module
public import RotaRepetitions.Features

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}

def LocalStock (R : Finset E) (c : Finset E → ℕ) : Prop :=
  ∀ A : Finset E, (∑ T, c T) * (A ∩ R).card ≤ (∑ e ∈ A, usage c e) + 3 * (∑ T, c T)

theorem LocalList.toStock {U : List (Finset E)} (h : LocalList R U) :
    LocalStock R (stock U) := by
  intro A
  let φ (e : E) : ℤ := if e ∈ A then 1 else 0
  have readout T : score φ T = ((A ∩ T).card : ℤ) := by
    rw [inter_comm]
    simp [score,φ]
  have eq (L : List (Finset E)) :
      (L.map (score φ)).sum = ((∑ e ∈ A, usage (stock L) e : ℕ) : ℤ) := by
    induction L with
    | nil => simp [usage,stock]
    | cons T l ih =>
      have step (e) : usage (stock (T::l)) e = occurs e T + usage (stock l) e := by
        simp [usage,stock,add_mul,sum_add_distrib]
      have count : ∑ e ∈ A, occurs e T = (A ∩ T).card := by simp [occurs]
      simp only [List.map_cons,List.sum_cons,ih,step,sum_add_distrib,readout,count,Nat.cast_add]
  have b := h φ (fun e => by unfold φ; split <;> norm_num)
    (fun e => by unfold φ; split <;> norm_num)
  rw [readout,eq] at b
  rw [stockMass]
  exact_mod_cast b

theorem LocalStock.add {c d : Finset E → ℕ} (h : LocalStock R c) (k : LocalStock R d) :
    LocalStock R (c+d) := by
  intro A
  simp only [usageAdd,Pi.add_apply,sum_add_distrib,add_mul,mul_add]
  have := h A
  have := k A
  omega

theorem localCombine {I : Type*} [Fintype I] (m : I → ℕ) {f : I → Finset E → ℕ}
    (h : ∀ i, LocalStock R (f i)) : LocalStock R (combine m f) := by
  intro A
  have mass : (∑ T, combine m f T) = ∑ i, m i * (∑ T, f i T) := by
    simp only [combine,mul_sum]; rw [sum_comm]
  simp only [mass,usageCombine]
  rw [sum_mul,mul_sum]
  rw [sum_comm (s := A),← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sum,mul_assoc,mul_left_comm 3,← mul_add]
  exact Nat.mul_le_mul_left _ (h i A)

/-- Prepare both signs of every instruction before the residual is known. -/
theorem Features.reserveTrades (F : Features ρ B R) (L : ℕ) :
    ∃ c, Valid ρ B c ∧ (∑ U, c U) ≤ Fintype.card (Instr E n) * (L*108) ∧ LocalStock R c ∧
      ∀ d : Instr E n → ℤ, (∀ q, |d q| ≤ L) →
        ∃ b, Valid ρ B b ∧ ∀ e, (usage b e : ℤ) =
          usage c e + ∑ q, d q * F.D q (atPoint e) := by
  have parts (q) : ∃ u v, Valid ρ B u ∧ Valid ρ B v ∧
      (∑ U, u U) + (∑ U, v U) ≤ 108 ∧ LocalStock R u ∧ LocalStock R v ∧
      ∀ e, (usage u e : ℤ) - usage v e = F.D q (atPoint e) := by
    obtain ⟨U,V,a,b,same,le,loc,loc2,eq⟩ := F.trade q
    exact ⟨stock U,stock V,stockValid U a,stockValid V b,
      by rw [stockMass,stockMass]; omega,loc.toStock,loc2.toStock,fun e => by rw [stockUsage,stockUsage,eq]⟩
  choose u v ok using parts
  let c := combine (fun _ => L) u + combine (fun _ => L) v
  have good (a b : Instr E n → ℕ) : Valid ρ B (combine a u + combine b v) :=
    validAdd (combineValid _ (fun q => (ok q).1)) (combineValid _ (fun q => (ok q).2.1))
  refine ⟨c,good _ _,?_,?_,?_⟩
  · simp only [c,Pi.add_apply,combine,sum_add_distrib]
    rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset (Instr E n))),← sum_add_distrib]
    calc
      _ ≤ ∑ _q : Instr E n, L * 108 := by
        apply sum_le_sum
        intro q _
        rw [← mul_sum,← mul_sum,← mul_add]
        exact Nat.mul_le_mul_left _ (ok q).2.2.1
      _ = _ := by simp
  · exact (localCombine _ (fun q => (ok q).2.2.2.1)).add
      (localCombine _ (fun q => (ok q).2.2.2.2.1))
  intro d bound
  let a q := ((L : ℤ) + d q).toNat
  let b q := ((L : ℤ) - d q).toNat
  refine ⟨combine a u + combine b v,good _ _,fun e => ?_⟩
  have step q :
      (a q : ℤ) * usage (u q) e + (b q : ℤ) * usage (v q) e =
      (L : ℤ) * usage (u q) e + (L : ℤ) * usage (v q) e + d q * F.D q (atPoint e) := by
    have bd := abs_le.mp (bound q)
    unfold a b
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),← (ok q).2.2.2.2.2 e]
    ring
  have all := sum_congr (s₁ := univ) rfl (fun q _ => step q)
  simp only [sum_add_distrib] at all
  simpa only [c,usageAdd,usageCombine,Nat.cast_add,Nat.cast_sum,Nat.cast_mul] using all

/-- Exact decomposition above a polynomial threshold, without a divisibility condition. -/
theorem quarticBound (h : Square ρ B) (pos : 0 < n) (k : ℕ)
    (large : 1080 * n^4 ≤ k) : Decomposition ρ B k := by
  obtain ⟨σ,sq,le,sat⟩ := refinement h
  have lift (U) (hu : Rep σ B U) : Rep ρ B U :=
    ⟨hu.sub,hu.one,le_antisymm (h.law.bound U) (hu.indep.symm.trans_le (le U))⟩
  have existsRep : ∃ R, Rep σ B R := by
    obtain ⟨c,len,val,_⟩ := factorialPeriod sq pos
    by_contra! fail
    have zero : (∑ U, c U) = 0 := by
      apply sum_eq_zero
      intro U _
      by_contra ne
      exact fail U (val U ne)
    exact (Nat.mul_pos (Nat.factorial_pos _) pos).ne' (len.symm.trans zero)
  obtain ⟨R,hr⟩ := existsRep
  let p : Fin n := ⟨0,pos⟩
  obtain ⟨F⟩ := featuresExist sq hr p
  obtain ⟨c,ok,cap,_,add⟩ := F.reserveTrades (5*n)
  have card : Fintype.card E = n*n := by
    rw [← card_univ,← h.cover,card_biUnion (h.sep.pairwise _)]
    simp [h.size]
  have upper : n * (∑ U, c U) ≤ k := by
    apply (Nat.mul_le_mul_left n cap).trans
    unfold Instr
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card]
    exact le_trans (le_of_eq (by ring : n * ((n*n+n*n) * (5*n*108)) = 1080*n^4)) large
  obtain ⟨a,nn,len,valid,target⟩ := reserve sq sat pos ok k upper
  obtain ⟨b,d,v,bound,eq⟩ := F.signedRound pos a nn valid _ len _ target
  obtain ⟨w,good,u⟩ := add d bound
  have used (e) : usage (w+b) e = k := by
    have hsum := u e
    rw [eq] at hsum
    have le : usage c e ≤ k := (usage_le c e).trans ((Nat.le_mul_of_pos_left _ pos).trans upper)
    rw [usageAdd]
    omega
  refine ⟨w+b,?_,fun U ne => lift U (validAdd good v U ne),fun e => ?_⟩
  · have total := exactOn (validAdd good v) (A := B p) (r := 1) (fun U hu => hu.one p)
    simp only [used,sum_const,smul_eq_mul,h.size,mul_one] at total
    rw [← total,mul_comm]
  · simpa [usage,occurs] using used e

/-- Input bases may overlap. Distinguish every occurrence and take k copies. -/
theorem matroidQuarticBound {α : Type*} (M : Matroid α) (π : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => π (i,j)))
    (k : ℕ) (large : 1080*n^4 ≤ k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn π ↑U ∧ M.IsBase (π '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  have sq := matroidSquare M π hn rank rows
  exact liftCounts M π rank sq (quarticBound sq hn k large)

end Repetition
