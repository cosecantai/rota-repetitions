module
public import RotaRepetitions.Packing.Representatives
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E}

structure Square (ρ : Finset E → ℕ) (B : Fin n → Finset E) : Prop where
  law : RankLaw ρ
  sep : Separated B
  cover : univ.biUnion B = univ
  size : ∀ i, (B i).card = n
  base : ∀ i, ρ (B i) = n
  full : ρ univ = n

theorem Square.count (h : Square ρ B) (A : Finset E) : A.card ≤ n * ρ A := by
  have sub : A ⊆ univ.biUnion B := by rw [h.cover]; exact subset_univ _
  rw [← h.sep.sum_inter sub]
  calc
    _ ≤ ∑ _i : Fin n, ρ A := by
      apply sum_le_sum
      intro i _
      rw [← indep_subset h.law ((h.base i).trans (h.size i).symm)
        (show A ∩ B i ⊆ B i from inter_subset_right)]
      exact h.law.mono inter_subset_left
    _ = _ := by simp

/-- All-subset form of the residual test. The length is allowed to be zero.
The output weights give an actual fractional list with the requested marginals. -/
theorem remainder (h : Square ρ B) (z : E → ℚ) (D : ℚ) (hd : 0 ≤ D)
    (nn : ∀ e, 0 ≤ z e) (row : ∀ i, mass z (B i) = D)
    (test : ∀ A, mass z A ≤ D * ρ A) :
    ∃ w : Finset E → ℚ, (∀ U, 0 ≤ w U) ∧ (∑ U, w U) = D ∧
      (∀ U, w U ≠ 0 → Rep ρ B U) ∧ ∀ e, (∑ U, w U * indicator U e) = z e := by
  have total : mass z univ = D * n := by
    unfold mass
    conv_lhs => rw [← h.cover, sum_biUnion (h.sep.pairwise _)]
    change (∑ i, mass z (B i)) = _
    simp [row,mul_comm]
  rcases hd.eq_or_lt with eq | pos
  · subst D
    refine ⟨fun _ => 0,by simp,by simp,by simp,fun e => ?_⟩
    have le := test {e}
    simp [mass] at le
    simpa using le_antisymm (nn e) le
  let x := fun e => z e / D
  have split (A : Finset E) : mass x A = mass z A / D := by
    simp [x,mass,div_eq_mul_inv,sum_mul]
  have fx : Fractional ρ B x := by
    refine ⟨fun e => div_nonneg (nn e) pos.le,?_,?_,?_,?_⟩
    · simp [h.cover]
    · intro A
      rw [split,div_le_iff₀ pos,mul_comm]
      exact test A
    · intro i
      rw [split,row,div_self pos.ne']
    · unfold Tight
      rw [split,total,h.full,mul_div_cancel_left₀ _ pos.ne']
  obtain ⟨w,hw,eq⟩ := Fractional.realizes h.law h.sep fx
  refine ⟨fun U => D * w U,fun U => mul_nonneg pos.le (hw.nn U),?_,?_,?_⟩
  · rw [← mul_sum,hw.total,mul_one]
  · exact fun U hu => hw.support U (right_ne_zero_of_mul hu)
  · intro e
    simp only [mul_assoc,← mul_sum,eq,x,mul_div_cancel₀ _ pos.ne']

theorem balanced (h : Square ρ B) :
    ∃ w : Finset E → ℚ, (∀ U, 0 ≤ w U) ∧ (∑ U, w U) = n ∧
      (∀ U, w U ≠ 0 → Rep ρ B U) ∧ ∀ e, (∑ U, w U * indicator U e) = 1 := by
  apply remainder h (fun _ => 1) n (Nat.cast_nonneg _) (by simp)
  · simp [mass,h.size]
  · intro A
    simp only [mass,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h.count A

def Decomposition (ρ : Finset E → ℕ) (B : Fin n → Finset E) (k : ℕ) : Prop :=
  ∃ c : Finset E → ℕ, (∑ U, c U) = k * n ∧ (∀ U, c U ≠ 0 → Rep ρ B U) ∧
    ∀ e, (∑ U, if e ∈ U then c U else 0) = k

theorem clearDen (q : ℚ) (nn : 0 ≤ q) (k : ℕ) (d : q.den ∣ k) :
    ∃ c : ℕ, (c : ℚ) = k * q := by
  obtain ⟨m,rfl⟩ := d
  refine ⟨m * q.num.toNat,?_⟩
  have a : (q.num.toNat : ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr nn)
  have b : (q.den : ℚ) * q = q.num :=
    (mul_comm _ _).trans ((eq_div_iff (by exact_mod_cast q.den_pos.ne')).mp q.num_div_den.symm)
  rw [Nat.cast_mul,Nat.cast_mul,a,mul_comm (q.den : ℚ),mul_assoc,b]

/-- A common period for exact integral decompositions. It can depend on
the instance. No estimate on this period is asserted. -/
theorem multiples (h : Square ρ B) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, d ∣ k → Decomposition ρ B k := by
  obtain ⟨w,nn,total,supp,eq⟩ := balanced h
  refine ⟨∏ U, (w U).den, prod_pos fun U _ => (w U).den_pos, ?_⟩
  intro k hk
  choose c hc using fun U => clearDen (w U) (nn U) k
    ((dvd_prod_of_mem (fun V => (w V).den) (mem_univ U)).trans hk)
  refine ⟨c,?_,?_,?_⟩
  · have a : (∑ U, (c U : ℚ)) = (k : ℚ) * n := by
      simp only [hc,← mul_sum,total]
    exact_mod_cast a
  · intro U hu
    apply supp
    intro he
    have a := hc U
    simp [he,hu] at a
  · intro e
    have a : (∑ U, if e ∈ U then (c U : ℚ) else 0) = (k : ℚ) := by
      calc
        _ = ∑ U, (k : ℚ) * (w U * indicator U e) := by
          apply sum_congr rfl
          intro U _
          by_cases mem : e ∈ U <;> simp [indicator,mem,hc]
        _ = _ := by rw [← mul_sum,eq,mul_one]
    exact_mod_cast a

def row (i : Fin n) := univ.image (fun k : Fin n => (i,k))

theorem matroidSquare {α : Type*} (M : Matroid α) (π : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => π (i,j))) :
    Square (occRank M π) row := by
  have sep : Separated (row (n := n)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    simp [row] at ha hb
    exact ne (ha.trans hb.symm)
  have cover : univ.biUnion (row (n := n)) = univ := by
    ext ⟨a,b⟩
    simp [row]
  have base (i : Fin n) : occRank M π (row i) = n := by
    have hh := occRank_cast M π (row i)
    rw [row,coe_image,coe_univ,Set.image_image,Set.image_univ] at hh
    change _ = M.eRk (Set.range fun j => π (i,j)) at hh
    rw [(rows i).eRk_eq_eRank,rank] at hh
    exact_mod_cast hh
  have sq : Square (occRank M π) row := by
    refine ⟨occRank_law M π, sep, cover, ?_, base, le_antisymm ?_ ?_⟩
    · intro i
      rw [row,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      simp
    · have h := M.eRk_le_eRank (π '' ((univ : Finset (Fin n × Fin n)) : Set _))
      rw [← occRank_cast, rank] at h
      exact_mod_cast h
    · exact (base ⟨0,hn⟩).symm.trans_le ((occRank_law M π).mono (subset_univ _))
  exact sq

theorem liftCounts {α : Type*} (M : Matroid α) (π : Fin n × Fin n → α)
    (rank : M.eRank = n) (sq : Square (occRank M π) row)
    {k : ℕ} (hc : Decomposition (occRank M π) row k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn π ↑U ∧ M.IsBase (π '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  have sep := sq.sep
  obtain ⟨c,total,valid,eq⟩ := hc
  refine ⟨c,total,fun U hu => ?_,eq⟩
  have good := valid U hu
  have size : U.card = n := by
    rw [← sep.sum_inter good.sub]
    simp [inter_comm U,good.one]
  have hr : M.eRk (π '' (U : Set (Fin n × Fin n))) = U.card := by rw [← occRank_cast,good.indep]
  have same : (π '' (U : Set (Fin n × Fin n))).encard = (U : Set (Fin n × Fin n)).encard := by
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← hr]
    exact M.eRk_le_encard _
  have hfin := U.finite_toSet.image π
  have hind : M.Indep (π '' (U : Set (Fin n × Fin n))) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr
      (by rw [hr,same,Set.encard_coe_eq_coe_finsetCard])
  exact ⟨good.one,U.finite_toSet.injOn_of_encard_image_eq same,
    hind.isBase_of_eRk_ge hfin (by rw [rank,hr,size])⟩

/-- Every positive-rank square has an exact decomposition at all multiples
of some positive period, even with overlapping input bases. -/
theorem matroidMultiples {α : Type*} (M : Matroid α) (π : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => π (i,j))) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, d ∣ k →
      ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn π ↑U ∧ M.IsBase (π '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  have sq := matroidSquare M π hn rank rows
  obtain ⟨d,hd,all⟩ := multiples sq
  exact ⟨d,hd,fun k div => liftCounts M π rank sq (all k div)⟩

end Repetition
