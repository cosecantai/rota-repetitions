module
public import RotaRepetitions.Signal

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price
variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {h : Fin n}

theorem project (w : Finset E → ℚ) (z : E → ℕ)
    (eq : ∀ e, ∑ U, w U * indicator U e = z e) (f : E → ℤ) :
    ∑ U, (w U : ℝ) * (∑ e ∈ U, (f e:ℝ)) = ∑ e, (z e:ℝ) * (f e:ℝ) := by
  have read e : ∑ U, (w U:ℝ) * (indicator U e:ℝ) = (z e:ℝ) := by exact_mod_cast eq e
  simp only [← read,sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  rw [← mul_sum]
  simp [indicator,apply_ite,ite_mul]

theorem Corrections.round (C : Corrections ρ B h) (sq : Square ρ B)
    (w : Finset E → ℚ) (nn : ∀ U, 0 ≤ w U) (t : ℕ) (len : ∑ U, w U = t)
    (good : ∀ U, w U ≠ 0 → Rep ρ B U)
    (z : E → ℕ) (eq : ∀ e, ∑ U, w U * indicator U e = z e) (H : ℕ)
    (D : ℝ) (pos : 0 < D) (scale : 49*Real.sqrt (Walk.levels n)*D ≤ H)
    (bd : ∀ T, w T ≠ 0 →
      ∑ q, (∑ e ∈ T, (C.weight q e : ℝ))^2 ≤ D^2) :
    ∃ b, Valid ρ B b ∧ (∑ U, b U) = t ∧ Tolerable C (fun e => (z e:ℤ)-usage b e) H := by
  obtain ⟨b,off,mass,err⟩ := Walk.roundVector
    (fun U : Finset E => fun q => ∑ e ∈ U, (C.weight q e : ℝ))
    D pos (signalCard sq (Nat.zero_lt_of_lt h.isLt)) w nn t len bd
  refine ⟨b,fun U ne => good U (fun z => ne (off U z)),mass,C.tolerates _ _ (fun q => ?_)⟩
  have a := project (fun T => (b T:ℚ)) _ (usage_cast b) (C.weight q)
  simp only [Rat.cast_natCast] at a
  specialize err q
  rw [a,project w _ eq,abs_sub_comm,← sum_sub_distrib] at err
  have result := err.trans scale
  simp only [← sub_mul] at result
  exact_mod_cast result

theorem assemble (sq : Square ρ B) (sat : Saturated ρ B) (C : Corrections ρ B h) (H k : ℕ)
    (full : ∀ c, Valid ρ B c → Limited ρ n c (budget n H) →
      ∃ b, Valid ρ B b ∧ (∑ U, (c+b) U) = k*n ∧
        Tolerable C (fun e => (k:ℤ)-usage (c+b) e) H) : Decomposition ρ B k := by
  obtain ⟨c,hc,lim,res⟩ := C.reserve sq H
  obtain ⟨b,hb,len,small⟩ := full _ hc lim
  obtain ⟨zero,tight⟩ := residualZero sq sat k _ (validAdd hc hb) len
  obtain ⟨d,hd,change⟩ := res _ zero tight small
  have used (e) : usage (d+b) e = k := by
    have eq := change e
    rw [usageAdd] at eq ⊢
    omega
  refine ⟨d+b,?_,validAdd hd hb,fun e => ?_⟩
  · have total := exactOn (validAdd hd hb) (A := B h) (r := 1) (fun _ ht => ht.one h)
    simp only [used,sum_const,smul_eq_mul,sq.size,mul_one] at total
    rw [← total,mul_comm]
  · simpa [usage,occurs] using used e

theorem wholeHull (sq : Square ρ B) (sat : Saturated ρ B) (C : Corrections ρ B h) (k : ℕ)
    (large : budget n (98*n*depth n) ≤ k) : Decomposition ρ B k := by
  have pos := Nat.zero_lt_of_lt h.isLt
  apply assemble sq sat C (98*n*depth n)
  intro c hc lim
  obtain ⟨w,nn,len,good,target⟩ := lim.complete sq sat hc h k large
  let D := 2*(n:ℝ)*Real.sqrt (Walk.levels n)
  have dp : 0 < D := by unfold D Walk.levels; positivity
  have scale : 49*Real.sqrt (Walk.levels n)*D ≤ ((98*n*depth n : ℕ):ℝ) := by
    have eq : (depth n:ℝ) = Walk.levels n := by simp [depth,Walk.levels,add_comm]
    rw [Nat.cast_mul,Nat.cast_mul,eq]
    norm_num
    unfold D
    have sqr := Real.sq_sqrt (show 0 ≤ Walk.levels n by unfold Walk.levels; positivity)
    nlinarith [congrArg (fun t : ℝ => n*t) sqr]
  obtain ⟨b,hb,bl,err⟩ := C.round sq w nn _ len good _ target _ D dp scale
    (fun T ht => C.basis sq T (good T ht))
  refine ⟨b,hb,?_,?_⟩
  · simp only [Pi.add_apply,sum_add_distrib,bl]
    exact Nat.add_sub_of_le ((lim.length sq hc h).trans (Nat.mul_le_mul_right _ large))
  · have used e := (lim.used e).trans large
    simpa only [usageAdd,Nat.cast_add,Nat.cast_sub (used _),sub_add_eq_sub_sub] using err

end Repetition.Price

namespace Repetition
open Price
variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

theorem quadraticLogBound (h : Square ρ B) (pos : 0 < n) (k : ℕ)
    (large : 7056000*n^2*(depth n)^2 ≤ k) : Decomposition ρ B k := by
  obtain ⟨σ,sq,le,sat⟩ := refinement h
  obtain ⟨C⟩ := Price.corrections sq sat ⟨0,pos⟩
  have size : budget n (98*n*depth n) ≤ k :=
    (show budget n (98*n*depth n) = 7056000*n^2*(depth n)^2 by unfold budget; ring).trans_le large
  obtain ⟨c,mass,valid,counts⟩ := wholeHull sq sat C k size
  refine ⟨c,mass,fun U ne => ?_,counts⟩
  have hu := valid U ne
  exact ⟨hu.sub,hu.one,le_antisymm (h.law.bound U) (hu.indep.symm.trans_le (le U))⟩

/-- Input bases may overlap. Distinguish every occurrence and take k copies. -/
theorem matroidQuadraticLogBound {α : Type*} (M : Matroid α) (lab : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => lab (i,j)))
    (k : ℕ) (large : 7056000*n^2*(depth n)^2 ≤ k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn lab ↑U ∧ M.IsBase (lab '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  have sq := matroidSquare M lab hn rank rows
  exact liftCounts M lab rank sq (quadraticLogBound sq hn k large)

end Repetition
