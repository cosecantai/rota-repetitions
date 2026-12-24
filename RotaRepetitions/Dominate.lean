module
public import RotaRepetitions.Assembly

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

theorem dominate (w : X → ℝ) (nn : ∀ x, 0 ≤ w x) (Z : X → I → ℝ) (V : Y → I → ℝ)
    (cost : ∀ y, ∑ x, w x * |∑ i, Z x i * V y i| ≤ 2) :
    ∃ G : X → ℝ, (∀ x, 0 ≤ G x) ∧ (∑ x, w x * G x ≤ 2*Fintype.card I) ∧
      ∀ y x, |∑ i, Z x i * V y i| ≤ G x := by
  classical
  let z (i) := ∑ x, w x * |Z x i|
  have non i : 0 ≤ z i := sum_nonneg fun x _ => mul_nonneg (nn _) (abs_nonneg _)
  let D := 1+∑ i, z i
  have dp : 0 < D := by unfold D; exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => non i)
  let W : I ⊕ Y → I → ℝ := Sum.elim (fun i j => if j=i then D⁻¹ else 0) V
  have low (u) : ∑ x, w x * |∑ i, Z x i * W u i| ≤ 2 := by
    cases u with
    | inr y => exact cost y
    | inl i =>
      simp only [W,Sum.elim_inl,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,abs_mul,
        abs_of_pos (inv_pos.mpr dp),← mul_assoc,← sum_mul]
      rw [← div_eq_mul_inv,div_le_iff₀ dp]
      have le := single_le_sum (f := z) (fun j _ => non j) (mem_univ i)
      change z i ≤ 2*D
      unfold D
      linarith [non i]
  obtain ⟨f,select⟩ := selectTests W _ (inv_pos.mpr dp) (fun i => ⟨Sum.inl i,fun _ => rfl⟩)
  refine ⟨fun x => ∑ i, |∑ j, Z x j * W (f i) j|,fun _ => sum_nonneg fun _ _ => abs_nonneg _,
    ?_,fun y x => select (Sum.inr y) (Z x)⟩
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => low (f i))).trans (by simp [mul_comm])

structure Measure (ρ : Finset E → ℕ) (B : Fin n → Finset E) (D : ℕ) (z : E → ℕ) where
  w : Finset E → ℝ
  nonneg : ∀ T, 0 ≤ w T
  total : ∑ T, w T = D
  valid : ∀ T, w T ≠ 0 → Rep ρ B T
  mean : ∀ e, ∑ T, w T * pointFee e T = z e

def deficit (ρ : Finset E → ℕ) (A T : Finset E) : ℝ := ρ A - ((A ∩ T).card:ℝ)
def slack (ρ : Finset E → ℕ) (D : ℕ) (z : E → ℕ) (A : Finset E) : ℝ :=
  D * (ρ A : ℝ) - ∑ e ∈ A, (z e:ℝ)

namespace Measure

variable {D : ℕ} {z : E → ℕ} (M : Measure ρ B D z)

theorem linear (f : E → ℝ) :
    (∑ T, M.w T * ∑ e ∈ T, f e) = ∑ e, (z e:ℝ) * f e := by
  simp only [← M.mean,sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun T _ => by rw [← mul_sum]; simp [pointFee,ite_mul]

theorem count (A : Finset E) :
    (∑ T, M.w T * (A ∩ T).card) = ∑ e ∈ A, (z e:ℝ) := by
  have eq := M.linear (fun e => if e ∈ A then 1 else 0)
  simpa [inter_comm A] using eq

theorem deficitMean (A : Finset E) : ∑ T, M.w T * deficit ρ A T = slack ρ D z A := by
  simp only [deficit,slack,mul_sub,sum_sub_distrib,← sum_mul,M.total,M.count]

theorem deficitNN (sq : Square ρ B) (A T : Finset E) (ht : M.w T ≠ 0) :
    0 ≤ deficit ρ A T := by
  apply sub_nonneg.mpr
  exact_mod_cast (indep_subset sq.law (M.valid T ht).indep inter_subset_right).symm.trans_le
    (sq.law.mono (show A ∩ T ⊆ A from inter_subset_left))

theorem deficitSmall (sq : Square ρ B) (A T : Finset E) (ht : M.w T ≠ 0)
    (tight : slack ρ D z A = 0) : deficit ρ A T = 0 := by
  have nn U : 0 ≤ M.w U * deficit ρ A U := by
    by_cases e : M.w U = 0
    · simp [e]
    exact mul_nonneg (M.nonneg _) (M.deficitNN sq A _ e)
  have h := single_le_sum (f := fun U => M.w U * deficit ρ A U) (fun U _ => nn U) (mem_univ T)
  rw [M.deficitMean,tight] at h
  exact (mul_eq_zero.mp (le_antisymm h (nn T))).resolve_left ht

end Measure
end Repetition.Price
