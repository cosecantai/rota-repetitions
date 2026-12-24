module
public import RotaRepetitions.Hull

@[expose] public section
noncomputable section
open Finset Real RotaAllocation RotaPacking
open scoped RealInnerProductSpace
namespace Repetition.Tail
open Walk Price

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E : Type*} [Fintype E] [DecidableEq E] {n d t : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

omit [Fintype E] [DecidableEq E] in
theorem rescale (B : Fin n → Finset E) (v : E → V) (a : ℝ) (T : Finset E) :
    centered B (fun e => a • v e) T = a • centered B v T := by
  simp only [centered,avg,rowMean,smul_sub,smul_sum]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => smul_comm _ _ _

theorem oracle (sq : Square ρ B) (p : 0 < n) (v : E → V) {a : ℝ} (ap : 0 < a)
    (unit : ∀ e, ‖v e‖ ≤ a) (w : V) :
    ∃ U, Rep ρ B U ∧ ‖centered B v U‖ ≤ a*(40*√(n:ℝ)*√(levels n)) ∧
      (2*(n:ℝ))*⟪centered B v U,w⟫ ≤ 1 ∧
      ∀ T, Rep ρ B T → (2*(n:ℝ))*⟪centered B v U,w⟫ ≤ ⟪centered B v T,w⟫ + 1 := by
  have small e : ‖a⁻¹ • v e‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap)]
    exact (inv_mul_le_iff₀ ap).mpr (by simpa using unit e)
  obtain ⟨U,hu,norm,le,cmp⟩ := support sq p (fun e => a⁻¹ • v e) small (a • w)
  simp only [rescale,real_inner_smul_left,real_inner_smul_right,
    mul_inv_cancel_left₀ ap.ne'] at le cmp
  rw [rescale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap),inv_mul_le_iff₀ ap] at norm
  exact ⟨U,hu,norm,le,cmp⟩

theorem innerHull (sq : Square ρ B) (p : 0 < n) (v : E → V) {a : ℝ} (ap : 0 < a)
    (unit : ∀ e, ‖v e‖ ≤ a) {z : E → ℕ} (M : Measure ρ B d z)
    (amount : 2*n*d ≤ t) :
    ∃ b : Finset E → ℚ, (∀ T, 0 ≤ b T) ∧
      (∀ T, b T ≠ 0 → Rep ρ B T ∧ ‖centered B v T‖ ≤ a*(40*√(n:ℝ)*√(levels n))) ∧
      (∑ T, b T) = t ∧ ‖(∑ T, (b T:ℝ) • centered B v T) -
        (∑ T, M.w T • centered B v T)‖ ≤ 1 := by
  apply approximate
  intro w
  obtain ⟨U,hu,small,low,pay⟩ := oracle sq p v ap unit w
  refine ⟨U,⟨hu,small⟩,?_⟩
  let x := ⟪centered B v U,w⟫
  have dBound : (2:ℝ)*n*d ≤ t := by exact_mod_cast amount
  have step T : M.w T * (2*(n:ℝ)*x - 1) ≤ M.w T * ⟪centered B v T,w⟫ := by
    by_cases off : M.w T = 0
    · simp [off]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (pay T (M.valid T off))) (M.nonneg _)
  have total := sum_le_sum (s := univ) (fun T _ => step T)
  rw [← sum_mul,M.total] at total
  rw [inner_sub_left,real_inner_smul_left,sum_inner]
  simp only [real_inner_smul_left]
  have top : (2:ℝ)*n*x ≤ 1 := low
  have ge : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have one : x ≤ 1 := by nlinarith
  change t*x - _ ≤ _
  linarith [mul_le_mul_of_nonneg_left one (sub_nonneg.mpr dBound),
    mul_le_mul_of_nonneg_right ge (Nat.cast_nonneg (α := ℝ) d)]

theorem centeredTotal (sq : Square ρ B) (p : 0 < n) (v : E → V) :
    (n:ℝ) • avg B v = ∑ e, v e := by
  simp only [avg,rowMean,sq.size,smul_sum,smul_inv_smul₀ (show (n:ℝ) ≠ 0 by positivity)]
  rw [← sum_biUnion (sq.sep.pairwise _),sq.cover]

theorem sumWeighted (v : E → V) (b : Finset E → ℝ) (center : V) :
    ∑ T, b T • ((∑ e ∈ T, v e) - center) =
      (∑ e, (∑ T, b T * pointFee e T) • v e) - (∑ T, b T) • center := by
  simp only [smul_sub,sum_sub_distrib,← sum_smul]
  congr 1
  simp only [sum_smul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun T _ => by simp [pointFee,ite_smul,smul_sum]

theorem target (sq : Square ρ B) (p : 0 < n) (v : E → V)
    {z : E → ℕ} (M : Measure ρ B d z) (l : ℕ) :
    (∑ T, M.w T • centered B v T) =
      (∑ e, ((z e+l:ℕ):ℝ) • v e) - ((d+l*n:ℕ):ℝ) • avg B v := by
  unfold centered
  rw [sumWeighted]
  simp only [M.mean,M.total,Nat.cast_add,Nat.cast_mul,add_smul,sum_add_distrib,
    ← smul_sum,mul_smul,centeredTotal sq p]
  abel

end Repetition.Tail
