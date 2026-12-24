module
public import RotaRepetitions.Slots

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price.Measure

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {D : ℕ} {z : E → ℕ}
    (M : Measure ρ B D z) {R : Finset E}

theorem localBad (sq : Square ρ B) (high : ∀ e, 2 ≤ z e) (R : Finset E) :
    ∃ G : Finset E → ℝ, (∀ T, 0 ≤ G T) ∧ (∑ T, M.w T * G T ≤ 2*n) ∧
      ∀ A, (A ∩ R).card = ρ A → M.w R ≠ 0 → 0 < slack ρ D z A →
        ∀ T, slack ρ D z A < deficit ρ A T → 1/2 ≤ G T := by
  classical
  by_cases zero : M.w R = 0
  · exact ⟨fun _ => 0,by simp,by simp,fun _ _ h => (h zero).elim⟩
  have hr := M.valid R zero
  obtain ⟨P,bal,spans⟩ := M.slots sq hr (fun e => by have := high e; omega)
  let I := ↥R
  let Y := {A : Finset E // (A ∩ R).card = ρ A ∧ 0 < slack ρ D z A}
  let σ (a : Y) := slack ρ D z a.val
  choose J size cover using fun a : Y => spans _ a.property.1
  let q (a : Y) (e : E) := (∑ i ∈ J a, P i e) - pointFee e a.val
  have nn a e : 0 ≤ q a e := sub_nonneg.mpr (cover a e)
  have mean a : ∑ e, (z e:ℝ)*q a e = σ a := by
    unfold q
    simp only [mul_sub,sum_sub_distrib,mul_sum]
    rw [sum_comm]
    simp only [bal,sum_const,nsmul_eq_mul,size]
    simp [σ,slack,pointFee,mul_comm]
  have small a (T : Finset E) : 2 * (∑ e ∈ T, q a e) ≤ σ a := by
    rw [← mean,mul_sum]
    apply (sum_le_sum (s := T) (fun e _ => mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ z e by exact_mod_cast high e) (nn a e))).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => mul_nonneg
      (Nat.cast_nonneg _) (nn a e))
  let Z (T : Finset E) (i : I) := 1 - ∑ e ∈ T, P i e
  let V (a : Y) := test (J a) (σ a)⁻¹
  have read (a : Y) (T : Finset E) :
      (∑ i, Z T i * V a i) =
        (deficit ρ a.val T - ∑ e ∈ T, q a e) / σ a := by
    have price : (∑ e ∈ T, pointFee e a.val) = ((a.val ∩ T).card:ℝ) := by
      rw [inter_comm]; simp [pointFee]
    simp only [Z,V,test,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
      ← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,size,
      deficit,q,price,div_eq_mul_inv]
    rw [sum_comm]
    ring
  have cost a : ∑ T, M.w T * |∑ i, Z T i * V a i| ≤ 2 := by
    have pos : 0 < σ a := a.property.2
    simp only [read,abs_div,abs_of_pos pos,← mul_div_assoc,← sum_div]
    apply (div_le_iff₀ pos).mpr
    have aux T : M.w T * |deficit ρ a.val T - ∑ e ∈ T, q a e| ≤
        M.w T * (deficit ρ a.val T + ∑ e ∈ T, q a e) := by
      by_cases off : M.w T = 0
      · simp [off]
      apply mul_le_mul_of_nonneg_left _ (M.nonneg T)
      have lo := M.deficitNN sq a.val T off
      have hi := sum_nonneg (s := T) (fun e _ => nn a e)
      rw [abs_le]
      constructor <;> linarith
    apply (sum_le_sum (fun T _ => aux T)).trans
    simp only [mul_add,sum_add_distrib,M.deficitMean,M.linear,mean]
    exact le_of_eq (by rw [two_mul])
  obtain ⟨G,hg,costG,all⟩ := dominate M.w M.nonneg Z V cost
  have card : Fintype.card I = n := by simp [I,repSize sq hr]
  rw [card] at costG
  refine ⟨G,hg,costG,fun A eq _ pos T bad => ?_⟩
  let a : Y := ⟨A,eq,pos⟩
  apply le_trans _ (all a T)
  rw [read]
  apply le_trans _ (le_abs_self _)
  apply (le_div_iff₀ (show 0 < σ a from pos)).mpr
  change σ a < deficit ρ a.val T at bad
  linarith [small a T]

end Repetition.Price.Measure
