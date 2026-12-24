module
public import RotaRepetitions.LocalBad

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price.Measure

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {D : ℕ} {z : E → ℕ}
    (M : Measure ρ B D z)

include M in
theorem pick (sq : Square ρ B) (high : ∀ e, 2 ≤ z e) (large : 16*n ≤ D)
    (p : 0 < D) (c : E → ℝ) (nn : ∀ e, 0 ≤ c e)
    (cp : 0 < ∑ e, (z e:ℝ)*c e) :
    ∃ T, Rep ρ B T ∧ (∀ A, deficit ρ A T ≤ slack ρ D z A) ∧
      (D:ℝ) * (∑ e ∈ T, c e) ≤ 2*(∑ e, (z e:ℝ)*c e) := by
  classical
  choose G pos bill test using M.localBad sq high
  let S T := ∑ R, M.w R * G R T
  have ns T : 0 ≤ S T := sum_nonneg fun R _ => mul_nonneg (M.nonneg R) (pos R T)
  have bound : ∑ T, M.w T * S T ≤ (D:ℝ)*(2*n) := by
    simp only [S,mul_sum]
    rw [sum_comm]
    have step R : (∑ T, M.w T * (M.w R * G R T)) ≤ M.w R * (2*n) := by
      have g := mul_le_mul_of_nonneg_left (bill R) (M.nonneg R)
      rw [mul_sum] at g
      apply le_trans _ g
      exact le_of_eq (sum_congr rfl fun T _ => mul_left_comm _ _ _)
    apply (sum_le_sum (fun R _ => step R)).trans
    rw [← sum_mul,M.total]
  have dp : 0 < (D:ℝ) := by exact_mod_cast p
  have large' : 16*(n:ℝ) ≤ D := by exact_mod_cast large
  let C := ∑ e, (z e:ℝ)*c e
  let F T := 4*S T*C + ((D:ℝ)^2/2)*(∑ e ∈ T, c e)
  have cost : ∑ T, M.w T * F T ≤ D*((D:ℝ)*C) := by
    have eq T : M.w T * F T = 4*C*(M.w T*S T) + ((D:ℝ)^2/2)*(M.w T * ∑ e ∈ T,c e) :=
      by unfold F; ring
    simp only [eq,sum_add_distrib,← mul_sum,M.linear]
    change _ + _ * C ≤ _
    have ok : 4*(∑ T, M.w T * S T) ≤ (D:ℝ)^2/2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right ok (show 0 ≤ C from cp.le)]
  obtain ⟨T,ht,low⟩ : ∃ T, M.w T ≠ 0 ∧ F T ≤ D*C := by
    by_contra! no
    have some : ∃ T, M.w T ≠ 0 := by
      by_contra! zero
      exact dp.ne' (M.total.symm.trans (sum_eq_zero (fun T _ => zero T)))
    obtain ⟨U,hu⟩ := some
    have bad := sum_lt_sum (s := univ) (f := fun T => M.w T*(D*C))
      (g := fun T => M.w T*F T) (fun T _ => by
        by_cases zt : M.w T = 0
        · simp [zt]
        exact mul_le_mul_of_nonneg_left (no T zt).le (M.nonneg T))
      ⟨U,mem_univ _,mul_lt_mul_of_pos_left (no U hu) (lt_of_le_of_ne (M.nonneg U) (Ne.symm hu))⟩
    rw [← sum_mul,M.total] at bad
    exact bad.not_ge cost
  unfold F at low
  have cn := sum_nonneg (s := T) (fun e _ => nn e)
  have cp' : 0 < C := cp
  refine ⟨T,M.valid T ht,?_,?_⟩
  · intro A
    by_contra! bad
    have sl : 0 ≤ slack ρ D z A := by
      rw [← M.deficitMean]
      refine sum_nonneg fun U _ => ?_
      by_cases zero : M.w U = 0
      · simp [zero]
      exact mul_nonneg (M.nonneg _) (M.deficitNN sq _ _ zero)
    have sp : 0 < slack ρ D z A := sl.lt_of_ne (fun eq =>
      bad.ne (eq.symm.trans (M.deficitSmall sq _ _ ht eq.symm).symm))
    have amount R : M.w R ≤ M.w R * deficit ρ A R + 2 * (M.w R * G R T) := by
      by_cases zero : M.w R = 0
      · simp [zero]
      by_cases eq : (A ∩ R).card = ρ A
      · have g := test R A eq zero sp T bad
        linarith [mul_le_mul_of_nonneg_left g (M.nonneg R),mul_nonneg (M.nonneg R) (M.deficitNN sq A R zero)]
      have one : 1 ≤ deficit ρ A R := by
        have le := M.deficitNN sq A R zero
        have lo : (A ∩ R).card ≤ ρ A := by exact_mod_cast sub_nonneg.mp le
        have strict := Nat.succ_le_of_lt (lt_of_le_of_ne lo eq)
        unfold deficit
        rw [le_sub_iff_add_le,add_comm]
        exact_mod_cast strict
      linarith [mul_le_mul_of_nonneg_left one (M.nonneg R),mul_nonneg (M.nonneg R) (pos R T)]
    have q := sum_le_sum (s := univ) (fun R _ => amount R)
    rw [M.total,sum_add_distrib,M.deficitMean,← mul_sum] at q
    have upper : deficit ρ A T ≤ n :=
      (sub_le_self _ (Nat.cast_nonneg _)).trans
        (by exact_mod_cast (sq.law.mono (subset_univ A)).trans_eq sq.full)
    have useful : (D:ℝ) < 4*S T := by unfold S; linarith
    linarith [mul_lt_mul_of_pos_right useful cp',mul_nonneg
      (show (0:ℝ) ≤ (D:ℝ)^2/2 by positivity) cn]
  · change _ ≤ 2*C
    apply le_of_mul_le_mul_left _ dp
    linarith [mul_nonneg (ns T) cp'.le]

end Repetition.Price.Measure
