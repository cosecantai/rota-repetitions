module
public import RotaRepetitions.RepetitionBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Finset Real
namespace Repetition
open Price Walk

def fillConstant : ℕ := 64 + ⌈10*exp 32⌉₊
def mainConstant : ℝ := 32 * (9*72000*3922 + 2*(fillConstant:ℝ))

theorem logScale (n : ℕ) (p : 0 < n) : levels n ≤ 4*log (2*(n:ℝ)) := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have lo : (1:ℝ)/2 ≤ log 2 := by
    apply (le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mpr
    exact (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).trans (by norm_num)
  rw [log_mul (by norm_num) (by positivity)]
  unfold levels
  by_cases one : n = 1
  · subst n
    simp
    linarith
  let k := Nat.clog 2 n - 1
  have top : (2:ℝ)^k ≤ (n:ℝ) := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)).le
  have lower := log_le_log (by positivity) top
  rw [log_pow] at lower
  have small : (Nat.clog 2 n:ℝ) ≤ k+1 := by exact_mod_cast (show Nat.clog 2 n ≤ k+1 by unfold k; omega)
  linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) k),log_nonneg nn]

theorem thresholdScale (n : ℕ) (p : 0 < n) :
    (threshold n:ℝ) ≤ mainConstant * (n:ℝ)^(3/2:ℝ) * log (2*(n:ℝ))^(5/2:ℝ) := by
  let l := levels n
  let z := log (2*(n:ℝ))
  have lp : 1 ≤ l := (Tail.levelsRange p).1
  have upper : l ≤ 4*z := logScale n p
  have zp : 0 < z := by linarith
  have np : 0 < (n:ℝ) := by positivity
  have a : 1 ≤ √(n:ℝ) := le_sqrt_of_sq_le (by simpa using (show 1 ≤ (n:ℝ) by exact_mod_cast p))
  have b : 1 ≤ √l := le_sqrt_of_sq_le (by simpa using lp)
  have unit : 1 ≤ √(n:ℝ)*l*√l := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le a lp) b
  have bound : (marginNew n:ℝ) ≤ 3922*√(n:ℝ)*l*√l := by
    unfold marginNew
    rw [Nat.cast_succ]
    change (⌈3920*√(n:ℝ)*l*√l⌉₊:ℝ)+1 ≤ _
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 3920*√(n:ℝ)*l*√l by positivity)]
  have high : √l ≤ 2*√z := by
    apply (sqrt_le_sqrt upper).trans
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ)=2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
  have scale : l*l*√l ≤ 32*(z*z*√z) := by
    apply (mul_le_mul (mul_self_le_mul_self (by linarith) upper) high
      (sqrt_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  have cast : (depth n:ℝ) = l := by simp [l,levels,depth,add_comm]
  have fill : (tolerance n:ℝ) = fillConstant*l := by unfold tolerance fillConstant; rw [Nat.cast_mul,cast]
  have front : (threshold n:ℝ) = 9*(72000*n*l*(marginNew n:ℝ)) + 2*(fillConstant:ℝ)*l*n := by
    unfold threshold Price.budget
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      cast,fill]
    simp only [Nat.cast_ofNat]
    ring
  have logPower : z^(5/2:ℝ) = z*z*√z := by
    rw [show (5/2:ℝ) = (2:ℕ)+(1/2:ℝ) by norm_num,rpow_add zp,rpow_natCast,
      sqrt_eq_rpow,sq]
  have rankPower : (n:ℝ)^(3/2:ℝ) = n*√(n:ℝ) := by
    rw [show (3/2:ℝ) = 1+(1/2:ℝ) by norm_num,rpow_add np,rpow_one,sqrt_eq_rpow]
  change _ ≤ mainConstant * _ * z^(5/2:ℝ)
  rw [front,logPower,rankPower]
  unfold mainConstant
  have cost := mul_le_mul_of_nonneg_left bound (show 0 ≤ 9*72000*(n:ℝ)*l by positivity)
  have tail := mul_le_mul_of_nonneg_left unit (show 0 ≤ 2*(fillConstant:ℝ)*l*n by positivity)
  have full := mul_le_mul_of_nonneg_left scale
    (show 0 ≤ (9*72000*3922 + 2*(fillConstant:ℝ))*(n*√(n:ℝ)) by positivity)
  linarith

/-- Theorem 1. The constant is independent of the rank, ground type,
matroid, overlap of the input bases, and integral multiplicity. -/
theorem matroidMain :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} (n : ℕ) (M : Matroid α) (lab : Fin n × Fin n → α),
    0 < n → M.eRank = n → (∀ i, M.IsBase (Set.range fun j => lab (i,j))) →
    ∀ k : ℕ, C * (n:ℝ)^(3/2:ℝ) * log (2*(n:ℝ))^(5/2:ℝ) ≤ k →
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn lab ↑U ∧ M.IsBase (lab '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  refine ⟨mainConstant,by unfold mainConstant; positivity,fun {_} n M lab hn rank rows k large => ?_⟩
  exact matroidRepetitionBound M lab hn rank rows k
    (Nat.cast_le.mp ((thresholdScale n hn).trans large))

end Repetition
