module
public import RotaRepetitions.Pick

@[expose] public section
noncomputable section
open Finset Real RotaAllocation RotaPacking
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {D N : ℕ} {z : E → ℕ}

def rate (N D : ℕ) := exp (-32*D/N) / 2
def energy (N D : ℕ) (z : E → ℕ) := ∑ e, exp (-rate N D * z e)

theorem ratePos (N D) : 0 < rate N D := by unfold rate; positivity
theorem rateLow (N D) : rate N D ≤ 1/2 := by
  unfold rate
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem rateStep (big : 32 ≤ N) (late : N ≤ 4*(D+1)) :
    4 * rate N D ≤ ((D:ℝ)+1)*(rate N D-rate N (D+1)) := by
  have hi : (32:ℝ) ≤ N := by exact_mod_cast big
  have lo : (N:ℝ) ≤ 4*(D+1:ℝ) := by exact_mod_cast late
  have pos : 0 < (N:ℝ) := by linarith
  have step : rate N (D+1) ≤ rate N D * (1 - 16/N) := by
    have nn : 0 ≤ (32:ℝ)/N := by positivity
    have cap : (32:ℝ)/N ≤ 1 := (div_le_one pos).mpr hi
    have eq : (16:ℝ)/N = (32/N)/2 := by ring
    have bound := mul_le_mul_of_nonneg_left (add_one_le_exp (32/N)) (show 0 ≤ 1-16/(N:ℝ) by rw [eq]; linarith)
    have estimate : exp (-(32/(N:ℝ))) ≤ 1-16/N := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      rw [eq] at bound ⊢
      nlinarith [mul_nonneg nn (sub_nonneg.mpr cap)]
    unfold rate
    rw [Nat.cast_add,Nat.cast_one,show -32*((D:ℝ)+1)/N = -32*D/N + -(32/N) by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_left estimate (exp_pos (-32*D/(N:ℝ))).le]
  have gap : 16 * rate N D ≤ N * (rate N D-rate N (D+1)) := by
    have := mul_le_mul_of_nonneg_left step pos.le
    field_simp at this
    linarith
  have diff : 0 ≤ rate N D-rate N (D+1) :=
    nonneg_of_mul_nonneg_right (le_trans (by have := ratePos N D; positivity) gap) pos
  linarith [mul_le_mul_of_nonneg_right lo diff]

theorem energyStep (z : E → ℕ) (big : 32 ≤ N) (late : N ≤ 4*(D+1))
    (T : Finset E) (high : ∀ e, 2 ≤ z e)
    (low : ((D:ℝ)+1)*(∑ e ∈ T, exp (-rate N D*z e)) ≤
      2*(∑ e, (z e:ℝ)*exp (-rate N D*z e))) :
    energy N D (fun e => z e - occurs e T) ≤ energy N (D+1) z := by
  let r := rate N D
  let t := rate N (D+1)
  let c (e) := exp (-r*z e)
  have pos : 0 < r := ratePos N D
  have half : r ≤ 1/2 := rateLow N D
  have upper : exp r ≤ 1+2*r := by
    apply (exp_bound_div_one_sub_of_interval pos.le (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have new e : exp (-r*((z e - occurs e T : ℕ):ℝ)) ≤ c e + 2*r*(if e ∈ T then c e else 0) := by
    by_cases m : e ∈ T
    · have a : 1 ≤ z e := by have := high e; omega
      simp only [occurs,m,ite_true,Nat.cast_sub a,Nat.cast_one]
      rw [show -r*((z e:ℝ)-1) = -r*z e + r by ring,exp_add]
      unfold c
      linarith [mul_le_mul_of_nonneg_left upper (exp_pos (-r*z e)).le]
    simp [occurs,m,c]
  have old e : c e + (r-t)*((z e:ℝ)*c e) ≤ exp (-t*z e) := by
    have a := mul_le_mul_of_nonneg_left (add_one_le_exp ((r-t)*z e)) (exp_pos (-r*z e)).le
    rw [← exp_add,show -r*z e+(r-t)*z e = -t*z e by ring] at a
    unfold c
    linarith
  apply (sum_le_sum (s := univ) (fun e _ => new e)).trans
  apply le_trans _ (sum_le_sum (s := univ) (fun e _ => old e))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
  apply add_le_add_right
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ)+1 by positivity)
  have sl : 4*r ≤ ((D:ℝ)+1)*(r-t) := rateStep big late
  have nn : 0 ≤ ∑ e, (z e:ℝ)*c e := sum_nonneg fun e _ => by unfold c; positivity
  change ((D:ℝ)+1)*(∑ e ∈ T, c e) ≤ 2*(∑ e, (z e:ℝ)*c e) at low
  linarith [mul_le_mul_of_nonneg_right sl nn,mul_le_mul_of_nonneg_left low pos.le]

end Repetition.Price
