module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace Repetition.Walk
open Real

/-- Logarithmic moment of a centered Bernoulli variable. -/
def bern (x b : ℝ) := log (1-x + x*exp b) - x*b

def tilt (x b : ℝ) := x*exp b / (1-x + x*exp b) - x

def cost (x a b : ℝ) := bern x b + (1-a)*b^2

variable {x a b d h k : ℝ}

theorem denom (lo : 0 ≤ x) (hi : x ≤ 1) (b : ℝ) :
    0 < 1-x + x*exp b := by
  rcases lo.eq_or_lt with z|p
  · simp [← z]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hi) (mul_pos p (exp_pos _))

theorem bern_deriv (lo : 0 ≤ x) (hi : x ≤ 1) (b : ℝ) :
    HasDerivAt (bern x) (tilt x b) b := by
  have z := (((hasDerivAt_exp b).const_mul x).const_add (1-x)).log (denom lo hi b).ne'
  have h := z.fun_sub ((hasDerivAt_id' b).const_mul x)
  rw [mul_one] at h
  exact h

theorem tilt_le (lo : 0 ≤ x) (hi : x ≤ 1) (b : ℝ) : |tilt x b| ≤ |b| := by
  have pos := denom lo hi b
  have hx : 0 ≤ 1 - x := sub_nonneg.mpr hi
  have q : tilt x b = (x*(1-x)*(exp b - 1))/(1-x+x*exp b) := by
    unfold tilt
    field_simp
    ring
  rw [q,abs_div,abs_of_pos pos,abs_mul,abs_of_nonneg (mul_nonneg lo hx),div_le_iff₀ pos]
  rcases le_total 0 b with p|p
  · have bp : 0 ≤ exp b - 1 := by linarith [add_one_le_exp b]
    have cap : exp b - 1 ≤ b * exp b := by
      have w := mul_le_mul_of_nonneg_right (add_one_le_exp (-b)) (exp_pos b).le
      rw [← exp_add,neg_add_cancel,exp_zero] at w
      linarith
    rw [abs_of_nonneg bp,abs_of_nonneg p]
    apply (mul_le_mul_of_nonneg_left cap (mul_nonneg lo hx)).trans
    have step : x * (1-x) * exp b ≤ 1-x+x*exp b :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right lo (by linarith : 1-x ≤ 1))
        (exp_pos _).le) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left step p]
  · have bp : exp b - 1 ≤ 0 := sub_nonpos.mpr (exp_le_one_iff.mpr p)
    rw [abs_of_nonpos bp,abs_of_nonpos p]
    have cap : -(exp b - 1) ≤ -b := by linarith [add_one_le_exp b]
    apply (mul_le_mul_of_nonneg_left cap (mul_nonneg lo hx)).trans
    have step : x * (1-x) ≤ 1-x+x*exp b :=
      le_trans (mul_le_of_le_one_left hx hi) (le_add_of_nonneg_right (mul_nonneg lo (exp_pos _).le))
    nlinarith [mul_le_mul_of_nonneg_left step (neg_nonneg.mpr p)]

theorem bern_step (lo : 0 ≤ x) (hi : x ≤ 1) (b d : ℝ) :
    bern x (b+d) - bern x b ≤ (|b| + |d|) * |d| := by
  have cont : Continuous (bern x) := continuous_iff_continuousAt.mpr fun y =>
    (bern_deriv lo hi y).continuousAt
  have lim (c : ℝ) (h : |c-b| ≤ |d|) : tilt x c * d ≤ (|b|+|d|)*|d| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (tilt_le lo hi c).trans
    calc
      |c| = |b+(c-b)| := by ring_nf
      _ ≤ |b| + |c-b| := abs_add_le _ _
      _ ≤ _ := by linarith
  rcases lt_trichotomy d 0 with neg|z|pos
  · obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope (bern x) (tilt x)
      (show b+d < b by linarith) cont.continuousOn (fun c _ => bern_deriv lo hi c)
    have t := (eq_div_iff (by linarith : b-(b+d) ≠ 0)).mp eq
    have g := lim c (by rw [abs_of_neg neg,abs_le]; constructor <;> linarith [hc.1,hc.2])
    linarith
  · simp [z]
  · obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope (bern x) (tilt x)
      (show b < b+d by linarith) cont.continuousOn (fun c _ => bern_deriv lo hi c)
    have t := (eq_div_iff (by linarith : b+d-b ≠ 0)).mp eq
    have g := lim c (by rw [abs_of_pos pos,abs_le]; constructor <;> linarith [hc.1,hc.2])
    linarith

theorem cost_step (lo : 0 ≤ x) (hi : x ≤ 1) (base : 0 ≤ a)
    (gain : 0 ≤ h) (cap : a + h ≤ 1) (drop : 0 ≤ k) (cs : d^2 ≤ h*k) :
    cost x (a+h) (b+d) ≤ cost x a b + 5*k := by
  have dd : d^2 ≤ k := cs.trans (mul_le_of_le_one_left drop (by linarith))
  have cross : 3*|b| *|d| ≤ h*b^2 + 3*k := by
    rcases gain.eq_or_lt with z|p
    · have dz : d = 0 := by nlinarith [show d^2 ≤ 0 by simpa [← z] using cs]
      simp [dz,← z,drop]
    apply le_of_mul_le_mul_left _ p
    have sq := sq_nonneg (2*h*|b| - 3*|d|)
    rw [sub_sq,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs] at sq
    nlinarith [mul_nonneg gain drop]
  have rest : (1-(a+h))*(2*b*d+d^2) ≤ 2*|b| *|d| + d^2 := by
    have s := le_abs_self (b*d)
    rw [abs_mul] at s
    apply (mul_le_mul_of_nonneg_left
      (show 2*b*d+d^2 ≤ 2*|b| *|d|+d^2 by linarith) (sub_nonneg.mpr cap)).trans
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  unfold cost
  linarith [bern_step lo hi b d,sq_abs d]

theorem cost_start (lo : 0 ≤ x) (hi : x ≤ 1) (base : 0 ≤ a)
    (cap : a ≤ 1) (drop : 0 ≤ k) (cs : b^2 ≤ a*k) :
    cost x a b ≤ 5*k := by
  have z : cost x 0 0 = 0 := by simp [cost,bern]
  simpa only [zero_add,z] using
    (cost_step (b := 0) lo hi le_rfl base (by simpa) drop cs)

theorem cost_end (frozen : x = 0 ∨ x = 1) (cap : a ≤ 1) (b : ℝ) :
    0 ≤ cost x a b := by
  have base : bern x b = 0 := by rcases frozen with h|h <;> simp [bern,h]
  simp only [cost,base,zero_add]
  exact mul_nonneg (sub_nonneg.mpr cap) (sq_nonneg _)

theorem cost_exp (lo : 0 ≤ x) (hi : x ≤ 1) (a b : ℝ) :
    exp (x*b + cost x a b) = exp ((1-a)*b^2) * (1-x+x*exp b) := by
  unfold cost bern
  rw [show x*b+(log (1-x+x*exp b)-x*b+(1-a)*b^2) = (1-a)*b^2 + log (1-x+x*exp b) by ring]
  rw [exp_add,exp_log (denom lo hi b)]

theorem mix_exp {y z r s : ℝ} (yl : 0 ≤ y) (yu : y ≤ 1) (zl : 0 ≤ z) (zu : z ≤ 1)
    (pr : 0 ≤ r) (ps : 0 ≤ s) (sum : r+s=1) (mean : r*y+s*z=x) (a b : ℝ) :
    r*exp ((y-x)*b+cost y a b) + s*exp ((z-x)*b+cost z a b) = exp (cost x a b) := by
  have lo : 0 ≤ x := mean ▸ add_nonneg (mul_nonneg pr yl) (mul_nonneg ps zl)
  have hi : x ≤ 1 := by nlinarith
  apply mul_left_cancel₀ (exp_pos (x*b)).ne'
  rw [mul_add,mul_left_comm (exp (x*b)) r,mul_left_comm (exp (x*b)) s,← exp_add,← exp_add,← exp_add]
  rw [show x*b+((y-x)*b+cost y a b) = y*b+cost y a b by ring,
      show x*b+((z-x)*b+cost z a b) = z*b+cost z a b by ring,
      cost_exp yl yu,cost_exp zl zu,cost_exp lo hi]
  rw [← mean]
  linear_combination exp ((1-a)*b^2) * sum

end Repetition.Walk
