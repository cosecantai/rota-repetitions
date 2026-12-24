module
public import RotaRepetitions.Prescribe

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
open scoped RealInnerProductSpace
namespace Repetition.Tail
open Walk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

def slope (n : ℕ) := √(levels n)/(4*√(n:ℝ))

theorem levelsRange (pos : 0 < n) : 1 ≤ levels n ∧ levels n ≤ n := by
  have h : (Price.depth n:ℝ) ≤ n := by exact_mod_cast Price.depthLe pos
  simpa [levels,Price.depth,add_comm] using
    (show 1 ≤ (Price.depth n:ℝ) ∧ (Price.depth n:ℝ) ≤ n from
      ⟨by unfold Price.depth; push_cast; simp,h⟩)

theorem bounds (pos : 0 < n) : 0 < slope n ∧ slope n ≤ 1/4 := by
  obtain ⟨lo,hi⟩ := levelsRange pos
  have p : 0 < levels n := by linarith
  unfold slope
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [sqrt_le_sqrt hi])⟩

omit [InnerProductSpace ℝ V] in
theorem startCost (pos : 0 < n) (x : V) (short : ‖x‖ ≤ 4) {m : ℕ} (le : m ≤ n) :
    exp (m * drift (slope n) √(n:ℝ)) * potential (slope n) √(n:ℝ) x ≤ exp (5*levels n) := by
  let c := √(n:ℝ)
  let l := √(levels n)
  obtain ⟨lo,hi⟩ := levelsRange pos
  have rp := (bounds pos).1
  have nn : 0 < levels n := by linarith
  have cp : 0 < c := by unfold c; positivity
  have c1 : 1 ≤ c := by
    exact le_sqrt_of_sq_le (by simpa using (show 1 ≤ (n:ℝ) by exact_mod_cast pos))
  have l1 : 1 ≤ l := le_sqrt_of_sq_le (by simpa using lo)
  have ls : l^2 = levels n := sq_sqrt nn.le
  have cs : c^2 = n := sq_sqrt (by positivity)
  have sq : (smooth c x)^2 = ‖x‖^2 + c^2 := sq_sqrt (by positivity)
  have upper : smooth c x ≤ 5*c := by nlinarith [norm_nonneg x]
  have e : (n:ℝ)*drift (slope n) c = 2*l + l^2 := by
    change (n:ℝ)*(8*(l/(4*c))/c+16*(l/(4*c))^2) = _
    rw [← cs]
    field_simp
    ring
  have cap : slope n*smooth c x ≤ 5*l/4 := by
    apply (mul_le_mul_of_nonneg_left upper rp.le).trans
    change l/(4*c)*(5*c) ≤ _
    exact le_of_eq (by field_simp)
  unfold potential
  rw [← exp_add,exp_le_exp]
  change (m:ℝ)*drift (slope n) c + slope n*smooth c x ≤ _
  have mm : (m:ℝ) ≤ n := by exact_mod_cast le
  have gain : 0 ≤ drift (slope n) c := by unfold drift; positivity
  linarith [mul_le_mul_of_nonneg_right mm gain,show l ≤ levels n by nlinarith]

omit [InnerProductSpace ℝ V] in
theorem finishCost (pos : 0 < n) (x : V)
    (bound : potential (slope n) √(n:ℝ) x ≤ exp (10*levels n)) :
    ‖x‖ ≤ 40*√(n:ℝ)*√(levels n) := by
  have lp : 0 < levels n := lt_of_lt_of_le one_pos (levelsRange pos).1
  unfold potential at bound
  have b := exp_le_exp.mp bound
  apply le_of_mul_le_mul_left _ (bounds pos).1
  apply (mul_le_mul_of_nonneg_left (smoothLarge √(n:ℝ) x).1 (bounds pos).1.le).trans
  apply b.trans
  unfold slope
  field_simp
  nlinarith [sq_sqrt lp.le]

theorem discount (n : ℕ) : 2*(n:ℝ)*exp (5*levels n) ≤ exp (10*levels n) := by
  have two : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul two (rank_le n)
    (Nat.cast_nonneg _) (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  unfold levels
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]

end Repetition.Tail
