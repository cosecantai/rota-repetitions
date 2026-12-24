module
public import RotaRepetitions.Improve

@[expose] public section
noncomputable section
open Finset Real RotaAllocation RotaPacking
open scoped RealInnerProductSpace
namespace Repetition.Tail

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def smooth (c : ℝ) (x : V) := √(‖x‖^2 + c^2)

def potential (r c : ℝ) (x : V) := exp (r*smooth c x)

def drift (r c : ℝ) := 8*r/c + 16*r^2

omit [InnerProductSpace ℝ V] in
theorem smoothLarge (c : ℝ) (x : V) : ‖x‖ ≤ smooth c x ∧ c ≤ smooth c x := by
  unfold smooth
  exact ⟨le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem smoothStep {c : ℝ} (cp : 0 < c) (x y : V) (small : ‖y‖ ≤ 4) :
    smooth c (x+y) ≤ smooth c x + ⟪y,x⟫ / smooth c x + 8/c := by
  have hi := (smoothLarge c x).2
  have pos := cp.trans_le hi
  have h (a : V) : (smooth c a)^2 = ‖a‖^2 + c^2 := sq_sqrt (by positivity)
  have g := h (x+y)
  rw [norm_add_sq_real,real_inner_comm] at g
  have rc : smooth c x*(8/c) ≥ 8 := by
    rw [← mul_div_assoc,ge_iff_le,le_div_iff₀ cp]; linarith
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add,mul_add,mul_div_cancel₀ _ pos.ne']
  nlinarith [h x,sq_nonneg (smooth c (x+y)-smooth c x),norm_nonneg y]

theorem potentialStep {r c : ℝ} (rp : 0 ≤ r) (small : r ≤ 1/4) (cp : 0 < c)
    (x y : V) (short : ‖y‖ ≤ 4) :
    potential r c (x+y) ≤ potential r c x * exp (drift r c) +
      (potential r c x * exp (8*r/c) * r / smooth c x) * ⟪y,x⟫ := by
  have le := smoothLarge c x
  have dp := cp.trans_le le.2
  let t := r * ⟪y,x⟫ / smooth c x
  have t0 : |t| ≤ 4*r := by
    unfold t
    rw [abs_div,abs_mul,abs_of_pos dp,abs_of_nonneg rp,div_le_iff₀ dp]
    have ok := (abs_real_inner_le_norm y x).trans (mul_le_mul short le.1 (norm_nonneg x) (by norm_num))
    linarith [mul_le_mul_of_nonneg_left ok rp]
  have one := abs_exp_sub_one_sub_id_le (show |t| ≤ 1 by linarith)
  have a : exp t ≤ exp (16*r^2) + t := by
    have u := pow_le_pow_left₀ (abs_nonneg _) t0 2
    rw [sq_abs] at u
    linarith [(abs_le.mp one).2,add_one_le_exp (16*r^2)]
  have q : r*smooth c (x+y) ≤ r*smooth c x + 8*r/c + t := by
    unfold t
    exact (mul_le_mul_of_nonneg_left (smoothStep cp x y short) rp).trans_eq (by ring)
  unfold potential drift
  apply (exp_le_exp.mpr q).trans
  rw [exp_add,exp_add,exp_add]
  apply (mul_le_mul_of_nonneg_left a (by positivity)).trans
  unfold t
  exact le_of_eq (by ring)

theorem chooseStep {m : ℕ} (hm : 0 < m) {r c : ℝ} (rp : 0 ≤ r) (small : r ≤ 1/4)
    (cp : 0 < c) (x : V) (u : Fin m → V)
    (near : ∀ i, ‖u i - x‖ ≤ 4) (avg : ∑ i, u i = (m:ℝ) • x)
    (w : V) (a : ℝ) (nn : 0 ≤ a) :
    ∃ i, ⟪u i,w⟫ + a * potential r c (u i) ≤
      ⟪x,w⟫ + a * (potential r c x * exp (drift r c)) := by
  let b := potential r c x * exp (8*r/c) * r / smooth c x
  let F i := ⟪u i-x,w⟫ + a*b*⟪u i-x,x⟫
  have sum : ∑ i, F i = 0 := by
    have zero : ∑ i, (u i - x) = 0 := by
      rw [sum_sub_distrib,avg,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,sub_self]
    unfold F
    rw [sum_add_distrib,← mul_sum,← sum_inner,zero,inner_zero_left,← sum_inner,zero]
    simp
  have pick : ∃ i, F i ≤ 0 := by
    by_contra! all
    have pos := sum_pos (s := univ) (fun i _ => all i) ⟨⟨0,hm⟩,mem_univ _⟩
    linarith
  obtain ⟨i,hi⟩ := pick
  have change := potentialStep rp small cp x _ (near i)
  rw [add_sub_cancel] at change
  unfold F b at hi
  rw [inner_sub_left] at hi
  exact ⟨i,by linarith [mul_le_mul_of_nonneg_left change nn]⟩

end Repetition.Tail
