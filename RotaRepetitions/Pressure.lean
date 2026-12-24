module
public import RotaRepetitions.Concentration

@[expose] public section
noncomputable section
open Finset Real
namespace Repetition.Price

/-- Removing a bounded charge a and inserting b into one coordinate. -/
theorem exp_change (x a b : ℝ) (ha : 0 ≤ a) (ua : a ≤ 1/2) (hb : 0 ≤ b) (ub : b ≤ 1/2) :
    exp (x-a+b) ≤ exp x * (1-a/2+2*b) := by
  have left : (exp a)⁻¹ ≤ 1-a/2 := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos a)]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp a)
      (show 0 ≤ 1-a/2 by linarith)]
  have right : exp b ≤ 1+2*b := by
    apply (exp_bound_div_one_sub_of_interval hb (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [sub_eq_add_neg,exp_add,exp_add,exp_neg,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos x).le
  apply (mul_le_mul left right (exp_pos b).le (by linarith)).trans
  nlinarith

theorem potential_bound {I : Type*} [Fintype I] (x : I → ℝ) (C D : ℝ)
    (cap : (Fintype.card I : ℝ) ≤ exp D)
    (low : ∑ i, exp (x i) * x i ≤ C * ∑ i, exp (x i)) :
    ∀ i, x i ≤ C + D := by
  have step (i) : exp (x i) ≤ exp (x i) * x i - C*exp (x i) + exp C := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (C-x i)) (exp_pos (x i)).le
    rw [← exp_add,show x i + (C-x i) = C by ring] at h
    linarith
  have sum := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at sum
  intro i
  rw [← exp_le_exp,exp_add]
  apply (single_le_sum (f := fun j => exp (x j)) (fun j _ => (exp_pos _).le)
    (mem_univ i)).trans
  linarith [mul_le_mul_of_nonneg_right cap (exp_pos C).le]

/-- Choose a separate option in each group. At a minimum of the
exponential potential, one-coordinate deviations bound the weighted
load against every competitor. -/
theorem simultaneousChoice {I A Q : Type*} [Fintype I] [Nonempty I] [Finite A]
    [Fintype Q] (ok : Q → A → Prop) (fee : A → I → ℝ)
    (bounds : ∀ q a, ok q a → ∀ i, 0 ≤ fee a i ∧ fee a i ≤ 1/2)
    (C D : ℝ) (cap : (Fintype.card I : ℝ) ≤ exp D)
    (cheap : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∃ g : Q → A, (∀ q, ok q (g q)) ∧ (∑ q, ∑ i, p i * fee (g q) i) ≤ C) :
    ∃ f : Q → A, (∀ q, ok q (f q)) ∧ ∀ i, (∑ q, fee (f q) i) ≤ 4*C + D := by
  classical
  let := Fintype.ofFinite A
  let L (f : Q → A) (i : I) := ∑ q, fee (f q) i
  let S := univ.filter fun f : Q → A => ∀ q, ok q (f q)
  let Z f := ∑ i, exp (L f i)
  obtain ⟨u,hu,_⟩ := cheap (fun i => if i = Classical.arbitrary I then 1 else 0)
    (fun i => by split <;> norm_num) (by simp)
  obtain ⟨f,hf,minimal⟩ := exists_min_image S Z ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have vf := (mem_filter.mp hf).2
  have pos : 0 < Z f := sum_pos (fun i _ => exp_pos _) univ_nonempty
  obtain ⟨g,vg,cost⟩ := cheap (fun i => exp (L f i)/Z f)
    (fun i => div_nonneg (exp_pos _).le pos.le) (by rw [← sum_div]; exact div_self pos.ne')
  simp only [div_mul_eq_mul_div,← sum_div] at cost
  rw [div_le_iff₀ pos] at cost
  have step q : (∑ i, exp (L f i)*fee (f q) i) ≤ 4 * ∑ i, exp (L f i)*fee (g q) i := by
    let z := Function.update f q (g q)
    have valid : z ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,fun r => ?_⟩
      by_cases e : r = q
      · simp [z,e,vg]
      simp [z,e,vf]
    have change (i) : L z i = L f i - fee (f q) i + fee (g q) i := by
      unfold L
      rw [← sum_erase_add _ _ (mem_univ q),← sum_erase_add _ (fun r => fee (f r) i) (mem_univ q)]
      have keep : (∑ r ∈ univ.erase q, fee (z r) i) = ∑ r ∈ univ.erase q, fee (f r) i :=
        sum_congr rfl fun r hr => by rw [show z r = f r from Function.update_of_ne (mem_erase.mp hr).1 _ _]
      rw [keep,add_sub_cancel_right,show z q = g q from Function.update_self _ _ _]
    have one i : exp (L z i) ≤ exp (L f i) - exp (L f i)*fee (f q) i/2 +
        2*(exp (L f i)*fee (g q) i) := by
      obtain ⟨a,b⟩ := bounds q _ (vf q) i
      obtain ⟨c,d⟩ := bounds q _ (vg q) i
      rw [change]
      linarith [exp_change (L f i) _ _ a b c d]
    have h := (minimal z valid).trans (sum_le_sum (s := univ) (fun i _ => one i))
    unfold Z at h
    rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum] at h
    linarith
  have total := sum_le_sum (s := univ) (fun q _ => step q)
  rw [← mul_sum,sum_comm] at total
  refine ⟨f,vf,potential_bound (L f) (4*C) D cap ?_⟩
  have eq : (∑ i, exp (L f i) * L f i) = ∑ i, ∑ q, exp (L f i) * fee (f q) i :=
    sum_congr rfl fun i _ => mul_sum _ _ _
  rw [eq]
  unfold Z at cost
  linarith

end Repetition.Price
