module
public import RotaRepetitions.Support

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
open scoped RealInnerProductSpace
namespace Repetition.Tail

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Type*} [Fintype X]

/-- Approximate a support-function comparison by a rational list.
A fixed additive error in the linear oracle only changes the slope
of the squared-distance estimate. -/
theorem greedy (A : X → V) (good : X → Prop) (C : ℝ)
    (step : ∀ w : V, ∃ x, good x ∧ ⟪A x,w⟫ ≤ C) :
    ∃ (m : ℕ) (b : X → ℕ), 0 < m ∧ (∀ x, b x ≠ 0 → good x) ∧
      (∑ x, b x) = m ∧ ‖∑ x, (b x:ℝ) • A x‖ ≤ m := by
  classical
  let M := 2*C + ∑ x, ‖A x‖^2
  have many (k : ℕ) : ∃ b : X → ℕ, (∀ x, b x ≠ 0 → good x) ∧
      (∑ x, b x) = k ∧ ‖∑ x, (b x:ℝ) • A x‖^2 ≤ k*M := by
    induction k with
    | zero => exact ⟨fun _ => 0,by simp⟩
    | succ k ih =>
      obtain ⟨b,v,len,low⟩ := ih
      let w := ∑ x, (b x:ℝ) • A x
      obtain ⟨u,g,h⟩ := step w
      refine ⟨fun x => b x + if x = u then 1 else 0,?_,by simp [sum_add_distrib,len],?_⟩
      · intro x ne
        by_cases eq : x = u
        · exact eq.symm ▸ g
        exact v x (by simpa [eq] using ne)
      have eq : (∑ x, ((b x + if x = u then 1 else 0 : ℕ):ℝ) • A x) = w + A u := by
        simp [w,add_smul,sum_add_distrib,ite_smul]
      rw [eq,norm_add_sq_real,real_inner_comm,Nat.cast_add,Nat.cast_one]
      change ‖w‖^2 ≤ k*M at low
      have cap : ‖A u‖^2 ≤ ∑ x, ‖A x‖^2 :=
        single_le_sum (f := fun x => ‖A x‖^2) (fun _ _ => sq_nonneg _) (mem_univ u)
      unfold M at low ⊢
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max M 0)
  have low := (le_max_left M 0).trans hm.le
  have mp : 0 < (m:ℝ) := (le_max_right M 0).trans_lt hm
  obtain ⟨b,v,len,bd⟩ := many m
  exact ⟨m,b,by exact_mod_cast mp,v,len,by nlinarith⟩

theorem approximate (F : X → V) (good : X → Prop) (t : ℕ) (target : V)
    (step : ∀ w : V, ∃ x, good x ∧ ⟪(t:ℝ) • F x - target,w⟫ ≤ t) :
    ∃ b : X → ℚ, (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≠ 0 → good x) ∧
      (∑ x, b x) = t ∧ ‖(∑ x, (b x:ℝ) • F x) - target‖ ≤ 1 := by
  obtain ⟨m,u,mp,v,len,near⟩ := greedy _ _ _ step
  let b (x) : ℚ := t * (u x:ℚ) / m
  refine ⟨b,fun x => by unfold b; positivity,fun x ne => v x (fun hz =>
    ne (by simp [b,hz])),?_,?_⟩
  · unfold b
    rw [← sum_div,← mul_sum,← Nat.cast_sum,len,mul_div_cancel_right₀ _ (by positivity)]
  have eq : (∑ x, (b x:ℝ) • F x) - target =
      (m:ℝ)⁻¹ • ∑ x, (u x:ℝ) • ((t:ℝ) • F x - target) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,← Nat.cast_sum,len,
      inv_smul_smul₀ (show (m:ℝ) ≠ 0 by positivity)]
    rw [smul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp [b,smul_smul,div_eq_mul_inv,mul_comm,mul_left_comm]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ (m:ℝ)⁻¹)).trans inv_mul_le_one

end Repetition.Tail
