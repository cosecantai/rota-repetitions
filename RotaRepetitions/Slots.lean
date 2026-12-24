module
public import RotaRepetitions.Dominate

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price.Measure

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {D : ℕ} {z : E → ℕ}
    (M : Measure ρ B D z) {R : Finset E}

include M in
theorem slots (sq : Square ρ B) (hr : Rep ρ B R) (high : ∀ e, 0 < z e) :
    ∃ P : ↥R → E → ℝ, (∀ i, ∑ e, (z e:ℝ) * P i e = D) ∧
      ∀ A, (A ∩ R).card = ρ A →
        ∃ J : Finset ↥R, J.card = ρ A ∧ ∀ e, pointFee e A ≤ ∑ i ∈ J, P i e := by
  classical
  have matchOne T : ∃ f : ↥R → E, M.w T ≠ 0 →
      Function.Injective f ∧ (∀ j, j.val ∈ partners ρ R (f j)) ∧
        ∀ e ∈ T, ∃ j, f j = e := by
    by_cases zero : M.w T = 0
    · exact ⟨Subtype.val,fun h => (h zero).elim⟩
    have ht := M.valid T zero
    obtain ⟨u,hit⟩ := exchange sq.law ht.indep hr.indep
      ((repSize sq ht).trans (repSize sq hr).symm) (fun U =>
        (sq.law.mono (subset_univ U)).trans_eq (sq.full.trans (repSize sq hr).symm))
    refine ⟨fun i => (u.symm i).val,fun _ => ⟨Subtype.val_injective.comp u.symm.injective,?_,?_⟩⟩
    · intro j
      refine mem_filter.mpr ⟨j.property,?_⟩
      simpa using hit (u.symm j)
    · intro e he
      exact ⟨u ⟨e,he⟩,by simp⟩
  choose f hf using matchOne
  let P (i : ↥R) (e : E) := (∑ T, if f T i = e then M.w T else 0) / (z e:ℝ)
  have eval i e : (z e:ℝ) * P i e = ∑ T, if f T i = e then M.w T else 0 := by
    unfold P
    exact mul_div_cancel₀ _ (by exact_mod_cast (high e).ne')
  have nn i e : 0 ≤ P i e :=
    div_nonneg (sum_nonneg fun T _ => by split; exact M.nonneg T; exact le_rfl) (by positivity)
  refine ⟨P,fun i => ?_,?_⟩
  · simp only [eval]
    rw [sum_comm]
    simpa using M.total
  intro A eq
  let J := univ.filter fun j : ↥R => j.val ∈ A
  have image : J.image Subtype.val = A ∩ R := by
    ext e
    constructor
    · intro m
      obtain ⟨j,hj,rfl⟩ := mem_image.mp m
      exact mem_inter.mpr ⟨(mem_filter.mp hj).2,j.property⟩
    intro m
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact mem_image.mpr ⟨⟨e,b⟩,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩
  refine ⟨J,by rw [← card_image_of_injective _ Subtype.val_injective,image,eq],?_⟩
  intro e
  by_cases inside : e ∈ A
  case neg => simpa [pointFee,inside] using sum_nonneg (s := J) (fun i _ => nn i e)
  have sp : ρ (insert e (A ∩ R)) = ρ (A ∩ R) := by
    have r := (indep_subset sq.law hr.indep (show A ∩ R ⊆ R from inter_subset_right)).trans eq
    exact le_antisymm ((sq.law.mono (insert_subset inside inter_subset_left)).trans_eq r.symm)
      (sq.law.mono (subset_insert _ _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < z e by exact_mod_cast high e)
  rw [show pointFee e A = 1 by simp [pointFee,inside],mul_one,mul_sum]
  simp only [eval]
  rw [sum_comm,← M.mean]
  apply sum_le_sum
  intro T _
  have positive j : 0 ≤ if f T j = e then M.w T else 0 := by split; exact M.nonneg _; exact le_rfl
  by_cases zero : M.w T = 0
  · simp [zero]
  by_cases he : e ∈ T
  case neg => simpa [pointFee,he] using sum_nonneg (s := J) (fun j _ => positive j)
  obtain ⟨j,hj⟩ := (hf T zero).2.2 e he
  have em : j ∈ J := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra out
    have sub : A ∩ R ⊆ R.erase j.val := by
      intro x m
      obtain ⟨a,b⟩ := mem_inter.mp m
      exact mem_erase.mpr ⟨fun h => out (h ▸ a),b⟩
    have hit := (mem_filter.mp ((hf T zero).2.1 j)).2
    rw [hj,span_mono sq.law sp sub] at hit
    exact (card_erase_lt_of_mem j.property).not_ge (hit.symm.trans_le (sq.law.bound _))
  simpa [hj,pointFee,he] using single_le_sum
    (f := fun i => if f T i = e then M.w T else 0) (fun i _ => positive i) em

end Repetition.Price.Measure
