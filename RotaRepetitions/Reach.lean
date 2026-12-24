module
public import RotaRepetitions.Reserve

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}

/-- A cut of the reference slots either admits a crossing entry of the
given row or already provides an entry outside the hyperplane. -/
theorem expand (h : Square ρ B) (hr : Rep ρ B R) (i : Fin n)
    (H X : Finset E) (sub : X ⊆ R) (dis : Disjoint X H)
    {p : E} (hp : p ∈ X) (out : ρ (insert p H) > ρ H) :
    ∃ y ∈ B i, (∃ x ∈ X, x ∈ partners ρ R y) ∧
      (ρ (insert y H) > ρ H ∨ ∃ z ∈ partners ρ R y, z ∉ X ∧ z ∉ H) := by
  have size : R.card = n := by
    rw [← h.sep.sum_inter hr.sub]
    simp [inter_comm R,hr.one]
  have top (U : Finset E) := (h.law.mono (subset_univ U)).trans_eq (h.full.trans size.symm)
  let C := R ∩ H
  let Y := (B i).filter (fun y => ∃ x ∈ X, x ∈ partners ρ R y)
  let J := Y ∪ C
  by_contra fail
  have none (y : E) (hy : y ∈ Y) :
      ρ (insert y H) = ρ H ∧ partners ρ R y ⊆ X ∪ C := by
    obtain ⟨mem,hit⟩ := mem_filter.mp hy
    refine ⟨le_antisymm (le_of_not_gt (fun e => fail ⟨y,mem,hit,Or.inl e⟩))
      (h.law.mono (subset_insert _ _)),?_⟩
    intro z hz
    by_cases zx : z ∈ X
    · exact mem_union_left _ zx
    · have zh : z ∈ H := by
        by_contra bad
        exact fail ⟨y,mem,hit,Or.inr ⟨z,hz,zx,bad⟩⟩
      exact mem_union_right _ (mem_inter.mpr ⟨(mem_filter.mp hz).1,zh⟩)
  have small : ρ (insert p J) ≤ X.card + C.card := by
    have eq := span_union (A:=Y) (B:=X ∪ C) h.law (fun y hy =>
      span_mono h.law (partners_span h.law hr.indep top y) (none y hy).2)
    have inc : insert p J ⊆ Y ∪ (X ∪ C) := by
      unfold J; exact insert_subset (mem_union_right _ (mem_union_left _ hp))
        (union_subset_union_right (subset_union_right : C ⊆ X ∪ C))
    exact (h.law.mono inc).trans (eq.trans_le ((h.law.bound _).trans (card_union_le _ _)))
  have strict : ρ J < ρ (insert p J) := by
    by_contra! le
    have eq : ρ (insert p J) = ρ J := le_antisymm le (h.law.mono (subset_insert _ _))
    have same : ρ (Y ∪ H) = ρ H := span_union h.law (fun y hy => (none y hy).1)
    have up := span_mono h.law eq
      (show J ⊆ Y ∪ H from union_subset_union_right inter_subset_right)
    have inc : insert p H ⊆ insert p (Y ∪ H) := insert_subset_insert p subset_union_right
    exact out.not_ge ((h.law.mono inc).trans_eq (up.trans same))
  let T := R \ X
  have covered : ρ (T ∪ J) ≥ n := by
    have eq : ρ (B i ∪ (T ∪ J)) = ρ (T ∪ J) := by
      apply span_union h.law
      intro y hy
      by_cases mem : y ∈ Y
      · rw [insert_eq_of_mem (show y ∈ T ∪ J from mem_union_right _ (mem_union_left _ mem))]
      apply span_mono h.law (partners_span h.law hr.indep top y)
      intro z hz
      exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hz).1,
        fun zx => mem (mem_filter.mpr ⟨hy,z,zx,hz⟩)⟩)
    exact (h.base i).symm.trans_le ((h.law.mono subset_union_left).trans_eq eq)
  have inter : C ⊆ T ∩ J := by
    intro z hz
    obtain ⟨r,s⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨r,fun zx => disjoint_left.mp dis zx s⟩,
      mem_union_right _ hz⟩
  have low := h.law.mono inter
  rw [indep_subset h.law hr.indep (show C ⊆ R from inter_subset_left)] at low
  have := h.law.sub T J
  have := h.law.bound T
  have tot : T.card + X.card = R.card := card_sdiff_add_card_eq_card sub
  omega

end Repetition
