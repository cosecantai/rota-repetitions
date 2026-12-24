module
public import RotaRepetitions.GapPrice

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E} {w : E → ℝ}

structure Optimal (ρ : Finset E → ℕ) (B : Fin n → Finset E) (R : Finset E) (w : E → ℝ) : Prop where
  square : Square ρ B
  rainbow : Rep ρ B R
  support : ∀ x y, y ∈ partners ρ R x → w x ≥ w y

variable (h : Optimal ρ B R w)
include h

theorem Optimal.cheapest {T : Finset E} (full : ρ T = n) (sz : T.card = n) :
    val w R ≤ val w T :=
  ordinary h.square h.rainbow h.support (full.trans sz.symm) sz

theorem Optimal.gap (i : Fin n) {x y : E}
    (support : y ∈ partners ρ (B i) x) :
    w y ≤ w x + (val w (B i) - val w R) := by
  obtain ⟨yi,full⟩ := mem_filter.mp support
  have fresh : x ∉ (B i).erase y := by
    intro m
    rw [insert_eq_of_mem m] at full
    exact (card_erase_lt_of_mem yi).not_ge (full.symm.trans_le (h.square.law.bound _))
  have cost := h.cheapest (full.trans (h.square.size i))
    (by rw [card_insert_of_notMem fresh,card_erase_add_one yi,h.square.size])
  unfold val at *
  rw [sum_insert fresh] at cost
  linarith [add_sum_erase (B i) w yi]

theorem Optimal.above {x : E} {H : Finset E} (small : H.card < n)
    (r : ρ H + 1 = n) (out : ρ H < ρ (insert x H)) :
    val w R - val w H ≤ w x := by
  have top := (h.square.law.mono (subset_univ (insert x H))).trans_eq h.square.full
  have fresh : x ∉ H := by intro m; rw [insert_eq_of_mem m] at out; omega
  have full : ρ (insert x H) = n := by omega
  have sz : (insert x H).card = n := by
    have := h.square.law.bound (insert x H)
    have := card_insert_le x H
    omega
  have cost := h.cheapest full sz
  unfold val at *
  rw [sum_insert fresh] at cost
  linarith

/-- Every slot is spanned by row entries whose adjusted weights exceed
the slot weight by at most the entire gap of the row. -/
theorem Optimal.spanCheap (i : Fin n) {x : E}
    (A : Finset E) (inc : ∀ y ∈ B i, w y ≤ w x + (val w (B i) - val w R) → ρ (insert y A) = ρ A) :
    ρ (insert x A) = ρ A := by
  have hd := (h.square.base i).trans (h.square.size i).symm
  have top U := (h.square.law.mono (subset_univ U)).trans_eq
    (h.square.full.trans (h.square.size i).symm)
  have eq : ρ (partners ρ (B i) x ∪ A) = ρ A := span_union h.square.law
    (fun y hy => inc y (mem_filter.mp hy).1 (h.gap i hy))
  have up := span_mono h.square.law (partners_span h.square.law hd top x)
    (subset_union_left : partners ρ (B i) x ⊆ partners ρ (B i) x ∪ A)
  exact le_antisymm ((h.square.law.mono (insert_subset_insert x subset_union_right)).trans_eq
    (up.trans eq)) (h.square.law.mono (subset_insert _ _))

/-- In the search, slots already spanned by H can be set aside. Every
remaining slot has a common lower weight bound. -/
theorem Optimal.grow (i : Fin n) (H X : Finset E)
    (sub : X ⊆ R) (active : ∀ x ∈ X, ρ H < ρ (insert x H))
    {p : E} (hp : p ∈ X)
    (t : ℝ) (price : ∀ x ∈ X, w x + (val w (B i) - val w R) ≤ t) :
    ∃ y ∈ B i, w y ≤ t ∧ (∃ x ∈ X, x ∈ partners ρ R y) ∧
      (ρ (insert y H) > ρ H ∨ ∃ z ∈ partners ρ R y, z ∉ X ∧ ρ (insert z H) > ρ H) := by
  let law := h.square.law
  have size := repSize h.square h.rainbow
  have top U := (law.mono (subset_univ U)).trans_eq (h.square.full.trans size.symm)
  let C := R.filter fun x => ρ (insert x H) = ρ H
  let Y := (B i).filter fun y => w y ≤ t ∧ ∃ x ∈ X, x ∈ partners ρ R y
  let J := Y ∪ C
  by_contra fail
  have none (y : E) (hy : y ∈ Y) :
      ρ (insert y H) = ρ H ∧ partners ρ R y ⊆ X ∪ C := by
    obtain ⟨mem,bound,hit⟩ := mem_filter.mp hy
    refine ⟨le_antisymm (le_of_not_gt (fun e => fail ⟨y,mem,bound,hit,Or.inl e⟩))
      (law.mono (subset_insert _ _)),?_⟩
    intro z hz
    by_cases zx : z ∈ X
    · exact mem_union_left _ zx
    have eq : ρ (insert z H) = ρ H :=
      le_antisymm (le_of_not_gt (fun e => fail ⟨y,mem,bound,hit,Or.inr ⟨z,hz,zx,e⟩⟩))
        (law.mono (subset_insert _ _))
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hz).1,eq⟩)
  have small : ρ (insert p J) ≤ X.card + C.card := by
    have eq := span_union (A:=Y) (B:=X ∪ C) law (fun y hy =>
      span_mono law (partners_span law h.rainbow.indep top y) (none y hy).2)
    have inc : insert p J ⊆ Y ∪ (X ∪ C) := by
      unfold J; exact insert_subset (mem_union_right _ (mem_union_left _ hp))
        (union_subset_union_right (subset_union_right : C ⊆ X ∪ C))
    exact (law.mono inc).trans (eq.trans_le ((law.bound _).trans (card_union_le _ _)))
  have strict : ρ J < ρ (insert p J) := by
    by_contra! le
    have eq : ρ (insert p J) = ρ J := le_antisymm le (law.mono (subset_insert _ _))
    have same : ρ (J ∪ H) = ρ H := span_union law (fun y hy =>
      (mem_union.mp hy).elim (fun m => (none y m).1) (fun m => (mem_filter.mp m).2))
    have up := span_mono law eq (subset_union_left : J ⊆ J ∪ H)
    exact (active p hp).not_ge ((law.mono (insert_subset_insert p subset_union_right)).trans_eq
      (up.trans same))
  let T := R \ X
  have covered : ρ (T ∪ J) ≥ n := by
    have eq : ρ (X ∪ (T ∪ J)) = ρ (T ∪ J) := by
      apply span_union law
      intro x hx
      apply h.spanCheap i
      intro y hy cheap
      by_cases mem : y ∈ Y
      · rw [insert_eq_of_mem (show y ∈ T ∪ J from mem_union_right _ (mem_union_left _ mem))]
      -- A cheap entry missing X lies in the span of R \\ X.
      apply span_mono law (partners_span law h.rainbow.indep top y)
      intro z hz
      exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun zx =>
        mem (mem_filter.mpr ⟨hy,cheap.trans (price x hx),z,zx,hz⟩)⟩)
    have inc : R ⊆ X ∪ (T ∪ J) := by
      intro y yr
      by_cases m : y ∈ X
      · exact mem_union_left _ m
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨yr,m⟩))
    exact (h.rainbow.indep.trans size).symm.trans_le ((law.mono inc).trans_eq eq)
  have inc : C ⊆ T ∩ J := by
    intro z hz
    obtain ⟨r,s⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨r,fun zx => (active z zx).ne s.symm⟩,mem_union_right _ hz⟩
  have low := law.mono inc
  rw [indep_subset law h.rainbow.indep (show C ⊆ R from filter_subset _ _)] at low
  have := law.sub T J
  have := law.bound T
  have tot : T.card + X.card = R.card := card_sdiff_add_card_eq_card sub
  omega

end Repetition.Price
