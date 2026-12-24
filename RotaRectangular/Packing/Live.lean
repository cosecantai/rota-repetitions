module

public import RotaRectangular.Allocation
public import Mathlib.Combinatorics.Hall.Finite

/-! Finite rank calculations and the exchange bijection for the live bases.
The argument uses the rank law for labelled occurrences, so overlapping
input bases require no distinctness assumption across rows. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E : Type*} [DecidableEq E] {ρ : Finset E → ℕ} {A B D I : Finset E}

theorem rank_empty (law : RankLaw ρ) : ρ ∅ = 0 :=
  Nat.eq_zero_of_le_zero (law.bound ∅)

theorem rank_union_le (law : RankLaw ρ) (A B : Finset E) :
    ρ (A ∪ B) ≤ ρ A + ρ B := by
  have := law.sub A B
  omega

theorem indep_subset (law : RankLaw ρ) (h : ρ B = B.card) (hs : A ⊆ B) :
    ρ A = A.card := by
  have hle := rank_union_le law A (B \ A)
  rw [union_sdiff_of_subset hs] at hle
  have := card_sdiff_add_card_eq_card hs
  have := law.bound (B \ A)
  have := law.bound A
  omega

/-- Rank in the contraction by the entries already fixed in a column. -/
def residual (ρ : Finset E → ℕ) (I U : Finset E) := ρ (I ∪ U) - ρ I

theorem residual_eq (law : RankLaw ρ) (I U : Finset E) :
    residual ρ I U + ρ I = ρ (I ∪ U) :=
  Nat.sub_add_cancel (law.mono subset_union_left)

theorem residual_law (law : RankLaw ρ) (I : Finset E) :
    RankLaw (residual ρ I) := by
  constructor
  · intro U
    have := residual_eq law I U
    have := rank_union_le law I U
    have := law.bound U
    omega
  · intro S T h
    exact Nat.sub_le_sub_right (law.mono (union_subset_union_right h)) _
  · intro S T
    have sub := law.sub (I ∪ S) (I ∪ T)
    rw [← union_inter_distrib_left,
      show (I ∪ S) ∪ (I ∪ T) = I ∪ (S ∪ T) by ext x; simp; tauto] at sub
    have := residual_eq law I S
    have := residual_eq law I T
    have := residual_eq law I (S ∩ T)
    have := residual_eq law I (S ∪ T)
    omega

theorem residual_residual (law : RankLaw ρ) (I U : Finset E) :
    residual (residual ρ I) U = residual ρ (I ∪ U) := by
  funext T
  have h := residual_eq law I (U ∪ T)
  rw [← union_assoc] at h
  have := residual_eq law I U
  have := residual_eq (residual_law law I) U T
  have := residual_eq law (I ∪ U) T
  omega

theorem residual_anti (law : RankLaw ρ) (h : A ⊆ B) (U : Finset E) :
    residual ρ B U ≤ residual ρ A U := by
  have sub := law.sub (A ∪ U) B
  rw [show (A ∪ U) ∪ B = B ∪ U by
    rw [union_right_comm, union_eq_right.mpr h]] at sub
  have : ρ A ≤ ρ ((A ∪ U) ∩ B) := law.mono (subset_inter subset_union_left h)
  have := residual_eq law A U
  have := residual_eq law B U
  omega

theorem lift_indep (law : RankLaw ρ) (hi : ρ I = I.card)
    (ha : residual ρ I A = A.card) :
    ρ (I ∪ A) = (I ∪ A).card ∧ Disjoint I A := by
  have := residual_eq law I A
  have := law.bound (I ∪ A)
  have := card_union_add_card_inter I A
  refine ⟨by omega, ?_⟩
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

theorem span_mono (law : RankLaw ρ) {x : E} (h : ρ (insert x A) = ρ A)
    (hs : A ⊆ B) : ρ (insert x B) = ρ B := by
  have hh := residual_anti law hs {x}
  simp [residual, h] at hh
  exact le_antisymm (Nat.sub_eq_zero_iff_le.mp hh) (law.mono (subset_insert _ _))

theorem span_union (law : RankLaw ρ) (h : ∀ x ∈ A, ρ (insert x B) = ρ B) :
    ρ (A ∪ B) = ρ B := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [insert_union, span_mono law (h x (mem_insert_self ..)) subset_union_right]
    exact ih fun y hy => h y (mem_insert_of_mem hy)

theorem span_inter (law : RankLaw ρ) {x : E}
    (hd : ρ D = D.card) (ha : A ⊆ D) (hb : B ⊆ D)
    (sa : ρ (insert x A) = ρ A) (sb : ρ (insert x B) = ρ B) :
    ρ (insert x (A ∩ B)) = ρ (A ∩ B) := by
  have sub := law.sub (insert x A) (insert x B)
  rw [← insert_inter_distrib, insert_union,
    union_insert, insert_idem, sa, sb,
    span_mono law sa subset_union_left,
    indep_subset law hd ha, indep_subset law hd hb,
    indep_subset law hd (union_subset ha hb)] at sub
  have := card_union_add_card_inter A B
  have := indep_subset law hd ((show A ∩ B ⊆ A from inter_subset_left).trans ha)
  have : ρ (A ∩ B) ≤ ρ (insert x (A ∩ B)) := law.mono (subset_insert _ _)
  omega

/-- Partners in D whose removal lets x preserve full rank. -/
def partners (ρ : Finset E → ℕ) (D : Finset E) (x : E) :=
  D.filter fun y => ρ (insert x (D.erase y)) = D.card

theorem partners_span (law : RankLaw ρ) (hd : ρ D = D.card)
    (top : ∀ U, ρ U ≤ D.card) (x : E) :
    ρ (insert x (partners ρ D x)) = ρ (partners ρ D x) := by
  let F := D.powerset.filter fun S => ρ (insert x S) = ρ S
  have dne : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    le_antisymm ((top _).trans_eq hd.symm) (law.mono (subset_insert _ _))⟩
  obtain ⟨S,mS,minS⟩ := exists_min_image F Finset.card ⟨D,dne⟩
  obtain ⟨hS,sS⟩ := mem_filter.mp mS
  replace hS := mem_powerset.mp hS
  apply span_mono law sS
  intro y hy
  have yd := hS hy
  refine mem_filter.mpr ⟨yd, ?_⟩
  by_contra bad
  have eq : ρ (insert x (D.erase y)) = ρ (D.erase y) := by
    have := indep_subset law hd (erase_subset y D)
    have := card_erase_add_one yd
    have : ρ (D.erase y) ≤ ρ (insert x (D.erase y)) := law.mono (subset_insert _ _)
    have := top (insert x (D.erase y))
    omega
  have tight := span_inter law hd hS (erase_subset y D) sS eq
  rw [show S ∩ D.erase y = S.erase y by
    ext z
    simp only [mem_inter, mem_erase]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hS h.2⟩⟩] at tight
  exact (card_erase_lt_of_mem hy).not_ge
    (minS _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hS),tight⟩))

/-- A single precommitted bijection works for every possible draw in B.
Every matched replacement is a basis, even when the two bases overlap. -/
theorem exchange (law : RankLaw ρ) (hb : ρ B = B.card) (hd : ρ D = D.card)
    (same : B.card = D.card) (top : ∀ U, ρ U ≤ D.card) :
    ∃ f : ↥B ≃ ↥D, ∀ x : ↥B, ρ (insert x.val (D.erase (f x).val)) = D.card := by
  let N (x : ↥B) := partners ρ D x.val
  have hall (S : Finset ↥B) : S.card ≤ (S.biUnion N).card := by
    let U := S.biUnion N
    have sub : S.image Subtype.val ⊆ B := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact x.property
    have eq : ρ (S.image Subtype.val ∪ U) = ρ U := by
      apply span_union law
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact span_mono law (partners_span law hd top x.val)
        (fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩)
    have le : ρ (S.image Subtype.val) ≤ ρ (S.image Subtype.val ∪ U) :=
      law.mono subset_union_left
    rw [eq, indep_subset law hb sub, card_image_of_injective _ Subtype.val_injective] at le
    exact le.trans (law.bound U)
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let f : ↥B → ↥D := fun x => ⟨g x, (mem_filter.mp (mem x)).1⟩
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨fun _ _ h => inj (congrArg Subtype.val h), by simpa using same⟩
  exact ⟨Equiv.ofBijective f bij, fun x => (mem_filter.mp (mem x)).2⟩

/-- Deleting the partner and contracting the draw reduces the size and
the ambient rank by exactly one. The choice of bijection precedes x. -/
theorem live_step (law : RankLaw ρ) (hb : ρ B = B.card) (hd : ρ D = D.card)
    (same : B.card = D.card) (top : ∀ U, ρ U ≤ D.card) :
    ∃ f : ↥B ≃ ↥D, ∀ x : ↥B,
      ρ {x.val} = 1 ∧
      (D.erase (f x).val).card = D.card - 1 ∧
      residual ρ {x.val} (D.erase (f x).val) = D.card - 1 ∧
      ∀ U, residual ρ {x.val} U ≤ D.card - 1 := by
  obtain ⟨f,hf⟩ := exchange law hb hd same top
  refine ⟨f,fun x => ?_⟩
  have one : ρ {x.val} = 1 :=
    (indep_subset law hb (singleton_subset_iff.mpr x.property)).trans (card_singleton _)
  refine ⟨one,card_erase_of_mem (f x).property,?_,fun U => ?_⟩
  · simp only [residual,singleton_union,hf,one]
  · unfold residual
    rw [one]
    exact Nat.sub_le_sub_right (top _) _

end RotaPacking
