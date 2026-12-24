module

public import RotaRectangular.Packing.Live
public import Mathlib.Data.Fintype.Sum

/-! A capacity form of the independent representatives criterion.
A dummy bin per row accounts for the entries we do not select. Applying
the finite partition theorem avoids assuming a matroid union theorem. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I : Type*} [DecidableEq E] [Fintype I] {ρ : Finset E → ℕ}
  {B : I → Finset E} {k : ℕ}

/-- Different lists contain different occurrences. -/
def Separated (B : I → Finset E) := ∀ i j, i ≠ j → Disjoint (B i) (B j)

/-- The rank-deficit inequality (P20), tested on all finite sets.
Taking the closure of a test leaves the rank unchanged and can only
decrease the outside count. -/
def Enough (ρ : Finset E → ℕ) (B : I → Finset E) (k : ℕ) :=
  ∀ (S : Finset I) (T : Finset E),
    k * S.card ≤ k * ρ T + (S.biUnion B \ T).card

omit [DecidableEq E] [Fintype I] in
theorem Separated.pairwise (sep : Separated B) (S : Finset I) :
    (S : Set I).PairwiseDisjoint B := fun i _ j _ h => sep i j h

theorem Separated.sum_inter (sep : Separated B) {U : Finset E}
    (hu : U ⊆ univ.biUnion B) : ∑ i, (U ∩ B i).card = U.card := by
  have d : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => U ∩ B i) :=
    (sep.pairwise _).mono (fun _ => inter_subset_right)
  rw [← card_biUnion d, ← inter_biUnion, inter_eq_left.mpr hu]

omit [Fintype I] in
theorem Separated.sum_outside (sep : Separated B) (S : Finset I) (T : Finset E) :
    ∑ i ∈ S, (B i \ T).card = (S.biUnion B \ T).card := by
  have d : (S : Set I).PairwiseDisjoint (fun i => B i \ T) :=
    (sep.pairwise _).mono (fun _ => sdiff_subset)
  rw [← card_biUnion d]
  congr 1
  ext x
  simp only [mem_biUnion,mem_sdiff]
  exact ⟨fun ⟨i,hi,hx,hn⟩ => ⟨⟨i,hi,hx⟩,hn⟩,
    fun ⟨⟨i,hi,hx⟩,hn⟩ => ⟨i,hi,hx,hn⟩⟩

omit [Fintype I] in
theorem Enough.size (law : RankLaw ρ) (h : Enough ρ B k) (i : I) :
    k ≤ (B i).card := by
  classical
  simpa [rank_empty law] using h {i} ∅

theorem uniform_rank (c : ℕ) : RankLaw (fun S : Finset E => min c S.card) := by
  constructor
  · exact fun _ => min_le_right _ _
  · exact fun _ _ h => min_le_min_left _ (card_le_card h)
  · intro S T
    have := card_union_add_card_inter S T
    have : (S ∩ T).card ≤ S.card := card_le_card inter_subset_left
    have : (S ∩ T).card ≤ T.card := card_le_card inter_subset_right
    omega

/-- Rank capacity plus the row-specific disposal capacities satisfy Hall. -/
theorem capacity_hall (sep : Separated B) (h : Enough ρ B k)
    {U : Finset E} (hu : U ⊆ univ.biUnion B) :
    U.card ≤ k * ρ U + ∑ i, min ((B i).card - k) (U ∩ B i).card := by
  classical
  let S := univ.filter fun i => (B i \ U).card < k
  let d (i : I) := k - (B i \ U).card
  have hsum : ∑ i, d i ≤ k * ρ U := by
    have eq : (∑ i, d i) + (S.biUnion B \ U).card = k * S.card := by
      rw [← sep.sum_outside, ← sum_subset (subset_univ S) (f := d) (by
        intro i _ hn
        simp [S] at hn
        exact Nat.sub_eq_zero_of_le hn), ← sum_add_distrib]
      calc
        _ = ∑ _i ∈ S, k := sum_congr rfl fun i hi =>
          Nat.sub_add_cancel (le_of_lt (mem_filter.mp hi).2)
        _ = _ := by simp [Nat.mul_comm]
    have := h S U
    omega
  rw [← sep.sum_inter hu]
  refine le_trans ?_ (Nat.add_le_add_right hsum _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have := card_sdiff_add_card_inter (B i) U
  rw [inter_comm] at this
  unfold d
  omega

/-- Choose k tokens per row so that any test set contains at most k
times its rank in chosen tokens. This gives the fractional point used
for independent representatives. -/
theorem select_capacity (law : RankLaw ρ) (sep : Separated B)
    (top : ∀ U, ρ U ≤ Fintype.card I) (h : Enough ρ B k) :
    ∃ Y ⊆ univ.biUnion B, (∀ i, (Y ∩ B i).card = k) ∧
      ∀ U, (Y ∩ U).card ≤ k * ρ U := by
  classical
  let D := univ.biUnion B
  let P : Fin k ⊕ I → Finset E := Sum.elim (fun _ => D) B
  let r : Fin k ⊕ I → Finset E → ℕ :=
    Sum.elim (fun _ => ρ) (fun i U => min ((B i).card - k) U.card)
  have sub (i : I) : B i ⊆ D := fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have laws : ∀ j, RankLaw (r j) := by
    rintro (j | i)
    · exact law
    · exact uniform_rank _
  have allowed : ∀ j, P j ⊆ D := by
    rintro (j | i)
    · exact Subset.rfl
    · exact sub i
  have hall : ∀ U ⊆ D, U.card ≤ ∑ j, r j (U ∩ P j) := by
    intro U hu
    rw [Fintype.sum_sum_type]
    simpa [P,r,inter_eq_left.mpr hu] using capacity_hall sep h hu
  obtain ⟨Q,part,permit,ind⟩ := select D P r laws allowed hall
  let Y := univ.biUnion (fun j : Fin k => Q (.inl j))
  have YD : Y ⊆ D := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact part.1 _ hj
  have ok (U : Finset E) : (Y ∩ U).card ≤ k * ρ U := by
    unfold Y
    rw [biUnion_inter]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j : Fin k, ρ U := by
        apply sum_le_sum
        intro j _
        have indep : ρ (Q (.inl j)) = (Q (.inl j)).card := ind (.inl j)
        rw [← indep_subset law indep (show Q (.inl j) ∩ U ⊆ Q (.inl j)
          from inter_subset_left)]
        exact law.mono inter_subset_right
      _ = k * ρ U := by simp
  have lower (i : I) (_ : i ∈ (univ : Finset I)) : k ≤ (Y ∩ B i).card := by
    have incl : B i ⊆ (Y ∩ B i) ∪ Q (.inr i) := by
      intro x hx
      obtain ⟨j,hj,_⟩ := part.2 x (sub i hx)
      rcases j with j|i'
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hj⟩,hx⟩))
      · have eq : i = i' := by
          by_contra hn
          exact disjoint_left.mp (sep i i' hn) hx (permit _ hj)
        subst i'
        exact mem_union.mpr (Or.inr hj)
    have := (card_le_card incl).trans (card_union_le _ _)
    have cap : min ((B i).card - k) (Q (.inr i)).card = (Q (.inr i)).card := ind (.inr i)
    have := Enough.size law h i
    omega
  have upper : ∑ i, (Y ∩ B i).card ≤ ∑ _i : I, k := by
    rw [sep.sum_inter YD]
    have up := (ok Y).trans (Nat.mul_le_mul_left _ (top _))
    simpa [Nat.mul_comm] using up
  exact ⟨Y,YD,fun i => ((sum_eq_sum_iff_of_le lower).mp
    (le_antisymm (sum_le_sum lower) upper) i (mem_univ _)).symm,ok⟩

end RotaPacking
