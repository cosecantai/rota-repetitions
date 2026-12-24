module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.NormNum

/-! A finite matroid partition argument. Instead of contracting a tight family,
minimize the number of allowed pairs. Two different permissions at the same
element cannot both be essential, by submodularity applied to their witnesses. -/

@[expose] public section
open Finset
namespace RotaAllocation

variable {E J : Type*} [DecidableEq E] [Fintype J]

/-- The rank axioms used by the pruning argument. -/
structure RankLaw (ρ : Finset E → ℕ) : Prop where
  bound : ∀ S, ρ S ≤ S.card
  mono : Monotone ρ
  sub : ∀ S T, ρ (S ∩ T) + ρ (S ∪ T) ≤ ρ S + ρ T

/-- One permissible column per element, bijectively accounting for all elements. -/
def Partition (D : Finset E) (Q : J → Finset E) : Prop :=
  (∀ j, Q j ⊆ D) ∧ ∀ e ∈ D, ∃! j, e ∈ Q j

theorem Partition.sum_card {D : Finset E} {Q : J → Finset E} (h : Partition D Q) :
    ∑ j, (Q j).card = D.card := by
  classical
  have col (j : J) : (Q j).card = ∑ e ∈ D, if e ∈ Q j then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (h.1 j)]
  simp_rw [col]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ D, 1 := by
      apply sum_congr rfl
      intro e he
      obtain ⟨j, hj, unique⟩ := h.2 e he
      rw [sum_eq_single_of_mem j (mem_univ _), ite_eq_left hj]
      exact fun k _ hkj => ite_eq_right fun hk => hkj (unique _ hk)
    _ = _ := by simp

/-- Finite Rado selection with column-dependent ranks. -/
theorem select (D : Finset E) (P : J → Finset E) (ρ : J → Finset E → ℕ)
    (law : ∀ j, RankLaw (ρ j)) (allowed : ∀ j, P j ⊆ D)
    (hall : ∀ U ⊆ D, U.card ≤ ∑ j, ρ j (U ∩ P j)) :
    ∃ Q : J → Finset E, Partition D Q ∧ (∀ j, Q j ⊆ P j) ∧
      ∀ j, ρ j (Q j) = (Q j).card := by
  classical
  let feasible (Q : J → Finset E) := (∀ j, Q j ⊆ P j) ∧
    ∀ U ⊆ D, U.card ≤ ∑ j, ρ j (U ∩ Q j)
  let cost (Q : J → Finset E) := ∑ j, (Q j).card
  have ex : ∃ n : ℕ, ∃ Q, feasible Q ∧ cost Q = n :=
    ⟨_, P, ⟨fun _ => Subset.rfl, hall⟩, rfl⟩
  obtain ⟨Q, ⟨sub, good⟩, opt⟩ := Nat.find_spec ex
  let drop (j : J) (e : E) (k : J) := if k = j then (Q k).erase e else Q k
  have dm (j : J) (e : E) (k : J) : drop j e k ⊆ Q k := by
    unfold drop
    split
    · exact erase_subset _ _
    · exact Subset.rfl
  have witness (j : J) (e : E) (he : e ∈ Q j) :
      ∃ U ⊆ D, e ∈ U ∧ (∑ k, ρ k (U ∩ drop j e k)) < U.card := by
    by_contra! bad
    have less : cost (drop j e) < cost Q := by
      apply sum_lt_sum (fun k _ => card_le_card (dm j e k))
      exact ⟨j, mem_univ _, by simpa [drop] using card_erase_lt_of_mem he⟩
    rw [opt] at less
    refine (Nat.find_min ex less) ⟨drop j e, ⟨fun k => (dm j e k).trans (sub k), ?_⟩, rfl⟩
    intro U hU
    by_cases h : e ∈ U
    · exact bad U hU h
    refine (good U hU).trans (sum_le_sum fun k _ => (law k).mono ?_)
    intro z hz
    obtain ⟨hzU,hzQ⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨hzU, ?_⟩
    unfold drop
    split
    · exact mem_erase.mpr ⟨fun eq => h (eq ▸ hzU), hzQ⟩
    · exact hzQ
  have part : Partition D Q := by
    refine ⟨fun j => (sub j).trans (allowed j), ?_⟩
    intro e he
    have one : ∃ j, e ∈ Q j := by
      by_contra! none
      have hh := good {e} (singleton_subset_iff.mpr he)
      have zero (k : J) : ρ k ({e} ∩ Q k) = 0 :=
        Nat.eq_zero_of_le_zero (by
          apply ((law k).bound _).trans
          simp [singleton_inter_of_notMem (none k)])
      simp [zero] at hh
    obtain ⟨j,hj⟩ := one
    refine ⟨j,hj,?_⟩
    intro i hi
    by_contra hij
    obtain ⟨U,hU,eu,bu⟩ := witness i e hi
    obtain ⟨V,hV,ev,bv⟩ := witness j e hj
    have both : ((U ∩ V).erase e).card + (U ∪ V).card ≤
        (∑ k, ρ k (U ∩ drop i e k)) + ∑ k, ρ k (V ∩ drop j e k) := by
      refine (Nat.add_le_add (good _ ((erase_subset _ _).trans (inter_subset_left.trans hU)))
        (good _ (union_subset hU hV))).trans ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro k _
      refine le_trans (Nat.add_le_add ((law k).mono ?_) ((law k).mono ?_))
        ((law k).sub (U ∩ drop i e k) (V ∩ drop j e k))
      · intro z hz
        simp only [mem_inter, mem_erase] at hz
        simp only [mem_inter, drop]
        split <;> split <;> (try simp only [mem_erase]) <;> tauto
      · intro z hz
        simp only [mem_inter, mem_union] at hz
        simp only [mem_union, mem_inter, drop]
        by_cases eq : z = e
        · subst z
          by_cases hki : k = i
          · exact Or.inr ⟨ev, by rw [ite_eq_right (hki ▸ hij : k ≠ j)]; exact hz.2⟩
          · exact Or.inl ⟨eu, by rw [ite_eq_right hki]; exact hz.2⟩
        · split <;> split <;> (try simp only [mem_erase]) <;> tauto
    have := card_erase_add_one (mem_inter.mpr ⟨eu,ev⟩)
    have := card_union_add_card_inter U V
    omega
  refine ⟨Q,part,sub,?_⟩
  have total := good D Subset.rfl
  simp_rw [show ∀ j, D ∩ Q j = Q j from fun j => inter_eq_right.mpr (part.1 j)] at total
  have bound := fun (j : J) (_ : j ∈ (univ : Finset J)) => (law j).bound (Q j)
  exact fun j => (sum_eq_sum_iff_of_le bound).mp
    (le_antisymm (sum_le_sum bound) (part.sum_card.trans_le total)) j (mem_univ j)

/-- Rank after projecting a finite set of occurrences onto its original labels. -/
noncomputable def occRank {α : Type*} (M : Matroid α) (π : E → α) (U : Finset E) : ℕ :=
  (M.eRk (π '' (U : Set E))).toNat

variable {α : Type*}

omit [DecidableEq E] in
theorem occRank_cast (M : Matroid α) (π : E → α) (U : Finset E) :
    (occRank M π U : ℕ∞) = M.eRk (π '' (U : Set E)) :=
  ENat.natCast_toNat (M.isRkFinite_of_finite (U.finite_toSet.image π)).eRk_lt_top.ne

theorem occRank_law (M : Matroid α) (π : E → α) : RankLaw (occRank M π) := by
  constructor
  · intro U
    have h := (M.eRk_le_encard (π '' (U : Set E))).trans
      ((Set.encard_image_le _ _).trans_eq (Set.encard_coe_eq_coe_finsetCard U))
    rw [← occRank_cast] at h
    exact_mod_cast h
  · intro U V h
    have le := M.eRk_mono (Set.image_mono (show (U : Set E) ⊆ V from h) (f := π))
    rw [← occRank_cast, ← occRank_cast] at le
    exact_mod_cast le
  · intro U V
    have le : M.eRk (π '' (↑(U ∩ V) : Set E)) + M.eRk (π '' (↑(U ∪ V) : Set E)) ≤
        M.eRk (π '' (U : Set E)) + M.eRk (π '' (V : Set E)) := by
      rw [coe_inter, coe_union, Set.image_union]
      exact (add_le_add_left (M.eRk_mono (Set.image_inter_subset _ _ _)) _).trans
        (M.eRk_inter_add_eRk_union_le _ _)
    simp only [← occRank_cast] at le
    exact_mod_cast le

/-- Rank-saturating assignments produce bases, with no repeated projected labels. -/
theorem selectBases (D : Finset E) (P : J → Finset E) (M : Matroid α) (π : E → α)
    (r : ℕ) (rank : M.eRank = r) (size : D.card = Fintype.card J * r)
    (allowed : ∀ j, P j ⊆ D) (hall : ∀ U ⊆ D, U.card ≤ ∑ j, occRank M π (U ∩ P j)) :
    ∃ Q : J → Finset E, Partition D Q ∧ (∀ j, Q j ⊆ P j) ∧
      ∀ j, (Q j).card = r ∧ Set.InjOn π (Q j) ∧ M.IsBase (π '' (Q j : Set E)) := by
  obtain ⟨Q,part,sub,ind⟩ := select D P (fun _ => occRank M π)
    (fun _ => occRank_law M π) allowed hall
  have hr (j : J) : M.eRk (π '' (Q j : Set E)) = (Q j).card := by
    rw [← occRank_cast, ind]
  have le (j : J) (_ : j ∈ (univ : Finset J)) : (Q j).card ≤ r := by
    have h := M.eRk_le_eRank (π '' (Q j : Set E))
    rw [hr, rank] at h
    exact_mod_cast h
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [part.sum_card, size]; simp)
  refine ⟨Q,part,sub,fun j => ?_⟩
  have same : (π '' (Q j : Set E)).encard = (Q j : Set E).encard := by
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← hr]
    exact M.eRk_le_encard _
  have hfin := (Q j).finite_toSet.image π
  have hind : M.Indep (π '' (Q j : Set E)) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr
      (by rw [hr,same,Set.encard_coe_eq_coe_finsetCard])
  exact ⟨eq j (mem_univ j), (Q j).finite_toSet.injOn_of_encard_image_eq same,
    hind.isBase_of_eRk_ge hfin (by rw [rank,hr,eq j (mem_univ j)])⟩

end RotaAllocation
