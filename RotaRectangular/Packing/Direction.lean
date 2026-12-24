module

public import RotaRectangular.Packing.Fractional
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! A nonintegral point admits a nonzero perturbation preserving every
tight rank inequality and every row sum. The only dimension argument is
the dependence of the columns of a short incidence matrix. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I J : Type*} [DecidableEq E] [Fintype I] [Fintype J]
  {B : I → Finset E} {D : J → Finset E} {F : Finset E}

theorem mass_restrict {d : E → ℚ} (hs : ∀ e, e ∉ F → d e = 0) (U : Finset E) :
    mass d (F ∩ U) = mass d U :=
  sum_subset inter_subset_right (fun e he hn => hs e (fun hf => hn (mem_inter.mpr ⟨hf,he⟩)))

/-- A homogeneous system with more unknowns than equations. -/
theorem null_direction (A : I → Finset E) (lt : Fintype.card I < F.card) :
    ∃ d : E → ℚ, (∃ e ∈ F, d e ≠ 0) ∧ (∀ e, e ∉ F → d e = 0) ∧
      ∀ i, mass d (A i) = 0 := by
  classical
  let v (e : ↥F) (i : I) : ℚ := if e.val ∈ A i then 1 else 0
  have dep : ¬ LinearIndependent ℚ v := by
    intro h
    have le := h.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe] at le
    exact lt.not_ge le
  obtain ⟨g,z,e,hg⟩ := Fintype.not_linearIndependent_iff.mp dep
  let d (f : E) := if hf : f ∈ F then g ⟨f,hf⟩ else 0
  have ds (f : E) (hf : f ∉ F) : d f = 0 := by simp [d,hf]
  refine ⟨d,⟨e.val,e.property,by simpa [d,e.property] using hg⟩,ds,fun i => ?_⟩
  rw [← mass_restrict ds]
  unfold mass
  rw [← sum_ite_mem, ← sum_finset_coe]
  have hz := congrFun z i
  rw [Finset.sum_apply] at hz
  simpa [d,v,Pi.smul_apply] using hz

def active (F : Finset E) (B : I → Finset E) :=
  univ.filter fun i => (F ∩ B i).Nonempty

theorem active_size (sep : Separated B)
    (many : ∀ i, (F ∩ B i).Nonempty → 2 ≤ (F ∩ B i).card) :
    2 * (active F B).card ≤ F.card := by
  have d : (↑(active F B) : Set I).PairwiseDisjoint (fun i => F ∩ B i) :=
    (sep.pairwise _).mono (fun _ => inter_subset_right)
  calc
    _ = ∑ _i ∈ active F B, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ active F B, (F ∩ B i).card :=
      sum_le_sum fun i hi => many i (mem_filter.mp hi).2
    _ ≤ _ := by
      rw [← card_biUnion d]
      apply card_le_card
      intro e he
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      exact (mem_inter.mp hi).1

theorem inactive_zero {d : E → ℚ} (supp : ∀ e, e ∉ F → d e = 0)
    {i : I} (hi : i ∉ active F B) : mass d (B i) = 0 := by
  rw [← mass_restrict supp]
  have eq : F ∩ B i = ∅ := not_nonempty_iff_eq_empty.mp
    (fun ne => hi (mem_filter.mpr ⟨mem_univ _,ne⟩))
  simp [mass,eq]

theorem sum_mass_cover (sep : Separated B) (cover : F ⊆ univ.biUnion B)
    {d : E → ℚ} (supp : ∀ e, e ∉ F → d e = 0) :
    ∑ i, mass d (B i) = mass d F := by
  unfold mass
  rw [← sum_biUnion (sep.pairwise _)]
  exact (sum_subset cover (fun e _ he => supp e he)).symm

/-- Two partitions of the fractional coordinates provide at most
one equation per coordinate in total. One equation is redundant. -/
theorem balance_two (sep : Separated B) (sep' : Separated D)
    (ne : F.Nonempty) (cover : F ⊆ univ.biUnion B) (cover' : F ⊆ univ.biUnion D)
    (many : ∀ i, (F ∩ B i).Nonempty → 2 ≤ (F ∩ B i).card)
    (many' : ∀ j, (F ∩ D j).Nonempty → 2 ≤ (F ∩ D j).card) :
    ∃ d : E → ℚ, (∃ e ∈ F, d e ≠ 0) ∧ (∀ e, e ∉ F → d e = 0) ∧
      (∀ i, mass d (B i) = 0) ∧ ∀ j, mass d (D j) = 0 := by
  classical
  obtain ⟨e,he⟩ := ne
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (cover' he)
  have ja : j ∈ active F D := mem_filter.mpr ⟨mem_univ _,⟨e,mem_inter.mpr ⟨he,hj⟩⟩⟩
  let A : (↥(active F B) ⊕ ↥((active F D).erase j)) → Finset E :=
    Sum.elim (fun i => B i.val) (fun j' => D j'.val)
  have small : Fintype.card (↥(active F B) ⊕ ↥((active F D).erase j)) < F.card := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    have := card_erase_add_one ja
    have := active_size sep many
    have := active_size sep' many'
    omega
  obtain ⟨d,hd,ds,z⟩ := null_direction A small
  have rows (i : I) : mass d (B i) = 0 := by
    by_cases hi : i ∈ active F B
    · exact z (.inl ⟨i,hi⟩)
    · exact inactive_zero ds hi
  have rest (j' : J) (_ : j' ∈ (univ : Finset J)) (hn : j' ≠ j) : mass d (D j') = 0 := by
    by_cases h' : j' ∈ active F D
    · exact z (.inr ⟨j',mem_erase.mpr ⟨hn,h'⟩⟩)
    · exact inactive_zero ds h'
  refine ⟨d,hd,ds,rows,fun j' => ?_⟩
  by_cases hn : j' = j
  · subst j'
    have h := (sum_mass_cover sep' cover' ds).trans (sum_mass_cover sep cover ds).symm
    rw [sum_eq_single_of_mem j (mem_univ _) rest] at h
    simpa [rows] using h
  · exact rest j' (mem_univ _) hn

namespace Fractional

variable [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}

def mixed (x : E → ℚ) := univ.filter fun e => 0 < x e ∧ x e < 1

omit [DecidableEq E] in
theorem mem_mixed {e : E} : e ∈ mixed x ↔ 0 < x e ∧ x e < 1 := by simp [mixed]

theorem boundary (law : RankLaw ρ) (h : Fractional ρ B x)
    {e : E} (hne : e ∉ mixed x) : x e = 0 ∨ x e = 1 := by
  by_cases hz : x e = 0
  · exact Or.inl hz
  · exact Or.inr (le_antisymm (le_one law h e)
      (le_of_not_gt (fun lt => hne (mem_mixed.mpr ⟨lt_of_le_of_ne (h.nn e) (Ne.symm hz),lt⟩))))

theorem two_mixed (law : RankLaw ρ) (h : Fractional ρ B x)
    (U : Finset E) (a : ℕ) (int : mass x U = a)
    (ne : (mixed x ∩ U).Nonempty) : 2 ≤ (mixed x ∩ U).card := by
  classical
  obtain ⟨e,he⟩ := ne
  by_contra! bad
  have single := card_le_one.mp (show (mixed x ∩ U).card ≤ 1 by omega)
  obtain ⟨me,ue⟩ := mem_inter.mp he
  have b (f : E) (hf : f ∈ U.erase e) : x f = if x f = 1 then 1 else 0 := by
    have nf : f ∉ mixed x := fun hm =>
      (mem_erase.mp hf).1 (single f (mem_inter.mpr ⟨hm,(mem_erase.mp hf).2⟩) e he)
    rcases boundary law h nf with eq|eq <;> simp [eq]
  let t := ((U.erase e).filter fun f => x f = 1).card
  have rest : ∑ f ∈ U.erase e, x f = (t : ℚ) := by
    rw [sum_congr rfl b, ← sum_filter]
    simp [t]
  have eq := sum_erase_add U x ue
  unfold mass at int
  rw [rest,int] at eq
  obtain ⟨pos,lt⟩ := mem_mixed.mp me
  have low : t < a := by exact_mod_cast (show (t : ℚ) < a by linarith)
  have high : a < t + 1 := by exact_mod_cast (show (a : ℚ) < t + 1 by linarith)
  omega

/-- A feasible point off the boundary can move in both signs without
changing the already saturated constraints. -/
theorem direction (law : RankLaw ρ) (sep : Separated B) (h : Fractional ρ B x)
    (ne : (mixed x).Nonempty) :
    ∃ d : E → ℚ, (∃ e ∈ mixed x, d e ≠ 0) ∧ (∀ e, e ∉ mixed x → d e = 0) ∧
      (∀ i, mass d (B i) = 0) ∧ ∀ U, Tight ρ x U → mass d U = 0 := by
  classical
  let D (T : Finset E) := univ.filter fun e => atom ρ x e = T
  have sep' : Separated D := by
    intro S T hn
    apply disjoint_left.mpr
    exact fun e hs ht => hn (((mem_filter.mp hs).2).symm.trans (mem_filter.mp ht).2)
  have cover : mixed x ⊆ univ.biUnion B := by
    intro e he
    by_contra hn
    exact (mem_mixed.mp he).1.ne' (h.support e hn)
  have cover' : mixed x ⊆ univ.biUnion D := fun e _ =>
    mem_biUnion.mpr ⟨atom ρ x e,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have many (i : I) := two_mixed law h (B i) 1 (by simpa using h.rows i)
  have many' (T : Finset E) (n : (mixed x ∩ D T).Nonempty) :
      2 ≤ (mixed x ∩ D T).card := by
    obtain ⟨e,he⟩ := n
    have eq : atom ρ x e = T := (mem_filter.mp (mem_inter.mp he).2).2
    obtain ⟨a,ha⟩ := part_integral law h T (eq ▸ atom_tight law h e)
    exact two_mixed law h (D T) a ha ⟨e,he⟩
  obtain ⟨d,hd,ds,rows,parts⟩ := balance_two sep sep' ne cover cover' many many'
  refine ⟨d,hd,ds,rows,fun U tu => ?_⟩
  have eq : (U.image (atom ρ x)).biUnion D = U := by
    ext e
    constructor
    · intro he
      obtain ⟨T,hT,et⟩ := mem_biUnion.mp he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hT
      have eq : atom ρ x e = atom ρ x f := (mem_filter.mp et).2
      exact atom_subset tu hf (eq ▸ self_mem ρ x e)
    · exact fun he => mem_biUnion.mpr
        ⟨atom ρ x e,mem_image_of_mem _ he,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have sum := sum_biUnion (f := d) (sep'.pairwise (U.image (atom ρ x)))
  rw [eq] at sum
  exact sum.trans (sum_eq_zero (fun T _ => parts T))

end Fractional
end RotaPacking
