module
public import RotaRepetitions.Potential
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
noncomputable section
open Submodule Finset Real
open scoped RealInnerProductSpace
namespace Repetition.Walk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {X : Type*} [Fintype X]

def live (u : X → ℝ) := univ.filter fun x => 0 < u x ∧ u x < 1

def Step (u : X → ℝ) (v : X → ℝ) :=
    (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
    (∀ x, x ∉ live u → v x = u x) ∧ (live v).card < (live u).card

theorem boundaryStep (u : X → ℝ) (box : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (d : X → ℝ) (non : ∃ r ∈ live u, d r ≠ 0)
    (off : ∀ x, x ∉ live u → d x = 0) :
    ∃ t : ℝ, 0 < t ∧ Step u (fun x => u x + t*d x) := by
  obtain ⟨r,_,ne⟩ := non
  let S := univ.filter fun x => d x ≠ 0
  let fee x := if 0 < d x then (1-u x)/d x else u x/(-d x)
  have nz (x) (hx : x ∈ S) : d x ≠ 0 := (mem_filter.mp hx).2
  have sub : S ⊆ live u := fun x hx => by
    by_contra bad
    exact nz x hx (off _ bad)
  obtain ⟨s,hs,least⟩ := exists_min_image S fee ⟨r,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  have a : 0 < fee s := by
    have b := (mem_filter.mp (sub hs)).2
    unfold fee
    split
    · exact div_pos (by linarith) (by assumption)
    · exact div_pos b.1 (neg_pos.mpr (by rcases (nz s hs).lt_or_gt with g|g <;> linarith))
  let v x := u x + fee s * d x
  have same (x) (hx : x ∉ live u) : v x = u x := by simp [v,off x hx]
  have bounds (x) : 0 ≤ v x ∧ v x ≤ 1 := by
    have bx := box x
    unfold v
    rcases lt_trichotomy (d x) 0 with neg|z|pos
    · have b := least x (mem_filter.mpr ⟨mem_univ _,neg.ne⟩)
      simp only [fee,not_lt.mpr neg.le,ite_false] at b
      have le : fee s * (-d x) ≤ u x := (le_div_iff₀ (neg_pos.mpr neg)).mp b
      constructor <;> nlinarith
    · simpa [z] using bx
    · have b := least x (mem_filter.mpr ⟨mem_univ _,pos.ne'⟩)
      simp only [fee,pos,ite_true] at b
      have le : fee s * d x ≤ 1-u x := (le_div_iff₀ pos).mp b
      constructor <;> nlinarith
  refine ⟨fee s,a,?_⟩
  change Step u v
  refine ⟨bounds,same,card_lt_card ⟨?_,?_⟩⟩
  · intro x hx
    by_contra bad
    have f := (mem_filter.mp hx).2
    rw [same x bad] at f
    exact bad (mem_filter.mpr ⟨mem_univ _,f⟩)
  · intro rev
    have b := (mem_filter.mp (rev (sub hs))).2
    unfold v fee at b
    split at b
    · rw [div_mul_cancel₀ _ (nz s hs)] at b
      linarith
    · rw [div_neg_eq_neg_div,neg_mul,div_mul_cancel₀ _ (nz s hs)] at b
      linarith

variable {I : Type*} [Fintype I] [DecidableEq I]

def spanOf (v : I → V) (S : Finset I) : Submodule ℝ V :=
  Submodule.span ℝ (v '' (S : Set I))

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℝ V] in
theorem spanOf_mono (v : I → V) {S T : Finset I} (incl : S ⊆ T) :
    spanOf v S ≤ spanOf v T := Submodule.span_mono (Set.image_mono incl)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℝ V] in
theorem spanOf_mem (v : I → V) {S : Finset I} {i : I} (mem : i ∈ S) :
    v i ∈ spanOf v S := Submodule.subset_span (Set.mem_image_of_mem v mem)

def output (v : I → V) (x : I → ℝ) (z : V) := ∑ i, x i * ⟪v i,z⟫

def space (v : I → V) (x : I → ℝ) (p : I) := spanOf v ((live x).erase p)

theorem direction (v : I → V) (x : I → ℝ) (p : I) (hp : p ∈ live x) :
    ∃ d : I → ℝ, d p = 1 ∧ (∀ i, i ∉ live x → d i = 0) ∧
      ∀ z, output v d z = ⟪residual (space v x p) (v p),z⟫ := by
  let S := (live x).erase p
  let U := space v x p
  obtain ⟨c,eq⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ
    (s := S) (v := v)).mp (show U.starProjection (v p) ∈ spanOf v S from proj_mem U _)
  let d (i : I) := (if i = p then (1 : ℝ) else 0) - if i ∈ S then c i else 0
  refine ⟨d,by simp [d,S],?_,?_⟩
  · intro i hi
    have ne : i ≠ p := fun h => hi (h.symm ▸ hp)
    simp [d,ne,S,hi]
  intro z
  change _ = ⟪v p - U.starProjection (v p),z⟫
  rw [← eq,inner_sub_left,sum_inner]
  simp only [output,d,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,real_inner_smul_left]
  simp

omit [DecidableEq I] [FiniteDimensional ℝ V] in
theorem output_line (v : I → V) (x d : I → ℝ) (t : ℝ) (z : V) :
    output v (fun i => x i + t*d i) z = output v x z + t * output v d z := by
  simp only [output,add_mul,mul_assoc,sum_add_distrib,mul_sum]

end Repetition.Walk
