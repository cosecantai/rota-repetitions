module

public import RotaRectangular.Packing.Direction

/-! Move a fractional point along a preserving direction until one
further rank or nonnegativity inequality becomes tight. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {J : Type*} [Fintype J]

/-- Positive slacks count the inequalities still available to tighten. -/
def room (a : J → ℚ) := (univ.filter fun j => 0 < a j).card

theorem pivot (a b : J → ℚ) (hn : ∀ j, 0 ≤ a j) (hz : ∀ j, a j = 0 → b j = 0)
    (neg : ∃ j, b j < 0) :
    ∃ t : ℚ, 0 < t ∧ (∀ j, 0 ≤ a j + t * b j) ∧
      room (fun j => a j + t * b j) < room a := by
  classical
  let S := univ.filter fun j => b j < 0
  obtain ⟨j,hj⟩ := neg
  have ne : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨i,hi,least⟩ := exists_min_image S (fun i => a i / (- b i)) ne
  have bi : b i < 0 := (mem_filter.mp hi).2
  have ai : 0 < a i := lt_of_le_of_ne (hn i) (fun z => bi.ne (hz i z.symm))
  let t := a i / (- b i)
  have pos : 0 < t := div_pos ai (neg_pos.mpr bi)
  refine ⟨t,pos,fun l => ?_,?_⟩
  · by_cases hl : b l < 0
    · have le : t * (-b l) ≤ a l := (le_div_iff₀ (neg_pos.mpr hl)).mp
        (least l (mem_filter.mpr ⟨mem_univ _,hl⟩))
      linarith
    · exact add_nonneg (hn l) (mul_nonneg pos.le (le_of_not_gt hl))
  · apply card_lt_card
    constructor
    · intro l hl
      refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hn l) ?_⟩
      intro eq
      have h := (mem_filter.mp hl).2
      simp [eq.symm,hz l eq.symm] at h
    · intro sub
      have h := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,ai⟩))).2
      have eq : t * (-b i) = a i := div_mul_cancel₀ _ (neg_ne_zero.mpr bi.ne)
      linarith

namespace Fractional

variable {E I : Type*} [DecidableEq E] [Fintype E] [Fintype I]
  {ρ : Finset E → ℕ} {B : I → Finset E} {x d : E → ℚ}

def slack (ρ : Finset E → ℕ) (x : E → ℚ) : E ⊕ Finset E → ℚ :=
  Sum.elim x (fun U => ρ U - mass x U)

def slope (d : E → ℚ) : E ⊕ Finset E → ℚ :=
  Sum.elim d (fun U => -mass d U)

def shift (x : E → ℚ) (t : ℚ) (d : E → ℚ) (e : E) := x e + t * d e

omit [DecidableEq E] [Fintype E] in
theorem mass_shift (x : E → ℚ) (t : ℚ) (d : E → ℚ) (U : Finset E) :
    mass (shift x t d) U = mass x U + t * mass d U := by
  simp [mass,shift,sum_add_distrib,mul_sum]

omit [DecidableEq E] [Fintype E] in
theorem slack_shift (ρ : Finset E → ℕ) (x : E → ℚ) (t : ℚ) (d : E → ℚ) :
    slack ρ (shift x t d) = fun j => slack ρ x j + t * slope d j := by
  funext j
  rcases j with e|U
  · rfl
  · simp only [slack,slope,Sum.elim_inr,mass_shift]
    ring

theorem move (h : Fractional ρ B x)
    (hd : ∃ e ∈ mixed x, d e ≠ 0) (ds : ∀ e, e ∉ mixed x → d e = 0)
    (dr : ∀ i, mass d (B i) = 0) (dt : ∀ U, Tight ρ x U → mass d U = 0) :
    ∃ t : ℚ, 0 < t ∧ Fractional ρ B (shift x t d) ∧
      room (slack ρ (shift x t d)) < room (slack ρ x) := by
  have nn (j) : 0 ≤ slack ρ x j := by
    rcases j with e|U
    · exact h.nn e
    · exact sub_nonneg.mpr (h.rank U)
  have z (j) : slack ρ x j = 0 → slope d j = 0 := by
    rcases j with e|U
    · intro h'
      exact ds e (fun he => (mem_mixed.mp he).1.ne' h')
    · intro h'
      exact neg_eq_zero.mpr (dt U (sub_eq_zero.mp h').symm)
  have neg : ∃ j, slope d j < 0 := by
    obtain ⟨e,_,de⟩ := hd
    rcases lt_or_gt_of_ne de with dn|dp
    · exact ⟨.inl e,dn⟩
    · exact ⟨.inr {e},by simpa [slope,mass] using dp⟩
  obtain ⟨t,pos,ok,less⟩ := pivot _ _ nn z neg
  rw [← slack_shift] at less
  have valid (j) : 0 ≤ slack ρ (shift x t d) j := by
    rw [slack_shift]
    exact ok j
  refine ⟨t,pos,⟨fun e => valid (.inl e),fun e he => ?_,
    fun U => sub_nonneg.mp (valid (.inr U)),fun i => ?_,?_⟩,less⟩
  · have xz := h.support e he
    have dz := ds e (fun mem => (mem_mixed.mp mem).1.ne' xz)
    simp [shift,xz,dz]
  · simp [mass_shift,dr,h.rows]
  · unfold Tight
    rw [mass_shift,dt _ h.full,mul_zero,add_zero]
    exact h.full

end Fractional
end RotaPacking
