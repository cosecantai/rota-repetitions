module
public import RotaRepetitions.WeightedTriangle

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E} {w : E → ℝ}

structure Atlas (ρ : Finset E → ℕ) (B : Fin n → Finset E) (R : Finset E) (w : E → ℝ) where
  opt : Optimal ρ B R w
  r : Fin n ≃ ↥R
  f : ∀ i, Fin n ≃ ↥(B i)
  mem : ∀ i, (r i).val ∈ B i
  diag : ∀ i, (f i i).val = (r i).val
  hit : ∀ i j, (r j).val ∈ partners ρ R (f i j).val

theorem atlas (opt : Optimal ρ B R w) : Nonempty (Atlas ρ B R w) := by
  obtain ⟨r,f,mem,diag,ex⟩ := index opt.square opt.rainbow
  exact ⟨⟨opt,r,f,mem,diag,fun i j => mem_filter.mpr ⟨(r j).property,
    (ex i j).trans (repSize opt.square opt.rainbow).symm⟩⟩⟩

omit [Fintype E] [DecidableEq E] in
theorem readVal {T : Finset E} (e : Fin n ≃ ↥T) (w : E → ℝ) :
    ∑ i, w (e i).val = val w T := by
  rw [Equiv.sum_comp e (fun z => w z.val)]
  exact sum_attach T w

namespace Atlas

variable (G : Atlas ρ B R w)

def gap (i j : Fin n) := w (G.f i j).val - w (G.r j).val

def debt (_G : Atlas ρ B R w) (i : Fin n) := val w (B i) - val w R

def shift (p i : Fin n) (φ : E → ℤ) := φ (G.f i p).val - φ (G.r i).val

def effect (p i j : Fin n) (x : E) (φ : E → ℤ) :=
  φ x - φ (G.r i).val + G.shift p j φ - G.shift p i φ

theorem gap_nonneg (i j) : 0 ≤ G.gap i j := sub_nonneg.mpr (G.opt.support _ _ (G.hit i j))

theorem gap_sum (i) : ∑ j, G.gap i j = G.debt i := by
  simp only [gap,debt,sum_sub_distrib,readVal]

theorem gap_le (i j) : G.gap i j ≤ G.debt i := by
  rw [← G.gap_sum]
  exact single_le_sum (f := G.gap i) (fun k _ => G.gap_nonneg i k) (mem_univ j)

theorem debt_nonneg (i) : 0 ≤ G.debt i := (G.gap_nonneg i i).trans (G.gap_le i i)

def charge (p i j : Fin n) (x : E) :=
  (w x - w (G.r j).val) + G.gap i p + G.debt j + G.debt p

/-- For one occurrence, pay only its specified gap, the gap of its
helper and the two destination row debts. -/
theorem ticket (p i j : Fin n) (x : E) (xi : x ∈ B i)
    (hit : (G.r j).val ∈ partners ρ R x) :
    Voucher ρ B R w 27 (203*G.charge p i j x) (G.effect p i j x) := by
  let δ := G.charge p i j x
  have gx := G.opt.support _ _ hit
  have gi := G.gap_nonneg i p
  have dj := G.debt_nonneg j
  have dp := G.debt_nonneg p
  have d0 : 0 ≤ δ := by unfold δ charge; linarith
  have gj : G.debt j ≤ δ := by unfold δ charge; linarith
  have gp : G.debt p ≤ δ := by unfold δ charge; linarith
  have count r s (dr : G.debt r ≤ δ) : w (G.f r s).val ≤ w (G.r s).val + δ :=
    sub_le_iff_le_add'.mp ((G.gap_le r s).trans dr)
  have px : w x ≤ w (G.r j).val + δ := by unfold δ charge; linarith
  have pi : w (G.f i p).val ≤ w (G.r p).val + δ := by
    unfold δ charge gap
    linarith
  have pivot (φ) : G.shift p p φ = 0 := by simp [shift,G.diag]
  have same (r) : (G.r r).val ∈ partners ρ R (G.r r).val := by
    simpa only [G.diag] using G.hit r r
  have supply (j) (low : G.debt j ≤ δ) :
      Supply ρ B R w {(G.r j).val} (G.r i).val δ := by
    intro b hb
    rw [mem_singleton.mp hb]
    exact ⟨j,G.mem j,_,(G.f j i).property,G.hit j i,count j i low⟩
  change Voucher ρ B R w 27 (203*δ) _
  by_cases ij : i = j
  · subst j
    apply (G.opt.switchSlot (G.mem i) (G.r i).property xi (G.mem i) hit (same i)
      (supply i gj) (mem_singleton_self _)).change (by decide) (by linarith)
    intro φ; unfold effect; ring
  by_cases jp : j = p
  · subst j
    apply (G.opt.switchSlot (G.mem i) (G.r i).property xi (G.f i p).property hit (G.hit i p)
      (supply p gp) (mem_singleton_self _)).change (by decide) (by linarith)
    intro φ; unfold effect; rw [pivot]; unfold shift; ring
  by_cases ip : i = p
  · subst i
    apply (G.opt.two (G.r p).property (G.r j).property (G.mem p) (G.mem j) xi
      (G.f j p).property hit (G.hit j p)).change (by decide) (by linarith [count j p gj])
    intro φ; unfold effect; rw [pivot]; unfold shift; ring
  let S : Finset E := {(G.r i).val,(G.r j).val,(G.r p).val}
  have give (r) (e : E) (ei : e ∈ B i) (target : (G.r r).val ∈ partners ρ R e)
      (ok : w e ≤ w (G.r r).val + δ) : Supply ρ B R w S (G.r r).val δ := by
    intro b hb
    simp only [S,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl
    · exact ⟨i,G.mem i,e,ei,target,ok⟩
    · exact ⟨j,G.mem j,_,(G.f j r).property,G.hit j r,count j r gj⟩
    · exact ⟨p,G.mem p,_,(G.f p r).property,G.hit p r,count p r gp⟩
  have tri := G.opt.three d0 ij jp ip (G.r i).property (G.r j).property (G.r p).property
    (G.mem i) (G.mem j) (G.mem p) xi (G.f j p).property (G.f p i).property
    hit (G.hit j p) (G.hit p i) px (count j p gj) (count p i gp) gj gp
    (give j x xi hit px) (give p _ (G.f i p).property (G.hit i p) pi)
  have pair := G.opt.two (G.r i).property (G.r p).property (G.mem i) (G.mem p)
    (G.f i p).property (G.f p i).property (G.hit i p) (G.hit p i)
  exact (tri.plus pair.neg).change (by decide) (by linarith [count p i gp])
    (by intro φ; unfold effect shift; ring)

end Atlas
end Repetition.Price
