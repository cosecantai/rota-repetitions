module
public import RotaRepetitions.Scalar
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section
noncomputable section
open Submodule Finset Real
open scoped RealInnerProductSpace
namespace Repetition.Walk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def residual (U : Submodule ℝ V) (v : V) := v - U.starProjection v

def budget (U : Submodule ℝ V) (x : ℝ) (v z : V) :=
  5 * ‖U.starProjection z‖^2 + cost x (‖residual U v‖^2) ⟪residual U v,z⟫

variable {U W : Submodule ℝ V} {x : ℝ}

theorem proj_mem (U : Submodule ℝ V) (v : V) : U.starProjection v ∈ U :=
  (U.orthogonalProjectionOnto v).property

theorem pythagoras (U : Submodule ℝ V) (v : V) :
    ‖residual U v‖^2 + ‖U.starProjection v‖^2 = ‖v‖^2 := by
  have zero : ⟪residual U v,U.starProjection v⟫ = 0 := starProjection_inner_eq_zero v _ (proj_mem U v)
  have eq := norm_add_sq_real (residual U v) (U.starProjection v)
  rw [zero,show residual U v+U.starProjection v = v from sub_add_cancel _ _] at eq
  linarith

theorem nested (incl : U ≤ W) (v : V) :
    ‖residual U v‖^2 = ‖residual W v‖^2 + ‖W.starProjection v - U.starProjection v‖^2 := by
  have q : residual U v = residual W v + (W.starProjection v - U.starProjection v) := by
    unfold residual
    abel
  rw [q]
  rw [norm_add_sq_real]
  have zero : ⟪residual W v,W.starProjection v - U.starProjection v⟫ = 0 :=
    starProjection_inner_eq_zero v _ (W.sub_mem (proj_mem W v) (incl (proj_mem U v)))
  rw [zero,mul_zero,add_zero]

theorem change_inner (incl : U ≤ W) (v z : V) :
    ⟪residual U v,z⟫ = ⟪residual W v,z⟫ +
      ⟪W.starProjection v - U.starProjection v,W.starProjection z - U.starProjection z⟫ := by
  have h1 := starProjection_inner_eq_zero z _ (W.sub_mem (proj_mem W v) (incl (proj_mem U v)))
  rw [real_inner_comm,inner_sub_right] at h1
  have h2 := starProjection_inner_eq_zero v _ (incl (proj_mem U z))
  have h3 := starProjection_inner_eq_zero v _ (proj_mem U z)
  rw [inner_sub_left] at h2 h3
  unfold residual
  rw [inner_sub_right,inner_sub_left _ _ (U.starProjection z)]
  rw [← sub_eq_zero.mp h1,inner_sub_left,inner_sub_left,inner_sub_left]
  linarith

/-- The pivot's residual may grow when other coordinates freeze.
The drop in projected test energy pays its entire increase in cost. -/
theorem budget_mono (incl : U ≤ W) (lo : 0 ≤ x) (hi : x ≤ 1)
    (v z : V) (unit : ‖v‖ ≤ 1) : budget U x v z ≤ budget W x v z := by
  let y := W.starProjection v - U.starProjection v
  let t := W.starProjection z - U.starProjection z
  have hs : ‖residual W v‖^2 + ‖y‖^2 ≤ 1 := by
    rw [← nested incl]
    nlinarith [pythagoras U v,sq_nonneg ‖U.starProjection v‖,norm_nonneg v]
  have cs : ⟪y,t⟫^2 ≤ ‖y‖^2 * ‖t‖^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  have step := cost_step (b := ⟪residual W v,z⟫) lo hi (sq_nonneg _) (sq_nonneg _) hs (sq_nonneg _) cs
  have drop : ‖U.starProjection z‖^2 + ‖t‖^2 = ‖W.starProjection z‖^2 := by
    unfold t
    linarith [pythagoras U z,pythagoras W z,nested incl z]
  unfold budget
  rw [nested incl,change_inner incl]
  unfold y t at *
  linarith

theorem budget_start (incl : U ≤ W) (lo : 0 ≤ x) (hi : x ≤ 1)
    (v z : V) (unit : ‖v‖ ≤ 1) (mem : v ∈ W) :
    budget U x v z ≤ 5 * ‖W.starProjection z‖^2 := by
  apply (budget_mono incl lo hi v z unit).trans
  have zero : residual W v = 0 := sub_eq_zero.mpr (starProjection_eq_self_iff.mpr mem).symm
  simp [budget,zero,cost,bern]

theorem budget_stop (frozen : x = 0 ∨ x = 1) (v z : V) (unit : ‖v‖ ≤ 1) :
    5 * ‖U.starProjection z‖^2 ≤ budget U x v z := by
  have cap : ‖residual U v‖^2 ≤ 1 := by
    nlinarith [pythagoras U v,sq_nonneg ‖U.starProjection v‖,norm_nonneg v]
  exact le_add_of_nonneg_right (cost_end frozen cap _)

end Repetition.Walk
