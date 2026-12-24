module
public import RotaRepetitions.Near

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
namespace Repetition
open Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

def threshold (n : ℕ) := 9*budget n (marginNew n) + 2*tolerance n*n

theorem reducedBound (sq : Square ρ B) (sat : Saturated ρ B) (p : Fin n)
    (k : ℕ) (large : threshold n ≤ k) : Decomposition ρ B k := by
  obtain ⟨C⟩ := Price.corrections sq sat p
  apply assemble sq sat C (marginNew n)
  intro c valid limit
  obtain ⟨t,d,inc,good,bound,cap,excess⟩ := improveReserve sq sat p _ c valid limit
  let g := t*n - ∑ T, d T
  have h : g ≤ tolerance n*n := excess
  let l := k-t
  unfold threshold at large
  have step : 2*g ≤ l := by
    unfold l
    rw [mul_assoc 2] at large
    omega
  have size : 2*n*g ≤ g+l*n := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right n step).trans (Nat.le_add_left ..)
  obtain ⟨M⟩ := bound.law sq sat good p (show g = _ from rfl)
  obtain ⟨u,hu,len,small⟩ := C.closeRound sq M l size
  have gd : Valid ρ B (d-c) := by
    intro T ne
    exact good T (fun eq => ne (by simp [eq]))
  have plus : c+(d-c) = d := funext fun e => Nat.add_sub_of_le (inc e)
  refine ⟨(d-c)+u,validAdd gd hu,?_,?_⟩
  · rw [← add_assoc,plus]
    simp only [Pi.add_apply,sum_add_distrib,len]
    have hn := Nat.mul_le_mul_right n (show t ≤ k by omega)
    have dm := bound.length sq good p
    unfold g l
    rw [Nat.sub_mul]
    omega
  · rw [← add_assoc,plus]
    have eq e : (((left t d e+l:ℕ):ℤ) - usage u e) = (k:ℤ) - usage (d+u) e := by
      have used := bound.used e
      unfold left l
      rw [usageAdd]
      omega
    simp only [eq] at small
    exact small

theorem repetitionBound (h : Square ρ B) (pos : 0 < n) (k : ℕ)
    (large : threshold n ≤ k) : Decomposition ρ B k := by
  obtain ⟨σ,sq,le,sat⟩ := refinement h
  obtain ⟨c,mass,valid,counts⟩ := reducedBound sq sat ⟨0,pos⟩ k large
  refine ⟨c,mass,fun U ne => ?_,counts⟩
  have hu := valid U ne
  exact ⟨hu.sub,hu.one,le_antisymm (h.law.bound U) (hu.indep.symm.trans_le (le U))⟩

/-- Input bases may overlap. Distinguish every occurrence and take k copies. -/
theorem matroidRepetitionBound {α : Type*} (M : Matroid α) (lab : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => lab (i,j)))
    (k : ℕ) (large : threshold n ≤ k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn lab ↑U ∧ M.IsBase (lab '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  have sq := matroidSquare M lab hn rank rows
  exact liftCounts M lab rank sq (repetitionBound sq hn k large)

end Repetition
