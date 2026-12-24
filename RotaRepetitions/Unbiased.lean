module
public import RotaRepetitions.Discrepancy
public import RotaRepetitions.Stock

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}

/-- For any requested length there is a distribution with exactly
uniform expected usage and worst-case error at most 2n. -/
theorem additiveLaw (h : Square ρ B) (pos : 0 < n) (N : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℚ) (b : Ω → Finset E → ℕ),
      (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧
      (∀ e, ∑ ω, p ω * usage (b ω) e = (N : ℚ) / n) ∧
      ∀ ω, Valid ρ B (b ω) ∧ (∑ T, b ω T) = N ∧
        ∀ e, |(usage (b ω) e : ℚ) - (N : ℚ)/n| ≤ (2*n : ℕ) := by
  classical
  obtain ⟨w,nn,len,valid,eq⟩ := balanced h
  let y T := ((N : ℚ) / n) * w T
  have ny (T) : 0 ≤ y T := mul_nonneg (by positivity) (nn T)
  have massY : ∑ T, y T = N := by
    simp only [y,← mul_sum,len,div_mul_cancel₀ _ (show (n : ℚ) ≠ 0 by positivity)]
  let A e := univ.filter (fun T => Rep ρ B T ∧ e ∈ T)
  have thin (T) : ∑ e, (if T ∈ A e then 1 else 0 : ℕ) ≤ n := by
    by_cases ht : Rep ρ B T
    · simp [A,ht,repSize h ht]
    simp [A,ht]
  obtain ⟨Ω,fin,p,b,np,sp,mean,good⟩ := sparseLaw A n pos thin y ny N massY
  have ok ω : Valid ρ B (b ω) := by
    intro T non
    exact valid _ (fun z => non ((good ω).1 _ (by simp [y,z])))
  have target (e : E) : ∑ T, y T * (occurs e T : ℚ) = (N : ℚ) / n := by
    have r : ∀ T, (occurs e T : ℚ) = indicator T e := by intro T; simp [occurs,indicator]
    simp only [y,r,mul_assoc,← mul_sum,eq,mul_one]
  have obs (e : E) : mass y (A e) = (N : ℚ) / n := by
    rw [← target e]
    unfold mass A
    rw [sum_filter]
    apply sum_congr rfl
    intro T _
    by_cases z : w T = 0
    · simp [y,z]
    simp [valid T z,occurs]
  refine ⟨Ω,fin,p,b,np,sp,?_,?_⟩
  · intro e
    rw [← target e]
    simp only [usage,Nat.cast_sum,Nat.cast_mul,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,mean]
  · intro ω
    refine ⟨ok ω,(good ω).2.1,fun e => ?_⟩
    have useEq : ∑ T ∈ A e, b ω T = usage (b ω) e := by
      unfold A usage
      rw [sum_filter]
      apply sum_congr rfl
      intro T _
      by_cases z : b ω T = 0
      · simp [z]
      simp [ok ω T z,occurs]
    rw [← useEq,← obs e]
    exact (good ω).2.2 e

theorem matroidAdditiveLaw {α : Type*} (M : Matroid α) (π : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => π (i,j))) (N : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℚ) (b : Ω → Finset (Fin n × Fin n) → ℕ),
      (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧
      (∀ e, ∑ ω, p ω * usage (b ω) e = (N : ℚ) / n) ∧
      ∀ ω, (∑ U, b ω U) = N ∧
        (∀ U, b ω U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn π ↑U ∧ M.IsBase (π '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, |(usage (b ω) e : ℚ) - (N : ℚ)/n| ≤ (2*n : ℕ) := by
  have sq := matroidSquare M π hn rank rows
  obtain ⟨Ω,fin,p,b,np,sp,mean,good⟩ := additiveLaw sq hn N
  refine ⟨Ω,fin,p,b,np,sp,mean,fun ω => ⟨(good ω).2.1,?_,(good ω).2.2⟩⟩
  intro U hu
  have valid := (good ω).1 U hu
  have size := repSize sq valid
  have hr : M.eRk (π '' (U : Set (Fin n × Fin n))) = U.card := by rw [← occRank_cast,valid.indep]
  have same : (π '' (U : Set (Fin n × Fin n))).encard = (U : Set (Fin n × Fin n)).encard := by
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← hr]
    exact M.eRk_le_encard _
  have hfin := U.finite_toSet.image π
  have hind : M.Indep (π '' (U : Set (Fin n × Fin n))) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr
      (by rw [hr,same,Set.encard_coe_eq_coe_finsetCard])
  exact ⟨valid.one,U.finite_toSet.injOn_of_encard_image_eq same,
    hind.isBase_of_eRk_ge hfin (by rw [rank,hr,size])⟩

end Repetition
