module
public import RotaRepetitions.MeanStep

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
open scoped RealInnerProductSpace
namespace Repetition.Tail

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E : Type*} [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

omit [DecidableEq E] in
theorem jumpSum (B : Fin (n+1) → Finset E) (size : ∀ i, (B i).card = n+1)
    (v : E → V) (X : Fin (n+1) → Fin (n+1) → E)
    (row : ∀ i, ∃ e : Fin (n+1) ≃ ↥(B i), ∀ t, X i t = (e t).val) :
    ∀ i, ∑ t, shift B v (fun j => X j t) i = 0 := by
  intro i
  obtain ⟨e,he⟩ := row i
  have eq : (∑ t, v (e t).val) = ∑ x ∈ B i, v x := by
    rw [Equiv.sum_comp e (fun x => v x.val)]
    exact sum_attach _ _
  simp only [shift,he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,eq,rowMean,size]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (by positivity),sub_self]

omit [DecidableEq E] in
theorem bias (B : Fin (n+1) → Finset E) (size : ∀ i, (B i).card = n+1)
    (v : E → V) (X : Fin (n+1) → Fin (n+1) → E)
    (row : ∀ i, ∃ e : Fin (n+1) ≃ ↥(B i), ∀ t, X i t = (e t).val) :
    ∑ t, jump B v (fun j => X j t) t =
      (1+(n:ℝ)⁻¹) • ((∑ t, v (X t t)) - avg B v) := by
  let d t := shift B v (fun j => X j t)
  have eq t : jump B v (fun j => X j t) t =
      (1+(n:ℝ)⁻¹) • d t t - (n:ℝ)⁻¹ • ∑ j, d t j := by
    change d t t - _ • ∑ i ∈ univ.erase t, d t i = _
    rw [sum_erase_eq_sub (mem_univ t)]
    module
  simp only [eq,sum_sub_distrib,← Finset.smul_sum]
  have zero : ∑ t, ∑ j, d t j = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun i _ => jumpSum B size v X row i
  rw [zero,smul_zero,sub_zero]
  simp only [d,shift,sum_sub_distrib,avg]

theorem drive (frame : Walk.Frame ρ B) (v : E → V) (unit : ∀ e, ‖v e‖ ≤ 1)
    (w : V) {r c : ℝ} (rp : 0 ≤ r) (small : r ≤ 1/4) (cp : 0 < c)
    (a : ℝ) (nn : 0 ≤ a) (z : V) :
    ∃ T, Rep ρ B T ∧
      ⟪z + ∑ e ∈ T, v e,w⟫ + a * potential r c (z + ∑ e ∈ T, v e) ≤
      ⟪z + avg B v,w⟫ + (a * exp (n*drift r c)) * potential r c (z + avg B v) := by
  induction n generalizing ρ z with
  | zero =>
    have ok : Rep ρ B ∅ := ⟨empty_subset _,fun i => Fin.elim0 i,rank_empty frame.law⟩
    exact ⟨∅,ok,by simp [avg]⟩
  | succ n ih =>
    obtain ⟨F,σ,row,step⟩ := Walk.stage frame
    let x := z + avg B v
    let X t i := F i t
    have mem t i : X t i ∈ B i := by
      obtain ⟨e,he⟩ := row i
      unfold X
      rw [he]
      exact (e t).property
    let u t := x + jump B v (X t) 0
    have avgStep : ∑ t, u t = ((n+1:ℕ):ℝ) • x := by
      have first := jumpSum B frame.size v F row
      have other : ∑ t, ∑ i ∈ univ.erase 0, shift B v (X t) i = 0 := by
        rw [sum_comm]; exact sum_eq_zero fun i _ => first i
      simp only [u,jump,sum_add_distrib,sum_sub_distrib,← Finset.smul_sum,other,smul_zero,
        sub_zero,sum_const,card_univ,Fintype.card_fin,first,X]
      rw [add_zero,Nat.cast_smul_eq_nsmul]
    have near t : ‖u t - x‖ ≤ 4 := by
      rw [show u t - x = jump B v (X t) 0 by unfold u; abel]
      exact jumpSmall _ _ unit _ _
    obtain ⟨t,le⟩ := chooseStep (Nat.succ_pos n) rp small cp x u near avgStep w
      (a * exp (n*drift r c)) (by positivity)
    let D (i : Fin n) := (B i.succ).erase (F i.succ t)
    have fr : Walk.Frame (σ t) D := (step t).1
    obtain ⟨T,ht,bound⟩ := ih fr (z + v (F 0 t))
    obtain ⟨out,ok⟩ := (step t).2 T ht
    have eq : z + v (F 0 t) + avg D v = u t := by
      change z + v (X t 0) + avg D v = z + avg B v + jump B v (X t) 0
      rw [add_assoc,add_assoc]
      exact congrArg (z + ·) (nextEq B frame.size v (X t) (mem t) 0)
    rw [eq] at bound
    refine ⟨_,ok,?_⟩
    rw [sum_insert out,← add_assoc,Nat.cast_succ,add_mul,one_mul,exp_add]
    exact bound.trans (le.trans_eq (by unfold x; ring))

end Repetition.Tail
