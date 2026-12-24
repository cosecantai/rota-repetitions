module
public import RotaRepetitions.Smooth

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
open scoped RealInnerProductSpace
namespace Repetition.Tail

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E : Type*} [DecidableEq E] {n : ℕ}

def rowMean (A : Finset E) (v : E → V) := (A.card:ℝ)⁻¹ • ∑ e ∈ A, v e

def avg {m : ℕ} (B : Fin m → Finset E) (v : E → V) := ∑ i, rowMean (B i) v

def shift (B : Fin (n+1) → Finset E) (v : E → V) (x : Fin (n+1) → E)
    (i : Fin (n+1)) := v (x i) - rowMean (B i) v

def jump (B : Fin (n+1) → Finset E) (v : E → V) (x : Fin (n+1) → E)
    (j : Fin (n+1)) := shift B v x j -
      (n:ℝ)⁻¹ • ∑ i ∈ univ.erase j, shift B v x i

omit [DecidableEq E] in
theorem rowSmall (A : Finset E) (v : E → V) (unit : ∀ e, ‖v e‖ ≤ 1) :
    ‖rowMean A v‖ ≤ 1 := by
  unfold rowMean
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum (fun e _ => unit e))) (by positivity : 0 ≤ (A.card:ℝ)⁻¹)).trans
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact inv_mul_le_one

omit [DecidableEq E] in
theorem jumpSmall (B : Fin (n+1) → Finset E) (v : E → V) (unit : ∀ e, ‖v e‖ ≤ 1)
    (x : Fin (n+1) → E) (j : Fin (n+1)) : ‖jump B v x j‖ ≤ 4 := by
  have low i : ‖shift B v x i‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans ((add_le_add (unit _) (rowSmall _ v unit)).trans (by norm_num))
  unfold jump
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (add_le_add (low j) (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum (fun i _ => low i))) (by positivity : 0 ≤ (n:ℝ)⁻¹))).trans
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,Nat.add_sub_cancel,← mul_assoc]
  linarith [show (n:ℝ)⁻¹*n ≤ 1 from inv_mul_le_one]

theorem rowErase (A : Finset E) (size : A.card = n+1) (v : E → V)
    (x : E) (m : x ∈ A) (zero : n ≠ 0) :
    rowMean (A.erase x) v = rowMean A v - (n:ℝ)⁻¹ • (v x - rowMean A v) := by
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast zero
  have q : (n:ℝ)+1 ≠ 0 := by positivity
  unfold rowMean
  rw [card_erase_of_mem m,size,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,sum_erase_eq_sub m]
  match_scalars <;> field_simp; ring

theorem nextEq (B : Fin (n+1) → Finset E) (size : ∀ i, (B i).card = n+1)
    (v : E → V) (x : Fin (n+1) → E) (mem : ∀ i, x i ∈ B i) (j : Fin (n+1)) :
    v (x j) + avg (fun i => (B (j.succAbove i)).erase (x (j.succAbove i))) v =
      avg B v + jump B v x j := by
  unfold avg jump shift
  have erase i := rowErase _ (size (j.succAbove i)) v _ (mem _) (Nat.zero_lt_of_lt i.isLt).ne'
  simp only [erase,sum_sub_distrib,← Finset.smul_sum]
  have outside (f : Fin (n+1) → V) :
      ∑ i, f (j.succAbove i) = ∑ i ∈ univ.erase j, f i := by
    have h := Fin.sum_univ_succAbove f j
    rw [← sum_erase_add _ f (mem_univ j)] at h
    exact add_left_cancel (by rw [← h,add_comm])
  rw [outside (fun i => rowMean (B i) v),outside (fun i => v (x i))]
  rw [← sum_erase_add _ (fun i => rowMean (B i) v) (mem_univ j)]
  abel

end Repetition.Tail
