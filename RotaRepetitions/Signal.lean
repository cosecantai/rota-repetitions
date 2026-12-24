module
public import RotaRepetitions.Completion
public import RotaRepetitions.VectorRound

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {h : Fin n}

abbrev Signal (E : Type*) (n : ℕ) := E ⊕ (Fin (depth n) × Fin n)

theorem depthLe (p : 0 < n) : depth n ≤ n := by
  have aux : n ≤ 2^(n-1) := by
    have : n-1 < 2^(n-1) := Nat.lt_two_pow_self
    omega
  have := Nat.clog_le_of_le_pow aux
  unfold depth
  omega

theorem signalCard (sq : Square ρ B) (p : 0 < n) :
    Fintype.card (Signal E n) ≤ n*n+n*n := by
  have eq : Fintype.card E = n*n := by
    rw [← card_univ,← sq.cover,card_biUnion (sq.sep.pairwise _)]
    simp [sq.size]
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (depthLe p)) _

namespace Corrections

variable (C : Corrections ρ B h)

def bin (i : Fin n) (k : Fin (depth n)) : Fin n :=
  ⟨C.pos i / 2^k.val, (Nat.div_le_self ..).trans_lt (C.small _)⟩

def weight (q : Signal E n) (e : E) : ℤ :=
  match q with
  | Sum.inl x => if x = e then 1 else 0
  | Sum.inr (k,j) => (if C.bin (C.src e) k = j then 1 else 0) -
                        (if C.bin (C.dst e) k = j then 1 else 0)

theorem entry (e : E) : ∑ q, (C.weight q e : ℝ)^2 ≤ 4*Walk.levels n := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have first : (∑ x : E, (C.weight (Sum.inl x) e : ℝ)^2) = 1 := by
    simp [weight,ite_pow]
  have pair (k : Fin (depth n)) : ∑ j : Fin n, (C.weight (Sum.inr (k,j)) e : ℝ)^2 ≤ 2 := by
    let v (i j : Fin n) : ℝ := if C.bin i k = j then 1 else 0
    have one j : (C.weight (Sum.inr (k,j)) e : ℝ)^2 ≤ v (C.src e) j + v (C.dst e) j := by
      simp only [weight,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,v]
      split_ifs <;> norm_num
    apply (sum_le_sum (s := univ) (fun j _ => one j)).trans
    norm_num [sum_add_distrib,v]
  rw [first]
  have bound := sum_le_sum (s := univ) (fun k _ => pair k)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  apply (add_le_add (le_refl (1:ℝ)) bound).trans
  clear bound
  unfold depth
  rw [Nat.cast_add,Nat.cast_one]
  unfold Walk.levels
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]

theorem basis (sq : Square ρ B) (T : Finset E) (ht : Rep ρ B T) :
    (∑ q, (∑ e ∈ T, (C.weight q e : ℝ))^2) ≤ (2*n*Real.sqrt (Walk.levels n))^2 := by
  have step q : (∑ e ∈ T, (C.weight q e : ℝ))^2 ≤
      (T.card:ℝ) * ∑ e ∈ T, (C.weight q e : ℝ)^2 :=
    by simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun e => (C.weight q e : ℝ))
  apply (sum_le_sum (s := univ) (fun q _ => step q)).trans
  rw [← mul_sum,sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := T) (fun e _ => C.entry e))
    (Nat.cast_nonneg _)).trans
  rw [sum_const,nsmul_eq_mul,repSize sq ht,mul_pow,Real.sq_sqrt (by unfold Walk.levels; positivity)]
  exact le_of_eq (by ring)

theorem tolerates (y : E → ℤ) (H : ℕ)
    (small : ∀ q, |∑ e, y e * C.weight q e| ≤ H) : Tolerable C y H := by
  constructor
  · intro e
    simpa [weight] using small (Sum.inl e)
  intro k hk j hj
  let a : Fin (depth n) := ⟨k,hk⟩
  let b : Fin n := ⟨j,hj⟩
  have eq : block C.pos (demand C.src C.dst y) k j = ∑ e, y e * C.weight (Sum.inr (a,b)) e := by
    unfold block
    rw [← sum_filter]
    unfold demand
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [sum_sub_distrib]
    simp only [sum_ite_eq',mem_filter,mem_univ,true_and]
    simp [weight,mul_sub,bin,a,b,Fin.ext_iff]
  rw [eq]
  exact small _

end Corrections
end Repetition.Price
