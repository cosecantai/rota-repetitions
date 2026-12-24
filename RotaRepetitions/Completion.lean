module
public import RotaRepetitions.Bank

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {c : Finset E → ℕ} {P : ℕ}

theorem Limited.used (lim : Limited ρ n c P) (e : E) : usage c e ≤ P := by
  have eq : price c (pointFee e) = (usage c e : ℝ) := by
    simp [usage,price,occurs,pointFee]
  exact Nat.cast_le.mp (eq.ge.trans (lim.1 e))

theorem totalPrice (sq : Square ρ B) (sat : Saturated ρ B) (good : Valid ρ B c)
    (A : Finset E) : price c (flatFee ρ n A) * gap ρ n A =
      ((∑ U, c U : ℕ) : ℝ) * ρ A - ((∑ e ∈ A, usage c e : ℕ):ℝ) := by
  rw [usage_sum]
  simp only [price,Nat.cast_sum,Nat.cast_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun T _ => ?_
  by_cases z : c T = 0
  · simp [z]
  rw [mul_assoc,recover sat sq.count _ _ (good T z),mul_sub]

theorem Limited.rank (lim : Limited ρ n c P) (sq : Square ρ B) (sat : Saturated ρ B)
    (good : Valid ρ B c) (A : Finset E) (k : ℕ) (le : P ≤ k) :
    (∑ U, c U) * ρ A + A.card*k ≤ (∑ e ∈ A, usage c e) + k*n*ρ A := by
  have bound := mul_le_mul_of_nonneg_right ((lim.2 A).trans
    (Nat.cast_le.mpr le)) (Nat.cast_nonneg (α := ℝ) (gap ρ n A))
  rw [totalPrice sq sat good, gap,Nat.cast_sub (sq.count _),Nat.cast_mul] at bound
  have aux : ((∑ U, c U : ℕ):ℝ) * ρ A + A.card*(k:ℝ) ≤
      ((∑ e ∈ A, usage c e : ℕ):ℝ) + (k:ℝ)*n*ρ A := by linarith
  exact_mod_cast aux

theorem Limited.length (lim : Limited ρ n c P) (sq : Square ρ B)
    (good : Valid ρ B c) (h : Fin n) : (∑ U, c U) ≤ P*n := by
  have bound := sum_le_sum (s := B h) (fun e _ => lim.used e)
  rwa [exactOn good (r := 1) (fun _ hT => hT.one h),mul_one,sum_const,smul_eq_mul,
    sq.size,mul_comm n] at bound

theorem Limited.complete (lim : Limited ρ n c P) (sq : Square ρ B) (sat : Saturated ρ B)
    (good : Valid ρ B c) (_h : Fin n) (k : ℕ) (le : P ≤ k) :
    ∃ w : Finset E → ℚ, (∀ U, 0 ≤ w U) ∧ (∑ U, w U) = ↑(k*n - ∑ U, c U) ∧
      (∀ U, w U ≠ 0 → Rep ρ B U) ∧
      ∀ e, (∑ U, w U * indicator U e) = ↑(k - usage c e) := by
  let z (e : E) : ℚ := ↑(k - usage c e)
  have used e := (lim.used e).trans le
  have balance (A : Finset E) :
      mass z A = ↑((A.card*k) - ∑ e ∈ A, usage c e) := by
    have total : (∑ e ∈ A, usage c e) ≤ A.card*k := by
      simpa using sum_le_sum (s := A) (fun e _ => used e)
    unfold mass z
    rw [Nat.cast_sub total]
    simp [Nat.cast_sub (used _),sum_sub_distrib]
  apply remainder sq z _ (Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
  · intro i
    rw [balance,sq.size,exactOn good (r := 1) (fun U hu => hu.one i),Nat.mul_one,mul_comm]
  · intro A
    rw [balance,← Nat.cast_mul,Nat.sub_mul]
    apply Nat.cast_le.mpr
    have := lim.rank sq sat good A k le
    omega

theorem residualZero (sq : Square ρ B) (sat : Saturated ρ B) (k : ℕ) (v : Finset E → ℕ)
    (good : Valid ρ B v) (len : ∑ U, v U = k*n) :
    ZeroRows B (fun e => (k:ℤ) - usage v e) ∧
    ZeroTight ρ n (fun e => (k:ℤ) - usage v e) := by
  constructor
  · intro i
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum,exactOn good (r := 1)
      (fun U hu => hu.one i),sq.size,len,mul_one,Nat.cast_mul,mul_comm,sub_self]
  · intro A tight
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum,exactOn good (sat A tight),
      tight,len,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    ring

end Repetition.Price
