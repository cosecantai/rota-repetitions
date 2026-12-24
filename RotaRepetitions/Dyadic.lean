module
public import RotaRepetitions.Forest

@[expose] public section
noncomputable section
open Finset
namespace Repetition.Price

variable {I : Type*} [Fintype I] {n : ℕ}

def depth (n : ℕ) := Nat.clog 2 n + 1

def block (pos : I → ℕ) (y : I → ℤ) (k j : ℕ) :=
  ∑ i, if pos i / 2^k = j then y i else 0

def prefixSum (pos : I → ℕ) (y : I → ℤ) (k b : ℕ) :=
  ∑ i, if pos i / 2^k < b then y i else 0

theorem halve (pos : I → ℕ) (y : I → ℤ) (k b : ℕ) :
    prefixSum pos y k b = prefixSum pos y (k+1) (b/2) +
      if b%2 = 1 then block pos y k (2*(b/2)) else 0 := by
  unfold prefixSum block
  split
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    generalize pos i / 2^k = x
    split_ifs <;> omega
  · rw [add_zero]
    apply sum_congr rfl
    intro i _
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    split_ifs <;> omega

theorem prefixBound (pos : I → ℕ) (y : I → ℤ) (H : ℕ)
    (small : ∀ k < depth n, ∀ j < n, |block pos y k j| ≤ H)
    (d k b : ℕ) (levels : k+d ≤ depth n) (fit : b < 2^d) (size : b ≤ n) :
    |prefixSum pos y k b| ≤ (d : ℤ) * H := by
  induction d generalizing k b with
  | zero =>
    have eq : b = 0 := by simpa using fit
    simp [eq,prefixSum]
  | succ d ih =>
    by_cases empty : b = 0
    · simp [empty,prefixSum]
    rw [pow_succ] at fit
    have hi := ih (k+1) (b/2) (by omega) (by omega) (by omega)
    rw [halve,Nat.cast_succ,add_mul,one_mul,add_comm ((d:ℤ)*H)]
    split
    · have lo := small k (by omega) (2*(b/2)) (by omega)
      rw [add_comm]
      exact (abs_add_le _ _).trans (add_le_add lo hi)
    rw [add_zero]
    omega

theorem intervalBound (pos : I → ℕ) (y : I → ℤ) (H : ℕ)
    (small : ∀ k < depth n, ∀ j < n, |block pos y k j| ≤ H)
    (size : Fintype.card I = n) (u : Finset I) (hu : Interval univ pos u) :
    |∑ i ∈ u, y i| ≤ 2 * (depth n : ℤ)*H := by
  classical
  obtain ⟨a,b,bn,eq⟩ := hu
  rw [card_univ,size] at bn
  by_cases ab : a ≤ b
  case neg =>
    have e : u = ∅ := by ext i; simp [eq]; omega
    rw [e,sum_empty,abs_zero]
    positivity
  have diff : (∑ i ∈ u, y i) = prefixSum pos y 0 b - prefixSum pos y 0 a := by
    have test : u = univ.filter fun i => a ≤ pos i ∧ pos i < b := by ext; simp [eq]
    rw [test,sum_filter]
    unfold prefixSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [pow_zero,Nat.div_one]
    split_ifs <;> omega
  have top : n < 2^depth n := by
    unfold depth
    rw [pow_succ]
    have h := Nat.le_pow_clog (by decide : 1 < 2) n
    have g : 0 < 2^(Nat.clog 2 n) := by positivity
    omega
  have bound (c) (hc : c ≤ n) : |prefixSum pos y 0 c| ≤ (depth n : ℤ) * H :=
    prefixBound pos y H small _ _ _ (by omega) (hc.trans_lt top) hc
  rw [diff]
  exact (abs_sub _ _).trans (by linarith [bound b bn,bound a (ab.trans bn)])

end Repetition.Price
