module
public import RotaRepetitions.Fill

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

/-- Fill in stages. The excess is measured in columns. Increasing the
test budget by one costs exactly n columns. -/
theorem improve (sq : Square ρ B) (sat : Saturated ρ B) (h : Fin n)
    (g k : ℕ) (c : Finset E → ℕ) (hc : Valid ρ B c) (lim : Limited ρ n c k)
    (eq : g = k*n - ∑ T, c T) :
    ∃ t d, c ≤ d ∧ Valid ρ B d ∧ Limited ρ n d t ∧
      (t*n ≤ k*n + 8*g) ∧ t*n - (∑ T, d T) ≤ tolerance n*n := by
  have p := Nat.zero_lt_of_lt h.isLt
  induction g using Nat.strong_induction_on generalizing k c with
  | ind g ih =>
    by_cases stop : g ≤ tolerance n*n
    · exact ⟨k,c,le_rfl,hc,lim,Nat.le_add_right ..,by rwa [← eq]⟩
    let r := g / n + 1
    have tl := Nat.mul_le_mul_right n (tolLow n)
    have upper : r*n ≤ 2*g := by
      unfold r
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self g n
      omega
    have lower : tolerance n ≤ r := by
      unfold r
      exact (Nat.le_div_iff_mul_le p |>.mpr (lt_of_not_ge stop).le).trans (Nat.le_succ _)
    let N := g+r*n
    have limit := lim.raise (Nat.le_add_right k r)
    have high e : tolerance n ≤ left (k+r) c e := by
      have bound := lim.used e
      unfold left
      omega
    have low := energyInit (N := N) sq (by unfold N; omega) high
    have next : N = (k+r)*n - ∑ T, c T := by
      rw [Nat.add_mul]
      have := lim.length sq hc h
      unfold N
      omega
    obtain ⟨d,larger,valid,bound,small⟩ := fill sq sat h (N := N) (by unfold N; omega)
      N c hc limit next low
    let f := (k+r)*n - ∑ T, d T
    have tiny : 4*f ≤ N := small
    unfold N at tiny
    obtain ⟨t,u,le,vu,lu,cap,done⟩ := ih f (by omega) (k+r) d valid bound rfl
    rw [Nat.add_mul] at cap
    exact ⟨t,u,larger.trans le,vu,lu,by omega,done⟩

theorem improveReserve (sq : Square ρ B) (sat : Saturated ρ B) (h : Fin n)
    (k : ℕ) (c : Finset E → ℕ) (hc : Valid ρ B c) (lim : Limited ρ n c k) :
    ∃ t d, c ≤ d ∧ Valid ρ B d ∧ Limited ρ n d t ∧ t ≤ 9*k ∧
      t*n - (∑ T, d T) ≤ tolerance n*n := by
  obtain ⟨t,d,le,hd,ld,cap,done⟩ := improve sq sat h _ k c hc lim rfl
  refine ⟨t,d,le,hd,ld,?_,done⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt h.isLt)
  rw [mul_assoc]
  omega

end Repetition.Price
