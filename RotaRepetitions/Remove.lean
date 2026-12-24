module
public import RotaRepetitions.Energy

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {D N : ℕ} {z : E → ℕ}

def tolerance (n : ℕ) := (64 + ⌈10*exp 32⌉₊) * depth n

theorem tolLow (n : ℕ) : 64 ≤ tolerance n := by
  unfold tolerance depth
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem energyInit (sq : Square ρ B) (p : 0 < N) (high : ∀ e, tolerance n ≤ z e) :
    energy N N z ≤ exp (-2) := by
  have card : Fintype.card E = n*n := by
    rw [← card_univ,← sq.cover,card_biUnion (sq.sep.pairwise _)]
    simp [sq.size]
  let t : ℝ := Nat.clog 2 n
  have sign : 0 ≤ t := by unfold t; positivity
  have start : rate N N = (exp 32)⁻¹/2 := by
    unfold rate
    rw [mul_div_cancel_right₀ _ (by positivity),exp_neg]
  have step e : exp (-rate N N*z e) ≤ exp (-2*t-2) := by
    have low : 10*exp 32 ≤ ((64 + ⌈10*exp 32⌉₊:ℕ):ℝ) := by
      rw [Nat.cast_add]; linarith [Nat.le_ceil (10*exp 32),Nat.cast_nonneg (α:=ℝ) 64]
    have bound : 10*exp 32*(t+1) ≤ (z e:ℝ) := by
      apply le_trans _ (Nat.cast_le.mpr (high e))
      unfold tolerance depth
      rw [Nat.cast_mul,Nat.cast_add (Nat.clog 2 n),Nat.cast_one]
      exact mul_le_mul_of_nonneg_right low (by positivity)
    rw [exp_le_exp,start]
    field_simp
    nlinarith [exp_pos 32]
  apply (sum_le_sum (s := univ) (fun e _ => step e)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,card,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (Nat.cast_nonneg _) (Walk.rank_le n)) (exp_pos _).le).trans
  rw [← exp_add,← exp_add]
  change exp (t+t+(-2*t-2)) ≤ _
  exact le_of_eq (by ring_nf)

omit [DecidableEq E] in
theorem energyHigh (low : energy N D z ≤ exp (-2)) (e : E) : 2 ≤ z e := by
  have le := (single_le_sum (f := fun x => exp (-rate N D*z x)) (fun _ _ => (exp_pos _).le)
    (mem_univ e)).trans low
  rw [exp_le_exp] at le
  have aux := mul_le_mul_of_nonneg_right (rateLow N D) (Nat.cast_nonneg (α := ℝ) (z e))
  exact_mod_cast (show (2:ℝ) ≤ z e by linarith)

theorem remove (sq : Square ρ B) (h : Fin n) (M : Measure ρ B (D+1) z)
    (big : 64*n ≤ N) (late : N ≤ 4*(D+1))
    (low : energy N (D+1) z ≤ exp (-2)) :
    ∃ T, Rep ρ B T ∧ (∀ A, deficit ρ A T ≤ slack ρ (D+1) z A) ∧
      energy N D (fun e => z e - occurs e T) ≤ exp (-2) := by
  have p := Nat.zero_lt_of_lt h.isLt
  let c e := exp (-rate N D*z e)
  have cp e : 0 < (z e:ℝ)*c e :=
    mul_pos (by exact_mod_cast (show 0 < z e by have := energyHigh low e; omega)) (exp_pos _)
  have non : (univ : Finset E).Nonempty := by
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < (B h).card by rw [sq.size]; exact p)
    exact ⟨x,mem_univ _⟩
  obtain ⟨T,ht,valid,pick⟩ := M.pick sq (energyHigh low) (by omega) (by omega)
    c (fun _ => (exp_pos _).le) (sum_pos (fun e _ => cp e) non)
  rw [Nat.cast_add,Nat.cast_one] at pick
  exact ⟨T,ht,valid,(energyStep z (by omega) late T (energyHigh low) pick).trans low⟩

end Repetition.Price
