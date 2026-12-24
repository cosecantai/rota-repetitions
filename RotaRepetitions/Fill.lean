module
public import RotaRepetitions.Remove

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {D N k : ℕ} {c : Finset E → ℕ}

def left (k : ℕ) (c : Finset E → ℕ) (e : E) := k - usage c e

theorem pricePoint (c : Finset E → ℕ) (e : E) : price c (pointFee e) = (usage c e:ℝ) := by
  simp [usage,price,occurs,pointFee]

theorem leftAdd (k : ℕ) (c : Finset E → ℕ) (T : Finset E) (e : E) :
    left k (c+stock [T]) e = left k c e - occurs e T := by
  have h : usage (stock [T]) e = occurs e T := by
    have eq := stockUsage [T] e
    simpa [pointScore] using eq
  unfold left
  rw [usageAdd,h,Nat.sub_add_eq]

theorem Limited.raise (lim : Limited ρ n c k) {t : ℕ} (step : k ≤ t) :
    Limited ρ n c t :=
  ⟨fun e => (lim.1 e).trans (Nat.cast_le.mpr step),fun A => (lim.2 A).trans (Nat.cast_le.mpr step)⟩

theorem Limited.law (lim : Limited ρ n c k) (sq : Square ρ B) (sat : Saturated ρ B)
    (hc : Valid ρ B c) (h : Fin n) (eq : D = k*n - ∑ T, c T) :
    Nonempty (Measure ρ B D (left k c)) := by
  obtain ⟨w,nn,len,val,mean⟩ := lim.complete sq sat hc h k le_rfl
  refine ⟨⟨fun T => w T,fun _ => by exact_mod_cast nn _,?_,fun T m => val T (by exact_mod_cast m),?_⟩⟩
  · rw [eq]
    exact_mod_cast len
  intro e
  have convert (T : Finset E) : pointFee e T = (indicator T e:ℝ) := by
    simp [pointFee,indicator,apply_ite]
  simp only [convert]
  unfold left
  exact_mod_cast mean e

theorem Limited.deficitPrice (lim : Limited ρ n c k) (sq : Square ρ B)
    (sat : Saturated ρ B) (hc : Valid ρ B c) (h : Fin n) (A : Finset E)
    (eq : D = k*n - ∑ U, c U) :
    slack ρ D (left k c) A = (k - price c (flatFee ρ n A)) * gap ρ n A := by
  unfold slack left
  simp only [eq,Nat.cast_sub (lim.length sq hc h),Nat.cast_mul,Nat.cast_sub (lim.used _),
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [sub_mul (k:ℝ),totalPrice sq sat hc,gap,Nat.cast_sub (sq.count _),Nat.cast_mul]
  simp only [Nat.cast_sum]
  ring

theorem Limited.append (lim : Limited ρ n c k) (sq : Square ρ B) (sat : Saturated ρ B)
    (hc : Valid ρ B c) (h : Fin n) (eq : D = k*n - ∑ U, c U)
    (high : ∀ e, 2 ≤ left k c e) (T : Finset E) (ht : Rep ρ B T)
    (pay : ∀ A, deficit ρ A T ≤ slack ρ D (left k c) A) :
    Limited ρ n (c+stock [T]) k := by
  constructor
  · intro e
    rw [priceAdd,pricePoint,priceStock]
    have cap := high e
    unfold left at cap
    have room : (usage c e:ℝ) + 1 ≤ k := by exact_mod_cast (by omega : usage c e + 1 ≤ k)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,pointFee]
    split <;> linarith
  intro A
  rw [priceAdd,priceStock]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  by_cases zero : gap ρ n A = 0
  · simpa [flatFee,zero] using lim.2 A
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < gap ρ n A by positivity)
  rw [add_mul,recover sat sq.count A T ht]
  have cost := pay A
  rw [lim.deficitPrice sq sat hc h A eq] at cost
  unfold deficit at cost
  linarith

theorem fill (sq : Square ρ B) (sat : Saturated ρ B) (h : Fin n)
    (big : 64*n ≤ N) (D : ℕ) (c : Finset E → ℕ) (hc : Valid ρ B c) (lim : Limited ρ n c k)
    (eq : D = k*n - ∑ T, c T) (low : energy N D (left k c) ≤ exp (-2)) :
    ∃ d, c ≤ d ∧ Valid ρ B d ∧ Limited ρ n d k ∧ 4*(k*n - ∑ T, d T) ≤ N := by
  induction D generalizing c with
  | zero => exact ⟨c,le_rfl,hc,lim,by rw [← eq]; simp⟩
  | succ D ih =>
    by_cases done : 4*(D+1) ≤ N
    · exact ⟨c,le_rfl,hc,lim,by rw [← eq]; exact done⟩
    obtain ⟨M⟩ := lim.law sq sat hc h eq
    obtain ⟨T,ht,pay,next⟩ := remove sq h M big (by omega) low
    have v := validAdd hc (stockValid [T] (by simpa using ht))
    have l := lim.append sq sat hc h eq (energyHigh low) T ht pay
    have e : D = k*n - ∑ U, (c+stock [T]) U := by
      simp only [Pi.add_apply,sum_add_distrib,stockMass,List.length_cons,List.length_nil]
      omega
    rw [show (fun e => left k c e - occurs e T) = left k (c+stock [T]) from
      funext fun e => (leftAdd k c T e).symm] at next
    obtain ⟨d,le,valid,bound,final⟩ := ih _ v l e next
    exact ⟨d,le_trans (fun U => Nat.le_add_right ..) le,valid,bound,final⟩

end Repetition.Price
