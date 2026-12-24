module
public import RotaRepetitions.Simultaneous

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

def gap (ρ : Finset E → ℕ) (n : ℕ) (A : Finset E) := n * ρ A - A.card

def flatFee (ρ : Finset E → ℕ) (n : ℕ) (A U : Finset E) :=
  ((ρ A : ℝ) - (A ∩ U).card) / gap ρ n A

def pointFee (e : E) (U : Finset E) : ℝ := if e ∈ U then 1 else 0

omit [Fintype E] in
theorem flatLocal {R : Finset E} (hs : Safe ρ n R) (A : Finset E)
    (L : List (Finset E)) (h : LocalList R L) :
    (L.map (flatFee ρ n A)).sum ≤ 8 * (L.length : ℝ) := by
  let d := gap ρ n A
  by_cases zero : d = 0
  · have eq : flatFee ρ n A = (fun _ => 0) := by ext; simp [flatFee,← show d = gap ρ n A from rfl,zero]
    simp [eq]
  have nz : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr zero
  have pos : A.card < n * ρ A := by unfold d gap at nz; omega
  let φ (e : E) : ℤ := if e ∈ A then 1 else 0
  have eq T : score φ T = (A ∩ T).card := by rw [inter_comm]; simp [score,φ]
  have localBound := h φ (fun e => by unfold φ; split <;> simp) (fun e => by unfold φ; split <;> simp)
  rw [eq] at localBound
  have loc : (L.length : ℝ)*(A ∩ R).card ≤ ((L.map (score φ)).sum : ℤ) + 3*(L.length : ℝ) := by
    exact_mod_cast localBound
  have size : (ρ A : ℝ) ≤ (A ∩ R).card + 5*(d : ℝ) := by exact_mod_cast hs A pos
  have one : 1 ≤ (d : ℝ) := by exact_mod_cast nz
  have rewrite (U : List (Finset E)) :
      (U.map (flatFee ρ n A)).sum * (d : ℝ) =
        (U.length : ℝ)*ρ A - ((U.map (score φ)).sum : ℤ) := by
    induction U with
    | nil => simp
    | cons T U ih =>
      simp only [List.map_cons,List.sum_cons,add_mul,ih,List.length_cons,Nat.cast_add,
        Nat.cast_one,Int.cast_add,eq T,Int.cast_natCast]
      unfold flatFee
      rw [div_mul_cancel₀ _ (show (d : ℝ) ≠ 0 by linarith)]
      ring
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by linarith)
  rw [rewrite]
  linarith [mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α := ℝ) L.length),
    mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) L.length)]

omit [Fintype E] in
theorem pointLocal (e : E) (L : List (Finset E)) :
    (L.map (pointFee e)).sum ≤ 8 * (L.length : ℝ) := by
  induction L with
  | nil => simp
  | cons T L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,pointFee]
    split <;> linarith

def GoodTest (ρ : Finset E → ℕ) (B : Fin n → Finset E) (b : Finset E → ℝ) : Prop :=
  Aff b ∧ (∀ T, Rep ρ B T → 0 ≤ b T) ∧ (∑ i, b (B i) ≤ 1) ∧
    ∀ R, Safe ρ n R → ∀ L, LocalList R L → (L.map b).sum ≤ 8*(L.length : ℝ)

theorem goodFlat (sq : Square ρ B) (A : Finset E) : GoodTest ρ B (flatFee ρ n A) := by
  refine ⟨?_,?_,?_,fun _ hs L h => flatLocal hs A L h⟩
  · refine ⟨ρ A / (gap ρ n A : ℝ),fun e => -((if e ∈ A then 1 else 0)/(gap ρ n A : ℝ)),?_⟩
    intro T
    simp only [sum_neg_distrib,← sum_div,flatFee,sub_eq_add_neg,add_div,neg_div]
    rw [inter_comm A]
    simp
  · intro T ht
    have le : (A ∩ T).card ≤ ρ A :=
      (indep_subset sq.law ht.indep inter_subset_right).symm.trans_le (sq.law.mono inter_subset_left)
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast le)) (by positivity)
  · unfold flatFee gap
    rw [← sum_div,sum_sub_distrib,hitsTotal sq,Nat.cast_sub (sq.count A),Nat.cast_mul]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact div_self_le_one _

theorem goodPoint (sq : Square ρ B) (e : E) : GoodTest ρ B (pointFee e) := by
  refine ⟨⟨0,fun x => if x = e then 1 else 0,fun T => by simp [pointFee]⟩,
    fun T _ => by unfold pointFee; split <;> simp,?_,fun _ _ L _ => pointLocal e L⟩
  have eq (T : Finset E) : pointFee e T = (({e} ∩ T).card : ℝ) := by
    by_cases h : e ∈ T <;> simp [pointFee,h]
  simp only [eq,hitsTotal sq,card_singleton,Nat.cast_one,le_refl]

omit [Fintype E] in
theorem GoodTest.high {b : Finset E → ℝ} (good : GoodTest ρ B b)
    {h : Fin n} {x a : E} {M : Move E} (v : Legal ρ B h x a M) :
    M.bill b ≤ 1728 := by
  obtain ⟨_,_,_,_,eq,le,⟨R,hs,c,d⟩,_⟩ := v
  have bound : (M.debit.length : ℝ) ≤ 108 := by exact_mod_cast le
  unfold Move.bill
  have u := good.2.2.2 R hs _ c
  rw [eq] at u
  linarith [good.2.2.2 R hs _ d]

end Repetition.Price
