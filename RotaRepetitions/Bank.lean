module
public import RotaRepetitions.Corrections
public import RotaRepetitions.Quartic

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {h : Fin n}
    {I : Type*} [Fintype I]

def price (c : Finset E → ℕ) (b : Finset E → ℝ) := ∑ U, (c U : ℝ)*b U

omit [DecidableEq E] in
theorem priceAdd (c d : Finset E → ℕ) (b : Finset E → ℝ) :
    price (c+d) b = price c b + price d b := by
  simp [price,add_mul,sum_add_distrib]

theorem priceStock (L : List (Finset E)) (b : Finset E → ℝ) :
    price (stock L) b = (L.map b).sum := by
  unfold price
  induction L with
  | nil => simp [stock]
  | cons U L ih =>
    simp [stock,add_mul,sum_add_distrib,ite_mul,ih]

theorem priceCombo (L : I → List (Finset E)) (H : ℕ) (b : Finset E → ℝ) :
    price (combine (fun _ => H) (fun i => stock (L i))) b =
      H * ∑ i, ((L i).map b).sum := by
  simp only [price,combine,Nat.cast_sum,Nat.cast_mul,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,← priceStock]
  rfl

theorem prepare (M : I → Move E) (H : ℕ)
    (ok : ∀ i, ∃ x a, Legal ρ B h x a (M i)) :
    ∃ c, Valid ρ B c ∧ (∀ b, price c b = H * ∑ i, (M i).bill b) ∧
      ∀ z : I → ℤ, (∀ i, |z i| ≤ H) →
        ∃ d, Valid ρ B d ∧ ∀ e, (usage d e : ℤ) =
          usage c e + ∑ i, z i * (M i).change (atPoint e) := by
  let u i := stock (M i).credit
  let v i := stock (M i).debit
  choose x a legal using ok
  have valid (c d : I → ℕ) : Valid ρ B (combine c u + combine d v) :=
    validAdd (combineValid _ (fun i => stockValid _ (legal i).2.2.1))
      (combineValid _ (fun i => stockValid _ (legal i).2.2.2.1))
  let c := combine (fun _ => H) u + combine (fun _ => H) v
  refine ⟨c,valid _ _,fun b => ?_,fun z bound => ?_⟩
  · unfold c u v
    rw [priceAdd,priceCombo,priceCombo,← mul_add]
    simp only [Move.bill,sum_add_distrib]
  let r i := ((H : ℤ) + z i).toNat
  let t i := ((H : ℤ) - z i).toNat
  refine ⟨combine r u + combine t v,valid _ _,fun e => ?_⟩
  have step i :
      (r i : ℤ) * usage (u i) e + (t i : ℤ) * usage (v i) e =
      (H : ℤ) * usage (u i) e + (H : ℤ) * usage (v i) e +
        z i * (M i).change (atPoint e) := by
    have bd := abs_le.mp (bound i)
    unfold r t u v Move.change
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),stockUsage,stockUsage]
    ring
  have all := sum_congr (s₁ := univ) rfl (fun i _ => step i)
  simp only [sum_add_distrib] at all
  simpa only [c,usageAdd,usageCombine,Nat.cast_add,Nat.cast_sum,Nat.cast_mul] using all

def budget (n H : ℕ) := 72000*n*depth n*H

def Limited (ρ : Finset E → ℕ) (n : ℕ) (c : Finset E → ℕ) (P : ℕ) :=
  (∀ e, price c (pointFee e) ≤ P) ∧ (∀ A, price c (flatFee ρ n A) ≤ P)

def Tolerable (C : Corrections ρ B h) (y : E → ℤ) (H : ℕ) :=
  (∀ e, |y e| ≤ H) ∧ (∀ k < depth n, ∀ j < n, |block C.pos (demand C.src C.dst y) k j| ≤ H)

theorem Corrections.reserve (sq : Square ρ B) (C : Corrections ρ B h) (H : ℕ) :
    ∃ c, Valid ρ B c ∧ Limited ρ n c (budget n H) ∧
      ∀ y : E → ℤ, ZeroRows B y → ZeroTight ρ n y → Tolerable C y H →
        ∃ d, Valid ρ B d ∧ ∀ e, (usage d e : ℤ) = usage c e + y e := by
  obtain ⟨u,hu,pu,ru⟩ := prepare (h := h) (ρ := ρ) (B := B) C.direct H
    (fun i => ⟨i,C.valid i⟩)
  obtain ⟨v,hv,pv,rv⟩ := prepare (h := h) (ρ := ρ) (B := B) C.tree (2*depth n*H)
    (fun i => by obtain ⟨x,t⟩ := C.legal i; exact ⟨x,x,t⟩)
  have limit b (hb : GoodTest ρ B b) (bound : ∑ e, (C.direct e).bill b ≤ 68000*n*Walk.levels n) :
      price (u+v) b ≤ budget n H := by
    have extra : (∑ i, (C.tree i).bill b) ≤ 1728*n := by
      apply le_trans (b := ∑ _ : Fin C.m, (1728:ℝ))
      · apply sum_le_sum
        intro i _
        obtain ⟨x,t⟩ := C.legal i
        exact hb.high t
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast C.size) (by norm_num)
    rw [priceAdd,pu,pv]
    have levels : Walk.levels n = (depth n : ℝ) := by simp [Walk.levels,depth,add_comm]
    rw [levels] at bound
    apply (add_le_add (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left extra (Nat.cast_nonneg _))).trans
    unfold budget
    push_cast
    linarith [show (0:ℝ) ≤ n*depth n*H by positivity]
  refine ⟨u+v,validAdd hu hv,⟨fun e => limit _ (goodPoint sq e) (C.points e),
    fun A => limit _ (goodFlat sq A) (C.sets A)⟩,?_⟩
  rintro y zero tight ⟨small,dyadic⟩
  obtain ⟨z,bound,effect⟩ := C.effect y zero tight H dyadic
  obtain ⟨a,ha,ea⟩ := ru y small
  obtain ⟨b,hb,eb⟩ := rv z (by simpa using bound)
  refine ⟨a+b,validAdd ha hb,fun e => ?_⟩
  rw [usageAdd,usageAdd,Nat.cast_add,Nat.cast_add,ea,eb]
  have id := effect (atPoint e)
  simp [atPoint] at id
  linarith

end Repetition.Price
