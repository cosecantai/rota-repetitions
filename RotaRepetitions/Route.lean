module
public import RotaRepetitions.Dyadic

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E} {w : E → ℝ}
    {Q : Type*} [Fintype Q]

def Move.change (M : Move E) (φ : E → ℤ) :=
  (M.credit.map (score φ)).sum - (M.debit.map (score φ)).sum

def demand (src dst : Q → Fin n) (y : Q → ℤ) (j : Fin n) :=
  ∑ q, ((if j = src q then y q else 0) - (if j = dst q then y q else 0))

theorem demandEffect (src dst : Q → Fin n) (y : Q → ℤ) (φ : Fin n → ℤ) :
    ∑ j, demand src dst y j * φ j = ∑ q, y q * (φ (src q) - φ (dst q)) := by
  simp only [demand,sum_mul]
  rw [sum_comm]
  simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]

omit [Fintype E] in
theorem tightZero (sat : Saturated ρ B) (A : Finset E) (eq : A.card = n*ρ A)
    {h : Fin n} {x a : E} {M : Move E} (v : Legal ρ B h x a M) :
    M.change (fun e => if e ∈ A then 1 else 0) = 0 := by
  let φ (e : E) : ℤ := if e ∈ A then 1 else 0
  have aux (L : List (Finset E)) (val : ∀ T ∈ L, Rep ρ B T) :
      (L.map (score φ)).sum = (L.length:ℤ) * ρ A := by
    induction L with
    | nil => simp
    | cons T L ih =>
      have hit : score φ T = ρ A := by
        have := sat A eq T (val T (by simp))
        rw [inter_comm] at this
        simp [score,φ,this]
      simp only [List.map_cons,List.sum_cons,hit,ih (fun U m => val U (by simp [m])),
        List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
  exact sub_eq_zero.mpr ((aux M.credit v.2.2.1).trans (by
    rw [v.2.2.2.2.1,aux M.debit v.2.2.2.1]))

namespace Atlas

variable (G : Atlas ρ B R w) (h : Fin n)

def read (h : Fin n) (φ : E → ℤ) (j : Fin n) := φ (G.f h j).val

theorem route (h : Fin n) (safe : Safe ρ n R) (P : Plan G.edge univ none) :
    ∃ M : Fin P.steps.length → Move E,
      (∀ i, ∃ x, Legal ρ B h x x (M i)) ∧
      ∀ y : Fin n → ℤ, Balanced G.edge y → ∀ (H : ℕ),
        (∀ k < depth n, ∀ j < n, |block P.pos y k j| ≤ H) →
        ∃ z : Fin P.steps.length → ℤ, (∀ i, |z i| ≤ 2*(depth n : ℤ)*H) ∧
          ∀ φ, ∑ i, z i * (M i).change φ = ∑ j, y j * G.read h φ j := by
  have grp i := P.spec _ (P.steps.get_mem i)
  choose x M v le ri using fun i => G.edgeTrade h safe (grp i).1
  refine ⟨M,fun i => ⟨x i,v i⟩,fun y hy H small =>
    ⟨fun i => ∑ j ∈ (P.steps.get i).group, y j,?_,?_⟩⟩
  · intro i
    exact intervalBound P.pos y H small (Fintype.card_fin n) _ (grp i).2
  intro φ
  have move i : (M i).change φ =
      G.read h φ (P.steps.get i).src - G.read h φ (P.steps.get i).dst := by
    unfold Move.change read
    rw [(v i).2.2.2.2.2.2.2 φ,le,ri]
    ring
  have eq := P.effect y (G.read h φ) hy
  simp only [parentValue,Option.map_none,Option.getD_none,sub_zero] at eq
  rw [← eq]
  have aux (L : List (Branch (Fin n))) (f : Branch (Fin n) → ℤ) :
      (L.map f).sum = ∑ i, f (L.get i) := by
    have ht := congrArg (List.map f) (List.ofFn_get L).symm
    rw [List.map_ofFn] at ht
    rw [ht,List.sum_ofFn]
    rfl
  rw [aux]
  exact sum_congr rfl (fun i _ => by rw [move]; rfl)

end Atlas

end Repetition.Price
