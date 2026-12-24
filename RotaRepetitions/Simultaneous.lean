module
public import RotaRepetitions.Menu
public import RotaRepetitions.Pressure

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {I : Type*} [Fintype I]

def Short (E : Type*) := {M : Move E // M.credit.length ≤ 108 ∧ M.debit.length ≤ 108}

omit [DecidableEq E] in
instance : Finite (Short E) := by
  classical
  let enc (U : List (Finset E)) (k : Fin 108) := U[k.val]?
  have inj (U V : List (Finset E)) (u : U.length ≤ 108) (v : V.length ≤ 108)
      (e : enc U = enc V) : U = V := by
    apply List.ext_getElem?
    intro k
    by_cases h : k < 108
    · exact congrFun e ⟨k,h⟩
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  apply Finite.of_injective (fun M : Short E =>
    (M.val.src,M.val.dst,enc M.val.credit,enc M.val.debit))
  rintro ⟨⟨s,d,U,V⟩,u,v⟩ ⟨⟨s',d',U',V'⟩,u',v'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,c,b⟩ := h
  cases inj _ _ u u' c
  cases inj _ _ v v' b
  rfl

omit [DecidableEq E] [Fintype E] in
theorem Move.mix (M : Move E) (l : I → Finset E → ℝ) (p : I → ℝ) :
    M.bill (fun U => ∑ i, p i*l i U) = ∑ i, p i*M.bill (l i) := by
  have aux (L : List (Finset E)) :
      (L.map (fun U => ∑ i, p i*l i U)).sum = ∑ i, p i*(L.map (l i)).sum := by
    induction L with
    | nil => simp
    | cons T L ih => simp only [List.map_cons,List.sum_cons,ih,mul_add,sum_add_distrib]
  simp only [Move.bill,aux,mul_add,sum_add_distrib]

omit [DecidableEq E] [Fintype E] in
theorem Move.pos (M : Move E) {b : Finset E → ℝ}
    (u : ∀ T ∈ M.credit, 0 ≤ b T) (v : ∀ T ∈ M.debit, 0 ≤ b T) : 0 ≤ M.bill b := by
  apply add_nonneg <;> apply List.sum_nonneg <;> simp_all

theorem simultaneousMenu [Nonempty I] (sq : Square ρ B) (h : Fin n)
    {T : Finset E} (a : Fin n ≃ ↥T) (ht : Rep ρ B T) (mem : ∀ i, (a i).val ∈ B i)
    (cheap : ∀ A, A.card + ρ A ≤ n * ρ A + (A ∩ T).card)
    (g : ∀ i, Fin n ≃ ↥(B i)) (l : I → Finset E → ℝ)
    (aff : ∀ i, Aff (l i)) (nonneg : ∀ i T, Rep ρ B T → 0 ≤ l i T)
    (cost : ∀ i, ∑ j, l i (B j) ≤ 1) (D : ℝ) (cap : (Fintype.card I : ℝ) ≤ Real.exp D)
    (high : ∀ x y M, Legal ρ B h x y M → ∀ i, M.bill (l i) ≤ 1728) :
    ∃ M : Fin n × Fin n → Move E,
      (∀ q, Legal ρ B h (g q.1 q.2).val (a q.1).val (M q)) ∧
      ∀ i, ∑ q, (M q).bill (l i) ≤ 52000*n + 4000*D := by
  let ok (q : Fin n × Fin n) (M : Short E) := Legal ρ B h (g q.1 q.2).val (a q.1).val M.val
  let load (M : Short E) (i : I) := M.val.bill (l i) / 4000
  have bounds q M (v : ok q M) i : 0 ≤ load M i ∧ load M i ≤ 1/2 := by
    have low := M.val.pos (b := l i) (fun U m => nonneg i U (v.2.2.1 U m))
      (fun U m => nonneg i U (v.2.2.2.1 U m))
    unfold load
    constructor <;> linarith [high _ _ _ v i]
  have aux (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1) :
      ∃ f : Fin n × Fin n → Short E, (∀ q, ok q (f q)) ∧
        (∑ q, ∑ i, p i * load (f q) i) ≤ 13000*n/4000 := by
    let b (U : Finset E) := ∑ i, p i*l i U
    have af : Aff b := by
      apply Aff.sum (fun i U => p i*l i U)
      intro i
      obtain ⟨c,w,hw⟩ := aff i
      exact ⟨p i*c,fun e => p i*w e,fun U => by simp only [hw,mul_add,mul_sum]⟩
    have nn U (hu : Rep ρ B U) : 0 ≤ b U :=
      sum_nonneg fun i _ => mul_nonneg (hp i) (nonneg i U hu)
    have le : ∑ j, b (B j) ≤ 1 := by
      unfold b
      rw [sum_comm]
      simp only [← mul_sum]
      exact (sum_le_sum (fun i _ => mul_le_of_le_one_right (hp i) (cost i))).trans unit.le
    obtain ⟨M,H,L⟩ := menu sq h a ht mem cheap g b af nn le
    have bd (q) := (H q).2.2.2.2
    refine ⟨fun q => ⟨M q,(bd q).1.le.trans (bd q).2.1,(bd q).2.1⟩,H,?_⟩
    simp only [load,← mul_div_assoc,← sum_div,← Move.mix]
    exact div_le_div_of_nonneg_right L (by norm_num)
  obtain ⟨f,hf,low⟩ := simultaneousChoice ok load bounds _ D cap aux
  refine ⟨fun q => (f q).val,hf,fun i => ?_⟩
  specialize low i
  unfold load at low
  rw [← sum_div] at low
  linarith

end Repetition.Price
