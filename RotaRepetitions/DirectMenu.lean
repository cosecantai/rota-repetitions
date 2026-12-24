module
public import RotaRepetitions.Flats

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

omit [Fintype E] in
theorem recover (sat : Saturated ρ B) (sqcount : ∀ A, A.card ≤ n * ρ A)
    (A T : Finset E) (ht : Rep ρ B T) :
    flatFee ρ n A T * gap ρ n A = (ρ A : ℝ) - (A ∩ T).card := by
  unfold flatFee
  by_cases h : gap ρ n A = 0
  · have eq := sat A (le_antisymm (sqcount A) (Nat.sub_eq_zero_iff_le.mp h)) T ht
    simp [h,eq]
  exact div_mul_cancel₀ _ (by exact_mod_cast h)

theorem extendBill (sq : Square ρ B) (sat : Saturated ρ B)
    {A C : Finset E} (sub : A ⊆ C) (eq : ρ C = ρ A)
    {h : Fin n} {x a : E} {M : Move E} (v : Legal ρ B h x a M) :
    M.bill (flatFee ρ n A) * gap ρ n A =
      M.bill (flatFee ρ n C) * gap ρ n C + ∑ e ∈ C \ A, M.bill (pointFee e) := by
  have one (T : Finset E) (ht : Rep ρ B T) :
      flatFee ρ n A T * gap ρ n A =
        flatFee ρ n C T * gap ρ n C + ∑ e ∈ C \ A, pointFee e T := by
    rw [recover sat sq.count A T ht,recover sat sq.count C T ht,eq]
    have split : C ∩ T = (A ∩ T) ∪ ((C \ A) ∩ T) := by
      ext e
      have := @sub e
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    have dis : Disjoint (A ∩ T) ((C \ A) ∩ T) :=
      disjoint_left.mpr (fun _ m t => (mem_sdiff.mp (mem_inter.mp t).1).2 (mem_inter.mp m).1)
    rw [split,card_union_of_disjoint dis,Nat.cast_add]
    simp [pointFee]
    ring
  have aux (L : List (Finset E)) (valid : ∀ T ∈ L, Rep ρ B T) :
      (L.map (flatFee ρ n A)).sum * gap ρ n A =
        (L.map (flatFee ρ n C)).sum * gap ρ n C +
        ∑ e ∈ C \ A, (L.map (pointFee e)).sum := by
    induction L with
    | nil => simp
    | cons T L ih =>
      simp only [List.map_cons,List.sum_cons,add_mul,one T (valid T (by simp)),
        ih (fun U m => valid U (by simp [m])),sum_add_distrib]
      ring
  simp only [Move.bill,add_mul,aux _ v.2.2.1,aux _ v.2.2.2.1,sum_add_distrib]
  ring

theorem directMenu (sq : Square ρ B) (sat : Saturated ρ B) (h : Fin n)
    {T : Finset E} (a : Fin n ≃ ↥T) (ht : Rep ρ B T) (mem : ∀ i, (a i).val ∈ B i)
    (cheap : ∀ A, A.card + ρ A ≤ n * ρ A + (A ∩ T).card)
    (g : ∀ i, Fin n ≃ ↥(B i)) :
    ∃ M : Fin n × Fin n → Move E,
      (∀ q, Legal ρ B h (g q.1 q.2).val (a q.1).val (M q)) ∧
      (∀ e, ∑ q, (M q).bill (pointFee e) ≤ 68000*n*Walk.levels n) ∧
      ∀ A, ∑ q, (M q).bill (flatFee ρ n A) ≤ 68000*n*Walk.levels n := by
  let l : E ⊕ (Fin n → Option E) → Finset E → ℝ :=
    Sum.elim pointFee (fun f => flatFee ρ n (cl ρ (decode f)))
  have good i : GoodTest ρ B (l i) := by
    cases i with
    | inl e => exact goodPoint sq e
    | inr f => exact goodFlat sq _
  have pos := Nat.zero_lt_of_lt h.isLt
  obtain ⟨M,v,le⟩ := simultaneousMenu sq h a ht mem cheap g l (fun i => (good i).1)
    (fun i => (good i).2.1) (fun i => (good i).2.2.1) _ (testCard sq pos)
    (fun _ _ _ hm i => (good i).high hm)
  let K := 68000*(n:ℝ)*Walk.levels n
  have bound i : ∑ q, (M q).bill (l i) ≤ K := by
    apply (le i).trans
    unfold K Walk.levels
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n))]
  have points e : ∑ q, (M q).bill (pointFee e) ≤ K := bound (Sum.inl e)
  refine ⟨M,v,points,fun A => ?_⟩
  obtain ⟨f,sub,eq⟩ := encodedFlat sq A
  let C := cl ρ (decode f)
  have flats : ∑ q, (M q).bill (flatFee ρ n C) ≤ K := bound (Sum.inr f)
  by_cases zero : gap ρ n A = 0
  · have van : flatFee ρ n A = (fun _ => 0) := by ext; simp [flatFee,zero]
    simp [van,Move.bill,Walk.levels]
    positivity
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < gap ρ n A by positivity)
  rw [sum_mul]
  simp only [fun q => extendBill sq sat sub eq (v q),sum_add_distrib,← sum_mul]
  rw [sum_comm (t := C \ A)]
  have diff : (gap ρ n A : ℝ) = gap ρ n C + ((C \ A).card : ℝ) := by
    have h1 := sq.count C
    change ρ C = ρ A at eq
    rw [card_sdiff_of_subset sub]
    have h2 : A.card ≤ C.card := card_le_card sub
    have num : gap ρ n A = gap ρ n C + (C.card-A.card) := by
      unfold gap
      rw [eq] at h1 ⊢
      omega
    exact_mod_cast num
  have sum := sum_le_sum (s := C \ A) (fun e _ => points e)
  rw [sum_const,nsmul_eq_mul] at sum
  change (∑ q, (M q).bill (flatFee ρ n C)) * (gap ρ n C : ℝ) + _ ≤ K * _
  rw [diff]
  linarith [mul_le_mul_of_nonneg_right flats (Nat.cast_nonneg (α := ℝ) (gap ρ n C))]

end Repetition.Price
