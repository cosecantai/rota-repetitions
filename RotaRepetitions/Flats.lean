module
public import RotaRepetitions.Loads

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation Real
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

def cl (ρ : Finset E → ℕ) (S : Finset E) := univ.filter fun e => ρ (insert e S) = ρ S

def decode (f : Fin n → Option E) := univ.filter fun e => ∃ i, f i = some e

theorem encode (S : Finset E) (le : S.card ≤ n) : ∃ f : Fin n → Option E, decode f = S := by
  classical
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin n) by simpa using le)
  let f (i : Fin n) : Option E := if h : ∃ x, u x = i then some h.choose.val else none
  refine ⟨f,?_⟩
  ext e
  simp only [decode,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    unfold f at hi
    split at hi
    · exact (Option.some.inj hi) ▸ Subtype.property _
    contradiction
  · intro he
    let x : ↥S := ⟨e,he⟩
    have h : ∃ y, u y = u x := ⟨x,rfl⟩
    refine ⟨u x,?_⟩
    unfold f
    rw [dite_eq_left h,u.injective h.choose_spec]

theorem encodedFlat (sq : Square ρ B) (A : Finset E) :
    ∃ f : Fin n → Option E, A ⊆ cl ρ (decode f) ∧ ρ (cl ρ (decode f)) = ρ A := by
  let P := A.powerset.filter fun S => ρ S = S.card
  have h0 : ∅ ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),rank_empty sq.law⟩
  obtain ⟨S,mem,maximal⟩ := exists_max_image P card ⟨_,h0⟩
  obtain ⟨hs,ind⟩ := mem_filter.mp mem
  have sub := mem_powerset.mp hs
  have bound := (sq.law.mono (subset_univ S)).trans_eq sq.full
  obtain ⟨f,hf⟩ := encode S (ind.symm.trans_le bound)
  refine ⟨f,?_⟩
  rw [hf]
  have inc : A ⊆ cl ρ S := by
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases h : e ∈ S
    · rw [insert_eq_of_mem h]
    have lower := sq.law.mono (subset_insert e S)
    have upper := sq.law.bound (insert e S)
    have sz := card_insert_of_notMem h
    by_contra ne
    have g := maximal (insert e S) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset he sub),by omega⟩)
    omega
  have tight := span_union (A := cl ρ S) (B := S) sq.law (fun _ h => (mem_filter.mp h).2)
  exact ⟨inc,le_antisymm (((sq.law.mono subset_union_left).trans_eq tight).trans
    (sq.law.mono sub)) (sq.law.mono inc)⟩

theorem testCard (sq : Square ρ B) (pos : 0 < n) :
    (Fintype.card (E ⊕ (Fin n → Option E)) : ℝ) ≤ exp (4*n*Walk.levels n) := by
  classical
  have card : Fintype.card E = n*n := by
    have eq := sq.sep.sum_inter (show (univ : Finset E) ⊆ univ.biUnion B by rw [sq.cover])
    simpa [sq.size] using eq.symm
  simp only [Fintype.card_sum,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,card,
    Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_one]
  let z : ℝ := Nat.clog 2 n
  have one : 1 ≤ (n : ℝ) := by exact_mod_cast pos
  have nz : 0 ≤ z := by unfold z; positivity
  have est : (n : ℝ)*n ≤ exp (2*z) := by
    rw [two_mul,exp_add]
    exact mul_self_le_mul_self (by positivity) (Walk.rank_le n)
  have twice : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have u : (n : ℝ)*n + 1 ≤ exp (1+2*z) := by
    rw [exp_add]
    nlinarith [mul_le_mul_of_nonneg_right twice (exp_pos (2*z)).le]
  have v := pow_le_pow_left₀ (by positivity) u n
  rw [← exp_nat_mul] at v
  have w : (n : ℝ)*n ≤ exp (n * (1+2*z)) :=
    est.trans (exp_le_exp.mpr (by nlinarith))
  apply le_trans (b := exp (1+n*(1+2*z)))
  · rw [exp_add]
    linarith [mul_le_mul_of_nonneg_right twice (exp_pos (n*(1+2*z))).le]
  apply exp_le_exp.mpr
  change _ ≤ 4*n*(1+z)
  nlinarith

end Repetition.Price
