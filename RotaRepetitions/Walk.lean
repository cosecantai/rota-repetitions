module
public import RotaRepetitions.Trades
public import Mathlib.Data.Nat.Factorial.Basic

/-! A factorial-period decomposition from exchange matchings. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E}

/-- Combine the smaller walks over the possible first entries. -/
def merge (A : Finset E) (w : ↥A → Finset E → ℕ) (U : Finset E) :=
  ∑ x, ∑ V, if insert x.val V = U then w x V else 0

theorem merge_sum (A : Finset E) (w : ↥A → Finset E → ℕ) (g : Finset E → ℕ) :
    (∑ U, merge A w U * g U) = ∑ x, ∑ V, w x V * g (insert x.val V) := by
  unfold merge
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp

theorem merge_valid {A : Finset E} {w : ↥A → Finset E → ℕ}
    (lift : ∀ x V, w x V ≠ 0 → Rep ρ B (insert x.val V)) :
    Valid ρ B (merge A w) := by
  intro U hu
  by_contra bad
  apply hu
  refine sum_eq_zero fun x _ => sum_eq_zero fun V _ => ?_
  split
  · next he => exact by_contra fun ne => bad (he ▸ lift x V ne)
  · rfl

/-- At each draw delete the matched element of every other row and contract
the draw. Counting all walks produces uniform occurrence counts. -/
theorem walk (law : RankLaw ρ) (sep : Separated B) (size : ∀ i, (B i).card = n)
    (rank : ∀ i, ρ (B i) = n) (top : ∀ U, ρ U ≤ n) :
    ∃ c, Valid ρ B c ∧ (∑ U, c U) = n.factorial ∧
      ∀ i, ∀ e ∈ B i, (∑ U, c U * occurs e U) = (n-1).factorial := by
  induction n generalizing ρ with
  | zero =>
    refine ⟨fun U => if U = ∅ then 1 else 0,?_,by simp,fun i => Fin.elim0 i⟩
    intro U hu
    have : U = ∅ := by_contra fun ne => hu (by simp [ne])
    subst U
    exact ⟨empty_subset _,fun i => Fin.elim0 i,by simp [rank_empty law]⟩
  | succ n ih =>
    let A := B 0
    have step (i : Fin n) := live_step law ((rank 0).trans (size 0).symm)
      ((rank i.succ).trans (size i.succ).symm) ((size 0).trans (size i.succ).symm)
      (fun U => (top U).trans_eq (size i.succ).symm)
    choose f hf using step
    let C (x : ↥A) (i : Fin n) := (B i.succ).erase (f i x).val
    have sub (x : ↥A) (i) : C x i ⊆ B i.succ := erase_subset _ _
    have sep' (x : ↥A) : Separated (C x) :=
      fun i j ne => (sep i.succ j.succ (fun e => ne (Fin.succ_injective _ e))).mono
        (sub x i) (sub x j)
    have size' (x : ↥A) (i) : (C x i).card = n := by
      simpa only [size,Nat.add_sub_cancel] using (hf i x).2.1
    have rank' (x : ↥A) (i) : residual ρ {x.val} (C x i) = n := by
      simpa only [size,Nat.add_sub_cancel] using (hf i x).2.2.1
    have one (x : ↥A) : ρ {x.val} = 1 :=
      (indep_subset law ((rank 0).trans (size 0).symm)
        (singleton_subset_iff.mpr x.property)).trans (card_singleton _)
    have top' (x : ↥A) (U) : residual ρ {x.val} U ≤ n := by
      unfold residual
      rw [one]
      have := top ({x.val} ∪ U)
      omega
    choose w hw using fun x => ih (residual_law law {x.val}) (sep' x)
      (size' x) (rank' x) (top' x)
    have excluded (x : ↥A) (i : Fin n) : x.val ∉ B i.succ :=
      disjoint_left.mp (sep _ _ (Fin.succ_ne_zero i).symm) x.property
    have skip (x : ↥A) {V : Finset E} (hv : w x V ≠ 0) {e : E} (he : e ∈ A) : e ∉ V := by
      intro bad
      obtain ⟨i,_,hei⟩ := mem_biUnion.mp (((hw x).1 V hv).sub bad)
      exact disjoint_left.mp (sep _ _ (Fin.succ_ne_zero i).symm) he (sub x i hei)
    have ban (x : ↥A) {V : Finset E} (hv : w x V ≠ 0) (i : Fin n) :
        (f i x).val ∉ V := by
      intro bad
      obtain ⟨j,_,mem⟩ := mem_biUnion.mp (((hw x).1 V hv).sub bad)
      by_cases eq : i = j
      · subst j; exact notMem_erase _ _ mem
      exact disjoint_left.mp (sep i.succ j.succ (fun e => eq (Fin.succ_injective _ e)))
        (f i x).property (sub x j mem)
    refine ⟨merge A w,merge_valid ?_,?_,?_⟩
    · intro x V hv
      have prev := (hw x).1 V hv
      refine ⟨?_,?_,?_⟩
      · refine insert_subset (mem_biUnion.mpr ⟨0,mem_univ _,x.property⟩) ?_
        intro e he
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp (prev.sub he)
        exact mem_biUnion.mpr ⟨i.succ,mem_univ _,sub x i hi⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          have empty : B 0 ∩ V = ∅ :=
            disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr (fun _ he => skip x hv he))
          rw [inter_insert_of_mem x.property,empty,insert_empty_eq,card_singleton]
        | succ i =>
          have eq := prev.one i
          unfold C at eq
          rw [erase_inter,erase_eq_of_notMem (fun mem => ban x hv i (mem_inter.mp mem).2)] at eq
          rw [inter_insert_of_notMem (excluded x i),eq]
      · simpa only [singleton_union] using (lift_indep law
          ((one x).trans (card_singleton _).symm) prev.indep).1
    · have len := merge_sum A w (fun _ => 1)
      simpa [fun x => (hw x).2.1,A,size,Nat.factorial_succ] using len
    · intro i e he
      rw [merge_sum,Nat.add_sub_cancel]
      cases i using Fin.cases with
      | zero =>
        let z : ↥A := ⟨e,he⟩
        have mass (x : ↥A) : (∑ V, w x V * occurs e (insert x.val V)) =
            if z = x then n.factorial else 0 := by
          by_cases eq : z = x
          · subst x
            simp [occurs,z,(hw z).2.1]
          rw [ite_eq_right eq]
          apply sum_eq_zero
          intro V _
          by_cases zero : w x V = 0
          · simp [zero]
          have ne : e ≠ x.val := fun h => eq (Subtype.ext h)
          simp [occurs,ne,skip x zero he]
        simp only [mass,Fintype.sum_ite_eq]
      | succ i =>
        let z := (f i).symm ⟨e,he⟩
        have lost (x : ↥A) : e = (f i x).val ↔ z = x := by
          constructor
          · intro eq
            apply (f i).injective
            rw [show f i z = ⟨e,he⟩ from (f i).apply_symm_apply _]
            exact Subtype.ext eq
          · rintro rfl
            simp [z]
        have mass (x : ↥A) : (∑ V, w x V * occurs e (insert x.val V)) =
            if z = x then 0 else (n-1).factorial := by
          have ne : e ≠ x.val := fun h => excluded x i (h ▸ he)
          by_cases eq : z = x
          · rw [ite_eq_left eq]
            apply sum_eq_zero
            intro V _
            by_cases zero : w x V = 0
            · simp [zero]
            have out : e ∉ V := by rw [(lost x).mpr eq]; exact ban x zero i
            simp [occurs,ne,out]
          rw [ite_eq_right eq]
          have kept : e ∈ C x i := mem_erase.mpr ⟨mt (lost x).mp eq,he⟩
          simpa [occurs,ne] using (hw x).2.2 i e kept
        have plus (x : ↥A) : (∑ V, w x V * occurs e (insert x.val V)) +
            (if z = x then (n-1).factorial else 0) = (n-1).factorial := by
          rw [mass]; split <;> simp
        have total := sum_congr (s₁ := univ) rfl (fun x _ => plus x)
        rw [sum_add_distrib,Fintype.sum_ite_eq,sum_const,card_univ,Fintype.card_coe,
          Nat.nsmul_eq_mul,show A.card = n+1 from size 0,add_mul,one_mul] at total
        have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
        have mul : n*(n-1).factorial = n.factorial := by
          cases n with
          | zero => omega
          | succ m => rw [Nat.add_sub_cancel,Nat.factorial_succ]
        omega

/-- An explicit common period for all inputs of the same rank. -/
theorem factorialPeriod (h : Square ρ B) (pos : 0 < n) :
    Decomposition ρ B (n-1).factorial := by
  obtain ⟨c,valid,len,cnt⟩ := walk h.law h.sep h.size h.base
    (fun U => (h.law.mono (subset_univ U)).trans_eq h.full)
  refine ⟨c,?_,valid,fun e => ?_⟩
  · rw [len,mul_comm]
    cases n with
    | zero => omega
    | succ m => rw [Nat.add_sub_cancel,Nat.factorial_succ]
  · obtain ⟨i,_,mem⟩ := mem_biUnion.mp (show e ∈ univ.biUnion B by rw [h.cover]; simp)
    simpa [occurs] using cnt i e mem

/-- All integers at or above (n-1)n! work in every rank-n instance. -/
theorem factorialBound (h : Square ρ B) (pos : 0 < n) (k : ℕ)
    (large : (n-1)*n.factorial ≤ k) : Decomposition ρ B k := by
  apply extendPeriod h pos (Nat.factorial_pos _) (factorialPeriod h pos)
  rw [mul_comm n,mul_assoc]
  have fac : n*(n-1).factorial = n.factorial := by
    cases n with
    | zero => omega
    | succ m => rw [Nat.add_sub_cancel,Nat.factorial_succ]
  rwa [fac]

/-- The threshold depends only on rank, and the input rows may overlap. -/
theorem matroidFactorialBound {α : Type*} (M : Matroid α) (π : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => π (i,j)))
    (k : ℕ) (large : (n-1)*n.factorial ≤ k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn π ↑U ∧ M.IsBase (π '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  have sq := matroidSquare M π hn rank rows
  exact liftCounts M π rank sq (factorialBound sq hn k large)

end Repetition
