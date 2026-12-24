module
public import RotaRepetitions.Triangle

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}

theorem symmetric (h : Square ρ B) (ind : ρ R = R.card) (size : R.card = n)
    {x : E} (mem : x ∈ R) (i : Fin n) :
    ∃ y ∈ B i, ρ (insert x ((B i).erase y)) = n ∧ ρ (insert y (R.erase x)) = n := by
  let S := partners ρ (B i) x
  let D := R.erase x
  have count : D.card + 1 = n := (card_erase_add_one mem).trans size
  have rd : ρ D = D.card := indep_subset h.law ind (erase_subset _ _)
  have top (U) := (h.law.mono (subset_univ U)).trans_eq h.full
  have sp : ρ (insert x S) = ρ S :=
    partners_span h.law ((h.base i).trans (h.size i).symm) (fun U =>
      (top U).trans_eq (h.size i).symm) x
  by_contra! bad
  have eq : ρ (S ∪ D) = ρ D := by
    apply span_union h.law
    intro y hy
    obtain ⟨fy,yx⟩ := mem_filter.mp hy
    have ne : ρ (insert y D) ≠ n := bad y fy (yx.trans (h.size i))
    have := h.law.mono (subset_insert y D)
    have := top (insert y D)
    omega
  have last := span_mono h.law sp (show S ⊆ S ∪ D from subset_union_left)
  have sub : R ⊆ insert x (S ∪ D) := by
    intro z hz
    by_cases zy : z = x
    · exact mem_insert.mpr (Or.inl zy)
    exact mem_insert_of_mem (mem_union_right _ (mem_erase.mpr ⟨zy,hz⟩))
  have := h.law.mono sub
  omega

omit [Fintype E] in
theorem switchCount (A T : Finset E) {x y : E} (h : x ∈ T) (no : y ∉ T) :
    (A ∩ insert y (T.erase x)).card + occurs x A = (A ∩ T).card + occurs y A := by
  have eq (U : Finset E) (e : E) (fresh : e ∉ U) :
      (A ∩ insert e U).card = (A ∩ U).card + occurs e A := by
    by_cases mem : e ∈ A
    · rw [inter_insert_of_mem mem,card_insert_of_notMem (by simp [fresh])]
      simp [occurs,mem]
    rw [inter_insert_of_notMem mem]
    simp [occurs,mem]
  have old := eq (T.erase x) x (notMem_erase _ _)
  rw [insert_erase h] at old
  rw [eq _ y (by simp [no]),old]
  omega

theorem spareReference (h : Square ρ B) (p : Fin n) :
    ∃ R, Rep ρ B R ∧ ∀ A, A.card + ρ A ≤ n * ρ A + (A ∩ R).card := by
  have aux (S : Finset (Fin n)) (no : p ∉ S) :
      ∃ T, ρ T = n ∧ T.card = n ∧
        (∀ j, (B j ∩ T).card = if j = p then n - S.card else if j ∈ S then 1 else 0) ∧
        ∀ A, (A ∩ B p).card + (∑ i ∈ S, (A ∩ B i).card) ≤
          S.card * ρ A + (A ∩ T).card := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨B p,h.base p,h.size p,?_,by simp⟩
      intro j
      by_cases jp : j = p
      · simp [jp,h.size]
      simp [jp,disjoint_iff_inter_eq_empty.mp (h.sep _ _ jp)]
    | @insert i S fresh ih =>
      have ps : p ∉ S := fun hp => no (mem_insert_of_mem hp)
      have ip : i ≠ p := fun he => no (mem_insert.mpr (Or.inl he.symm))
      obtain ⟨T,rk,sz,cnt,cost⟩ := ih ps
      have bounds : (insert i S).card < n := by
        simpa using card_lt_card (ssubset_univ_iff.mpr (show insert i S ≠ univ from fun he => no (he.symm ▸ mem_univ p)))
      rw [card_insert_of_notMem fresh] at bounds
      have has : 0 < (B p ∩ T).card := by rw [cnt,ite_eq_left rfl]; omega
      obtain ⟨x,hx⟩ := card_pos.mp has
      obtain ⟨xp,xt⟩ := mem_inter.mp hx
      obtain ⟨y,yi,comp,full⟩ := symmetric h (rk.trans sz.symm) sz xt i
      have empty : (B i ∩ T).card = 0 := by simp [cnt,ip,fresh]
      have yt : y ∉ T := fun m => (card_pos.mpr ⟨y,mem_inter.mpr ⟨yi,m⟩⟩).ne' empty
      have xi : x ∉ B i := disjoint_left.mp (h.sep p i ip.symm) xp
      refine ⟨insert y (T.erase x),full,?_,?_,?_⟩
      · rw [card_insert_of_notMem (by simp [yt]),card_erase_add_one xt,sz]
      · intro j
        have e := switchCount (B j) T xt yt (y := y)
        rw [cnt,card_insert_of_notMem fresh] at *
        by_cases jp : j = p
        · subst j
          have yp : y ∉ B p := disjoint_left.mp (h.sep i p ip) yi
          simp [occurs,xp,yp] at e ⊢
          omega
        have xj : x ∉ B j := disjoint_left.mp (h.sep p j (Ne.symm jp)) xp
        by_cases ji : j = i
        · subst j; simp [occurs,yi,xi,ip,fresh] at e ⊢; omega
        have yj : y ∉ B j := disjoint_left.mp (h.sep i j (Ne.symm ji)) yi
        simp [occurs,xj,yj,jp,ji] at e ⊢
        exact e
      · intro A
        let U := insert x ((B i).erase y)
        have ind : ρ U = U.card := by
          unfold U; rw [comp,card_insert_of_notMem (by simp [xi]),card_erase_add_one yi,h.size]
        have le : (A ∩ U).card ≤ ρ A :=
          (indep_subset h.law ind inter_subset_right).symm.trans_le (h.law.mono inter_subset_left)
        have c := cost A
        have e := switchCount A T xt yt
        have f := switchCount A (B i) yi xi
        unfold U at le
        rw [card_insert_of_notMem fresh,sum_insert fresh,add_mul,one_mul]
        omega
  let S := univ.erase p
  obtain ⟨T,rk,sz,cnt,cost⟩ := aux S (notMem_erase _ _)
  have card : S.card + 1 = n := by simpa [S] using card_erase_add_one (mem_univ p)
  refine ⟨T,h.rep (fun j => ?_) rk,fun A => ?_⟩
  · rw [cnt]; split
    · omega
    · rename_i ne; simp [S,ne]
  have sum : (A ∩ B p).card + (∑ i ∈ S, (A ∩ B i).card) = A.card := by
    unfold S
    rw [add_sum_erase _ (fun i => (A ∩ B i).card) (mem_univ p)]
    exact (h.sep.sum_inter (show A ⊆ univ.biUnion B by rw [h.cover]; simp))
  have c := cost A
  rw [sum] at c
  have eq : S.card * ρ A + ρ A = n * ρ A := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,card]
  omega

end Repetition
