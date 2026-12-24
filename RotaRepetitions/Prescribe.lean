module
public import RotaRepetitions.Drive

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
open scoped RealInnerProductSpace
namespace Repetition.Tail

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin (n+1) → Finset E}

theorem restore (sq : Square ρ B) (j : Fin (n+1)) (x : Fin (n+1) → E)
    (mem : ∀ i, x i ∈ B i) (one : ρ {x j} = 1) (U : Finset E)
    (prev : Rep (RotaPacking.residual ρ {x j})
      (fun i => (B (j.succAbove i)).erase (x (j.succAbove i))) U) :
    x j ∉ U ∧ Rep ρ B (insert (x j) U) := by
  have valid (i : Fin (n+1)) : x i ∉ U := by
    intro m
    obtain ⟨k,_,mk⟩ := mem_biUnion.mp (prev.sub m)
    by_cases eq : i = j.succAbove k
    · subst i
      exact (mem_erase.mp mk).1 rfl
    exact disjoint_left.mp (sq.sep i _ eq) (mem i) (mem_erase.mp mk).2
  refine ⟨valid j,?_,?_,?_⟩
  · rw [sq.cover]; exact subset_univ _
  · intro i
    by_cases eq : i = j
    · subst i
      have empty : B j ∩ U = ∅ := by
        apply disjoint_iff_inter_eq_empty.mp
        apply disjoint_left.mpr
        intro y hy m
        obtain ⟨k,_,mk⟩ := mem_biUnion.mp (prev.sub m)
        exact disjoint_left.mp (sq.sep j _ (j.ne_succAbove k)) hy (mem_erase.mp mk).2
      rw [inter_insert_of_mem (mem _),empty,insert_empty_eq,card_singleton]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    have ban : x j ∉ B (j.succAbove k) :=
      disjoint_left.mp (sq.sep _ _ (j.ne_succAbove k)) (mem j)
    have e := prev.one k
    rw [erase_inter,erase_eq_of_notMem (fun m => valid _ (mem_inter.mp m).2)] at e
    rw [inter_insert_of_notMem ban,e]
  · simpa only [singleton_union] using (lift_indep sq.law (one.trans (card_singleton _).symm)
      prev.indep).1

theorem prescribe (sq : Square ρ B) (T : Finset E) (ht : Rep ρ B T) :
    ∃ X : Fin (n+1) → Fin (n+1) → E,
      (∀ i, ∃ e : Fin (n+1) ≃ ↥(B i), ∀ t, X i t = (e t).val) ∧
      (∃ e : Fin (n+1) ≃ ↥T, ∀ t, X t t = (e t).val) ∧
      ∀ j, let A := fun i => (B (j.succAbove i)).erase (X (j.succAbove i) j)
           let σ := RotaPacking.residual ρ {X j j}
           Walk.Frame σ A ∧ ∀ U, Rep σ A U → X j j ∉ U ∧ Rep ρ B (insert (X j j) U) := by
  obtain ⟨a,_,mem,_,_⟩ := index sq ht
  choose g step using fun i => live_step sq.law ht.indep ((sq.base i).trans (sq.size i).symm)
    ((repSize sq ht).trans (sq.size i).symm) (fun U =>
      (sq.law.mono (subset_univ U)).trans_eq (sq.full.trans (sq.size i).symm))
  let X i j := (g i (a j)).val
  have diag i : X i i = (a i).val := by
    by_contra ne
    have hi := (step i (a i)).2.2.1
    unfold RotaPacking.residual at hi
    have m : (a i).val ∈ (B i).erase (X i i) := mem_erase.mpr ⟨Ne.symm ne,mem i⟩
    change ρ ({(a i).val} ∪ (B i).erase (X i i)) - ρ {(a i).val} = _ at hi
    rw [singleton_union,insert_eq_of_mem m,(step i (a i)).1] at hi
    have bound := sq.law.bound ((B i).erase (X i i))
    rw [card_erase_of_mem (g i (a i)).property,sq.size] at bound
    rw [sq.size] at hi
    by_cases zero : n = 0
    · have lt := card_pos.mpr ⟨_,m⟩
      rw [card_erase_of_mem (g i (a i)).property,sq.size,zero] at lt
      omega
    omega
  refine ⟨X,fun i => ⟨a.trans (g i),fun _ => rfl⟩,⟨a,diag⟩,fun j => ?_⟩
  have one : ρ {X j j} = 1 := by rw [diag]; exact (step j (a j)).1
  refine ⟨⟨residual_law sq.law _,?_,?_,?_,?_⟩,fun U hu =>
    restore sq j (fun i => X i j) (fun i => (g i (a j)).property) one U hu⟩
  · exact fun i k ne => (sq.sep _ _ (fun h => ne (Fin.succAbove_right_injective h))).mono
      (erase_subset _ _) (erase_subset _ _)
  · intro i
    simp [X,sq.size]
  · intro i
    rw [diag]
    simpa [X,sq.size] using (step (j.succAbove i) (a j)).2.2.1
  intro U
  rw [diag]
  simpa [sq.size] using (step j (a j)).2.2.2 U

end Repetition.Tail
