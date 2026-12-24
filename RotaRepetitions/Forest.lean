module
public import RotaRepetitions.Pieces

@[expose] public section
noncomputable section
open Finset
namespace Repetition.Price

variable {I : Type*} [DecidableEq I] {G : I → I → Prop} {s t : Finset I} {p : Option I}

def Shut (G : I → I → Prop) (t : Finset I) : Prop := ∀ i ∈ t, ∀ j, G i j → j ∈ t

def Balanced (G : I → I → Prop) (y : I → ℤ) : Prop :=
  ∀ t, Shut G t → ∑ j ∈ t, y j = 0

structure Branch (I : Type*) where
  src : I
  dst : I
  group : Finset I

def Branch.flow (b : Branch I) (y φ : I → ℤ) :=
  (∑ j ∈ b.group, y j) * (φ b.src - φ b.dst)

def parentValue (p : Option I) (φ : I → ℤ) := (p.map φ).getD 0

def Interval (s : Finset I) (pos : I → ℕ) (u : Finset I) :=
  ∃ a b : ℕ, b ≤ s.card ∧ ∀ i, i ∈ u ↔ i ∈ s ∧ a ≤ pos i ∧ pos i < b

structure Plan (G : I → I → Prop) (s : Finset I) (p : Option I) where
  pos : I → ℕ
  range : ∀ i ∈ s, pos i < s.card
  steps : List (Branch I)
  size : steps.length ≤ s.card
  spec : ∀ b ∈ steps, G b.src b.dst ∧ Interval s pos b.group
  effect : ∀ y φ, Balanced G y →
    (steps.map (fun b => b.flow y φ)).sum = ∑ i ∈ s, y i * (φ i - parentValue p φ)

namespace Plan

def empty (G : I → I → Prop) (p : Option I) : Plan G ∅ p :=
  ⟨fun _ => 0,by simp,[],by simp,by simp,by simp⟩

def join (P : Plan G s p) (Q : Plan G t p) (d : Disjoint s t) : Plan G (s ∪ t) p := by
  let ord (i : I) := if i ∈ s then P.pos i else s.card + Q.pos i
  have left i (m : i ∈ s) : ord i = P.pos i := ite_eq_left m
  have right i (m : i ∈ t) : ord i = s.card + Q.pos i :=
    ite_eq_right (fun v => disjoint_left.mp d v m)
  refine ⟨ord,?_,P.steps ++ Q.steps,?_,?_,?_⟩
  · intro i m
    rw [card_union_of_disjoint d]
    rcases mem_union.mp m with h|h
    · rw [left i h]; exact (P.range i h).trans_le (Nat.le_add_right ..)
    rw [right i h]; exact Nat.add_lt_add_left (Q.range i h) _
  · rw [List.length_append,card_union_of_disjoint d]
    exact Nat.add_le_add P.size Q.size
  · intro e m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨g,a,b,v,r⟩ := P.spec _ h
      refine ⟨g,a,b,v.trans (card_le_card subset_union_left),fun i => ?_⟩
      rw [r,mem_union]
      by_cases hs : i ∈ s
      · simp [hs,left i hs]
      simp only [hs,false_and,false_or]
      refine ⟨False.elim,?_⟩
      rintro ⟨ht,_,upper⟩
      rw [right i ht] at upper
      omega
    · obtain ⟨g,a,b,v,r⟩ := Q.spec _ h
      refine ⟨g,s.card+a,s.card+b,by rw [card_union_of_disjoint d]; omega,fun i => ?_⟩
      rw [r,mem_union]
      by_cases ht : i ∈ t
      · simp [ht,right i ht]
      simp only [ht,false_and,or_false]
      refine ⟨False.elim,?_⟩
      rintro ⟨hs,lower,_⟩
      rw [left i hs] at lower
      have := P.range i hs
      omega
  · intro y φ hy
    rw [List.map_append,List.sum_append,P.effect y φ hy,Q.effect y φ hy,sum_union d]

def singleton (r : I) : Plan G {r} (some r) :=
  ⟨fun _ => 0,by simp,[],by simp,by simp,by simp [parentValue]⟩

def attach {r j : I} (P : Plan G s (some r)) (small : P.steps.length < s.card) (g : G r j) :
    Plan G s (some j) := by
  refine ⟨P.pos,P.range,⟨r,j,s⟩ :: P.steps,?_,?_,?_⟩
  · exact small
  · intro e h
    rcases List.mem_cons.mp h with rfl|he
    · refine ⟨g,0,s.card,le_rfl,fun i => ?_⟩
      exact ⟨fun v => ⟨v,Nat.zero_le _,P.range i v⟩,fun v => v.1⟩
    exact P.spec _ he
  · intro y φ hy
    rw [List.map_cons,List.sum_cons,P.effect y φ hy]
    simp only [Branch.flow,parentValue,Option.map_some,Option.getD_some,sum_mul,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)

def finish {r : I} (P : Plan G s (some r)) (closed : Shut G s) : Plan G s none := by
  refine ⟨P.pos,P.range,P.steps,P.size,P.spec,?_⟩
  intro y φ hy
  rw [P.effect y φ hy]
  simp only [parentValue,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,
    mul_sub,sum_sub_distrib,← sum_mul,hy s closed]
  ring

theorem addRoot {r : I} (P : Plan G (s.erase r) (some r)) (m : r ∈ s) :
    ∃ Q : Plan G s (some r), Q.steps.length < s.card := by
  generalize eq : s.erase r = t at P
  have no : r ∉ t := by simp [← eq]
  have full : {r} ∪ t = s := by simp [← eq, m]
  have d : Disjoint {r} t := disjoint_singleton_left.mpr no
  rw [← full]
  refine ⟨join (singleton r) P d,?_⟩
  rw [card_union_of_disjoint d]
  simp [join,singleton]; have := P.size; omega

def Inside (G : I → I → Prop) (s t : Finset I) :=
  ∀ i ∈ t, ∀ j ∈ s, G i j → j ∈ t

def Link (G : I → I → Prop) (s : Finset I) (p : Option I) :=
  ∀ t ⊆ s, t.Nonempty → Inside G s t →
    match p with
    | some j => ∃ i ∈ t, G i j
    | none => Shut G t

theorem build (sym : ∀ {i j}, G i j → G j i) (s : Finset I) (p : Option I)
    (link : Link G s p) : Nonempty (Plan G s p) := by
  classical
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases ne : s.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp ne]; exact ⟨empty G p⟩
    let S := s.powerset.filter fun t => t.Nonempty ∧ Inside G s t
    have mem : s ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ne,fun _ _ _ h _ => h⟩
    obtain ⟨t,ht,minimal⟩ := exists_min_image S card ⟨_,mem⟩
    obtain ⟨sub,tn,closed⟩ := mem_filter.mp ht
    replace sub := mem_powerset.mp sub
    have rest : Link G (s \ t) p := by
      intro u inc un ci
      refine link u (inc.trans sdiff_subset) un ?_
      intro i hi j hj ij
      have nj : j ∉ t := fun h => (mem_sdiff.mp (inc hi)).2
        (closed j h i (mem_sdiff.mp (inc hi)).1 (sym ij))
      exact ci i hi j (mem_sdiff.mpr ⟨hj,nj⟩) ij
    have small : s \ t ⊂ s := by
      obtain ⟨x,hx⟩ := tn
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (sub hx))).2 hx⟩
    obtain ⟨Q⟩ := ih _ small p rest
    have tree r (mr : r ∈ t) : ∃ P : Plan G t (some r), P.steps.length < t.card := by
      have lt : t.erase r ⊂ s := ⟨(erase_subset _ _).trans sub,fun h => (erase_ssubset mr).2 (sub.trans h)⟩
      have connect : Link G (t.erase r) (some r) := by
        intro u inc un ci
        change ∃ i ∈ u, G i r
        by_contra! no
        have closedU : Inside G s u := by
          intro i hi j hj ij
          have jt := closed i (mem_erase.mp (inc hi)).2 j hj ij
          exact ci i hi j (mem_erase.mpr ⟨fun eq => no i hi (eq ▸ ij),jt⟩) ij
        have g := minimal u (mem_filter.mpr
          ⟨mem_powerset.mpr (inc.trans lt.1),un,closedU⟩)
        exact (card_lt_card (erase_ssubset mr)).not_ge (g.trans (card_le_card inc))
      obtain ⟨P⟩ := ih _ lt (some r) connect
      exact addRoot P mr
    have left : Nonempty (Plan G t p) := by
      have use := link t sub tn closed
      cases p with
      | none =>
        obtain ⟨r,mr⟩ := tn
        obtain ⟨P,_⟩ := tree r mr
        exact ⟨P.finish use⟩
      | some j =>
        obtain ⟨r,mr,g⟩ := use
        obtain ⟨P,sz⟩ := tree r mr
        exact ⟨P.attach sz g⟩
    obtain ⟨P⟩ := left
    have Z := join P Q disjoint_sdiff_self_right
    rw [union_sdiff_of_subset sub] at Z
    exact ⟨Z⟩

theorem forest [Fintype I] (sym : ∀ {i j}, G i j → G j i) :
    Nonempty (Plan G univ none) := by
  apply build sym
  exact fun _ _ _ h i m j e => h i m j (mem_univ j) e

end Plan

end Repetition.Price
