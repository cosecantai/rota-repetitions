module
public import RotaRepetitions.DirectMenu

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price.Atlas

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E} {w : E → ℝ}
    (G : Atlas ρ B R w)

def edge (j k : Fin n) : Prop := ∃ x,
  (G.r j).val ∈ partners ρ R x ∧ (G.r k).val ∈ partners ρ R x

theorem edgeSymm : ∀ {j k}, G.edge j k → G.edge k j := by
  rintro _ _ ⟨x,a,b⟩; exact ⟨x,b,a⟩

theorem edgeTrade (h : Fin n) (safe : Safe ρ n R) {j k : Fin n} (e : G.edge j k) :
    ∃ x M, Legal ρ B h x x M ∧ M.src = (G.f h k).val ∧ M.dst = (G.f h j).val := by
  obtain ⟨x,u,v⟩ := e
  have cx : x ∈ univ.biUnion B := by rw [G.opt.square.cover]; simp
  obtain ⟨i,_,xi⟩ := mem_biUnion.mp cx
  have single (l : Fin n) (pass : (G.r l).val ∈ partners ρ R x) :=
    (G.ticket h i l x xi pass).plus
      (G.ticket h h l _ (G.f h l).property (G.hit h l)).neg
  obtain ⟨U,V,a,b,eq,le,s,t,_,effect⟩ := (single k v).plus (single j u).neg
  refine ⟨x,⟨(G.f h k).val,(G.f h j).val,U,V⟩,⟨(G.f h k).property,(G.f h j).property,
    a,b,eq,le,⟨R,safe,s,t⟩,?_⟩,rfl,rfl⟩
  intro φ
  simp only [effect,Atlas.effect]
  ring

def piece (s : Finset (Fin n)) :=
  univ.filter fun x => ∃ j ∈ s, (G.r j).val ∈ partners ρ R x

theorem piece_mem {s : Finset (Fin n)} (closed : ∀ j ∈ s, ∀ k, G.edge j k → k ∈ s)
    (i j : Fin n) : (G.f i j).val ∈ G.piece s ↔ j ∈ s := by
  constructor
  · intro m
    obtain ⟨k,ks,hit⟩ := (mem_filter.mp m).2
    exact closed k ks j ⟨_,hit,G.hit i j⟩
  exact fun js => mem_filter.mpr ⟨mem_univ _,j,js,G.hit i j⟩

theorem pieceTight {s : Finset (Fin n)} (closed : ∀ j ∈ s, ∀ k, G.edge j k → k ∈ s) :
    (G.piece s).card = n * ρ (G.piece s) := by
  have sq := G.opt.square
  let D := s.image fun j => (G.r j).val
  have bound : ρ (G.piece s) ≤ s.card := by
    have span (x) (hx : x ∈ G.piece s) : ρ (insert x D) = ρ D := by
      obtain ⟨j,js,hit⟩ := (mem_filter.mp hx).2
      apply span_mono sq.law (partners_span sq.law G.opt.rainbow.indep
        (fun U => ((sq.law.mono (subset_univ U)).trans_eq sq.full).trans_eq
          (repSize sq G.opt.rainbow).symm) x)
      intro e he
      obtain ⟨k,hk⟩ := G.r.surjective ⟨e,(mem_filter.mp he).1⟩
      have eq : (G.r k).val = e := congrArg Subtype.val hk
      exact mem_image.mpr ⟨k,closed j js k ⟨x,hit,eq.symm ▸ he⟩,eq⟩
    exact ((sq.law.mono subset_union_left).trans_eq (span_union sq.law span)).trans
      ((sq.law.bound D).trans card_image_le)
  have row (i) : (G.piece s ∩ B i).card = s.card := by
    have eq : G.piece s ∩ B i = s.image (fun j => (G.f i j).val) := by
      ext e
      constructor
      · intro m
        obtain ⟨j,hj⟩ := (G.f i).surjective ⟨e,(mem_inter.mp m).2⟩
        have eq : (G.f i j).val = e := congrArg Subtype.val hj
        exact mem_image.mpr ⟨j,(G.piece_mem closed i j).mp (eq.symm ▸ (mem_inter.mp m).1),eq⟩
      · intro m
        obtain ⟨j,js,rfl⟩ := mem_image.mp m
        exact mem_inter.mpr ⟨(G.piece_mem closed i j).mpr js,(G.f i j).property⟩
    rw [eq]
    exact card_image_of_injective _ (Subtype.val_injective.comp (G.f i).injective)
  refine le_antisymm (sq.count _) ?_
  rw [← sq.sep.sum_inter (show G.piece s ⊆ univ.biUnion B by rw [sq.cover]; simp)]
  simpa [row] using Nat.mul_le_mul_left n bound

end Repetition.Price.Atlas
