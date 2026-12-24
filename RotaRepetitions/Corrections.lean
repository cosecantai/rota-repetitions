module
public import RotaRepetitions.Route

@[expose] public section
noncomputable section
open Finset RotaPacking RotaAllocation
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E} {w : E → ℝ}

theorem pack (sq : Square ρ B) (g : ∀ i, Fin n ≃ ↥(B i)) :
    ∃ o : Fin n × Fin n ≃ E, ∀ q, o q = (g q.1 q.2).val := by
  let f (q : Fin n × Fin n) := (g q.1 q.2).val
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    change (g i j).val = (g k l).val at eq
    have e : i = k := by
      by_contra ne
      exact disjoint_left.mp (sq.sep i k ne) (g i j).property (eq.symm ▸ (g k l).property)
    subst k
    rw [(g i).injective (Subtype.ext eq)]
  have surj : Function.Surjective f := by
    intro e
    have m : e ∈ univ.biUnion B := by rw [sq.cover]; simp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp m
    obtain ⟨j,hj⟩ := (g i).surjective ⟨e,hi⟩
    exact ⟨(i,j),congrArg Subtype.val hj⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,fun _ => rfl⟩

def ZeroRows (B : Fin n → Finset E) (y : E → ℤ) := ∀ i, ∑ e ∈ B i, y e = 0
def ZeroTight (ρ : Finset E → ℕ) (n : ℕ) (y : E → ℤ) :=
  ∀ A, A.card = n * ρ A → ∑ e ∈ A, y e = 0

theorem anchorsZero (sq : Square ρ B) (A : E → E) (a : Fin n → E)
    (constant : ∀ i, ∀ e ∈ B i, A e = a i)
    (y : E → ℤ) (zero : ZeroRows B y) (φ : E → ℤ) : ∑ e, y e * φ (A e) = 0 := by
  rw [← sq.cover,sum_biUnion (sq.sep.pairwise _)]
  apply sum_eq_zero
  intro i _
  calc
    _ = ∑ e ∈ B i, y e * φ (a i) := sum_congr rfl fun e m => by rw [constant i e m]
    _ = _ := by rw [← sum_mul,zero i,zero_mul]

structure Corrections (ρ : Finset E → ℕ) (B : Fin n → Finset E) (h : Fin n) where
  src : E → Fin n
  dst : E → Fin n
  pos : Fin n → ℕ
  small : ∀ j, pos j < n
  m : ℕ
  size : m ≤ n
  direct : E → Move E
  tree : Fin m → Move E
  valid : ∀ e, ∃ a, Legal ρ B h e a (direct e)
  legal : ∀ i, ∃ x, Legal ρ B h x x (tree i)
  points : ∀ x, ∑ e, (direct e).bill (pointFee x) ≤ 68000*n*Walk.levels n
  sets : ∀ A, ∑ e, (direct e).bill (flatFee ρ n A) ≤ 68000*n*Walk.levels n
  effect : ∀ y : E → ℤ, ZeroRows B y → ZeroTight ρ n y → ∀ H : ℕ,
    (∀ k < depth n, ∀ j < n, |block pos (demand src dst y) k j| ≤ H) →
    ∃ z : Fin m → ℤ, (∀ i, |z i| ≤ 2*(depth n : ℤ)*H) ∧
      ∀ φ : E → ℤ, (∑ e, y e * (direct e).change φ) + (∑ i, z i * (tree i).change φ)
        = ∑ e, y e * φ e

namespace Atlas
variable (G : Atlas ρ B R w)

theorem residual (h : Fin n) (sat : Saturated ρ B) (M : E → Move E) (A : E → E)
    (a : Fin n → E) (constant : ∀ i, ∀ e ∈ B i, A e = a i)
    (legal : ∀ e, Legal ρ B h e (A e) (M e)) (src dst : E → Fin n)
    (hs : ∀ e, (G.f h (src e)).val = (M e).src)
    (hd : ∀ e, (G.f h (dst e)).val = (M e).dst)
    (y : E → ℤ) (zero : ZeroRows B y) (tight : ZeroTight ρ n y) :
    Balanced G.edge (demand src dst y) ∧
    ∀ φ : E → ℤ, (∑ e, y e * (M e).change φ) +
      (∑ j, demand src dst y j * G.read h φ j) = ∑ e, y e * φ e := by
  have identity (φ : E → ℤ) : (∑ e, y e * (M e).change φ) +
      (∑ j, demand src dst y j * G.read h φ j) = ∑ e, y e * φ e := by
    rw [demandEffect]
    have eq e : (M e).change φ = φ e - φ (A e) - φ (M e).src + φ (M e).dst :=
      (legal e).2.2.2.2.2.2.2 φ
    simp only [eq,read,hs,hd,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      anchorsZero G.opt.square A a constant y zero φ]
    ring
  refine ⟨?_,identity⟩
  intro s closed
  have t := G.pieceTight closed
  let φ (e : E) : ℤ := if e ∈ G.piece s then 1 else 0
  have van e : (M e).change φ = 0 := tightZero sat _ t (legal e)
  have values j : G.read h φ j = if j ∈ s then 1 else 0 := by
    simp [read,φ,G.piece_mem closed]
  have bound := identity φ
  simp only [van,mul_zero,sum_const_zero,zero_add,values,mul_ite,mul_one,← sum_filter] at bound
  simpa [φ,← sum_filter,tight _ t] using bound

end Atlas

theorem corrections (sq : Square ρ B) (sat : Saturated ρ B) (h : Fin n) :
    Nonempty (Corrections ρ B h) := by
  obtain ⟨R,rep,cheap⟩ := spareReference sq h
  have safe : Safe ρ n R := by
    intro A _
    have := cheap A
    omega
  obtain ⟨G⟩ := atlas (show Optimal ρ B R (fun _ => 0) from ⟨sq,rep,fun _ _ _ => le_rfl⟩)
  obtain ⟨o,eq⟩ := pack sq G.f
  obtain ⟨N,v,points,sets⟩ := directMenu sq sat h G.r rep G.mem cheap G.f
  let M (e : E) := N (o.symm e)
  let a (i : Fin n) := (G.r i).val
  let A (e : E) := a (o.symm e).1
  have row e : e ∈ B (o.symm e).1 := by
    have m := (G.f (o.symm e).1 (o.symm e).2).property
    rwa [← eq,o.apply_symm_apply] at m
  have constant i e (m : e ∈ B i) : A e = a i := by
    have index : (o.symm e).1 = i := by
      by_contra ne
      exact disjoint_left.mp (sq.sep _ _ ne) (row e) m
    unfold A
    rw [index]
  have legal e : Legal ρ B h e (A e) (M e) := by
    have hm := v (o.symm e)
    rw [← eq,o.apply_symm_apply] at hm
    exact hm
  have pull (b : Finset E → ℝ) :
      ∑ e, (M e).bill b = ∑ q, (N q).bill b := o.symm.sum_comp (fun q => (N q).bill b)
  let src e := (G.f h).symm ⟨(M e).src,(legal e).1⟩
  let dst e := (G.f h).symm ⟨(M e).dst,(legal e).2.1⟩
  have hs e : (G.f h (src e)).val = (M e).src := by simp [src]
  have hd e : (G.f h (dst e)).val = (M e).dst := by simp [dst]
  obtain ⟨P⟩ := Plan.forest (G := G.edge) G.edgeSymm
  obtain ⟨T,vt,route⟩ := G.route h safe P
  refine ⟨⟨src,dst,P.pos,fun j => by simpa using P.range j (mem_univ _),
    P.steps.length,by simpa using P.size,M,T,fun e => ⟨A e,legal e⟩,vt,
    fun x => (pull _).trans_le (points x),fun U => (pull _).trans_le (sets U),?_⟩⟩
  intro y zero tight H small
  obtain ⟨bal,id⟩ := G.residual h sat M A a constant legal src dst hs hd y zero tight
  obtain ⟨z,bound,eff⟩ := route _ bal H small
  exact ⟨z,bound,fun φ => by rw [eff,id]⟩

end Repetition.Price
