module
public import RotaRepetitions.Reach

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}

/-- The reserve for a short trade loses at most three marked entries per
basis compared with the reference. This estimate is additive in list length. -/
def LocalList (R : Finset E) (U : List (Finset E)) : Prop :=
  ∀ φ : E → ℤ, (∀ e, 0 ≤ φ e) → (∀ e, φ e ≤ 1) →
    (U.length : ℤ) * score φ R ≤ (U.map (score φ)).sum + 3*U.length

omit [DecidableEq E] [Fintype E] in
theorem LocalList.append {U V : List (Finset E)} (h : LocalList R U) (g : LocalList R V) :
    LocalList R (U++V) := by
  intro φ low high
  simp only [List.map_append,List.sum_append,List.length_append,Nat.cast_add,add_mul]
  linarith [h φ low high, g φ low high]

def Trade (ρ : Finset E → ℕ) (B : Fin n → Finset E) (R : Finset E) (m : ℕ) (d : (E → ℤ) → ℤ) :=
  ∃ U V : List (Finset E), (∀ T ∈ U, Rep ρ B T) ∧ (∀ T ∈ V, Rep ρ B T) ∧
    U.length = V.length ∧ V.length ≤ m ∧ LocalList R U ∧ LocalList R V ∧
    ∀ φ, (U.map (score φ)).sum - (V.map (score φ)).sum = d φ

variable {m k : ℕ} {d f : (E → ℤ) → ℤ}

omit [Fintype E] in
theorem Trade.change (a : Trade ρ B R m d) (le : m ≤ k) (eq : ∀ φ, d φ = f φ) :
    Trade ρ B R k f := by
  obtain ⟨U,V,u,v,s,t,l,r',r⟩ := a
  exact ⟨U,V,u,v,s,t.trans le,l,r',fun φ => (r φ).trans (eq φ)⟩

omit [Fintype E] in
theorem Trade.plus (a : Trade ρ B R m d) (b : Trade ρ B R k f) :
    Trade ρ B R (m+k) (fun φ => d φ + f φ) := by
  obtain ⟨U,V,u,v,s,t,l,r',r⟩ := a
  obtain ⟨W,Z,w,z,p,q,l',r'',g⟩ := b
  refine ⟨U++W,V++Z,?_,?_,by simp [s,p],by simp only [List.length_append]; omega,l.append l',r'.append r'',?_⟩
  · intro T h
    exact (List.mem_append.mp h).elim (u T) (w T)
  · intro T h
    exact (List.mem_append.mp h).elim (v T) (z T)
  · intro φ
    simp only [List.map_append,List.sum_append,← r,← g]
    ring

omit [Fintype E] in
theorem Trade.neg (a : Trade ρ B R m d) : Trade ρ B R m (fun φ => - d φ) := by
  obtain ⟨U,V,u,v,s,t,l,r',r⟩ := a
  exact ⟨V,U,v,u,s.symm,s.trans_le t,r',l,fun φ => by simp only [← r]; ring⟩

theorem twoTrade (h : Square ρ B) (hr : Rep ρ B R)
    {i j : Fin n} {a b x y : E}
    (ha : a ∈ R) (hb : b ∈ R) (ai : a ∈ B i) (bj : b ∈ B j)
    (xi : x ∈ B i) (yj : y ∈ B j)
    (hx : ρ (insert x (R.erase b)) = n) (hy : ρ (insert y (R.erase a)) = n) :
    Trade ρ B R 2 (fun φ => (φ x - φ a) + (φ y - φ b)) := by
  have ex : ∃ U V : Finset E, Rep ρ B U ∧ Rep ρ B V ∧ ∀ φ : E → ℤ,
      score φ U + score φ V - 2 * score φ R = (φ x - φ b) + (φ y - φ a) := by
    by_cases eq : i = j
    · subst j
      have e := Hits.unique hr.one ha ai hb bj
      subst b
      obtain ⟨u,du⟩ := switch h hr.one ha ai xi
      obtain ⟨v,dv⟩ := switch h hr.one ha ai yj
      exact ⟨_,_,h.rep u hx,h.rep v hy,fun φ => by linarith [du φ,dv φ]⟩
    exact pair h hr eq ha hb ai bj xi yj hx hy
  obtain ⟨U,V,u,v,p⟩ := ex
  refine ⟨[U,V],[R,R],?_,?_,rfl,le_rfl,?_,?_,?_⟩
  · simp [u,v]
  · simp [hr]
  · intro φ low high
    simp
    linarith [p φ,low x,low y,high a,high b]
  · intro φ _ _; simp; linarith
  · intro φ; simp; linarith [p φ]

theorem commonSlot (h : Square ρ B) (hr : Rep ρ B R)
    {i : Fin n} {x y b : E} (xi : x ∈ B i) (yi : y ∈ B i)
    (hx : b ∈ partners ρ R x) (hy : b ∈ partners ρ R y) :
    Trade ρ B R 4 (fun φ => φ x - φ y) := by
  obtain ⟨r,w,ri,_,ex⟩ := index h hr
  obtain ⟨j,hj⟩ := r.surjective ⟨b,(mem_filter.mp hx).1⟩
  have eq : (r j).val = b := congrArg Subtype.val hj
  have size : R.card = n := by simpa using (Fintype.card_congr r).symm
  have g (z : E) (zi : z ∈ B i) (hz : b ∈ partners ρ R z) :=
    twoTrade h hr (r i).property (r j).property (ri i) (ri j) zi (w j i).property
      (by rw [eq,← size]; exact (mem_filter.mp hz).2) (ex j i)
  exact ((g x xi hx).plus (g y yi hy).neg).change (by decide) (by intro φ; ring)


/-- Change an entry within its row to escape H, paying four trades for
each new slot. Only the slots of the reference missing from H count. -/
theorem escape (h : Square ρ B) (hr : Rep ρ B R)
    {i : Fin n} {y p : E} (yi : y ∈ B i) (hit : p ∈ partners ρ R y)
    (H : Finset E) (out : ρ (insert p H) > ρ H)
    (b : ℕ) (few : (R \ H).card ≤ b) :
    ∃ z ∈ B i, ρ (insert z H) > ρ H ∧ Trade ρ B R (4*b) (fun φ => φ z - φ y) := by
  let rec aux (X : Finset E) (sub : X ⊆ R) (dis : Disjoint X H) (mem : p ∈ X)
      (reach : ∀ x ∈ X, ∃ w ∈ B i, x ∈ partners ρ R w ∧
        Trade ρ B R (4*(X.card-1)) (fun φ => φ w - φ y)) :
      ∃ z ∈ B i, ρ (insert z H) > ρ H ∧ Trade ρ B R (4*b) (fun φ => φ z - φ y) := by
    obtain ⟨z,zi,⟨x,hx,edge⟩,next⟩ := expand h hr i H X sub dis mem out
    obtain ⟨w,wi,link,path⟩ := reach x hx
    have pos := card_pos.mpr (show X.Nonempty from ⟨p,mem⟩)
    have total : X.card ≤ b := (card_le_card (show X ⊆ R \ H from fun a ha =>
      mem_sdiff.mpr ⟨sub ha,fun bad => disjoint_left.mp dis ha bad⟩)).trans few
    have move : Trade ρ B R (4*X.card) (fun φ => φ z - φ y) :=
      ((commonSlot h hr zi wi edge link).plus path).change (by omega) (by intro φ; ring)
    rcases next with done | ⟨u,hu,fresh,free⟩
    · exact ⟨z,zi,done,move.change (by omega) (by intro; rfl)⟩
    have length := card_insert_of_notMem fresh
    have d : Disjoint (insert u X) H := by simp [free,dis]
    apply aux (insert u X) (insert_subset (mem_filter.mp hu).1 sub) d (mem_insert_of_mem mem)
    intro v hv
    rw [length,Nat.add_sub_cancel]
    rcases mem_insert.mp hv with rfl|old
    · exact ⟨z,zi,hu,move⟩
    obtain ⟨w',wi',link',path'⟩ := reach v old
    exact ⟨w',wi',link',path'.change (by omega) (by intro; rfl)⟩
  termination_by b-X.card
  decreasing_by
    have cap : (insert u X).card ≤ b := (card_le_card (show insert u X ⊆ R \ H from
      insert_subset (mem_sdiff.mpr ⟨(mem_filter.mp hu).1,free⟩) (fun a ha =>
        mem_sdiff.mpr ⟨sub ha,fun bad => disjoint_left.mp dis ha bad⟩))).trans few
    omega
  have free : p ∉ H := fun m => by rw [insert_eq_of_mem m] at out; omega
  apply aux {p} (singleton_subset_iff.mpr (mem_filter.mp hit).1) (by simp [free]) (mem_singleton_self _)
  intro x hx
  rw [mem_singleton.mp hx]
  exact ⟨y,yi,hit,[],[],by simp,by simp,rfl,Nat.zero_le _,by simp [LocalList],by simp [LocalList],by simp⟩

end Repetition
