module
public import RotaRepetitions.CheapEscape
public import RotaRepetitions.Stock

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E} {w : E → ℝ}

def fee (w : E → ℝ) (R T : Finset E) : ℝ := val w T - val w R

def Voucher (ρ : Finset E → ℕ) (B : Fin n → Finset E) (R : Finset E)
    (w : E → ℝ) (m : ℕ) (c : ℝ) (d : (E → ℤ) → ℤ) : Prop :=
  ∃ U V : List (Finset E), (∀ T ∈ U, Rep ρ B T) ∧ (∀ T ∈ V, Rep ρ B T) ∧
    U.length = V.length ∧ V.length ≤ m ∧ LocalList R U ∧ LocalList R V ∧
    (U.map (fee w R)).sum + (V.map (fee w R)).sum ≤ c ∧
    ∀ φ, (U.map (score φ)).sum - (V.map (score φ)).sum = d φ

variable {m k : ℕ} {d f : (E → ℤ) → ℤ} {c t : ℝ}

omit [Fintype E] in
theorem Voucher.change (a : Voucher ρ B R w m c d)
    (le : m ≤ k) (bd : c ≤ t) (eq : ∀ φ, d φ = f φ) : Voucher ρ B R w k t f := by
  obtain ⟨U,V,u,v,s,z,h,g,l,e⟩ := a
  exact ⟨U,V,u,v,s,z.trans le,h,g,l.trans bd,fun φ => (e φ).trans (eq φ)⟩

omit [Fintype E] in
theorem Voucher.plus (a : Voucher ρ B R w m c d) (b : Voucher ρ B R w k t f) :
    Voucher ρ B R w (m+k) (c+t) (fun φ => d φ + f φ) := by
  obtain ⟨U,V,u,v,s,z,h,g,l,e⟩ := a
  obtain ⟨U',V',u',v',s',z',h',g',l',e'⟩ := b
  refine ⟨U++U',V++V',?_,?_,by simp [s,s'],by simp only [List.length_append]; omega,
    h.append h',g.append g',?_,?_⟩
  · intro T a; exact (List.mem_append.mp a).elim (u T) (u' T)
  · intro T a; exact (List.mem_append.mp a).elim (v T) (v' T)
  · simp only [List.map_append,List.sum_append]; linarith
  · intro φ; simp only [List.map_append,List.sum_append,← e,← e']; ring

omit [Fintype E] in
theorem Voucher.neg (a : Voucher ρ B R w m c d) :
    Voucher ρ B R w m c (fun φ => - d φ) := by
  obtain ⟨U,V,u,v,s,z,h,g,l,e⟩ := a
  exact ⟨V,U,v,u,s.symm,s.trans_le z,g,h,by rwa [add_comm],fun φ => by simp only [← e]; ring⟩

theorem val_sum (w : E → ℝ) (T : Finset E) :
    val w T = ∑ x, w x * (score (atPoint x) T : ℝ) := by
  simp [val,pointScore,occurs,mul_ite]

theorem at_sum (w : E → ℝ) (x : E) : ∑ e, w e * (atPoint e x : ℝ) = w x := by
  simp [atPoint,mul_ite]

variable (h : Optimal ρ B R w)
include h

theorem Optimal.two {i j : Fin n} {a b x y : E}
    (ha : a ∈ R) (hb : b ∈ R) (ai : a ∈ B i) (bj : b ∈ B j)
    (xi : x ∈ B i) (yj : y ∈ B j)
    (hx : b ∈ partners ρ R x) (hy : a ∈ partners ρ R y) :
    Voucher ρ B R w 2 ((w x-w b)+(w y-w a)) (fun φ => (φ x-φ a)+(φ y-φ b)) := by
  have size := repSize h.square h.rainbow
  have fx := (mem_filter.mp hx).2.trans size
  have fy := (mem_filter.mp hy).2.trans size
  have ex : ∃ U V : Finset E, Rep ρ B U ∧ Rep ρ B V ∧ ∀ φ : E → ℤ,
      score φ U + score φ V - 2 * score φ R = (φ x - φ b) + (φ y - φ a) := by
    by_cases eq : i = j
    · subst j
      have e := Hits.unique h.rainbow.one ha ai hb bj
      subst b
      obtain ⟨u,du⟩ := switch h.square h.rainbow.one ha ai xi
      obtain ⟨v,dv⟩ := switch h.square h.rainbow.one ha ai yj
      exact ⟨_,_,h.square.rep u fx,h.square.rep v fy,fun φ => by linarith [du φ,dv φ]⟩
    exact pair h.square h.rainbow eq ha hb ai bj xi yj fx fy
  obtain ⟨U,V,u,v,p⟩ := ex
  refine ⟨[U,V],[R,R],?_,?_,rfl,le_rfl,?_,?_,?_,?_⟩
  · simp [u,v]
  · simp [h.rainbow]
  · intro φ lo hi; simp; linarith [p φ,lo x,lo y,hi a,hi b]
  · intro φ _ _; simp; linarith
  · have eq (e : E) := congrArg (fun z : ℤ => w e * (z : ℝ)) (p (atPoint e))
    have all := sum_congr (s₁ := univ) rfl (fun e _ => eq e)
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,mul_sub,mul_add,
      mul_left_comm (w _) 2,sum_add_distrib,sum_sub_distrib,← mul_sum,← val_sum,at_sum] at all
    simp [fee]
    linarith
  · intro φ; simp; linarith [p φ]

/-- Direct all intermediate requests within the active slots of the search. -/
def Supply (ρ : Finset E → ℕ) (B : Fin n → Finset E) (R : Finset E)
    (w : E → ℝ) (S : Finset E) (a : E) (δ : ℝ) :=
  ∀ b ∈ S, ∃ j, b ∈ B j ∧ ∃ y ∈ B j, a ∈ partners ρ R y ∧ w y ≤ w a + δ

theorem Optimal.switchSlot {i : Fin n} {a x y b : E} {δ : ℝ} {S : Finset E}
    (ai : a ∈ B i) (ha : a ∈ R) (xi : x ∈ B i) (yi : y ∈ B i)
    (hx : b ∈ partners ρ R x) (hy : b ∈ partners ρ R y)
    (supply : Supply ρ B R w S a δ) (mem : b ∈ S) :
    Voucher ρ B R w 4 ((w x - w b) + (w y - w b) + 2*δ) (fun φ => φ x - φ y) := by
  obtain ⟨j,bj,z,zj,hit,price⟩ := supply b mem
  have one := h.two ha (mem_filter.mp hx).1 ai bj xi zj hx hit
  have two := h.two ha (mem_filter.mp hy).1 ai bj yi zj hy hit
  exact (one.plus two.neg).change (by decide) (by linarith) (by intro φ; ring)


omit h in
theorem Optimal.escape (h : Optimal ρ B R w) {i : Fin n} {a y p : E} {δ α : ℝ} {S : Finset E}
    (ai : a ∈ B i) (ha : a ∈ R) (yi : y ∈ B i) (hit : p ∈ partners ρ R y)
    (supply : Supply ρ B R w S a δ)
    (H : Finset E) (small : H.card < n) (rank : ρ H + 1 = n)
    (out : ρ H < ρ (insert p H)) (incl : R \ H ⊆ S) (few : S.card ≤ 3)
    (d0 : 0 ≤ δ) (a0 : 0 ≤ α) (gap : val w (B i) - val w R ≤ δ)
    (start : w y ≤ val w R - val w H + α) :
    ∃ z ∈ B i, ρ (insert z H) > ρ H ∧ w z ≤ val w R - val w H + α + 3*δ ∧
      Voucher ρ B R w 12 (12*(α+4*δ)) (fun φ => φ z - φ y) := by
  let L := val w R - val w H
  let M := 4*(α+4*δ)
  have m0 : 0 ≤ M := by unfold M; positivity
  let rec aux (X : Finset E) (sub : X ⊆ R)
      (active : ∀ x ∈ X, ρ H < ρ (insert x H)) (mem : p ∈ X)
      (reach : ∀ x ∈ X, ∃ u ∈ B i, x ∈ partners ρ R u ∧
        w u ≤ L + α + ((X.card:ℝ)-1)*δ ∧
        Voucher ρ B R w (4*(X.card-1)) (((X.card:ℝ)-1)*M) (fun φ => φ u - φ y)) :
      ∃ z ∈ B i, ρ (insert z H) > ρ H ∧ w z ≤ L + α + 3*δ ∧
        Voucher ρ B R w 12 (12*(α+4*δ)) (fun φ => φ z - φ y) := by
    have subset : X ⊆ S := by
      intro x hx
      apply incl
      refine mem_sdiff.mpr ⟨sub hx,?_⟩
      intro m
      have lt := active x hx
      rw [insert_eq_of_mem m] at lt
      exact lt_irrefl _ lt
    have count := (card_le_card subset).trans few
    have pos := card_pos.mpr (show X.Nonempty from ⟨p,mem⟩)
    have cap : (X.card:ℝ) ≤ 3 := by exact_mod_cast count
    have cost x (hx : x ∈ X) : w x + (val w (B i) - val w R) ≤ L + α + X.card*δ := by
      obtain ⟨u,_,partner,up,_⟩ := reach x hx
      linarith [h.support u x partner]
    obtain ⟨z,zi,bd,⟨x,hx,edge⟩,next⟩ := h.grow i H X sub active mem _ cost
    obtain ⟨u,ui,link,uc,path⟩ := reach x hx
    have low : L ≤ w x := h.above small rank (active x hx)
    have high : w z ≤ L + α + 3*δ := by linarith [mul_le_mul_of_nonneg_right cap d0]
    have move : Voucher ρ B R w (4*X.card) (X.card*M) (fun φ => φ z - φ y) := by
      apply ((h.switchSlot ai ha zi ui edge link supply (subset hx)).plus path).change
        (by omega) _ (by intro φ; ring)
      have lim : (w z - w x) + (w u - w x) + 2*δ ≤ M := by
        unfold M
        linarith [mul_le_mul_of_nonneg_right cap d0]
      linarith
    rcases next with done | ⟨b,bz,fresh,free⟩
    · refine ⟨z,zi,done,high,move.change (by omega) ?_ (fun _ => rfl)⟩
      have := mul_le_mul_of_nonneg_right cap m0
      unfold M at *
      linarith
    have length := card_insert_of_notMem fresh
    have act : ∀ v ∈ insert b X, ρ H < ρ (insert v H) := by
      intro v hv
      rcases mem_insert.mp hv with rfl|old
      · exact free
      exact active v old
    apply aux (insert b X) (insert_subset (mem_filter.mp bz).1 sub) act (mem_insert_of_mem mem)
    intro v hv
    rw [length,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rcases mem_insert.mp hv with rfl|old
    · exact ⟨z,zi,bz,bd,move⟩
    obtain ⟨u',ui',link',uc',path'⟩ := reach v old
    exact ⟨u',ui',link',by linarith,path'.change (by omega) (by linarith) (fun _ => rfl)⟩
  termination_by (R \ H).card-X.card
  decreasing_by
    have inc : insert b X ⊆ R \ H := by
      intro v hv
      have vr := insert_subset (mem_filter.mp bz).1 sub hv
      refine mem_sdiff.mpr ⟨vr,fun vh => ?_⟩
      have := act v hv
      rw [insert_eq_of_mem vh] at this
      exact lt_irrefl _ this
    have := card_le_card inc
    omega
  apply aux {p} (singleton_subset_iff.mpr (mem_filter.mp hit).1) (by simpa using out)
    (mem_singleton_self _)
  intro x hx
  rw [mem_singleton.mp hx]
  exact ⟨y,yi,hit,by simpa [L] using start,[],[],by simp,by simp,rfl,Nat.zero_le _,
    by simp [LocalList],by simp [LocalList],by simp,by simp⟩

end Repetition.Price
