module
public import RotaRepetitions.ShortTrades

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}


theorem repSize (h : Square ρ B) (hr : Rep ρ B R) : R.card = n := by
  rw [← h.sep.sum_inter hr.sub]
  simp [inter_comm R,hr.one]

theorem threeTrade (h : Square ρ B) (hr : Rep ρ B R)
    {i j k : Fin n} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    {a b c x y z : E}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (ai : a ∈ B i) (bj : b ∈ B j) (ck : c ∈ B k)
    (xi : x ∈ B i) (yj : y ∈ B j) (zk : z ∈ B k)
    (hx : b ∈ partners ρ R x) (hy : c ∈ partners ρ R y) (hz : a ∈ partners ρ R z) :
    Trade ρ B R 25 (fun φ => (φ x - φ a) + (φ y - φ b) + (φ z - φ c)) := by
  have size := repSize h hr
  have diff {i j : Fin n} {a b : E} (ne : i ≠ j) (u : a ∈ B i) (v : b ∈ B j) : a ≠ b :=
    fun e => disjoint_left.mp (h.sep i j ne) u (e.symm ▸ v)
  have ab := diff ij ai bj
  have ac := diff ik ai ck
  have bc := diff jk bj ck
  let A := ((R.erase a).erase b).erase c
  have m1 := card_erase_add_one ha
  have m2 := card_erase_add_one (mem_erase.mpr ⟨ab.symm,hb⟩ : b ∈ R.erase a)
  have m3 : A.card + 1 = ((R.erase a).erase b).card := card_erase_add_one
    (mem_erase.mpr ⟨bc.symm,mem_erase.mpr ⟨ac.symm,hc⟩⟩)
  have cap : A.card + 3 = n := by omega
  have step (p : E) (H : Finset E) (sub : A ⊆ H) (low : H.card < n)
      (full : ρ (insert p H) = n) {r : Fin n} {u : E} (mem : u ∈ B r) (hit : p ∈ partners ρ R u) :
      ∃ v ∈ B r, ρ (insert v H) = n ∧ Trade ρ B R 12 (fun φ => φ v - φ u) := by
    have upper := h.law.bound H
    have few : (R \ H).card ≤ 3 := by
      have ar : A ⊆ R := (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
      have := card_sdiff_add_card_eq_card ar
      exact (card_le_card (show R \ H ⊆ R \ A from sdiff_subset_sdiff Subset.rfl sub)).trans (by omega)
    obtain ⟨v,vr,more,t⟩ := escape h hr mem hit H (by omega) 3 few
    have lim := (h.law.mono (subset_univ (insert v H))).trans_eq h.full
    have bar := rank_union_le h.law {p} H
    rw [singleton_union,full] at bar
    have one := h.law.bound {p}
    rw [card_singleton] at one
    exact ⟨v,vr,by omega,t⟩
  have full : ρ (insert c (insert x (insert a A))) = n := by
    have eq : insert c (insert a A) = R.erase b := by
      ext w
      simp only [A,mem_insert,mem_erase]
      by_cases wa : w = a
      · subst w; simp [ha,ab]
      by_cases wc : w = c
      · subst w; simp [hc,bc.symm]
      simp [wa,wc]
    rw [insert_comm c x,eq]
    exact (mem_filter.mp hx).2.trans size
  have low (u v : E) : (insert u (insert v A)).card < n := by
    have := card_insert_le u (insert v A)
    have := card_insert_le v A
    omega
  obtain ⟨s,sj,full',dy⟩ := step c _ ((subset_insert a A).trans (subset_insert x _)) (low x a) full yj hy
  rw [insert_comm x a,insert_comm s a] at full'
  obtain ⟨t,tk,fin,dz⟩ := step a _ ((subset_insert x A).trans (subset_insert s _)) (low s x) full' zk hz
  obtain ⟨tx,dx⟩ := switch h hr.one ha ai xi
  obtain ⟨ts,ds⟩ := switch h tx
    (mem_insert_of_mem (mem_erase.mpr ⟨ab.symm,hb⟩) : b ∈ insert x (R.erase a)) bj sj
  have cm : c ∈ insert s ((insert x (R.erase a)).erase b) :=
    mem_insert_of_mem (mem_erase.mpr ⟨bc.symm,mem_insert_of_mem (mem_erase.mpr ⟨ac.symm,hc⟩)⟩)
  obtain ⟨tt,dt⟩ := switch h ts cm ck tk
  have final := h.rep tt (by
    rw [erase_insert_of_ne (diff ij xi bj),erase_insert_of_ne (diff jk sj ck),
      erase_insert_of_ne (diff ik xi ck)]
    exact fin)
  have one : Trade ρ B R 1 (fun φ => (φ x - φ a) + (φ s - φ b) + (φ t - φ c)) := by
    refine ⟨[insert t ((insert s ((insert x (R.erase a)).erase b)).erase c)],[R],?_,by simp [hr],rfl,le_rfl,?_,?_,?_⟩
    · simpa using final
    · intro φ low high
      simp
      linarith [dx φ,ds φ,dt φ,low x,low s,low t,high a,high b,high c]
    · intro φ _ _; simp
    · intro φ; simp; linarith [dx φ,ds φ,dt φ]
  exact ((one.plus dy.neg).plus dz.neg).change (by decide) (by intro φ; ring)


/-- A single system of prices, one for each reference slot, corrects
every supported edge. No integrality assumption on the input matroid. -/
theorem slotPrices (h : Square ρ B) (hr : Rep ρ B R) (p : Fin n) :
    ∃ (a : Fin n ≃ ↥R) (v : Fin n → (E → ℤ) → ℤ),
      (∀ i, (a i).val ∈ B i) ∧
      ∀ i j (x : E), x ∈ B i → (a j).val ∈ partners ρ R x →
        Trade ρ B R 27 (fun φ => φ x - φ (a i).val + v j φ - v i φ) := by
  obtain ⟨a,w,ai,diag,ex⟩ := index h hr
  let v := fun (i : Fin n) (φ : E → ℤ) => φ (w i p).val - φ (a i).val
  have vp (φ : E → ℤ) : v p φ = 0 := by simp [v,diag]
  have e (i j : Fin n) : (a j).val ∈ partners ρ R (w i j).val :=
    mem_filter.mpr ⟨(a j).property,(ex i j).trans (repSize h hr).symm⟩
  refine ⟨a,v,ai,?_⟩
  intro i j x xi target
  by_cases ij : i = j
  · subst j
    have base : (a i).val ∈ partners ρ R (a i).val := by simpa [diag] using e i i
    exact (commonSlot h hr xi (ai i) target base).change (by decide) (by intro φ; ring)
  by_cases jp : j = p
  · subst j
    apply (commonSlot h hr xi (w i p).property target (e i p)).change (by decide)
    intro φ; rw [vp]; unfold v; ring
  by_cases ip : i = p
  · subst i
    apply (twoTrade h hr (a p).property (a j).property (ai p) (ai j) xi (w j p).property
      ((mem_filter.mp target).2.trans (repSize h hr)) (ex j p)).change (by decide)
    intro φ; rw [vp]; unfold v; ring
  have t := threeTrade h hr ij jp ip (a i).property (a j).property (a p).property
    (ai i) (ai j) (ai p) xi (w j p).property (w p i).property target (e j p) (e p i)
  have u := twoTrade h hr (a i).property (a p).property (ai i) (ai p)
    (w i p).property (w p i).property (ex i p) (ex p i)
  exact (t.plus u.neg).change (by decide) (by intro φ; unfold v; ring)

end Repetition
