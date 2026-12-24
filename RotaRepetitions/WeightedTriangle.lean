module
public import RotaRepetitions.Voucher

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}


omit [Fintype E] in
theorem val_full {w : E → ℝ} {H : Finset E} {x : E}
    (law : RankLaw ρ) (small : H.card < n) (full : ρ (insert x H) = n) :
    val w (insert x H) = w x + val w H := by
  have fresh : x ∉ H := by
    intro m
    rw [insert_eq_of_mem m] at full
    exact small.not_ge (full.symm.trans_le (law.bound H))
  exact sum_insert fresh

theorem Optimal.three {w : E → ℝ} (opt : Optimal ρ B R w) {δ : ℝ} (d0 : 0 ≤ δ)
    {i j k : Fin n} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    {a b c x y z : E}
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (ai : a ∈ B i) (bj : b ∈ B j) (ck : c ∈ B k)
    (xi : x ∈ B i) (yj : y ∈ B j) (zk : z ∈ B k)
    (hx : b ∈ partners ρ R x) (hy : c ∈ partners ρ R y) (hz : a ∈ partners ρ R z)
    (px : w x ≤ w b + δ) (py : w y ≤ w c + δ) (pz : w z ≤ w a + δ)
    (dj : val w (B j) - val w R ≤ δ) (dk : val w (B k) - val w R ≤ δ)
    (sy : Supply ρ B R w {a,b,c} b δ) (sz : Supply ρ B R w {a,b,c} c δ) :
    Voucher ρ B R w 25 (201*δ) (fun φ => (φ x - φ a) + (φ y - φ b) + (φ z - φ c)) := by
  have h := opt.square
  have hr := opt.rainbow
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
      (full : ρ (insert p H) = n) {r : Fin n} {u v : E} (mem : u ∈ B r)
      (hit : p ∈ partners ρ R u) (vr : v ∈ B r) (rv : v ∈ R)
      (supply : Supply ρ B R w {a,b,c} v δ) (d : val w (B r) - val w R ≤ δ)
      (fee : w u ≤ w p + δ) (α : ℝ) (ap : 0 ≤ α)
      (initial : val w (insert p H) ≤ val w R + α) :
      ∃ z ∈ B r, ρ (insert z H) = n ∧ val w (insert z H) ≤ val w R + α + 4*δ ∧
        Voucher ρ B R w 12 (12*((α + δ)+4*δ)) (fun φ => φ z - φ u) := by
    have upper := h.law.bound H
    have bar := rank_union_le h.law {p} H
    rw [singleton_union,full] at bar
    have one := h.law.bound {p}
    rw [card_singleton] at one
    have inc : R \ H ⊆ ({a,b,c} : Finset E) := by
      intro e he
      obtain ⟨r,m⟩ := mem_sdiff.mp he
      by_contra bad
      apply m
      apply sub
      simp only [A,mem_erase]
      simp only [mem_insert,mem_singleton,not_or] at bad
      exact ⟨bad.2.2,bad.2.1,bad.1,r⟩
    have few : ({a,b,c} : Finset E).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp : ({c} : Finset E).card + 1 ≤ 2)) 1)
    rw [val_full h.law low full] at initial
    have start : w u ≤ val w R - val w H + (α + δ) := by linarith
    obtain ⟨z,zr,more,bound,cost⟩ := opt.escape vr rv mem hit supply H low (by omega)
      (by omega) inc few d0 (add_nonneg ap d0) d start
    have lim := (h.law.mono (subset_univ (insert z H))).trans_eq h.full
    have done : ρ (insert z H) = n := by omega
    refine ⟨z,zr,done,?_,cost⟩
    rw [val_full h.law low done]
    linarith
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
  have charge : val w (insert c (insert x (insert a A))) ≤ val w R + δ := by
    have eq : insert c (insert a A) = R.erase b := by
      ext u
      simp only [A,mem_insert,mem_erase]
      by_cases ua : u = a
      · subst u; simp [ha,ab]
      by_cases uc : u = c
      · subst u; simp [hc,bc.symm]
      simp [ua,uc]
    rw [insert_comm c x,eq] at full ⊢
    rw [val_full h.law ((card_erase_lt_of_mem hb).trans_eq size) full]
    unfold val
    linarith [add_sum_erase R w hb]
  obtain ⟨s,sj,full',bd,dy⟩ := step c _ ((subset_insert a A).trans (subset_insert x _))
    (low x a) full yj hy bj hb sy dj py δ d0 charge
  rw [insert_comm x a,insert_comm s a] at full' bd
  obtain ⟨t,tk,fin,cost,dz⟩ := step a _ ((subset_insert x A).trans (subset_insert s _))
    (low s x) full' zk hz ck hc sz dk pz (δ+4*δ) (by positivity) (by linarith)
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
  have one : Voucher ρ B R w 1 (9*δ) (fun φ => (φ x - φ a) + (φ s - φ b) + (φ t - φ c)) := by
    refine ⟨[insert t ((insert s ((insert x (R.erase a)).erase b)).erase c)],[R],?_,by simp [hr],rfl,le_rfl,?_,?_,?_,?_⟩
    · simpa using final
    · intro φ low high
      simp
      linarith [dx φ,ds φ,dt φ,low x,low s,low t,high a,high b,high c]
    · intro φ _ _; simp
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fee,add_zero,sub_self]
      rw [erase_insert_of_ne (diff ij xi bj),erase_insert_of_ne (diff jk sj ck),
        erase_insert_of_ne (diff ik xi ck)]
      linarith
    · intro φ; simp; linarith [dx φ,ds φ,dt φ]
  exact ((one.plus dy.neg).plus dz.neg).change (by decide) (by linarith) (by intro φ; ring)


end Repetition.Price
