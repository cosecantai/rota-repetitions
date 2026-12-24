module
public import RotaRepetitions.Atlas

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E} {w : E → ℝ}

/-- A pair of lists realizing one correction and its two final-row entries. -/
structure Move (E : Type*) where
  src : E
  dst : E
  credit : List (Finset E)
  debit : List (Finset E)

def Move.bill (M : Move E) (b : Finset E → ℝ) :=
  (M.credit.map b).sum + (M.debit.map b).sum

def Safe (ρ : Finset E → ℕ) (n : ℕ) (R : Finset E) :=
  ∀ A : Finset E, A.card < n * ρ A → ρ A ≤ (A ∩ R).card + 5*(n*ρ A-A.card)

def Legal (ρ : Finset E → ℕ) (B : Fin n → Finset E) (h : Fin n) (x a : E)
    (M : Move E) : Prop :=
  M.src ∈ B h ∧ M.dst ∈ B h ∧
  (∀ T ∈ M.credit, Rep ρ B T) ∧ (∀ T ∈ M.debit, Rep ρ B T) ∧
  M.credit.length = M.debit.length ∧ M.debit.length ≤ 108 ∧
  (∃ R, Safe ρ n R ∧ LocalList R M.credit ∧ LocalList R M.debit) ∧
  ∀ φ : E → ℤ, (M.credit.map (score φ)).sum - (M.debit.map (score φ)).sum =
    φ x - φ a - φ M.src + φ M.dst

omit [Fintype E] in
theorem billList {b : Finset E → ℝ} (price : ∀ T, Rep ρ B T → b T ≤ 3/(n:ℝ) + fee w R T)
    (L : List (Finset E)) (valid : ∀ T ∈ L, Rep ρ B T) :
    (L.map b).sum ≤ L.length * (3/(n:ℝ)) + (L.map (fee w R)).sum := by
  induction L with
  | nil => simp
  | cons T L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [price T (valid T (by simp)),ih (fun U m => valid U (by simp [m]))]

namespace Atlas

variable (G : Atlas ρ B R w)

def toll (h p i j : Fin n) (x : E) :=
  G.charge p i j x + G.charge p h j (G.f h j).val

theorem direct (h p i j k : Fin n) (x a : E) (xi : x ∈ B i) (ai : a ∈ B i)
    (hit : (G.r j).val ∈ partners ρ R x) (other : (G.r k).val ∈ partners ρ R a)
    {b : Finset E → ℝ} (price : ∀ T, Rep ρ B T → b T ≤ 3/(n:ℝ) + fee w R T)
    (safe : Safe ρ n R) :
    ∃ M : Move E, Legal ρ B h x a M ∧
      M.bill b ≤ 648/(n:ℝ) + 203*(G.toll h p i j x + G.toll h p i k a) := by
  have single (e : E) (l : Fin n) (ei : e ∈ B i) (pass : (G.r l).val ∈ partners ρ R e) :=
    (G.ticket p i l e ei pass).plus
      (G.ticket p h l _ (G.f h l).property (G.hit h l)).neg
  obtain ⟨U,V,u,v,eq,le,s,t,cost,effect⟩ :=
    (single x j xi hit).plus (single a k ai other).neg
  refine ⟨⟨(G.f h j).val,(G.f h k).val,U,V⟩,⟨(G.f h j).property,(G.f h k).property,
    u,v,eq,le,⟨R,safe,s,t⟩,?_⟩,?_⟩
  · intro φ
    simp only [effect,Atlas.effect]
    ring
  · change (U.map b).sum + (V.map b).sum ≤ _
    have bound : (V.length : ℝ) ≤ 108 := by exact_mod_cast le
    have one := billList price U u
    rw [eq] at one
    unfold toll
    rw [show (648:ℝ)/n = 216*(3/n) by ring]
    linarith [billList price V v,mul_le_mul_of_nonneg_right bound
      (by positivity : (0:ℝ) ≤ 3/n)]

theorem pivot (h : Fin n) (all : ∑ i, G.debt i ≤ 3) :
    ∃ p, (n:ℝ)*(G.gap h p + G.debt p) ≤ 6 := by
  obtain ⟨p,_,min⟩ := exists_min_image univ (fun i => G.gap h i + G.debt i) ⟨h,mem_univ _⟩
  have le := sum_le_sum (s := univ) (fun i hi => min i hi)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,gap_sum] at le
  have cap := single_le_sum (f := G.debt) (fun i _ => G.debt_nonneg i) (mem_univ h)
  exact ⟨p,by linarith⟩

theorem totalToll (h p : Fin n) (all : ∑ i, G.debt i ≤ 3)
    (low : (n:ℝ)*(G.gap h p + G.debt p) ≤ 6) :
    (∑ i, ∑ j, G.toll h p i j (G.f i j).val) ≤ 30*(n:ℝ) := by
  have cap := single_le_sum (f := G.debt) (fun i _ => G.debt_nonneg i) (mem_univ h)
  have bound : ∑ i, G.gap i p ≤ 3 :=
    (sum_le_sum fun i _ => G.gap_le i p).trans all
  have fee i j : G.toll h p i j (G.f i j).val =
      G.gap i j + G.gap i p + 2*G.debt j + G.gap h j + (G.gap h p + G.debt p) + G.debt p := by
    unfold toll charge gap
    ring
  have near : n*G.debt p ≤ (6:ℝ) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (G.gap_nonneg h p)]
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have ge : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt h.isLt
  simp only [fee,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,G.gap_sum]
  linarith [mul_le_mul_of_nonneg_left bound hn,mul_le_mul_of_nonneg_left near hn,
    mul_le_mul_of_nonneg_left low hn,mul_le_mul_of_nonneg_left all hn,
    mul_le_mul_of_nonneg_left (cap.trans all) hn]

theorem anchors (h p : Fin n) (all : ∑ i, G.debt i ≤ 3)
    (low : (n:ℝ)*(G.gap h p + G.debt p) ≤ 6) {T : Finset E}
    (a : Fin n ≃ ↥T) (ht : Rep ρ B T)
    (cheap : ∀ A, A.card + ρ A ≤ n * ρ A + (A ∩ T).card) :
    ∃ s : Fin n ≃ Fin n, (∀ i, (G.r (s i)).val ∈ partners ρ R (a i).val) ∧
      (∑ i, G.toll h p i (s i) (a i).val) ≤ 30 := by
  obtain ⟨f,hf⟩ := exchange G.opt.square.law ht.indep G.opt.rainbow.indep
    ((repSize G.opt.square ht).trans (repSize G.opt.square G.opt.rainbow).symm)
    (fun A => (G.opt.square.law.mono (subset_univ A)).trans_eq
      (G.opt.square.full.trans (repSize G.opt.square G.opt.rainbow).symm))
  let s := (a.trans f).trans G.r.symm
  refine ⟨s,?_,?_⟩
  · intro i
    have hit : (f (a i)).val ∈ partners ρ R (a i).val :=
      mem_filter.mpr ⟨(f _).property,hf _⟩
    simpa [s] using hit
  have cap := single_le_sum (f := G.debt) (fun i _ => G.debt_nonneg i) (mem_univ h)
  have bound : ∑ i, G.gap i p ≤ 3 := (sum_le_sum fun i _ => G.gap_le i p).trans all
  have step := (anchor G.opt.square G.opt.rainbow G.opt.support (Nat.zero_lt_of_lt p.isLt)
    ht cheap).trans all
  have near : n*G.debt p ≤ (6:ℝ) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (G.gap_nonneg h p)]
  have fee i : G.toll h p i (s i) (a i).val = (w (a i).val - w (G.r (s i)).val) +
      G.gap i p + 2*G.debt (s i) + G.gap h (s i) + (G.gap h p + G.debt p) + G.debt p := by
    unfold toll charge gap
    ring
  simp only [fee,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum]
  rw [Equiv.sum_comp s (fun i => w (G.r i).val),readVal,readVal,
    Equiv.sum_comp s G.debt,Equiv.sum_comp s (G.gap h),G.gap_sum]
  linarith

end Atlas

theorem menu (sq : Square ρ B) (h : Fin n)
    {T : Finset E} (a : Fin n ≃ ↥T) (ht : Rep ρ B T) (mem : ∀ i, (a i).val ∈ B i)
    (cheap : ∀ A, A.card + ρ A ≤ n * ρ A + (A ∩ T).card)
    (g : ∀ i, Fin n ≃ ↥(B i)) (b : Finset E → ℝ)
    (aff : Aff b) (nonneg : ∀ T, Rep ρ B T → 0 ≤ b T)
    (cost : ∑ i, b (B i) ≤ 1) :
    ∃ M : Fin n × Fin n → Move E,
      (∀ q, Legal ρ B h (g q.1 q.2).val (a q.1).val (M q)) ∧
      ∑ q, (M q).bill b ≤ 13000*n := by
  obtain ⟨R,w,hr,price,support,all,safe⟩ := adjusted sq h b aff nonneg cost
  obtain ⟨G⟩ := atlas (show Optimal ρ B R w from ⟨sq,hr,support⟩)
  obtain ⟨p,low⟩ := G.pivot h all
  obtain ⟨s,targets,anchorCost⟩ := G.anchors h p all low a ht cheap
  have entryCost := G.totalToll h p all low
  let f (i) := (g i).trans (G.f i).symm
  have image i j : (g i j).val = (G.f i (f i j)).val := by simp [f]
  have hit i j : (G.r (f i j)).val ∈ partners ρ R (g i j).val := by
    rw [image]; exact G.hit _ _
  choose M good bill using fun i j => G.direct h p i (f i j) (s i) (g i j).val (a i).val
    (g i j).property (mem i) (hit i j) (targets i) price safe
  refine ⟨fun q => M q.1 q.2,fun q => good _ _,?_⟩
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => bill i j).trans
  have eq i : (∑ j, G.toll h p i (f i j) (g i j).val) =
      ∑ j, G.toll h p i j (G.f i j).val := by
    simp only [image]
    exact Equiv.sum_comp (f i) (fun j => G.toll h p i j (G.f i j).val)
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h.isLt
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,eq]
  rw [mul_div_cancel₀ _ hn.ne']
  linarith [mul_le_mul_of_nonneg_left anchorCost hn.le]

end Repetition.Price
