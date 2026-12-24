module
public import RotaRepetitions.FramePrice
public import RotaRepetitions.Assign
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E} {w : E → ℝ}

/-- An adjusted supply has one extra unit in row i and one missing in j.
Concatenation is addition. The zero-imbalance case admits a genuine rainbow
mixture by the rational residual criterion. -/
def offers (ρ : Finset E → ℕ) (B : Fin n → Finset E) (w : E → ℝ) (R : Finset E)
    (i j : Fin n) : Set ℝ :=
  {c | ∃ (D : ℚ) (x : E → ℚ), 0 ≤ D ∧ (∀ e, 0 ≤ x e) ∧
    (∀ k, mass x (B k) = D + (if k = i then 1 else 0) - (if k = j then 1 else 0)) ∧
    (∀ A, mass x A ≤ D * ρ A) ∧
    (∑ e, (x e : ℝ) * w e) - D * (∑ e ∈ R, w e) = c}

omit [DecidableEq E] in
theorem compose {i j k : Fin n} {c d : ℝ} (u : c ∈ offers ρ B w R i j)
    (v : d ∈ offers ρ B w R j k) : c+d ∈ offers ρ B w R i k := by
  obtain ⟨D,x,pos,nn,row,rank,rfl⟩ := u
  obtain ⟨L,y,pl,ny,ry,rk,rfl⟩ := v
  refine ⟨D+L,x+y,add_nonneg pos pl,fun e => add_nonneg (nn e) (ny e),?_,?_,?_⟩
  · intro k
    have eq : mass (x+y) (B k) = mass x (B k) + mass y (B k) := by
      simp [mass,sum_add_distrib]
    rw [eq,row,ry]; ring
  · intro A
    rw [add_mul]
    simpa only [mass,Pi.add_apply,sum_add_distrib] using add_le_add (rank A) (rk A)
  · simp only [Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib]; ring

omit [Fintype E] in
theorem indicatorCast (U : Finset E) (e : E) :
    (indicator U e : ℝ) = if e ∈ U then 1 else 0 := by
  unfold indicator
  split <;> simp

theorem closedOffer (h : Square ρ B) (least : ∀ T, Rep ρ B T →
    (∑ e ∈ R, w e) ≤ ∑ e ∈ T, w e)
    {i : Fin n} {c : ℝ} (u : c ∈ offers ρ B w R i i) : 0 ≤ c := by
  obtain ⟨D,x,pos,nn,row,rank,rfl⟩ := u
  obtain ⟨a,na,len,rep,usage⟩ := remainder h x D pos nn (by simpa using row) rank
  have factor (e) : (x e : ℝ) = ∑ T, (a T : ℝ) * (indicator T e : ℝ) := by
    exact_mod_cast (usage e).symm
  have lower T : (a T : ℝ) * (∑ e ∈ R, w e) ≤ (a T : ℝ) * ∑ e ∈ T, w e := by
    by_cases z : a T = 0
    · simp [z]
    exact mul_le_mul_of_nonneg_left (least T (rep T z)) (by exact_mod_cast na T)
  apply sub_nonneg.mpr
  have total : (D:ℝ) = ∑ T, (a T : ℝ) := by exact_mod_cast len.symm
  rw [total,sum_mul]
  apply (sum_le_sum (s := univ) (fun T _ => lower T)).trans
  simp only [factor,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro T _
  simp [indicatorCast,ite_mul,mul_ite,mul_sum]

theorem offerEdge (h : Square ρ B) (hr : Rep ρ B R)
    {x y : E} {i j : Fin n} (xi : x ∈ B i) (yj : y ∈ B j) (hit : y ∈ partners ρ R x) :
    w x - w y ∈ offers ρ B w R i j := by
  obtain ⟨yr,full⟩ := mem_filter.mp hit
  let U := insert x (R.erase y)
  have fresh : x ∉ R.erase y := by
    intro m
    rw [insert_eq_of_mem m] at full
    exact (card_erase_lt_of_mem yr).not_ge (full.symm.trans_le (h.law.bound _))
  have ind : ρ U = U.card := by
    unfold U; rw [full,card_insert_of_notMem fresh,card_erase_add_one yr]
  refine ⟨1,indicator U,by norm_num,fun e => by unfold indicator; split <;> norm_num,?_,?_,?_⟩
  · intro k
    have one (z : E) (l) (m : z ∈ B l) : (if z ∈ B k then (1:ℚ) else 0) =
        if k = l then 1 else 0 := by
      by_cases e : k = l
      · simp [e,m]
      simp [e,disjoint_right.mp (h.sep k l e) m]
    have exchange (A : Finset E) (z) (off : z ∉ A) :
        ((B k ∩ insert z A).card : ℚ) = (B k ∩ A).card + (if z ∈ B k then 1 else 0) := by
      by_cases mem : z ∈ B k
      · rw [inter_insert_of_mem mem,card_insert_of_notMem (by simp [off])]
        simp [mem]
      simp [inter_insert_of_notMem mem,mem]
    have ref := exchange (R.erase y) y (notMem_erase y R)
    rw [insert_erase yr,hr.one,Nat.cast_one,one y j yj] at ref
    rw [mass_indicator,exchange _ _ fresh,one x i xi]
    linarith
  · intro A
    rw [mass_indicator,one_mul]
    exact Nat.cast_le.mpr ((indep_subset h.law ind inter_subset_right).symm.trans_le
      (h.law.mono inter_subset_left))
  · have eq : ∑ e ∈ U, w e = w x + ∑ e ∈ R.erase y, w e := sum_insert fresh
    have orig := add_sum_erase R w yr
    have left : (∑ e, (indicator U e : ℝ) * w e) = ∑ e ∈ U, w e := by
      simp [indicatorCast,ite_mul]
    rw [left,eq,Rat.cast_one,one_mul]
    linarith


/-- Row potentials from infima of imbalance costs, with no duality axiom. -/
theorem potentials (h : Square ρ B) (p : Fin n) (hr : Rep ρ B R)
    (least : ∀ T, Rep ρ B T → (∑ e ∈ R, w e) ≤ ∑ e ∈ T, w e) :
    ∃ v : Fin n → ℝ, ∀ i j x y, x ∈ B i → y ∈ B j → y ∈ partners ρ R x →
      w x - v i ≥ w y - v j := by
  obtain ⟨a,F,ai,_,full⟩ := index h hr
  have nonempty (i j) : (offers ρ B w R i j).Nonempty := by
    have hit : (a j).val ∈ partners ρ R (F i j).val :=
      mem_filter.mpr ⟨(a j).property,(full i j).trans (repSize h hr).symm⟩
    exact ⟨_,offerEdge h hr (F i j).property (ai j) hit⟩
  have bounded (i) : BddBelow (offers ρ B w R i p) := by
    obtain ⟨x,hx⟩ := nonempty p i
    refine ⟨-x,fun y hy => ?_⟩
    linarith [closedOffer h least (compose hx hy)]
  let v i := sInf (offers ρ B w R i p)
  refine ⟨v,fun i j x y xi yj hit => ?_⟩
  have bd : v i - (w x - w y) ≤ v j := by
    apply le_csInf (nonempty j p)
    intro d hd
    have low : v i ≤ (w x - w y) + d :=
      csInf_le (bounded i) (compose (offerEdge h hr xi yj hit) hd)
    linarith
  linarith

def val (w : E → ℝ) (T : Finset E) := ∑ e ∈ T, w e

theorem minimize (h : Square ρ B) (p : Fin n) (b : Finset E → ℝ) (aff : Aff b) :
    ∃ (R : Finset E) (w : E → ℝ), Rep ρ B R ∧
      (∀ T, Rep ρ B T → b T = b R + (val w T - val w R)) ∧
      (∀ x y, y ∈ partners ρ R x → w x ≥ w y) ∧
      (∑ i, (val w (B i) - val w R)) = (∑ i, b (B i)) - n*b R := by
  classical
  obtain ⟨U,hu,_⟩ := spareReference h p
  let S := univ.filter fun T => Rep ρ B T
  obtain ⟨R,m,minimal⟩ := exists_min_image S b ⟨U,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hr : Rep ρ B R := (mem_filter.mp m).2
  obtain ⟨c,w,eq⟩ := aff
  have least (T) (ht : Rep ρ B T) : (∑ e ∈ R, w e) ≤ ∑ e ∈ T, w e := by
    have le := minimal T (mem_filter.mpr ⟨mem_univ _,ht⟩)
    rwa [eq,eq,add_le_add_iff_left] at le
  obtain ⟨v,cheap⟩ := potentials h p hr least
  have row (x : E) : ∃ i, x ∈ B i := by
    obtain ⟨i,_,j⟩ := mem_biUnion.mp (show x ∈ univ.biUnion B by rw [h.cover]; simp)
    exact ⟨i,j⟩
  choose g hg using row
  have unique (x i) (hi : x ∈ B i) : g x = i := by
    by_contra ne
    exact disjoint_left.mp (h.sep _ _ ne) (hg x) hi
  let u x := w x - v (g x)
  have readout T (ht : Rep ρ B T) : val u T = b T - c - ∑ i, v i := by
    rw [eq,add_sub_cancel_left]
    unfold val u
    rw [sum_sub_distrib]
    congr 1
    obtain ⟨a,_,mem,_,_⟩ := index h ht
    rw [← sum_attach T (fun x => v (g x))]
    change (∑ x : ↥T, v (g x.val)) = _
    rw [← Equiv.sum_comp a (fun x => v (g x.val))]
    exact sum_congr rfl fun i _ => congrArg v (unique _ i (mem i))
  refine ⟨R,u,hr,?_,?_,?_⟩
  · intro T ht
    rw [readout T ht,readout R hr]
    ring
  · intro x y partner
    exact cheap _ _ x y (hg x) (hg y) partner
  have cost (i) : val u (B i) = b (B i) - c - n*v i := by
    rw [eq,add_sub_cancel_left]
    unfold val u
    rw [sum_sub_distrib]
    have sum : ∑ x ∈ B i, v (g x) = n*v i := by
      rw [sum_congr rfl (fun x hx => congrArg v (unique x i hx)),sum_const,h.size,nsmul_eq_mul]
    rw [sum]
  simp only [cost,readout R hr,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum]
  ring


theorem ordinary (h : Square ρ B) (hr : Rep ρ B R)
    (support : ∀ x y, y ∈ partners ρ R x → w x ≥ w y)
    {T : Finset E} (ind : ρ T = T.card) (sz : T.card = n) :
    val w R ≤ val w T := by
  have size := repSize h hr
  obtain ⟨e,he⟩ := exchange h.law ind hr.indep (sz.trans size.symm)
    (fun U => (h.law.mono (subset_univ U)).trans_eq (h.full.trans size.symm))
  unfold val
  rw [← sum_attach R w,← sum_attach T w]
  change (∑ x : ↥R, w x.val) ≤ ∑ x : ↥T, w x.val
  rw [← Equiv.sum_comp e (fun x => w x.val)]
  exact sum_le_sum fun x _ => support _ _ (mem_filter.mpr ⟨(e x).property,he x⟩)

/-- For any normalized mix of residual tests, choose a reference with
simultaneous slack control and adjust the costs by row potentials. -/
theorem adjusted (h : Square ρ B) (p : Fin n) (b : Finset E → ℝ)
    (aff : Aff b) (nonneg : ∀ T, Rep ρ B T → 0 ≤ b T)
    (cost : ∑ i, b (B i) ≤ 1) :
    ∃ (R : Finset E) (w : E → ℝ), Rep ρ B R ∧
      (∀ T, Rep ρ B T → b T ≤ 3/(n:ℝ) + (val w T - val w R)) ∧
      (∀ x y, y ∈ partners ρ R x → w x ≥ w y) ∧
      (∑ i, (val w (B i) - val w R)) ≤ 3 ∧
      ∀ A : Finset E, A.card < n * ρ A → ρ A ≤ (A ∩ R).card + 5*(n*ρ A-A.card) := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.isLt
  obtain ⟨g,ag,cg,pg⟩ := simultaneous h hn
  let f T := b T + g T
  have af : Aff f := by
    obtain ⟨c,u,ub⟩ := aff
    obtain ⟨d,v,vg⟩ := ag
    refine ⟨c+d,fun e => u e + v e,?_⟩
    intro T
    unfold f
    rw [ub,vg,sum_add_distrib]
    ring
  obtain ⟨R,w,hr,result,support,eq⟩ := minimize h p f af
  have bound : ∑ i, f (B i) ≤ 3 := by
    unfold f; rw [sum_add_distrib]; linarith
  have bottom : 0 ≤ ∑ i, (val w (B i) - val w R) := by
    apply sum_nonneg
    intro i _
    exact sub_nonneg.mpr (ordinary h hr support ((h.base i).trans (h.size i).symm) (h.size i))
  have cap : (n:ℝ)*f R ≤ 3 := by linarith
  have low : g R ≤ f R := le_add_of_nonneg_left (nonneg R hr)
  have hi : 0 ≤ f R := (pg R hr.indep).1.trans low
  refine ⟨R,w,hr,?_,support,?_,?_⟩
  · intro T ht
    have left : b T ≤ f T := le_add_of_nonneg_right (pg T ht.indep).1
    rw [result T ht] at left
    have bnd : f R ≤ 3/(n:ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact cap)
    linarith
  · rw [eq]
    exact (sub_le_self _ (by positivity)).trans bound
  intro A strict
  have t := (pg R hr.indep).2 A strict
  have gp : (n:ℝ)*g R ≤ 3 := (mul_le_mul_of_nonneg_left low (by positivity)).trans cap
  have pos : 0 ≤ (n:ℝ)*ρ A - A.card := sub_nonneg.mpr (by exact_mod_cast strict.le)
  have hi' := t.trans (mul_le_mul_of_nonneg_left
    (show (2:ℝ) + n * g R ≤ 5 by linarith) pos)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub strict.le,Nat.cast_mul]
  norm_num
  linarith

theorem anchor (h : Square ρ B) (hr : Rep ρ B R)
    (support : ∀ x y, y ∈ partners ρ R x → w x ≥ w y) (hn : 0 < n)
    {T : Finset E} (ht : Rep ρ B T)
    (cheap : ∀ A, A.card + ρ A ≤ n * ρ A + (A ∩ T).card) :
    val w T - val w R ≤ ∑ i, (val w (B i) - val w R) := by
  let y (e : E) : ℕ := if e ∈ T then 0 else 1
  have count (A) : (∑ e ∈ A, y e) + (A ∩ T).card = A.card := by
    have eq : (A ∩ T).card = ∑ e ∈ A, (if e ∈ T then 1 else 0 : ℕ) := by simp
    rw [eq,← sum_add_distrib]
    simpa using sum_congr (s₁ := A) rfl (fun e _ =>
      show y e + (if e ∈ T then 1 else 0) = 1 by unfold y; split <;> simp)
  have rows (i) : ∑ e ∈ B i, y e = n-1 := by
    have c := count (B i)
    rw [ht.one i,h.size] at c
    omega
  have rk A : ∑ e ∈ A, y e ≤ (n-1)*ρ A := by
    have c := count A
    have := cheap A
    rw [Nat.sub_mul,one_mul]
    omega
  obtain ⟨a,_,_,_,_⟩ := index h hr
  obtain ⟨f,hf⟩ := assignSlots h hr a y (n-1) rows rk
  have comparison := sum_le_sum (s := univ) (fun q _ => support _ _ (hf q))
  rw [Equiv.sum_comp f (fun z => w (a z.1).val),Fintype.sum_prod_type,
    Fintype.sum_sigma] at comparison
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at comparison
  have orig : ∑ i, w (a i).val = val w R := by
    rw [Equiv.sum_comp a (fun z => w z.val)]
    exact sum_attach R w
  have res : (∑ e, (y e : ℝ) * w e) = (∑ e, w e) - val w T := by
    have eq e : (y e : ℝ) * w e = w e - if e ∈ T then w e else 0 := by
      by_cases mem : e ∈ T <;> simp [y,mem]
    simp [eq,sum_sub_distrib,val]
  have all : ∑ i, val w (B i) = ∑ e, w e := by
    unfold val
    rw [← sum_biUnion (h.sep.pairwise _),h.cover]
  rw [orig,res,Nat.cast_sub hn,Nat.cast_one] at comparison
  rw [sum_sub_distrib,all,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

end Repetition.Price
