module
public import RotaRepetitions.Spare
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition.Price

/-- Select a bounded coordinate system from a finite family padded by a
scaled copy of each coordinate vector. -/
theorem selectTests {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (w : A → I → ℝ) (d : ℝ) (hd : 0 < d)
    (pad : ∀ i, ∃ a, ∀ j, w a j = if j = i then d else 0) :
    ∃ f : I → A, ∀ (a : A) (z : I → ℝ),
      |∑ j, z j * w a j| ≤ ∑ i, |∑ j, z j * w (f i) j| := by
  classical
  choose g hg using pad
  let M (f : I → A) : Matrix I I ℝ := Matrix.of fun j i => w (f i) j
  obtain ⟨f,_,maximal⟩ := exists_max_image univ (fun f => |(M f).det|) ⟨g,mem_univ _⟩
  have pos : 0 < |(M f).det| := by
    apply lt_of_lt_of_le _ (maximal g (mem_univ _))
    have eq : M g = d • (1 : Matrix I I ℝ) := by
      ext j i
      simp [M,hg,Matrix.one_apply]
    rw [eq,Matrix.det_smul,Matrix.det_one,mul_one]
    positivity
  refine ⟨f,fun a z => ?_⟩
  let c := (M f).cramer (w a)
  have le (i) : |c i| ≤ |(M f).det| := by
    have eq : (M f).updateCol i (w a) = M (Function.update f i a) := by
      ext j k
      by_cases e : k = i
      · subst k; simp [M]
      simp [M,e]
    unfold c
    rw [Matrix.cramer_apply,eq]
    exact maximal _ (mem_univ _)
  have h (j) : (M f).det * w a j = ∑ i, w (f i) j * c i := by
    simpa [Matrix.mulVec,dotProduct,M,c] using
      (congrFun (Matrix.mulVec_cramer (M f) (w a)) j).symm
  have eq : (M f).det * (∑ j, z j * w a j) = ∑ i, c i * (∑ j, z j * w (f i) j) := by
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm,h,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_mul,eq,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le i) (abs_nonneg _)



variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

def pre (f : E → I) (J : Finset I) := univ.filter fun e => f e ∈ J

/-- Each original row sends one element to each slot. Whenever a set
is spanned by the reference slots it contains, its members stay inside. -/
theorem assign (h : Square ρ B) (p : Fin n) :
    ∃ f : E → ↥(B p), (∀ J, (pre f J).card = n * J.card) ∧
      ∀ A : Finset E, (A ∩ B p).card = ρ A →
        ∃ J, J.card = ρ A ∧ A ⊆ pre f J := by
  classical
  let D := B p
  have hd : ρ D = D.card := (h.base p).trans (h.size p).symm
  choose e he using fun i => exchange h.law ((h.base i).trans (h.size i).symm)
    hd ((h.size i).trans (h.size p).symm)
    (fun U => (h.law.mono (subset_univ U)).trans_eq (h.full.trans (h.size p).symm))
  have row (x : E) : ∃ i, x ∈ B i := by
    obtain ⟨i,_,j⟩ := mem_biUnion.mp (show x ∈ univ.biUnion B by rw [h.cover]; simp)
    exact ⟨i,j⟩
  choose g hg using row
  let f (x : E) := e (g x) ⟨x,hg x⟩
  have link i (x : ↥(B i)) : f x.val = e i x := by
    have eq : g x.val = i := by
      by_contra ne
      exact disjoint_left.mp (h.sep _ _ ne) (hg x.val) x.property
    have aux (j) (same : j = i) (m : x.val ∈ B j) : e j ⟨x.val,m⟩ = e i x := by
      subst j; rfl
    exact aux _ eq _
  refine ⟨f,?_,?_⟩
  · intro J
    have card (i) : (pre f J ∩ B i).card = J.card := by
      have eq : pre f J ∩ B i = J.image (fun j => ((e i).symm j).val) := by
        ext x
        constructor
        · intro hx
          obtain ⟨a,b⟩ := mem_inter.mp hx
          refine mem_image.mpr ⟨e i ⟨x,b⟩,?_,by simp⟩
          rw [← link]
          exact (mem_filter.mp a).2
        · intro hx
          obtain ⟨j,m,rfl⟩ := mem_image.mp hx
          refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,Subtype.property _⟩
          rw [link,Equiv.apply_symm_apply]; exact m
      rw [eq]
      exact card_image_of_injective _ (fun _ _ h => (e i).symm.injective (Subtype.val_injective h))
    rw [← h.sep.sum_inter (show pre f J ⊆ univ.biUnion B by rw [h.cover]; simp)]
    simp [card]
  intro A eq
  let J : Finset ↥D := univ.filter fun j => j.val ∈ A
  have image : J.image Subtype.val = A ∩ D := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,m,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp m).2,j.property⟩
    intro hx
    obtain ⟨m,b⟩ := mem_inter.mp hx
    exact mem_image.mpr ⟨⟨x,b⟩,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
  refine ⟨J,by rw [← card_image_of_injective _ Subtype.val_injective,image]; exact eq,?_⟩
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  by_contra out
  have sub : A ∩ D ⊆ D.erase (f x).val := by
    intro y hy
    obtain ⟨m,b⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨fun e => out (e ▸ m),b⟩
  have sp : ρ (insert x (A ∩ D)) = ρ (A ∩ D) := by
    rw [indep_subset h.law hd (show A ∩ D ⊆ D from inter_subset_right),eq]
    exact le_antisymm (h.law.mono (insert_subset hx inter_subset_left))
      (eq.symm.trans_le ((indep_subset h.law hd inter_subset_right).symm.trans_le
        (h.law.mono (subset_insert _ _))))
  have hit : ρ (insert x (D.erase (f x).val)) = D.card := he (g x) ⟨x,hg x⟩
  rw [span_mono h.law sp sub] at hit
  exact (card_erase_lt_of_mem (f x).property).not_ge (hit.symm.trans_le (h.law.bound _))


/-- Affine on the occurrence vectors. -/
def Aff (g : Finset E → ℝ) : Prop :=
  ∃ (c : ℝ) (w : E → ℝ), ∀ T, g T = c + ∑ e ∈ T, w e

omit [Fintype E] [DecidableEq E] in
theorem Aff.sum {A : Type*} [Fintype A] (g : A → Finset E → ℝ) (hg : ∀ a, Aff (g a)) :
    Aff (fun T => ∑ a, g a T) := by
  choose c w eq using hg
  refine ⟨∑ a, c a,fun e => ∑ a, w a e,fun T => ?_⟩
  simp only [eq,sum_add_distrib]
  rw [sum_comm (s := T)]

def test (J : Finset I) (d : ℝ) (i : I) := if i ∈ J then d else 0

def imbalance (f : E → I) (T : Finset E) (i : I) : ℝ :=
  1 - ∑ e ∈ T, if f e = i then (1:ℝ) else 0

theorem pairing (f : E → I) (J : Finset I) (d : ℝ) (T : Finset E) :
    (∑ i, imbalance f T i * test J d i) =
      d * ((J.card : ℝ) - (pre f J ∩ T).card) := by
  have first : ∑ i, test J d i = d * J.card := by simp [test,mul_comm]
  have second (e : E) :
      (∑ i, (if f e = i then (1:ℝ) else 0) * test J d i) =
        if e ∈ pre f J then d else 0 := by simp [ite_mul,test,pre]
  simp only [imbalance,sub_mul,one_mul,sum_sub_distrib,first,sum_mul]
  rw [sum_comm]
  simp only [second,mul_sub]
  rw [inter_comm (pre f J)]
  simp [mul_comm]

omit [Fintype I] [DecidableEq I] in
theorem hitsTotal (h : Square ρ B) (A : Finset E) :
    ∑ i, ((A ∩ B i).card : ℝ) = A.card := by
  exact_mod_cast h.sep.sum_inter (show A ⊆ univ.biUnion B by rw [h.cover]; simp)

theorem charge (h : Square ρ B) (f : E → I) (num : ∀ J, (pre f J).card = n * J.card)
    (J : Finset I) (A : Finset E) (inc : A ⊆ pre f J) (rank : ρ A ≤ J.card)
    (d : ℝ) (dd : 0 ≤ d) (small : d * ((n:ℝ)*J.card-A.card) ≤ 1) :
    ∃ g : Finset E → ℝ, Aff g ∧ ∑ i, g (B i) ≤ 2 ∧
      ∀ T, ρ T = T.card → |∑ i, imbalance f T i * test J d i| ≤ g T := by
  let X := pre f J
  let g (T : Finset E) := d * ((J.card : ℝ) + (X ∩ T).card - 2*(A ∩ T).card)
  refine ⟨g,?_,?_,?_⟩
  · refine ⟨d * J.card,fun e => d * ((if e ∈ X then 1 else 0) - 2*(if e ∈ A then 1 else 0)),?_⟩
    intro T
    simp only [g,← mul_sum,sum_sub_distrib]
    rw [inter_comm X,inter_comm A]
    simp
    ring
  · unfold g
    rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,hitsTotal h,hitsTotal h]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,X,num,Nat.cast_mul]
    linarith
  intro T ind
  have lo : (A ∩ T).card ≤ J.card :=
    (indep_subset h.law ind inter_subset_right).symm.trans_le
      ((h.law.mono inter_subset_left).trans rank)
  have hi : (A ∩ T).card ≤ (X ∩ T).card :=
    card_le_card (inter_subset_inter inc Subset.rfl)
  have lo' : ((A ∩ T).card : ℝ) ≤ J.card := by exact_mod_cast lo
  have hi' : ((A ∩ T).card : ℝ) ≤ (X ∩ T).card := by exact_mod_cast hi
  rw [pairing,abs_mul,abs_of_nonneg dd]
  apply mul_le_mul_of_nonneg_left _ dd
  change |(J.card : ℝ) - (X ∩ T).card| ≤ _
  rw [abs_le]
  constructor <;> linarith


theorem localBound (h : Square ρ B) (p : Fin n) :
    ∃ g : Finset E → ℝ, Aff g ∧ ∑ i, g (B i) ≤ 2*n ∧
      ∀ T, ρ T = T.card → 0 ≤ g T ∧
        ∀ A : Finset E, (A ∩ B p).card = ρ A → A.card < n * ρ A →
          (ρ A : ℝ) - (A ∩ T).card ≤ ((n:ℝ)*ρ A-A.card) * (1 + g T) := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt p.isLt
  obtain ⟨f,num,spans⟩ := assign h p
  let I := ↥(B p)
  let Z := {z : Finset I × Finset E // z.2 ⊆ pre f z.1 ∧ ρ z.2 ≤ z.1.card}
  let d (z : Z) : ℝ := (max 1 ((n:ℝ)*z.val.1.card-z.val.2.card))⁻¹
  let w (z : Z) := test z.val.1 (d z)
  have pad (i : I) : ∃ a, ∀ j, w a j = if j = i then (n:ℝ)⁻¹ else 0 := by
    have pos : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨⟨({i},∅),empty_subset _,by simp [rank_empty h.law]⟩,?_⟩
    intro j
    simp [w,test,d,max_eq_right pos]
  have get (z : Z) := charge h f num z.val.1 z.val.2 z.property.1 z.property.2 (d z)
    (by unfold d; positivity) (by
      unfold d
      rw [inv_mul_le_iff₀ (by positivity),mul_one]
      exact le_max_right _ _)
  choose u affine cheap pay using get
  obtain ⟨v,le⟩ := selectTests w (n:ℝ)⁻¹ (by positivity) pad
  let g T := ∑ j, u (v j) T
  refine ⟨g,Aff.sum _ (fun j => affine (v j)),?_,?_⟩
  · unfold g
    rw [sum_comm]
    apply (sum_le_sum (fun j _ => cheap (v j))).trans
    simp [I,h.size,mul_comm]
  intro T ind
  have nonneg (j) : 0 ≤ u (v j) T :=
    le_trans (abs_nonneg _) (pay (v j) T ind)
  refine ⟨sum_nonneg (fun j _ => nonneg j),?_⟩
  intro A rank strict
  obtain ⟨J,size,inc⟩ := spans A rank
  let z : Z := ⟨(J,A),inc,size.ge⟩
  have cert : |∑ i, imbalance f T i * test J (d z) i| ≤ g T :=
    (le z (imbalance f T)).trans (sum_le_sum (fun j _ => pay (v j) T ind))
  rw [pairing,size] at cert
  have slack : (1:ℝ) ≤ (n:ℝ)*ρ A-A.card := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast strict
  have eq : d z = ((n:ℝ)*ρ A-A.card)⁻¹ := by
    change (max 1 ((n:ℝ)*J.card-A.card))⁻¹ = _
    rw [size,max_eq_right slack]
  rw [eq] at cert
  have main := (inv_mul_le_iff₀ (by linarith : 0 < (n:ℝ)*ρ A-A.card)).mp
    ((le_abs_self _).trans cert)
  have count : (pre f J ∩ T).card + A.card ≤ n*ρ A + (A ∩ T).card := by
    have sub : (pre f J ∩ T) ∪ A ⊆ pre f J := union_subset inter_subset_left inc
    have top := card_le_card sub
    rw [num,size] at top
    have eq : (pre f J ∩ T) ∩ A = A ∩ T := by
      rw [inter_right_comm,inter_eq_right.mpr inc]
    have total := card_union_add_card_inter (pre f J ∩ T) A
    rw [eq] at total
    omega
  have count' : ((pre f J ∩ T).card : ℝ) + A.card ≤ (n:ℝ)*ρ A + (A ∩ T).card :=
    by exact_mod_cast count
  linarith


/-- A single affine price controls every positive-slack test. Summing the
missing-row deficits exactly avoids a split into two slack ranges. -/
theorem simultaneous (h : Square ρ B) (pos : 0 < n) :
    ∃ g : Finset E → ℝ, Aff g ∧ ∑ i, g (B i) ≤ 2 ∧
      ∀ T, ρ T = T.card → 0 ≤ g T ∧
        ∀ A : Finset E, A.card < n * ρ A →
          (ρ A : ℝ) - (A ∩ T).card ≤ ((n:ℝ)*ρ A-A.card) * (2 + n*g T) := by
  choose u affine cost pay using localBound h
  let g (T) := (∑ p, u p T) / (n:ℝ)^2
  have hp : 0 < (n:ℝ) := by exact_mod_cast pos
  refine ⟨g,?_,?_,?_⟩
  · obtain ⟨c,w,eq⟩ := Aff.sum u affine
    refine ⟨c / (n:ℝ)^2,fun e => w e / (n:ℝ)^2,?_⟩
    intro T
    unfold g
    have v := eq T
    dsimp only at v
    rw [v,add_div]
    simp only [div_eq_mul_inv,← sum_mul]
  · unfold g
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),sum_comm]
    apply (sum_le_sum (fun p _ => cost p)).trans
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  intro T ind
  have up p := (pay p T ind).1
  refine ⟨div_nonneg (sum_nonneg (fun p _ => up p)) (sq_nonneg _),?_⟩
  intro A strict
  let s := (n:ℝ)*ρ A-A.card
  have hs : 0 ≤ s := sub_nonneg.mpr (by exact_mod_cast strict.le)
  have step (p) : (ρ A:ℝ) - (A ∩ T).card ≤
      s * (1 + u p T) + (n:ℝ)*((ρ A:ℝ)-(A ∩ B p).card) := by
    by_cases eq : (A ∩ B p).card = ρ A
    · simpa [eq] using (pay p T ind).2 A eq strict
    have lt : (A ∩ B p).card < ρ A :=
      lt_of_le_of_ne ((indep_subset h.law ((h.base p).trans (h.size p).symm)
        inter_subset_right).symm.trans_le (h.law.mono inter_subset_left)) eq
    have one : (1:ℝ) ≤ (ρ A:ℝ) - (A ∩ B p).card := by
      rw [le_sub_iff_add_le,add_comm]; exact_mod_cast lt
    have top : (ρ A:ℝ) ≤ n := by
      exact_mod_cast (h.law.mono (subset_univ A)).trans_eq h.full
    have cheap : 0 ≤ s * (1 + u p T) := mul_nonneg hs (by linarith [up p])
    linarith [mul_le_mul_of_nonneg_left one hp.le,
      Nat.cast_nonneg (α := ℝ) (A ∩ T).card]
  have all := sum_le_sum (s := univ) fun p _ => step p
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,hitsTotal h] at all
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at all
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_sub] at all
  apply all.trans
  unfold s g
  exact le_of_eq (by field_simp; ring)

end Repetition.Price
