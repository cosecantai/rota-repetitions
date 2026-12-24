module
public import RotaRepetitions.Choice
public import RotaRepetitions.Walk
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section
noncomputable section
open Finset Real
open scoped RealInnerProductSpace
namespace Repetition.Walk

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] {n : ℕ}
open RotaAllocation RotaPacking

/-- A column's live rows need not cover the original ground set. -/
structure Frame (ρ : Finset E → ℕ) (B : Fin n → Finset E) : Prop where
  law : RankLaw ρ
  sep : Separated B
  size : ∀ i, (B i).card = n
  rank : ∀ i, ρ (B i) = n
  top : ∀ U, ρ U ≤ n

omit [Fintype E] in
theorem stage {ρ : Finset E → ℕ} {B : Fin (n+1) → Finset E} (h : Frame ρ B) :
    ∃ (F : Fin (n+1) → Fin (n+1) → E) (σ : Fin (n+1) → Finset E → ℕ),
      (∀ j, ∃ e : Fin (n+1) ≃ ↥(B j), ∀ t, F j t = (e t).val) ∧
      ∀ t, let D := fun j : Fin n => (B j.succ).erase (F j.succ t)
           Frame (σ t) D ∧
           ∀ U, Rep (σ t) D U → F 0 t ∉ U ∧ Rep ρ B (insert (F 0 t) U) := by
  obtain ⟨law,sep,size,rank,top⟩ := h
  let A := B 0
  let e : Fin (n+1) ≃ ↥A := (Fintype.equivFinOfCardEq (by simp [A,size])).symm
  have step (i : Fin n) := live_step law ((rank 0).trans (size 0).symm)
    ((rank i.succ).trans (size i.succ).symm) ((size 0).trans (size i.succ).symm)
    (fun U => (top U).trans_eq (size i.succ).symm)
  choose f hf using step
  let F : Fin (n+1) → Fin (n+1) → E :=
    Fin.cases (fun t => (e t).val) (fun j t => (f j (e t)).val)
  refine ⟨F,fun t => RotaPacking.residual ρ {(e t).val},?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨e,fun _ => rfl⟩
    | succ i => exact ⟨e.trans (f i),fun _ => rfl⟩
  intro t
  let x := e t
  let C (i : Fin n) := (B i.succ).erase (f i x).val
  have sub (i) : C i ⊆ B i.succ := erase_subset _ _
  have sep' : Separated C :=
    fun i j ne => (sep i.succ j.succ (fun g => ne (Fin.succ_injective _ g))).mono (sub i) (sub j)
  have size' (i) : (C i).card = n := by
    simpa only [size,Nat.add_sub_cancel] using (hf i x).2.1
  have rank' (i) : RotaPacking.residual ρ {x.val} (C i) = n := by
    simpa only [size,Nat.add_sub_cancel] using (hf i x).2.2.1
  have one : ρ {x.val} = 1 :=
    (indep_subset law ((rank 0).trans (size 0).symm)
      (singleton_subset_iff.mpr x.property)).trans (card_singleton _)
  have top' (U) : RotaPacking.residual ρ {x.val} U ≤ n := by
    unfold RotaPacking.residual
    rw [one]
    have := top ({x.val} ∪ U)
    omega
  refine ⟨⟨residual_law law {x.val},sep',size',rank',top'⟩,?_⟩
  intro U prev
  change Rep (RotaPacking.residual ρ {x.val}) C U at prev
  change x.val ∉ U ∧ Rep ρ B (insert x.val U)
  have excluded (i : Fin n) : x.val ∉ B i.succ :=
    disjoint_left.mp (sep _ _ (Fin.succ_ne_zero i).symm) x.property
  have skip {u : E} (he : u ∈ A) : u ∉ U := by
    intro bad
    obtain ⟨i,_,hei⟩ := mem_biUnion.mp (prev.sub bad)
    exact disjoint_left.mp (sep _ _ (Fin.succ_ne_zero i).symm) he (sub i hei)
  have ban (i : Fin n) : (f i x).val ∉ U := by
    intro bad
    obtain ⟨j,_,mem⟩ := mem_biUnion.mp (prev.sub bad)
    by_cases eq : i = j
    · subst j; exact notMem_erase _ _ mem
    exact disjoint_left.mp (sep i.succ j.succ (fun g => eq (Fin.succ_injective _ g)))
      (f i x).property (sub j mem)
  refine ⟨skip x.property,?_,?_,?_⟩
  · refine insert_subset (mem_biUnion.mpr ⟨0,mem_univ _,x.property⟩) ?_
    intro u hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (prev.sub hu)
    exact mem_biUnion.mpr ⟨i.succ,mem_univ _,sub i hi⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      have empty : B 0 ∩ U = ∅ :=
        disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr (fun _ he => skip he))
      rw [inter_insert_of_mem x.property,empty,insert_empty_eq,card_singleton]
    | succ i =>
      have eq := prev.one i
      unfold C at eq
      rw [erase_inter,erase_eq_of_notMem (fun mem => ban i (mem_inter.mp mem).2)] at eq
      rw [inter_insert_of_notMem (excluded i),eq]
  · simpa only [singleton_union] using (lift_indep law
      (one.trans (card_singleton _).symm) prev.indep).1

def fee (C : Fin n → Finset E) (z : E → ℝ) :=
  180 * (1 + (harmonic (n-1) : ℝ)) * ∑ j, energy (C j) z

omit [DecidableEq E] [Fintype E] in
theorem fee_step (C : Fin (n+1) → Finset E) (z : E → ℝ) :
    fee (fun j : Fin n => C j.succ) z + charge C z ≤ fee C z := by
  unfold fee charge later
  rw [Fin.sum_univ_succ (fun j => energy (C j) z)]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel,harmonic_succ,Rat.cast_add,Rat.cast_inv,
      Rat.cast_natCast,div_eq_mul_inv]
    have he : 0 ≤ energy (C 0) z := sum_nonneg fun e _ => sq_nonneg _
    have hh : 0 ≤ (harmonic n : ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      exact sum_nonneg (fun i _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
    have hp : 0 ≤ (↑(n+1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith [mul_nonneg hh he,mul_nonneg hp he]

def pathMass (x : I → Finset E) (z : E → ℝ) := ∑ i, ∑ e ∈ x i, z e

def family (ρ : I → Finset E → ℕ) (B : I → Fin n → Finset E) (C : Fin n → Finset E) :=
  ∃ a : Sample (I → Finset E), (∀ ω i, Rep (ρ i) (B i) (a.val ω i)) ∧
    (∀ z, a.avg (fun x => pathMass x z) = forecast B z) ∧
    ∀ z, a.avg (fun x => exp (pathMass x z - forecast B z)) ≤ exp (fee C z)

def Sample.map {X Y : Type*} (a : Sample X) (f : X → Y) : Sample Y :=
  ⟨a.Ω,a.mass,fun ω => f (a.val ω),a.nonneg,a.norm⟩

theorem Sample.avg_map {X Y : Type*} (a : Sample X) (f : X → Y) (g : Y → ℝ) :
    (a.map f).avg g = a.avg (fun x => g (f x)) := rfl

theorem Sample.avg_eq {X : Type*} (a : Sample X) {f g : X → ℝ}
    (eq : ∀ ω, f (a.val ω) = g (a.val ω)) : a.avg f = a.avg g :=
  sum_congr rfl fun ω _ => congrArg (a.mass ω * ·) (eq ω)

theorem Sample.avg_shift {X : Type*} (a : Sample X) (f : X → ℝ) (t : ℝ) :
    a.avg (fun x => t + f x) = t + a.avg f := by
  simp only [Sample.avg,mul_add,sum_add_distrib,← sum_mul,a.norm,one_mul]

theorem Sample.bindStep {X Y Z : Type*} (a : Sample X) (b : X → Sample Y)
    (ins : X → Y → Z) (read : Z → ℝ) (head : X → ℝ) (tail : Y → ℝ)
    (mid : X → ℝ) (start fee₁ fee₂ total : ℝ)
    (split : ∀ x (ω : (b x).Ω), read (ins x ((b x).val ω)) = head x + tail ((b x).val ω))
    (mgf : a.avg (fun x => exp (head x + mid x - start)) ≤ exp fee₁)
    (moment : ∀ x, (b x).avg (fun y => exp (tail y - mid x)) ≤ exp fee₂)
    (le : fee₂ + fee₁ ≤ total) :
    (a.bind (fun x => (b x).map (ins x))).avg (fun z => exp (read z - start)) ≤ exp total := by
  let g x := head x + mid x - start
  have cond (x) : (b x).avg (fun y => exp (read (ins x y) - start)) ≤
      exp fee₂ * exp (g x) := by
    have eq : (b x).avg (fun y => exp (read (ins x y) - start)) =
        (b x).avg (fun y => exp (g x) * exp (tail y - mid x)) := by
      apply Sample.avg_eq
      intro ω
      rw [split,← exp_add]
      unfold g
      congr 1
      ring
    rw [eq,Sample.avg_mul,mul_comm (exp fee₂)]
    exact mul_le_mul_of_nonneg_left (moment x) (exp_pos _).le
  simp only [Sample.avg_bind,Sample.avg_map]
  apply (a.avg_bound (g := fun x => exp (g x)) cond).trans
  apply (mul_le_mul_of_nonneg_left mgf (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  exact le

omit [Fintype E] [DecidableEq I] in
theorem extend {ρ : I → Finset E → ℕ} {B : I → Fin (n+1) → Finset E}
    (C : Fin (n+1) → Finset E) (F : I → Fin (n+1) → Fin (n+1) → E)
    (σ : I → Fin (n+1) → Finset E → ℕ)
    (a : Sample (I → Fin (n+1)))
    (mean : ∀ z, a.avg (fun x => takeRow F x z + forecast (removeRow B F x) z) = forecast B z)
    (mgf : ∀ z, a.avg (fun x => exp (takeRow F x z + forecast (removeRow B F x) z - forecast B z))
        ≤ exp (charge C z))
    (lift : ∀ (x : I → Fin (n+1)) i U, Rep (σ i (x i)) (removeRow B F x i) U →
      F i 0 (x i) ∉ U ∧ Rep (ρ i) (B i) (insert (F i 0 (x i)) U))
    (next : ∀ x, family (fun i => σ i (x i)) (removeRow B F x) (fun j => C j.succ)) :
    family ρ B C := by
  choose b rep avg moment using next
  let ins (x : I → Fin (n+1)) (y : I → Finset E) (i : I) := insert (F i 0 (x i)) (y i)
  have update (x) (ω : (b x).Ω) (z) :
      pathMass (ins x ((b x).val ω)) z = takeRow F x z + pathMass ((b x).val ω) z := by
    unfold pathMass takeRow ins
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_insert (lift x i _ (rep x ω i)).1
  refine ⟨a.bind (fun x => (b x).map (ins x)),?_,?_,?_⟩
  · rintro ⟨ω,η⟩ i
    exact (lift _ i _ (rep (a.val ω) η i)).2
  · intro z
    have part (x) : (b x).avg (fun y => pathMass (ins x y) z) =
        takeRow F x z + forecast (removeRow B F x) z := by
      rw [← avg x z,← Sample.avg_shift]
      exact Sample.avg_eq _ (fun ω => update x ω z)
    simp only [Sample.avg_bind,Sample.avg_map,part,mean]
  intro z
  exact Sample.bindStep a b ins (fun y => pathMass y z) (fun x => takeRow F x z)
    (fun y => pathMass y z) (fun x => forecast (removeRow B F x) z) (forecast B z)
    (charge C z) (fee (fun j => C j.succ) z) (fee C z) (fun x ω => update x ω z)
    (mgf z) (fun x => moment x z) (fee_step C z)

/-- Simultaneous walks, even if the live rank laws differ between columns. -/
theorem jointWalk (ρ : I → Finset E → ℕ) (B : I → Fin n → Finset E)
    (C : Fin n → Finset E) (frame : ∀ i, Frame (ρ i) (B i))
    (sub : ∀ i j, B i j ⊆ C j) : family ρ B C := by
  induction n generalizing ρ with
  | zero =>
    refine ⟨Sample.fixed (fun _ => ∅),?_,?_,?_⟩
    · intro _ i
      exact ⟨empty_subset _,fun j => Fin.elim0 j,rank_empty (frame i).law⟩
    · intro z; simp [pathMass,forecast]
    · intro z; simp [pathMass,forecast,fee]
  | succ n ih =>
    choose F σ perm run using fun i => stage (frame i)
    obtain ⟨a,mean,mgf⟩ := chooseRound B F perm C sub
    refine extend C F σ a mean mgf (fun x i => (run i (x i)).2) ?_
    intro x
    exact ih _ _ _ (fun i => (run i (x i)).1)
      (fun i j => (erase_subset _ _).trans (sub i j.succ))

def countAt (x : I → Finset E) (e : E) : ℕ := ∑ i, if e ∈ x i then 1 else 0

omit [DecidableEq I] in
theorem mass_count (x : I → Finset E) (z : E → ℝ) :
    pathMass x z = ∑ e, (countAt x e : ℝ) * z e := by
  simp only [countAt,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]

theorem squareLaw {ρ : Finset E → ℕ} {B : Fin n → Finset E} (h : Square ρ B) (N : ℕ) :
    ∃ a : Sample (Fin N → Finset E), (∀ ω i, Rep ρ B (a.val ω i)) ∧
      (∀ e, a.avg (fun x => (countAt x e : ℝ)) = (N : ℝ)/n) ∧
      ∀ z : E → ℝ, a.avg (fun x => exp (∑ e, ((countAt x e : ℝ) - (N : ℝ)/n) * z e))
          ≤ exp (180 * (1 + (harmonic (n-1) : ℝ)) * ∑ e, (z e)^2) := by
  have fr : Frame ρ B := ⟨h.law,h.sep,h.size,h.base,
    fun U => (h.law.mono (subset_univ U)).trans_eq h.full⟩
  obtain ⟨a,rep,mean,bound⟩ := jointWalk (fun _ : Fin N => ρ) (fun _ => B) B
    (fun _ => fr) (fun _ _ => Subset.rfl)
  have total (z : E → ℝ) : ∑ j, ∑ e ∈ B j, z e = ∑ e, z e := by
    rw [← sum_biUnion (h.sep.pairwise _),h.cover]
  have pre (z : E → ℝ) :
      forecast (fun _ : Fin N => B) z = (N : ℝ)/n * ∑ e, z e := by
    simp only [forecast,uniform,h.size,← sum_div,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  refine ⟨a,rep,?_,?_⟩
  · intro e
    have m := mean (fun u => if u = e then 1 else 0)
    rw [pre] at m
    simpa [mass_count] using m
  intro z
  have m := bound z
  have change (x : Fin N → Finset E) :
      pathMass x z - forecast (fun _ : Fin N => B) z =
      ∑ e, ((countAt x e : ℝ) - (N : ℝ)/n) * z e := by
    rw [mass_count,pre]
    simp only [sub_mul,sum_sub_distrib,mul_sum]
  simp only [change,fee,energy,total] at m
  exact m

end Repetition.Walk
