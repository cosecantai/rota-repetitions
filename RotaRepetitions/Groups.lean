module
public import RotaRepetitions.Signing

@[expose] public section
noncomputable section
open Submodule Finset Real
open scoped RealInnerProductSpace
namespace Repetition.Walk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {I J : Type*} [Fintype I] [DecidableEq I]

def score (v : I → J → V) (x : I → J) (z : V) := ∑ i, ⟪v i (x i), z⟫

omit [FiniteDimensional ℝ V] [DecidableEq I] in
theorem score_scale (v : I → J → V) (x : I → J) (t : ℝ) (z : V) :
    score v x (t • z) = t * score v x z := by
  simp only [score,real_inner_smul_right,mul_sum]

theorem binary (v : I → J → V) (unit : ∀ i j, ‖v i j‖ ≤ 1)
    (x y : I → J) (r s : ℝ) (pr : 0 ≤ r) (ps : 0 ≤ s) (sum : r+s=1) :
    ∃ a : Sample (I → J), (∀ ω i, a.val ω i = x i ∨ a.val ω i = y i) ∧
      (∀ i (f : J → ℝ), a.avg (fun w => f (w i)) = r*f (x i) + s*f (y i)) ∧
      ∀ z, a.avg (fun w => exp (score v w z - (r*score v x z + s*score v y z)))
        ≤ exp (20 * ‖z‖^2) := by
  let u i := (1/2 : ℝ) • (v i (x i) - v i (y i))
  have small i : ‖u i‖ ≤ 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_sub_le (v i (x i)) (v i (y i)),unit i (x i),unit i (y i)]
  obtain ⟨a,bit,mean,bound⟩ := gramSchmidt u small (fun _ => r) (fun _ => ⟨pr,by linarith⟩)
  let pick (ω : a.Ω) (i : I) := if a.val ω i = 1 then x i else y i
  let b : Sample (I → J) := ⟨a.Ω,a.mass,pick,a.nonneg,a.norm⟩
  have val (ω : a.Ω) (i) (f : J → ℝ) :
      f (pick ω i) = a.val ω i * f (x i) + (1-a.val ω i)*f (y i) := by
    rcases bit ω i with t|t <;> simp [pick,t]
  refine ⟨b,?_,?_,?_⟩
  · intro ω i
    change pick ω i = _ ∨ pick ω i = _
    unfold pick; split <;> simp
  · intro i f
    change (∑ ω, a.mass ω * f (pick ω i)) = _
    have eq : (∑ ω, a.mass ω * a.val ω i) = r := mean i
    simp only [val,mul_add,← mul_assoc,sum_add_distrib,← sum_mul,eq,mul_sub,sum_sub_distrib,mul_one,a.norm]
    rw [show 1-r=s by linarith]
  intro z
  have t := bound ((2:ℝ) • z)
  have cap : 5 * ‖(2 : ℝ) • z‖ ^ 2 = 20 * ‖z‖ ^ 2 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp only [cap] at t
  apply le_trans _ t
  change (∑ ω, a.mass ω * exp (score v (pick ω) z - _)) ≤ _
  apply le_of_eq
  refine sum_congr rfl fun ω _ => ?_
  congr 2
  unfold output score
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show ⟪v i (pick ω i),z⟫ = _ from val ω i (fun j => ⟪v i j,z⟫)]
  unfold u
  rw [real_inner_smul_right,real_inner_smul_left,inner_sub_left,show s=1-r by linarith]
  ring

def uniform (S : Finset J) (f : J → ℝ) := (∑ j ∈ S, f j) / S.card

def center (v : I → J → V) (S : Finset J) (z : V) :=
  ∑ i, uniform S (fun j => ⟪v i j,z⟫)

def Good (v : I → J → V) (S : Finset J) :=
  ∃ a : Sample (I → J), (∀ ω i, a.val ω i ∈ S) ∧
    (∀ i (f : J → ℝ), a.avg (fun w => f (w i)) = uniform S f) ∧
    ∀ z, a.avg (fun w => exp (score v w z - center v S z)) ≤ exp (45 * ‖z‖^2)

variable {S T : Finset J} {v : I → J → V} {r s : ℝ}

omit [DecidableEq I] [FiniteDimensional ℝ V] in
theorem scale_bound {a : Sample (I → J)}
    (bound : ∀ z, a.avg (fun w => exp (score v w z - center v S z)) ≤ exp (45 * ‖z‖^2))
    (r : ℝ) (pr : 0 ≤ r) (z : V) :
    a.avg (fun w => exp (r*(score v w z - center v S z))) ≤ exp (45 * r^2 * ‖z‖^2) := by
  have ce : center v S (r • z) = r * center v S z := by
    simp only [center,uniform,real_inner_smul_right,← mul_sum,mul_div_assoc]
  have b := bound (r • z)
  simp only [ce,score_scale,← mul_sub,norm_smul,Real.norm_of_nonneg pr,mul_pow,← mul_assoc] at b
  exact b

omit [DecidableEq I] [FiniteDimensional ℝ V] in
theorem Sample.avg_linear {X : Type*} (a : Sample X) (f g : X → ℝ) (r s : ℝ) :
    a.avg (fun x => r*f x + s*g x) = r*a.avg f + s*a.avg g := by
  rw [← Sample.avg_mul,← Sample.avg_mul]
  simp only [Sample.avg,mul_add,sum_add_distrib]

omit [DecidableEq I] [FiniteDimensional ℝ V] in
theorem Sample.avg_bound {X : Type*} (a : Sample X) {f g : X → ℝ} {t : ℝ}
    (le : ∀ x, f x ≤ t * g x) :
    a.avg f ≤ t * a.avg g := by
  rw [← Sample.avg_mul]
  exact a.mono (fun _ => le _)

theorem combineGroups [DecidableEq J] (unit : ∀ i j, ‖v i j‖ ≤ 1)
    (u : Good v S) (t : Good v T)
    (pr : 0 ≤ r) (ps : 0 ≤ s) (sum : r+s=1) (small : 20 + 45*s^2 + 45*r^2 ≤ 45)
    (unif : ∀ f, uniform (S ∪ T) f = r*uniform S f + s*uniform T f) :
    Good v (S ∪ T) := by
  obtain ⟨a,okA,uniA,mA⟩ := u
  obtain ⟨b,okB,uniB,mB⟩ := t
  choose c pick marg mgf using fun x y => binary v unit x y r s pr ps sum
  refine ⟨a.bind (fun x => b.bind (c x)),?_,?_,?_⟩
  · rintro ⟨i,j,k⟩ l
    change (c (a.val i) (b.val j)).val k l ∈ _
    rcases pick (a.val i) (b.val j) k l with h|h
    · exact mem_union_left _ (h.symm ▸ okA i l)
    exact mem_union_right _ (h.symm ▸ okB j l)
  · intro i f
    simp only [Sample.avg_bind,marg,Sample.avg_linear,Sample.avg_const,uniA,uniB,unif]
  intro z
  have ce : center v (S ∪ T) z = r*center v S z + s*center v T z := by
    simp only [center,unif,sum_add_distrib,mul_sum]
  let f (w : I → J) := exp (score v w z - center v (S ∪ T) z)
  let ga x := exp (r*(score v x z-center v S z))
  let gb y := exp (s*(score v y z-center v T z))
  let h := exp (20*‖z‖^2)
  have one x y : (c x y).avg f ≤ (ga x * h) * gb y := by
    have eq : f = fun w => (ga x * gb y) * exp (score v w z - (r*score v x z+s*score v y z)) := by
      funext w
      unfold f ga gb
      rw [ce,← exp_add,← exp_add]
      ring_nf
    rw [eq,Sample.avg_mul,mul_right_comm (ga x) h]
    exact mul_le_mul_of_nonneg_left (mgf x y z) (by unfold ga gb; positivity)
  have two x : (b.bind (c x)).avg f ≤ (h * exp (45*s^2*‖z‖^2)) * ga x := by
    rw [Sample.avg_bind]
    apply (b.avg_bound (g := gb) (one x)).trans
    rw [mul_comm _ (ga x),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (scale_bound mB s ps z) (by unfold ga h; positivity)
  change (a.bind _).avg f ≤ _
  rw [Sample.avg_bind]
  apply (a.avg_bound (g := ga) two).trans
  apply (mul_le_mul_of_nonneg_left (scale_bound mA r pr z) (by unfold h; positivity)).trans
  unfold h
  rw [← exp_add,← exp_add,exp_le_exp,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right small (sq_nonneg _)


/-- One uniform choice per group. A balanced recursive split avoids any
dyadic approximation or limiting step for groups of odd cardinality. -/
theorem grouped (v : I → J → V) (unit : ∀ i j, ‖v i j‖ ≤ 1)
    (A : Finset J) (pos : 0 < A.card) : Good v A := by
  classical
  by_cases single : A.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp single
    refine ⟨Sample.fixed (fun _ => j),fun _ _ => mem_singleton_self j,?_,?_⟩
    · intro i f; simp [uniform]
    · intro z
      rw [Sample.avg_fixed,exp_le_exp]
      simp [score,center,uniform]
  obtain ⟨B,sub,half⟩ := exists_subset_card_eq (s := A) (n := A.card/2) (by omega)
  let C := A \ B
  have size : C.card = A.card - B.card := card_sdiff_of_subset sub
  have bp : 0 < B.card := by omega
  have cp : 0 < C.card := by omega
  let p : ℝ := B.card
  let q : ℝ := C.card
  have pp : 0 < p := by unfold p; exact_mod_cast bp
  have pq : 0 < q := by unfold q; exact_mod_cast cp
  have both : (A.card : ℝ) = p+q := by
    unfold p q
    exact_mod_cast (by omega : A.card = B.card + C.card)
  have pq1 : p ≤ q := by
    unfold p q
    exact_mod_cast (by omega : B.card ≤ C.card)
  have pq2 : q ≤ 2*p := by
    unfold p q
    exact_mod_cast (by omega : C.card ≤ 2*B.card)
  let r := p/(p+q)
  let s := q/(p+q)
  have z := add_pos pp pq
  have sum : r+s=1 := by unfold r s; rw [← add_div,div_self z.ne']
  have low : 1/3 ≤ r := (le_div_iff₀ z).mpr (by linarith)
  have high : r ≤ 2/3 := (div_le_iff₀ z).mpr (by linarith)
  have small : 20 + 45*s^2 + 45*r^2 ≤ 45 := by
    rw [show s=1-r by linarith]
    nlinarith
  have unif (f : J → ℝ) : uniform (B ∪ C) f = r*uniform B f + s*uniform C f := by
    have eq : B ∪ C = A := union_sdiff_of_subset sub
    unfold uniform
    rw [sum_union disjoint_sdiff_self_right,eq,both]
    change _ = p/(p+q) * (_ / p) + q/(p+q) * (_ / q)
    field_simp
  have leftSmall : B.card < A.card := by omega
  have rightSmall : C.card < A.card := by omega
  have b := grouped v unit B bp
  have c := grouped v unit C cp
  have claim := combineGroups unit b c (div_pos pp z).le (div_pos pq z).le sum small unif
  rwa [show B ∪ C = A from union_sdiff_of_subset sub] at claim
termination_by A.card
decreasing_by
  · exact leftSmall
  · exact rightSmall

end Repetition.Walk
