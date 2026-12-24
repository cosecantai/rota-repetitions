module
public import RotaRepetitions.Move
public import RotaRepetitions.Sample

/-! A two-point potential proof for the Gram–Schmidt walk of Bansal,
Dadush, Garg and Lovett. The input coordinates range from zero to one. -/

@[expose] public section
noncomputable section
open Submodule Finset Real
open scoped RealInnerProductSpace
namespace Repetition.Walk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {I : Type*} [Fintype I] [DecidableEq I] {v : I → V} {x y : I → ℝ}

def Box (x : I → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def increment (v : I → V) (x y : I → ℝ) (p : I) :=
  ∀ z, output v y z - output v x z = (y p - x p)*⟪residual (space v x p) (v p),z⟫

theorem split (v : I → V) (box : Box x) (p : I) (hp : p ∈ live x) :
    ∃ y w r s, Step x y ∧ Step x w ∧
      increment v x y p ∧ increment v x w p ∧
      0 ≤ r ∧ 0 ≤ s ∧ r + s = 1 ∧ ∀ i, r*y i+s*w i = x i := by
  obtain ⟨d,one,off,eq⟩ := direction v x p hp
  obtain ⟨a,pa,va⟩ := boundaryStep x box d ⟨p,hp,one.trans_ne one_ne_zero⟩ off
  obtain ⟨b,pb,vb⟩ := boundaryStep x box (fun i => -d i) ⟨p,hp,by simp [one]⟩
    (fun i hi => by simp [off i hi])
  have pos := add_pos pa pb
  refine ⟨_,_,b/(a+b),a/(a+b),va,vb,?_,?_,(div_pos pb pos).le,(div_pos pa pos).le,?_,?_⟩
  · intro z
    simp only [output_line,eq,one]
    ring
  · intro z
    have neg : output v (fun i => -d i) z = -output v d z := by simp [output]
    simp only [output_line,neg,eq,one]
    ring
  · rw [← add_div,add_comm b a,div_self pos.ne']
  · intro i
    field_simp
    ring

/-- A single law for every real test vector, with correct marginals. -/
def Produces (v : I → V) (x : I → ℝ) (H : V → ℝ) :=
  ∃ a : Sample (I → ℝ), (∀ ω i, a.val ω i = 0 ∨ a.val ω i = 1) ∧
    (∀ i, a.avg (fun y => y i) = x i) ∧
    ∀ z, a.avg (fun y => exp (output v y z - output v x z)) ≤ exp (H z)

omit [DecidableEq I] [FiniteDimensional ℝ V] in
theorem Produces.weaken {H K : V → ℝ}
    (h : Produces v x H) (le : ∀ z, H z ≤ K z) : Produces v x K := by
  obtain ⟨a,u,e,b⟩ := h
  exact ⟨a,u,e,fun z => (b z).trans (exp_le_exp.mpr (le z))⟩

omit [DecidableEq I] in
theorem frozen (box : Box x) {i : I} (out : i ∉ live x) : x i = 0 ∨ x i = 1 := by
  have h := box i
  by_cases z : x i = 0
  · exact Or.inl z
  apply Or.inr
  exact le_antisymm h.2 (le_of_not_gt fun t =>
    out (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne h.1 (Ne.symm z),t⟩))

omit [DecidableEq I] [FiniteDimensional ℝ V] in
theorem finish (v : I → V) (box : Box x) (empty : ¬(live x).Nonempty)
    (H : V → ℝ) (pos : ∀ z, 0 ≤ H z) : Produces v x H := by
  refine ⟨Sample.fixed x,fun _ i => frozen box (fun hi => empty ⟨i,hi⟩),by simp,?_⟩
  intro z
  rw [Sample.avg_fixed,sub_self]
  exact exp_le_exp.mpr (pos z)

def after (v : I → V) (x : I → ℝ) (p : I) (y : I → ℝ) :=
  budget (space v x p) (y p) (v p)

theorem join (p : I) {w : I → ℝ} (ybox : Box y) (wbox : Box w)
    (iy : increment v x y p) (iw : increment v x w p)
    {r s : ℝ} (pr : 0 ≤ r) (ps : 0 ≤ s) (sum : r+s=1)
    (mean : ∀ i, r*y i+s*w i=x i)
    (u : Produces v y (after v x p y)) (t : Produces v w (after v x p w)) :
    Produces v x (after v x p x) := by
  obtain ⟨a,ab,ae,ac⟩ := u
  obtain ⟨b,bb,be,bc⟩ := t
  refine ⟨a.mix b r s pr ps sum,?_,?_,?_⟩
  · change ∀ ω : a.Ω ⊕ b.Ω, ∀ i, Sum.elim a.val b.val ω i = 0 ∨ Sum.elim a.val b.val ω i = 1
    rintro (ω|ω)
    · exact ab ω
    exact bb ω
  · intro i
    rw [Sample.avg_mix,ae,be,mean]
  intro z
  let U := space v x p
  let h := 5 * ‖U.starProjection z‖^2
  let f := ‖residual U (v p)‖^2
  let g := ⟪residual U (v p),z⟫
  have part (m : Sample (I → ℝ)) (q : I → ℝ) (move : increment v x q p)
      (bound : m.avg (fun l => exp (output v l z - output v q z)) ≤ exp (after v x p q z)) :
      m.avg (fun l => exp (output v l z - output v x z)) ≤ exp h * exp ((q p-x p)*g+cost (q p) f g) := by
    have fct : (fun l => exp (output v l z - output v x z)) =
        fun l => exp ((q p-x p)*g) * exp (output v l z - output v q z) := by
      funext l
      rw [← exp_add,← show output v q z - output v x z = (q p-x p)*g from move z]
      ring_nf
    rw [fct,Sample.avg_mul]
    apply (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans
    change exp _ * exp (h + cost (q p) f g) ≤ _
    rw [exp_add h,exp_add _ (cost (q p) f g),mul_left_comm]
  rw [Sample.avg_mix]
  apply (add_le_add (mul_le_mul_of_nonneg_left (part a y iy (ac z)) pr)
    (mul_le_mul_of_nonneg_left (part b w iw (bc z)) ps)).trans
  rw [mul_left_comm r,mul_left_comm s,← mul_add,
      mix_exp (ybox p).1 (ybox p).2 (wbox p).1 (wbox p).2 pr ps sum (mean p),← exp_add]
  exact le_rfl

theorem continueWalk (p : I) (step : Step x y) (unit : ∀ i, ‖v i‖ ≤ 1)
    (next : ∀ i ∈ live y, Produces v y (after v y i y)) :
    Produces v y (after v x p y) := by
  have sub : live y ⊆ live x := by
    intro i hi
    by_contra bad
    have fy := (mem_filter.mp hi).2
    rw [step.2.1 i bad] at fy
    exact bad (mem_filter.mpr ⟨mem_univ _,fy⟩)
  have box := step.1
  by_cases active : p ∈ live y
  · apply (next p active).weaken
    have le : space v y p ≤ space v x p :=
      spanOf_mono v (erase_subset_erase _ sub)
    exact fun z => budget_mono le (box p).1 (box p).2 _ z (unit p)
  have lower (z : V) := budget_stop (U := space v x p) (frozen box active) _ z (unit p)
  by_cases ne : (live y).Nonempty
  · obtain ⟨q,hq⟩ := ne
    apply (next q hq).weaken
    have incl : live y ⊆ (live x).erase p := by
      intro i hi
      exact mem_erase.mpr ⟨fun eq => active (eq ▸ hi),sub hi⟩
    have le : space v y q ≤ space v x p := spanOf_mono v ((erase_subset q _).trans incl)
    exact fun z => (budget_start le (box q).1 (box q).2 _ z (unit q)
      (spanOf_mem v (incl hq))).trans (lower z)
  exact finish v box ne _ (fun z => le_trans (by positivity) (lower z))

theorem advance (v : I → V) (unit : ∀ i, ‖v i‖ ≤ 1) (x : I → ℝ) (box : Box x)
    (p : I) (hp : p ∈ live x) : Produces v x (after v x p x) := by
  obtain ⟨y,w,r,s,sy,sw,iy,iw,pr,ps,sum,mean⟩ := split v box p hp
  apply join p sy.1 sw.1 iy iw pr ps sum mean
  · apply continueWalk p sy unit
    intro i hi
    exact advance v unit y sy.1 i hi
  · apply continueWalk p sw unit
    intro i hi
    exact advance v unit w sw.1 i hi
termination_by (live x).card
decreasing_by
  · exact sy.2.2
  · exact sw.2.2

/-- Gram–Schmidt rounding on the unit cube with exact individual means. -/
theorem gramSchmidt (v : I → V) (unit : ∀ i, ‖v i‖ ≤ 1) (x : I → ℝ) (box : Box x) :
    Produces v x (fun z => 5 * ‖z‖^2) := by
  by_cases ne : (live x).Nonempty
  · obtain ⟨p,hp⟩ := ne
    apply (advance v unit x box p hp).weaken
    intro z
    have cap := budget_start (U := space v x p) (W := ⊤) le_top
      (box p).1 (box p).2 _ z (unit p) (Submodule.mem_top)
    rwa [show (⊤ : Submodule ℝ V).starProjection z = z from
      starProjection_eq_self_iff.mpr (Submodule.mem_top)] at cap
  exact finish v box ne _ (fun _ => by positivity)

/-- A single unbiased signing law has the moment bound simultaneously for all tests. -/
theorem signing (v : I → V) (unit : ∀ i, ‖v i‖ ≤ 1) :
    ∃ m : Sample (I → ℝ), (∀ ω i, m.val ω i = -1 ∨ m.val ω i = 1) ∧
      (∀ i, m.avg (fun y => y i) = 0) ∧
      ∀ z, m.avg (fun y => exp (∑ i, y i * ⟪v i,z⟫)) ≤ exp (20 * ‖z‖^2) := by
  obtain ⟨a,binary,mean,step⟩ := gramSchmidt v unit (fun _ => 1/2) (by intro; norm_num)
  let m : Sample (I → ℝ) := ⟨a.Ω,a.mass,fun ω i => 2 * a.val ω i - 1,a.nonneg,a.norm⟩
  refine ⟨m,?_,?_,?_⟩
  · intro ω i
    change 2 * a.val ω i - 1 = -1 ∨ 2 * a.val ω i - 1 = 1
    rcases binary ω i with h|h <;> norm_num [h]
  · intro i
    change (∑ ω, a.mass ω * (2 * a.val ω i - 1)) = 0
    have eq := mean i
    unfold Sample.avg at eq
    simp only [mul_sub,mul_one,sum_sub_distrib,mul_left_comm _ (2 : ℝ),← mul_sum,a.norm,eq]
    norm_num
  intro z
  have bound := step ((2 : ℝ) • z)
  have cap : 5 * ‖(2 : ℝ) • z‖ ^ 2 = 20 * ‖z‖ ^ 2 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp only [cap] at bound
  apply le_trans _ bound
  change (∑ ω, a.mass ω * exp (∑ i, (2 * a.val ω i - 1)*⟪v i,z⟫)) ≤ _
  apply le_of_eq
  refine sum_congr rfl fun ω _ => ?_
  congr 2
  unfold output
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right]
  ring

end Repetition.Walk
