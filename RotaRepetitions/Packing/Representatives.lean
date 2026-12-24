module

public import RotaRepetitions.Packing.Pivot

/-! A finite distribution of independent representatives with a pointwise
inclusion cap. The constructive convex decomposition here uses two pivots
at each stage, so no integrality or optimization theorem is assumed. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation

namespace RotaPacking

variable {E I : Type*} [DecidableEq E] [Fintype E] [Fintype I]
  {ρ : Finset E → ℕ} {B : I → Finset E} {x y : E → ℚ} {k : ℕ}

structure Rep (ρ : Finset E → ℕ) (B : I → Finset E) (U : Finset E) : Prop where
  sub : U ⊆ univ.biUnion B
  one : ∀ i, (B i ∩ U).card = 1
  indep : ρ U = U.card

def indicator (U : Finset E) (e : E) : ℚ := if e ∈ U then 1 else 0

structure RepLaw (ρ : Finset E → ℕ) (B : I → Finset E)
    (w : Finset E → ℚ) : Prop where
  nn : ∀ U, 0 ≤ w U
  total : ∑ U, w U = 1
  support : ∀ U, w U ≠ 0 → Rep ρ B U

def Realizes (ρ : Finset E → ℕ) (B : I → Finset E) (x : E → ℚ) : Prop :=
  ∃ w, RepLaw ρ B w ∧ ∀ e, (∑ U, w U * indicator U e) = x e

omit [Fintype E] in
theorem mass_indicator (U V : Finset E) :
    mass (indicator U) V = (V ∩ U).card := by
  simp only [mass,indicator,sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]

theorem realizes_single {U : Finset E} (h : Rep ρ B U) :
    Realizes ρ B (indicator U) := by
  let w := fun V => if V = U then (1 : ℚ) else 0
  refine ⟨w,⟨fun V => ?_,by simp [w],fun V hv => ?_⟩,fun e => ?_⟩
  · unfold w
    split <;> norm_num
  · by_cases eq : V = U
    · exact eq.symm ▸ h
    · exact False.elim (hv (ite_eq_right eq))
  · simp [w]

theorem realizes_mix (hx : Realizes ρ B x) (hy : Realizes ρ B y)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Realizes ρ B (fun e => a * x e + b * y e) := by
  obtain ⟨v,hv,cv⟩ := hx
  obtain ⟨w,hw,cw⟩ := hy
  refine ⟨fun U => a * v U + b * w U,⟨fun U => add_nonneg (mul_nonneg ha (hv.nn U))
    (mul_nonneg hb (hw.nn U)),?_,fun U hu => ?_⟩,fun e => ?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,hv.total,hw.total,mul_one,mul_one,hab]
  · by_cases hn : v U = 0
    · exact hw.support U (fun hz => hu (by simp [hn,hz]))
    · exact hv.support U hn
  · simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,cv,cw]

namespace Fractional

theorem realizes_integral (law : RankLaw ρ) (h : Fractional ρ B x)
    (int : ¬ (mixed x).Nonempty) : Realizes ρ B x := by
  classical
  let U := univ.filter fun e => x e = 1
  have eq : x = indicator U := by
    funext e
    rcases boundary law h (e := e) (fun he => int ⟨e,he⟩) with he|he <;>
      simp [indicator,U,he]
  rw [eq]
  apply realizes_single
  constructor
  · intro e he
    by_contra hn
    exact zero_ne_one ((h.support e hn).symm.trans (mem_filter.mp he).2)
  · intro i
    have row := h.rows i
    rw [eq,mass_indicator] at row
    exact_mod_cast row
  · have le := h.rank U
    rw [eq,mass_indicator,inter_self] at le
    exact le_antisymm (law.bound _) (by exact_mod_cast le)

/-- Decompose a point by moving in both directions. Each endpoint adds
a new tight constraint, strictly decreasing the recursion measure. -/
theorem realizes {x : E → ℚ} (law : RankLaw ρ) (sep : Separated B) (h : Fractional ρ B x) :
    Realizes ρ B x := by
  by_cases ne : (mixed x).Nonempty
  · obtain ⟨d,hd,ds,dr,dt⟩ := direction law sep h ne
    obtain ⟨a,ha,hp,cp⟩ := move h hd ds dr dt
    let d' := fun e => -d e
    have neg (U : Finset E) : mass d' U = -mass d U := by simp [mass,d']
    have hd' : ∃ e ∈ mixed x, d' e ≠ 0 := by
      obtain ⟨e,he,z⟩ := hd
      exact ⟨e,he,neg_ne_zero.mpr z⟩
    obtain ⟨b,hb,hm,cm⟩ := move h hd' (fun e he => by simp [d',ds e he])
      (fun i => by rw [neg,dr,neg_zero]) (fun U tu => by rw [neg,dt U tu,neg_zero])
    have pos := add_pos ha hb
    have combine := realizes_mix (realizes law sep hp) (realizes law sep hm)
      (div_nonneg hb.le pos.le) (div_nonneg ha.le pos.le)
      (by rw [← add_div,add_comm b,div_self pos.ne'])
    have eq : (fun e => b / (a+b) * shift x a d e + a / (a+b) * shift x b d' e) = x := by
      funext e
      unfold shift d'
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff pos.ne']
      ring
    exact eq ▸ combine
  · exact realizes_integral law h ne
termination_by room (slack ρ x)
decreasing_by all_goals assumption

end Fractional

/-- Section 10.3. Under the rank-deficit inequalities each occurrence
can have inclusion probability at most 1/k in a distribution supported
on full independent representatives. -/
theorem representatives (law : RankLaw ρ) (sep : Separated B)
    (top : ∀ U, ρ U ≤ Fintype.card I) (hk : 0 < k) (h : Enough ρ B k) :
    ∃ w, RepLaw ρ B w ∧
      ∀ e, (∑ U, w U * indicator U e) ≤ 1 / (k : ℚ) := by
  obtain ⟨x,hx,bd⟩ := fractional_of_enough law sep top hk h
  obtain ⟨w,hw,eq⟩ := Fractional.realizes law sep hx
  exact ⟨w,hw,fun e => (eq e).trans_le (bd e)⟩

end RotaPacking
