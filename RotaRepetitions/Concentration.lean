module
public import RotaRepetitions.Stages
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
open Finset Real
open scoped RealInnerProductSpace
namespace Repetition.Walk

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] {n : ℕ}
open RotaAllocation RotaPacking

/-- The manuscript uses L = 1 + ceiling(log₂ n). -/
def levels (n : ℕ) : ℝ := 1 + (Nat.clog 2 n : ℝ)

theorem rank_le (n : ℕ) : (n : ℝ) ≤ exp (Nat.clog 2 n : ℝ) := by
  have two : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    _ ≤ exp 1 ^ Nat.clog 2 n := pow_le_pow_left₀ (by norm_num) two _
    _ = _ := by rw [← Real.exp_nat_mul,mul_one]

theorem harmonic_bound (n : ℕ) :
    180 * (1 + (harmonic (n-1) : ℝ)) ≤ 360 * levels n := by
  have le : log ((n-1 : ℕ) : ℝ) ≤ Nat.clog 2 n := by
    by_cases zero : n-1=0
    · simp [zero]
    have pos : 0 < ((n-1 : ℕ) : ℝ) := by positivity
    exact (Real.log_le_iff_le_exp pos).mpr (le_trans
      (by exact_mod_cast Nat.sub_le n 1 : ((n-1 : ℕ) : ℝ) ≤ n) (rank_le n))
  unfold levels
  linarith [harmonic_le_one_add_log (n-1),Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]

theorem fee_count (n : ℕ) :
    ((n*n : ℕ) : ℝ) * (exp (360 * levels n) + exp (360 * levels n)) ≤
      exp (363 * levels n) := by
  have two : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have top : (n : ℝ) * n ≤ exp (Nat.clog 2 n : ℝ) * exp (Nat.clog 2 n : ℝ) :=
    mul_self_le_mul_self (Nat.cast_nonneg _) (rank_le n)
  rw [Nat.cast_mul,← two_mul]
  apply (mul_le_mul top (mul_le_mul_of_nonneg_right two (exp_pos _).le)
    (by positivity) (by positivity)).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  unfold levels
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]

theorem Sample.exists_le {X : Type*} (a : Sample X) (g : X → ℝ) :
    ∃ ω, g (a.val ω) ≤ a.avg g := by
  have ne : (univ : Finset a.Ω).Nonempty := by
    by_contra bad
    have eq := not_nonempty_iff_eq_empty.mp bad
    have norm := a.norm
    rw [eq,sum_empty] at norm
    exact zero_ne_one norm
  obtain ⟨ω,_,least⟩ := exists_min_image univ (fun i => g (a.val i)) ne
  exact ⟨ω,(a.avg_const _).symm.trans_le
    (a.mono (f := fun _ => g (a.val ω)) (fun i => least i (mem_univ i)))⟩

/-- Extract one common outcome for all n² coordinates by summing the two tails. -/
theorem coordinate_bound {X : Type*} (a : Sample X) (err : X → E → ℝ)
    (card : Fintype.card E = n*n)
    (mgf : ∀ z : E → ℝ, a.avg (fun x => exp (∑ e, err x e * z e)) ≤
      exp (360 * levels n * ∑ e, (z e)^2)) :
    ∃ ω, ∀ e, |err (a.val ω) e| ≤ 363 * levels n := by
  let g (x : X) e := exp (err x e) + exp (-err x e)
  have bound (e : E) :
      a.avg (fun x => g x e) ≤ exp (360*levels n) + exp (360*levels n) := by
    have pos := mgf (fun u => if u = e then 1 else 0)
    have neg := mgf (fun u => if u = e then -1 else 0)
    simp [ite_pow] at pos neg
    unfold g Sample.avg at *
    rw [show (∑ i, a.mass i * (exp (err (a.val i) e) + exp (-err (a.val i) e))) = _ from
      sum_congr (s₁ := univ) rfl (fun i _ => mul_add (a.mass i)
        (exp (err (a.val i) e)) (exp (-err (a.val i) e))),sum_add_distrib]
    exact add_le_add pos neg
  obtain ⟨ω,least⟩ := a.exists_le (fun x => ∑ e, g x e)
  rw [Sample.avg_sum] at least
  have cap := least.trans (sum_le_sum (fun e _ => bound e))
  rw [sum_const,card_univ,card,nsmul_eq_mul] at cap
  refine ⟨ω,fun e => ?_⟩
  have single : g (a.val ω) e ≤ exp (363 * levels n) :=
    (single_le_sum (f := g (a.val ω)) (fun u _ => by unfold g; positivity)
      (mem_univ e)).trans (cap.trans (fee_count n))
  unfold g at single
  have lh : exp (-err (a.val ω) e) ≤ exp (363 * levels n) :=
    (le_add_of_nonneg_left (exp_pos _).le).trans single
  have rh : exp (err (a.val ω) e) ≤ exp (363 * levels n) :=
    (le_add_of_nonneg_right (exp_pos _).le).trans single
  exact abs_le.mpr ⟨neg_le.mp (exp_le_exp.mp lh),exp_le_exp.mp rh⟩

/-- Theorem 2. A single joint law works for every test vector, with
uniform occurrence means, and some list obeys all additive bounds. -/
theorem matroidConcentration {α : Type*} (M : Matroid α) (lab : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => lab (i,j))) (N : ℕ) :
    ∃ a : Sample (Fin N → Finset (Fin n × Fin n)),
      (∀ ω i, let U := a.val ω i
              (∀ j, (row j ∩ U).card = 1) ∧ Set.InjOn lab ↑U ∧
                M.IsBase (lab '' (U : Set (Fin n × Fin n)))) ∧
      (∀ e, a.avg (fun x => (countAt x e : ℝ)) = (N : ℝ)/n) ∧
      (∀ z : Fin n × Fin n → ℝ,
        a.avg (fun x => exp (∑ e, ((countAt x e : ℝ) - (N : ℝ)/n) * z e))
          ≤ exp (360 * levels n * ∑ e, (z e)^2)) ∧
      ∃ ω, ∀ e, |(countAt (a.val ω) e : ℝ) - (N : ℝ)/n| ≤ 363 * levels n := by
  have sq := matroidSquare M lab hn rank rows
  obtain ⟨a,good,mean,H⟩ := squareLaw sq N
  have mgf (z : Fin n × Fin n → ℝ) :
      a.avg (fun x => exp (∑ e, ((countAt x e : ℝ) - (N : ℝ)/n) * z e))
        ≤ exp (360 * levels n * ∑ e, (z e)^2) :=
    (H z).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (harmonic_bound n) (sum_nonneg fun e _ => sq_nonneg _)))
  refine ⟨a,?_,mean,mgf,coordinate_bound a (fun x e => (countAt x e : ℝ) - (N : ℝ)/n)
    (by simp) mgf⟩
  intro ω i
  let U := a.val ω i
  have valid : Rep (occRank M lab) row U := good ω i
  have size : U.card = n := by
    rw [← sq.sep.sum_inter valid.sub]
    simp [inter_comm U,valid.one]
  have hr : M.eRk (lab '' (U : Set (Fin n × Fin n))) = U.card := by rw [← occRank_cast,valid.indep]
  have same : (lab '' (U : Set (Fin n × Fin n))).encard = (U : Set (Fin n × Fin n)).encard := by
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← hr]
    exact M.eRk_le_encard _
  have hfin := U.finite_toSet.image lab
  have hind : M.Indep (lab '' (U : Set (Fin n × Fin n))) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr
      (by rw [hr,same,Set.encard_coe_eq_coe_finsetCard])
  exact ⟨valid.one,U.finite_toSet.injOn_of_encard_image_eq same,
    hind.isBase_of_eRk_ge hfin (by rw [rank,hr,size])⟩

end Repetition.Walk
