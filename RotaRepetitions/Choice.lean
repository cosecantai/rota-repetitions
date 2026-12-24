module
public import RotaRepetitions.Groups
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
open Finset Real
open scoped RealInnerProductSpace
namespace Repetition.Walk

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] {n : ℕ}

def energy (C : Finset E) (z : E → ℝ) := ∑ e ∈ C, (z e)^2

def later (C : Fin (n+1) → Finset E) (z : E → ℝ) := ∑ j : Fin n, energy (C j.succ) z

def charge (C : Fin (n+1) → Finset E) (z : E → ℝ) :=
  180 * (energy (C 0) z + later C z / n)

def readout (F : I → Fin (n+1) → Fin (n+1) → E) (x : I → Fin (n+1)) (z : E → ℝ) :=
  ∑ i, (z (F i 0 (x i)) - (∑ j : Fin n, z (F i j.succ (x i)))/n)

def axis (n : ℕ) (j : Fin (n+1)) : ℝ := if j = 0 then 1/2 else -((√n)⁻¹/2)
def probe (n : ℕ) (j : Fin (n+1)) : ℝ := if j = 0 then 2 else 2*(√n)⁻¹

theorem axis_sq (j : Fin n) : (axis n j.succ)^2 = (n : ℝ)⁻¹/4 := by
  simp only [axis,Fin.succ_ne_zero,ite_false,neg_sq,div_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

theorem probe_sq (j : Fin n) : (probe n j.succ)^2 = 4*(n : ℝ)⁻¹ := by
  simp only [probe,Fin.succ_ne_zero,ite_false,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

abbrev Tests (E : Type*) (n : ℕ) := EuclideanSpace ℝ (Fin (n+1) × E)

def options (F : I → Fin (n+1) → Fin (n+1) → E) (i : I) (t : Fin (n+1)) :
    Tests E n :=
  WithLp.toLp 2 fun q => if F i q.1 t = q.2 then axis n q.1 else 0

def test (C : Fin (n+1) → Finset E) (z : E → ℝ) : Tests E n :=
  WithLp.toLp 2 fun q => if q.2 ∈ C q.1 then probe n q.1 * z q.2 else 0

omit [DecidableEq I] [Fintype I] in
theorem options_norm (F : I → Fin (n+1) → Fin (n+1) → E) (i : I) (t : Fin (n+1)) :
    ‖options F i t‖ ≤ 1 := by
  have val : ‖options F i t‖^2 = ∑ j : Fin (n+1), (axis n j)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    simp [options,ite_pow]
  rw [Fin.sum_univ_succ] at val
  have zero : axis n 0 = 1/2 := by simp [axis]
  simp only [zero,axis_sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at val
  by_cases hn : (n : ℝ) = 0
  · rw [hn] at val; nlinarith
  have eq : (n : ℝ) * ((n : ℝ)⁻¹ / 4) = 1/4 := by field_simp
  rw [eq] at val
  nlinarith

omit [DecidableEq I] [Fintype I] in
theorem test_norm (C : Fin (n+1) → Finset E) (z : E → ℝ) :
    45 * ‖test C z‖^2 = charge C z := by
  have val : ‖test C z‖^2 = ∑ j, (probe n j)^2 * energy (C j) z := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    simp [test,ite_pow,mul_pow,energy,mul_sum]
  rw [val,Fin.sum_univ_succ]
  have zero : probe n 0 = 2 := by simp [probe]
  simp only [zero,probe_sq,← mul_sum]
  unfold charge later
  ring

omit [DecidableEq I] in
theorem option_score (F : I → Fin (n+1) → Fin (n+1) → E) (C : Fin (n+1) → Finset E)
    (inc : ∀ i j t, F i j t ∈ C j) (x : I → Fin (n+1)) (z : E → ℝ) :
    score (options F) x (test C z) = readout F x z := by
  refine sum_congr rfl fun i _ => ?_
  have val : ⟪options F i (x i), test C z⟫ =
      ∑ j, axis n j * probe n j * z (F i j (x i)) := by
    rw [PiLp.inner_apply,Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single (F i j (x i))]
    · simp [options,test,inc]; ring
    · intro e _ ne; simp [options,Ne.symm ne]
    · simp
  rw [val,Fin.sum_univ_succ]
  have zero : axis n 0 * probe n 0 = 1 := by norm_num [axis,probe]
  have pair (j : Fin n) : axis n j.succ * probe n j.succ = -(n : ℝ)⁻¹ := by
    simp only [axis,probe,Fin.succ_ne_zero,ite_false]
    rw [show -((√(n:ℝ))⁻¹/2) * (2*(√(n:ℝ))⁻¹) = -((√(n:ℝ))^2)⁻¹ by rw [← inv_pow]; ring,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [zero,one_mul,pair,← mul_sum]
  ring

def forecast (B : I → Fin n → Finset E) (z : E → ℝ) :=
  ∑ i, ∑ j, uniform (B i j) z

def removeRow (B : I → Fin (n+1) → Finset E)
    (F : I → Fin (n+1) → Fin (n+1) → E) (x : I → Fin (n+1)) (i : I) (j : Fin n) :=
  (B i j.succ).erase (F i j.succ (x i))

def takeRow (F : I → Fin (n+1) → Fin (n+1) → E) (x : I → Fin (n+1)) (z : E → ℝ) :=
  ∑ i, z (F i 0 (x i))

omit [DecidableEq I] [Fintype E] [DecidableEq E] in
theorem Sample.avg_sum {X : Type*} (a : Sample X) (f : X → I → ℝ) :
    a.avg (fun x => ∑ i, f x i) = ∑ i, a.avg (fun x => f x i) := by
  simp only [Sample.avg,mul_sum]
  rw [sum_comm]

omit [DecidableEq I] [Fintype E] in
theorem centering (B : I → Fin (n+1) → Finset E)
    (F : I → Fin (n+1) → Fin (n+1) → E)
    (perm : ∀ i j, ∃ e : Fin (n+1) ≃ ↥(B i j), ∀ t, F i j t = (e t).val)
    (x : I → Fin (n+1)) (z : E → ℝ) :
    takeRow F x z + forecast (removeRow B F x) z - forecast B z =
      readout F x z -
      ∑ i, uniform univ (fun t => z (F i 0 t) - (∑ j : Fin n, z (F i j.succ t))/n) := by
  have size i j : (B i j).card = n+1 := by
    obtain ⟨e,_⟩ := perm i j
    simpa using (Fintype.card_congr e).symm
  have mem i j t : F i j t ∈ B i j := by
    obtain ⟨e,h⟩ := perm i j
    rw [h]
    exact (e t).property
  have total i j : ∑ t, z (F i j t) = ∑ a ∈ B i j, z a := by
    obtain ⟨e,h⟩ := perm i j
    simp only [h]
    rw [Equiv.sum_comp e (fun t => z t.val)]
    exact sum_coe_sort _ _
  unfold takeRow forecast readout
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ (fun j => uniform (B i j) z)]
  have change (j : Fin n) :
      uniform (removeRow B F x i j) z - uniform (B i j.succ) z =
      - z (F i j.succ (x i)) / n + (∑ t, z (F i j.succ t)) / n / ((n : ℝ)+1) := by
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
    unfold uniform removeRow
    rw [card_erase_of_mem (mem i j.succ (x i)),size,Nat.add_sub_cancel,total,
      sum_erase_eq_sub (mem i j.succ (x i)),Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have eq := sum_congr (s₁ := univ) rfl (fun j _ => change j)
  simp only [sum_sub_distrib,sum_add_distrib,← sum_div,sum_neg_distrib] at eq
  have zero : uniform (B i 0) z = (∑ t, z (F i 0 t)) / ((n:ℝ)+1) := by
    simp only [uniform,total,size,Nat.cast_add,Nat.cast_one]
  rw [zero]
  unfold uniform at *
  rw [sum_sub_distrib,← sum_div,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  rw [sum_comm (f := fun t (j : Fin n) => z (F i j.succ t))]
  rw [neg_div] at eq
  rw [sub_div]
  linarith

theorem chooseRound (B : I → Fin (n+1) → Finset E)
    (F : I → Fin (n+1) → Fin (n+1) → E)
    (perm : ∀ i j, ∃ e : Fin (n+1) ≃ ↥(B i j), ∀ t, F i j t = (e t).val)
    (C : Fin (n+1) → Finset E) (sub : ∀ i j, B i j ⊆ C j) :
    ∃ a : Sample (I → Fin (n+1)),
      (∀ z, a.avg (fun x => takeRow F x z + forecast (removeRow B F x) z) = forecast B z) ∧
      ∀ z, a.avg (fun x => exp (takeRow F x z + forecast (removeRow B F x) z - forecast B z))
        ≤ exp (charge C z) := by
  obtain ⟨a,_,marg,mgf⟩ := grouped (options F) (options_norm F) univ (by simp)
  let name (z : E → ℝ) (i : I) t := z (F i 0 t) - (∑ j : Fin n, z (F i j.succ t))/n
  let target (z : E → ℝ) := ∑ i, uniform univ (name z i)
  have raw (z) : a.avg (fun x => readout F x z) = target z := by
    unfold readout target
    rw [Sample.avg_sum]
    exact sum_congr rfl fun i _ => marg i (name z i)
  refine ⟨a,?_,?_⟩
  · intro z
    have fct : (fun x => takeRow F x z + forecast (removeRow B F x) z) =
        fun x => readout F x z + (forecast B z - target z) := by
      funext x
      have h := centering B F perm x z
      unfold target name
      linarith
    rw [fct]
    have eq := raw z
    unfold Sample.avg at *
    rw [show (∑ i, a.mass i * (readout F (a.val i) z + (forecast B z - target z))) =
          _ from sum_congr (s₁ := univ) rfl (fun i _ =>
          mul_add (a.mass i) (readout F (a.val i) z) (forecast B z - target z)),
        sum_add_distrib,eq,← sum_mul,a.norm]
    ring
  intro z
  have inc (i j t) : F i j t ∈ C j := by
    obtain ⟨e,h⟩ := perm i j
    rw [h]; exact sub i j (e t).property
  have ctr : center (options F) univ (test C z) = target z := by
    have μ := raw z
    rw [← μ]
    have h : (fun x => readout F x z) = fun x => score (options F) x (test C z) :=
      funext fun x => (option_score F C inc x z).symm
    rw [h]
    unfold score center
    rw [Sample.avg_sum]
    exact sum_congr rfl fun i _ => (marg i (fun j => ⟪options F i j,test C z⟫)).symm
  have step := mgf (test C z)
  simp only [option_score F C inc,ctr,test_norm] at step
  simp only [centering B F perm]
  exact step

end Repetition.Walk
