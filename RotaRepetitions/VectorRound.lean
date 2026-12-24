module
public import RotaRepetitions.FeatureRound
public import RotaRepetitions.Bank

@[expose] public section
noncomputable section
open Finset Real RotaAllocation RotaPacking
open scoped RealInnerProductSpace
namespace Repetition.Walk

variable {X Q : Type*} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] {n : ℕ}

omit [Fintype X] [DecidableEq X] [DecidableEq Q] in
theorem radiusExtract (a : Sample X) (err : X → Q → ℝ) (d : ℝ) (dh : 0 < d)
    (card : Fintype.card Q ≤ n*n+n*n)
    (mgf : ∀ q (u : ℝ), a.avg (fun x => exp (err x q * (u / d))) ≤
      exp (45 * u^2)) :
    ∃ ω, ∀ q, |err (a.val ω) q| ≤ 49*√(levels n)*d := by
  let l := √(levels n)
  have lh : 0 < l := by unfold l levels; positivity
  have ls : l^2 = levels n := Real.sq_sqrt (by unfold levels; positivity)
  let g x q := exp (err x q * (l/d)) + exp (err x q * (-l/d))
  have bound q :
      a.avg (fun x => g x q) ≤ exp (45*levels n) + exp (45*levels n) := by
    have pos := mgf q l
    have neg := mgf q (-l)
    rw [ls] at pos
    rw [neg_sq,ls] at neg
    simp only [g,Sample.avg,mul_add,sum_add_distrib]
    exact add_le_add pos neg
  obtain ⟨ω,least⟩ := a.exists_le (fun x => ∑ q, g x q)
  rw [Sample.avg_sum] at least
  have cap := least.trans (sum_le_sum (fun q _ => bound q))
  rw [sum_const,card_univ,nsmul_eq_mul] at cap
  have card' : (Fintype.card Q : ℝ) ≤ ((n*n+n*n : ℕ):ℝ) := by exact_mod_cast card
  refine ⟨ω,fun q => ?_⟩
  have single : g (a.val ω) q ≤ exp (49 * levels n) :=
    (single_le_sum (f := g (a.val ω)) (fun u _ => by unfold g; positivity)
      (mem_univ q)).trans (cap.trans ((mul_le_mul_of_nonneg_right card' (by positivity)).trans (union_cost n)))
  unfold g at single
  have lo := exp_le_exp.mp ((le_add_of_nonneg_left (exp_pos _).le).trans single)
  have hi := exp_le_exp.mp ((le_add_of_nonneg_right (exp_pos _).le).trans single)
  have bd (x : ℝ) (le : x * (l/d) ≤ 49 * levels n) : x ≤ 49*l*d := by
    rw [← mul_div_assoc,div_le_iff₀ dh,← ls] at le
    apply le_of_mul_le_mul_right _ lh
    linarith
  apply abs_le.mpr
  refine ⟨neg_le.mp (bd _ ?_),bd _ hi⟩
  rwa [neg_mul,← mul_neg,← neg_div]

theorem roundVector (F : X → Q → ℝ) (D : ℝ) (pos : 0 < D) (card : Fintype.card Q ≤ n*n+n*n)
    (w : X → ℚ) (nn : ∀ x, 0 ≤ w x) (t : ℕ) (len : ∑ x, w x = t)
    (bd : ∀ x, w x ≠ 0 → ∑ q, (F x q)^2 ≤ D^2) :
    ∃ b : X → ℕ, (∀ x, w x = 0 → b x = 0) ∧ (∑ x, b x) = t ∧
      ∀ q, |(∑ x, (b x:ℝ) * F x q) - ∑ x, (w x:ℝ) * F x q| ≤ 49*√(levels n)*D := by
  classical
  by_cases zero : t = 0
  · have wz (x : X) : w x = 0 := by
      refine le_antisymm ?_ (nn x)
      apply (single_le_sum (f := w) (fun i _ => nn i) (mem_univ x)).trans
      simp [len,zero]
    refine ⟨fun _ => 0,by simp,by simp [zero],fun q => ?_⟩
    simp only [wz,Nat.cast_zero,Rat.cast_zero,zero_mul,sum_const_zero,sub_zero,abs_zero]
    positivity
  let d := ∏ x, (w x).den
  have dp : 0 < d := prod_pos fun x _ => (w x).den_pos
  choose m hm using fun x => clearDen (w x) (nn x) d
    (dvd_prod_of_mem (fun y => (w y).den) (mem_univ x))
  let J := Σ x, Fin (m x)
  have size : Fintype.card J = d*t := by
    simp only [J,Fintype.card_sigma,Fintype.card_fin]
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_sum,Nat.cast_mul]
    simp only [hm,← mul_sum,len]
  let V (_ : Fin t) (j : J) : EuclideanSpace ℝ Q := WithLp.toLp 2 fun q => F j.1 q / D
  have unit i (j : J) : ‖V i j‖ ≤ 1 := by
    have ne : w j.1 ≠ 0 := by
      intro hz
      have eq := hm j.1
      simp [hz] at eq
      exact (Nat.zero_lt_of_lt j.2.isLt).ne' eq
    have norm : ‖V i j‖^2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change (∑ q, (F j.1 q / D)^2) ≤ 1
      simp only [div_pow,← sum_div]
      exact (div_le_one (by positivity)).mpr (bd j.1 ne)
    nlinarith
  obtain ⟨a,_,_,mgf⟩ := grouped V unit univ
    (by rw [card_univ,size]; exact Nat.mul_pos dp (Nat.pos_of_ne_zero zero))
  let count (y : Fin t → J) (x : X) : ℕ := ∑ i, if (y i).1 = x then 1 else 0
  let err (y : Fin t → J) (q : Q) :=
    (∑ x, (count y x:ℝ) * F x q) - ∑ x, (w x:ℝ) * F x q
  have coord (q) (u : ℝ) :
      a.avg (fun y => exp (err y q * (u / D))) ≤ exp (45*u^2) := by
    let z := EuclideanSpace.single q u
    let r := u / D
    have test (i) (j : J) : ⟪V i j, z⟫ = F j.1 q * r := by
      rw [EuclideanSpace.inner_single_right]
      simp [V,r]; ring
    have cost : ‖z‖^2 = u^2 := by simp [z]
    have readout (y : Fin t → J) : score V y z = (∑ x, (count y x:ℝ) * F x q) * r := by
      simp only [score,test,count,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [ite_mul]
    have pre : center V univ z = (∑ x, (w x:ℝ) * F x q)*r := by
      simp only [center,uniform,test,card_univ,size,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hs : (∑ j : J, F j.1 q * r) =
          (d : ℝ) * (∑ x, (w x:ℝ) * F x q)*r := by
        rw [Fintype.sum_sigma]
        have eq (x) : (m x : ℝ) = (d : ℝ) * (w x : ℝ) := by exact_mod_cast hm x
        change (∑ x, ∑ _ : Fin (m x), F x q * r) = _
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eq,mul_sum,sum_mul,mul_assoc]
      rw [hs,Nat.cast_mul]
      have tp : 0 < t := Nat.pos_of_ne_zero zero
      field_simp
    have moment := mgf z
    simp only [readout,pre,cost,← sub_mul] at moment
    exact moment
  obtain ⟨ω,ok⟩ := radiusExtract a err D pos card coord
  refine ⟨count (a.val ω),?_,?_,?_⟩
  · intro x h
    apply sum_eq_zero
    intro i _
    have none : m x = 0 := by
      have hh := hm x
      simp [h] at hh
      exact hh
    apply ite_eq_right
    intro eq
    have : 0 < m (a.val ω i).1 := Nat.zero_lt_of_lt (a.val ω i).2.isLt
    rw [eq,none] at this
    omega
  · unfold count
    rw [sum_comm]
    simp
  · exact ok

end Repetition.Walk
