module
public import RotaRepetitions.Slope

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
open scoped RealInnerProductSpace
namespace Repetition.Tail
open Walk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    {ρ : Finset E → ℕ} {B : Fin n → Finset E}

def centered (B : Fin n → Finset E) (v : E → V) (T : Finset E) :=
  (∑ e ∈ T, v e) - avg B v

theorem minimum (sq : Square ρ B) (v : E → V) (unit : ∀ e, ‖v e‖ ≤ 1) (w : V) :
    ∃ T, Rep ρ B T ∧ ⟪centered B v T,w⟫ ≤ 0 ∧
      ∀ U, Rep ρ B U → ⟪centered B v T,w⟫ ≤ ⟪centered B v U,w⟫ := by
  classical
  have frame : Frame ρ B := ⟨sq.law,sq.sep,sq.size,sq.base,
    fun U => (sq.law.mono (subset_univ U)).trans_eq sq.full⟩
  obtain ⟨T,ht,lo⟩ := drive frame v unit w (r := 0) le_rfl (by norm_num)
    (c := 1) one_pos 0 le_rfl (-avg B v)
  have bound : ⟪centered B v T,w⟫ ≤ 0 := by
    simpa [centered,sub_eq_neg_add] using lo
  let S := univ.filter (Rep ρ B)
  obtain ⟨U,hu,least⟩ := exists_min_image S (fun U => ⟪centered B v U,w⟫)
    ⟨T,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  exact ⟨U,(mem_filter.mp hu).2,(least T (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans bound,
    fun A ha => least A (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

theorem force {B : Fin (n+1) → Finset E}
    (sq : Square ρ B) (v : E → V) (unit : ∀ e, ‖v e‖ ≤ 1) (w : V)
    (T : Finset E) (ht : Rep ρ B T) (d : ℝ) (id : ⟪centered B v T,w⟫ = d) (non : d ≤ 0)
    (a : ℝ) (nn : 0 ≤ a) :
    ∃ U, Rep ρ B U ∧
      ⟪centered B v U,w⟫ +
        a*potential (slope (n+1)) √((n+1:ℕ):ℝ) (centered B v U) ≤
        d/((n+1:ℕ):ℝ) + a*exp (5*levels (n+1)) := by
  obtain ⟨X,row,⟨b,diag⟩,st⟩ := prescribe sq T ht
  let dx j := jump B v (fun i => X i j) j
  have total : ∑ j, ⟪dx j,w⟫ ≤ d := by
    unfold dx
    rw [← sum_inner,bias B sq.size v X row,real_inner_smul_left]
    have eq : (∑ t, v (X t t)) = ∑ e ∈ T,v e := by
      simp only [diag]
      rw [Equiv.sum_comp b (fun x => v x.val)]
      exact sum_attach _ _
    rw [eq,← centered,id]
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ)⁻¹ by positivity) non]
  obtain ⟨j,_,min⟩ := exists_min_image univ (fun j => ⟪dx j,w⟫) ⟨0,mem_univ _⟩
  have avgj := (sum_le_sum (s := univ) min).trans total
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at avgj
  have low := (le_div_iff₀ (by positivity)).mpr avgj
  have pos := Nat.succ_pos n
  obtain ⟨rp,small⟩ := bounds pos
  have cp : 0 < √((n+1:ℕ):ℝ) := by positivity
  let z := -avg B v + v (X j j)
  let A := fun i => (B (j.succAbove i)).erase (X (j.succAbove i) j)
  obtain ⟨U,hu,le⟩ := drive (st j).1 v unit w rp.le small cp a nn z
  obtain ⟨out,good⟩ := (st j).2 U hu
  have mem i : X i j ∈ B i := by
    obtain ⟨f,hf⟩ := row i
    rw [hf]
    exact (f j).property
  have initial : z + avg A v = dx j := by
    have eq := nextEq B sq.size v (fun i => X i j) mem j
    unfold z A dx
    rw [add_assoc,eq,neg_add_cancel_left]
  have final : z + ∑ e ∈ U, v e = centered B v (insert (X j j) U) := by
    unfold z centered
    rw [sum_insert out]
    abel
  rw [initial,final] at le
  have cost := startCost pos (dx j) (jumpSmall _ _ unit _ _) (Nat.le_succ n)
  refine ⟨_,good,le.trans (add_le_add low ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left cost nn

theorem support (sq : Square ρ B) (pos : 0 < n) (v : E → V) (unit : ∀ e, ‖v e‖ ≤ 1)
    (w : V) :
    ∃ U, Rep ρ B U ∧ ‖centered B v U‖ ≤ 40*√(n:ℝ)*√(levels n) ∧
      (2*(n:ℝ))*⟪centered B v U,w⟫ ≤ 1 ∧
      ∀ T, Rep ρ B T → (2*(n:ℝ))*⟪centered B v U,w⟫ ≤ ⟪centered B v T,w⟫ + 1 := by
  obtain ⟨T,ht,non,min⟩ := minimum sq v unit w
  let d := ⟪centered B v T,w⟫
  let a := (1-d)/exp (10*levels n)
  have dp : d ≤ 0 := non
  have ap : 0 < a := div_pos (by linarith) (exp_pos _)
  have eq : a * exp (10*levels n) = 1-d := div_mul_cancel₀ _ (exp_pos _).ne'
  have np : 0 < (n:ℝ) := by positivity
  have choose : ∃ U, Rep ρ B U ∧
      ⟪centered B v U,w⟫ + a*potential (slope n) √(n:ℝ) (centered B v U) ≤
        d/(n:ℝ) + a*exp (5*levels n) := by
    cases n with
    | zero => omega
    | succ n => exact force sq v unit w T ht d rfl dp a ap.le
  obtain ⟨U,hu,le⟩ := choose
  have key := mul_le_mul_of_nonneg_left (discount n) ap.le
  have step := mul_le_mul_of_nonneg_left le np.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ np.ne'] at step
  have bound : 2*(n:ℝ)*⟪centered B v U,w⟫ ≤ d+1 := by
    have pay : 0 < (n:ℝ)*a*potential (slope n) √(n:ℝ) (centered B v U) :=
      mul_pos (mul_pos np ap) (exp_pos _)
    linarith
  have radius : potential (slope n) √(n:ℝ) (centered B v U) ≤ exp (10*levels n) := by
    apply le_of_mul_le_mul_left _ ap
    have mn : d ≤ ⟪centered B v U,w⟫ := min _ hu
    have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast pos
    rw [eq]
    apply le_of_mul_le_mul_left _ np
    linarith [mul_le_mul_of_nonneg_left mn np.le]
  exact ⟨U,hu,finishCost pos _ radius,bound.trans (by linarith),
    fun A ha => bound.trans (add_le_add_left (min _ ha) _)⟩

end Repetition.Tail
