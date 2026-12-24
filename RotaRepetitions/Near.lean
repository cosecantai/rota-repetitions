module
public import RotaRepetitions.Smaller

@[expose] public section
noncomputable section
open Finset Real RotaPacking RotaAllocation
namespace Repetition.Price
open Tail Walk

variable {X Q E : Type*} [Fintype X] [Fintype Q] [DecidableEq X] [Fintype E]
    [DecidableEq E] {n d t : ℕ} {ρ : Finset E → ℕ} {B : Fin n → Finset E}
    {h : Fin n}

omit [DecidableEq X] [Fintype Q] in
theorem vecSum (v : X → EuclideanSpace ℝ Q) (b : X → ℝ) (q : Q) :
    (∑ x, b x • v x) q = ∑ x, b x * v x q := by
  let L : EuclideanSpace ℝ Q →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Q => ℝ) q
  change L _ = _
  rw [map_sum]
  exact sum_congr rfl fun x _ => by rw [map_smul];rfl

theorem roundNear (v : X → EuclideanSpace ℝ Q) (b : X → ℚ) (target : EuclideanSpace ℝ Q)
    (card : Fintype.card Q ≤ n*n+n*n)
    (nn : ∀ x, 0 ≤ b x) (len : ∑ x, b x = t)
    (near : ‖(∑ x, (b x:ℝ) • v x) - target‖ ≤ 1)
    (D : ℝ) (dp : 0 < D) (bd : ∀ x, b x ≠ 0 → ‖v x‖ ≤ D) :
    ∃ c : X → ℕ, (∀ x, b x = 0 → c x = 0) ∧ (∑ x, c x) = t ∧
      ∀ q, |target q - (∑ x, (c x:ℝ) • v x) q| ≤ 49*√(levels n)*D+1 := by
  classical
  have bound x (m : b x ≠ 0) : ∑ q, (v x q)^2 ≤ D^2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (bd x m) _
  obtain ⟨c,off,mass,err⟩ := roundVector (fun x q => v x q) D dp card b nn t len bound
  refine ⟨c,off,mass,fun q => ?_⟩
  have lo := (PiLp.norm_apply_le _ q).trans near
  rw [Real.norm_eq_abs,PiLp.sub_apply,vecSum] at lo
  rw [abs_sub_comm,vecSum]
  exact (abs_sub_le _ _ _).trans (add_le_add (err q) lo)

def marginNew (n : ℕ) : ℕ := ⌈3920*√(n:ℝ)*Walk.levels n*√(Walk.levels n)⌉₊ + 1

namespace Corrections

variable (C : Corrections ρ B h)

def vec (e : E) : EuclideanSpace ℝ (Signal E n) :=
  WithLp.toLp 2 fun q => (C.weight q e:ℝ)

theorem closeRound (sq : Square ρ B) {z : E → ℕ} (M : Measure ρ B d z) (l : ℕ)
    (size : 2*n*d ≤ d+l*n) :
    ∃ b, Valid ρ B b ∧ (∑ T, b T) = d+l*n ∧
      Tolerable C (fun e => ((z e+l:ℕ):ℤ)-usage b e) (marginNew n) := by
  have p := Nat.zero_lt_of_lt h.isLt
  have lp : 0 < levels n := lt_of_lt_of_le one_pos (levelsRange p).1
  let a := 2*√(levels n)
  let D := a*(40*√(n:ℝ)*√(levels n))
  have ap : 0 < a := by unfold a; positivity
  have dp : 0 < D := by unfold D; positivity
  have unit e : ‖C.vec e‖ ≤ a := by
    have sqr : ‖C.vec e‖^2 ≤ a^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      unfold a
      rw [mul_pow,Real.sq_sqrt lp.le]
      rw [show (2:ℝ)^2 = 4 by norm_num]
      exact C.entry e
    nlinarith
  obtain ⟨b,nn,good,len,near⟩ := innerHull sq p _ ap unit M size
  obtain ⟨u,off,mass,err⟩ := roundNear (centered B C.vec) b _ (signalCard sq p)
    nn len near D dp (fun T m => (good T m).2)
  refine ⟨u,fun T ne => (good T (fun h => ne (off T h))).1,mass,C.tolerates _ _ (fun q => ?_)⟩
  have convert :
      ∑ T, (u T:ℝ) • centered B C.vec T =
        (∑ e, (usage u e:ℝ) • C.vec e) - ((d+l*n:ℕ):ℝ) • avg B C.vec := by
    unfold centered
    rw [sumWeighted,← Nat.cast_sum,mass]
    have pt e : (∑ T, (u T:ℝ)*pointFee e T) = (usage u e:ℝ) := pricePoint u e
    simp only [pt]
  have cap : 49*√(levels n)*D+1 ≤ marginNew n := by
    unfold marginNew
    rw [Nat.cast_succ]
    apply add_le_add_left
    unfold D a
    apply le_trans _ (Nat.le_ceil (3920*√(n:ℝ)*levels n*√(levels n)))
    have eq := Real.sq_sqrt lp.le
    calc
      _ = 3920*√(n:ℝ)*(√(levels n))^2*√(levels n) := by ring
      _ ≤ 3920*√(n:ℝ)*levels n*√(levels n) := by rw [eq]
  have bound := (err q).trans cap
  rw [Tail.target sq p C.vec M l,convert,PiLp.sub_apply,PiLp.sub_apply,sub_sub_sub_cancel_right,
    vecSum,vecSum,← sum_sub_distrib] at bound
  simp only [← sub_mul,vec,WithLp.ofLp_toLp] at bound
  exact_mod_cast bound

end Corrections
end Repetition.Price
