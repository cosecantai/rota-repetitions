module
public import RotaRepetitions.Scalar

@[expose] public section
noncomputable section
open Finset
namespace Repetition.Walk

/-- Finite laws, allowing distinct sample points with identical outputs. -/
structure Sample (X : Type*) where
  Ω : Type
  [fin : Fintype Ω]
  mass : Ω → ℝ
  val : Ω → X
  nonneg : ∀ i, 0 ≤ mass i
  norm : ∑ i, mass i = 1

attribute [instance] Sample.fin
variable {X Y : Type*}

namespace Sample

def avg (a : Sample X) (f : X → ℝ) : ℝ := ∑ i, a.mass i * f (a.val i)

def fixed (x : X) : Sample X :=
  ⟨Unit,fun _ => 1,fun _ => x,by simp,by simp⟩

@[simp] theorem avg_fixed (x : X) (f : X → ℝ) : (fixed x).avg f = f x := by
  change (∑ _ : Unit, 1 * f x) = f x
  simp

def mix (a b : Sample X) (r s : ℝ) (pr : 0 ≤ r) (ps : 0 ≤ s) (sum : r+s=1) :
    Sample X := by
  refine ⟨a.Ω ⊕ b.Ω,Sum.elim (fun i => r*a.mass i) (fun i => s*b.mass i),
    Sum.elim a.val b.val,?_,?_⟩
  · rintro (i|i)
    · exact mul_nonneg pr (a.nonneg i)
    exact mul_nonneg ps (b.nonneg i)
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← mul_sum,a.norm,b.norm,mul_one,sum]

theorem avg_mix (a b : Sample X) (r s : ℝ) (pr : 0 ≤ r) (ps : 0 ≤ s) (sum : r+s=1)
    (f : X → ℝ) :
    (mix a b r s pr ps sum).avg f = r*a.avg f + s*b.avg f := by
  change (∑ i : a.Ω ⊕ b.Ω, Sum.elim (fun j => r * a.mass j) (fun j => s * b.mass j) i *
    f (Sum.elim a.val b.val i)) = _
  simp only [avg,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]

theorem avg_mul (a : Sample X) (f : X → ℝ) (t : ℝ) :
    a.avg (fun x => t * f x) = t * a.avg f := by
  simp only [avg,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem avg_const (a : Sample X) (t : ℝ) : a.avg (fun _ => t) = t := by
  simp only [avg,← sum_mul,a.norm,one_mul]

theorem mono (a : Sample X) {f g : X → ℝ} (le : ∀ i, f (a.val i) ≤ g (a.val i)) :
    a.avg f ≤ a.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (a.nonneg i)

def bind (a : Sample X) (b : X → Sample Y) : Sample Y := by
  refine ⟨Σ i, (b (a.val i)).Ω,fun ij => a.mass ij.1 * (b (a.val ij.1)).mass ij.2,
    fun ij => (b (a.val ij.1)).val ij.2,?_,?_⟩
  · exact fun ij => mul_nonneg (a.nonneg ij.1) ((b _).nonneg _)
  · simp only [Fintype.sum_sigma,← mul_sum,Sample.norm,mul_one]

theorem avg_bind (a : Sample X) (b : X → Sample Y) (f : Y → ℝ) :
    (a.bind b).avg f = a.avg (fun x => (b x).avg f) := by
  change (∑ ij : Σ i, (b (a.val i)).Ω, a.mass ij.1 * (b (a.val ij.1)).mass ij.2 *
    f ((b (a.val ij.1)).val ij.2)) = _
  simp only [avg,Fintype.sum_sigma,mul_assoc,← mul_sum]

end Sample
end Repetition.Walk
