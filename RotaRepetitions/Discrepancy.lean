module
public import RotaRepetitions.Reserve

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]

def floats (u : X → ℚ) := univ.filter fun x => 0 < u x ∧ u x < 1

/-- A finitely supported probability law with rational weights and mean u. -/
def Law {X : Type*} (u : X → ℚ) (P : (X → ℚ) → Prop) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℚ) (b : Ω → X → ℚ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, P (b i)) ∧
    ∀ x, ∑ i, p i * b i x = u x

omit [Fintype X] [DecidableEq X] in
theorem Law.mix {u v : X → ℚ} {P : (X → ℚ) → Prop} (a : Law u P) (b : Law v P)
    (r s : ℚ) (hr : 0 ≤ r) (hs : 0 ≤ s) (sum : r+s=1) :
    Law (fun x => r * u x + s * v x) P := by
  obtain ⟨Ω,_,p,f,np,sp,fp,ep⟩ := a
  obtain ⟨Γ,_,q,g,nq,sq,gq,eq⟩ := b
  refine ⟨Ω ⊕ Γ,inferInstance,Sum.elim (fun i => r * p i) (fun j => s * q j),
    Sum.elim f g,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact mul_nonneg hr (np i)
    exact mul_nonneg hs (nq j)
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← mul_sum,sp,sq,mul_one,sum]
  · rintro (i|j)
    · exact fp i
    exact gq j
  · intro x
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum,ep,eq]

omit [Fintype X] [DecidableEq X] in
theorem Law.change {u : X → ℚ} {P Q : (X → ℚ) → Prop} (h : Law u P)
    (le : ∀ b, P b → Q b) : Law u Q := by
  obtain ⟨Ω,_,p,f,np,sp,fp,ep⟩ := h
  exact ⟨Ω,inferInstance,p,f,np,sp,fun i => le (f i) (fp i),ep⟩

def Step (u : X → ℚ) (A : I → Finset X) (v : X → ℚ) :=
    (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
    (∀ x, x ∉ floats u → v x = u x) ∧ (floats v).card < (floats u).card ∧
    ∀ i, mass v (A i) = mass u (A i)

omit [Fintype I] in
theorem boundaryStep (u : X → ℚ) (box : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (A : I → Finset X) (d : X → ℚ) (non : ∃ r ∈ floats u, d r ≠ 0)
    (off : ∀ x, x ∉ floats u → d x = 0) (zero : ∀ i, mass d (A i) = 0) :
    ∃ t : ℚ, 0 < t ∧ Step u A (fun x => u x + t*d x) := by
  obtain ⟨r,_,ne⟩ := non
  let S := univ.filter fun x => d x ≠ 0
  let cost x := if 0 < d x then (1-u x)/d x else u x/(-d x)
  have nz (x) (hx : x ∈ S) : d x ≠ 0 := (mem_filter.mp hx).2
  have sub : S ⊆ floats u := fun x hx => by
    by_contra bad
    exact nz x hx (off _ bad)
  obtain ⟨s,hs,least⟩ := exists_min_image S cost ⟨r,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  have a : 0 < cost s := by
    have b := (mem_filter.mp (sub hs)).2
    unfold cost
    split
    · exact div_pos (by linarith) (by assumption)
    · exact div_pos b.1 (neg_pos.mpr (by rcases (nz s hs).lt_or_gt with g|g <;> linarith))
  let v x := u x + cost s * d x
  have same (x) (hx : x ∉ floats u) : v x = u x := by simp [v,off x hx]
  have bounds (x) : 0 ≤ v x ∧ v x ≤ 1 := by
    have bx := box x
    unfold v
    rcases lt_trichotomy (d x) 0 with neg|z|pos
    · have b := least x (mem_filter.mpr ⟨mem_univ _,neg.ne⟩)
      simp only [cost,not_lt.mpr neg.le,ite_false] at b
      have le : cost s * (-d x) ≤ u x := (le_div_iff₀ (neg_pos.mpr neg)).mp b
      constructor <;> nlinarith
    · simpa [z] using bx
    · have b := least x (mem_filter.mpr ⟨mem_univ _,pos.ne'⟩)
      simp only [cost,pos,ite_true] at b
      have le : cost s * d x ≤ 1-u x := (le_div_iff₀ pos).mp b
      constructor <;> nlinarith
  refine ⟨cost s,a,?_⟩
  change Step u A v
  refine ⟨bounds,same,card_lt_card ⟨?_,?_⟩,?_⟩
  · intro x hx
    by_contra bad
    have f := (mem_filter.mp hx).2
    rw [same x bad] at f
    exact bad (mem_filter.mpr ⟨mem_univ _,f⟩)
  · intro rev
    have b := (mem_filter.mp (rev (sub hs))).2
    unfold v cost at b
    split at b
    · rw [div_mul_cancel₀ _ (nz s hs)] at b
      linarith
    · rw [div_neg_eq_neg_div,neg_mul,div_mul_cancel₀ _ (nz s hs)] at b
      linarith
  · intro i
    unfold mass
    simp only [v,sum_add_distrib,← mul_sum]
    have q := zero i
    unfold mass at q
    rw [q,mul_zero,add_zero]


theorem splitLawUnit (u : X → ℚ) (box : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (A : I → Finset X) (lt : Fintype.card I < (floats u).card) :
    ∃ (v w : X → ℚ) (r s : ℚ), Step u A v ∧ Step u A w ∧
      0 ≤ r ∧ 0 ≤ s ∧ r + s = 1 ∧ (fun x => r * v x + s * w x) = u := by
  obtain ⟨d,non,off,zero⟩ := null_direction A lt
  obtain ⟨a,pa,va⟩ := boundaryStep u box A d non off zero
  obtain ⟨b,pb,vb⟩ := boundaryStep u box A (fun x => -d x)
    (by simpa using non) (fun x hx => by simp [off x hx])
    (fun i => by simpa [mass] using zero i)
  have p := add_pos pa pb
  refine ⟨_,_,b/(a+b),a/(a+b),va,vb,(div_pos pb p).le,(div_pos pa p).le,?_,?_⟩
  · rw [← add_div,add_comm b a,div_self p.ne']
  · funext x
    field_simp
    ring

/-- Move in a null direction until a coefficient becomes integral. -/
theorem pivotUnit (u : X → ℚ) (box : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (A : I → Finset X) (lt : Fintype.card I < (floats u).card) :
    ∃ v, (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
      (∀ x, x ∉ floats u → v x = u x) ∧ (floats v).card < (floats u).card ∧
      ∀ i, mass v (A i) = mass u (A i) := by
  obtain ⟨d,non,off,zero⟩ := null_direction A lt
  obtain ⟨t,_,step⟩ := boundaryStep u box A d non off zero
  exact ⟨_,step⟩

omit [Fintype X] in
theorem fewHeavy (A : I → Finset X) (F : Finset X) (d : ℕ) (_dp : 0 < d)
    (thin : ∀ x, ∑ i, (if x ∈ A i then 1 else 0 : ℕ) ≤ d) (big : 2 ≤ F.card) :
    (univ.filter fun i => 2*d < (F ∩ A i).card).card + 1 < F.card := by
  let H := univ.filter fun i => 2*d < (F ∩ A i).card
  have ub : (∑ i, (F ∩ A i).card) ≤ F.card * d := by
    have eq (i) : (F ∩ A i).card = ∑ x ∈ F, (if x ∈ A i then 1 else 0 : ℕ) := by
      rw [← sum_filter,filter_mem_eq_inter]
      simp
    simp_rw [eq]
    rw [sum_comm]
    simpa using sum_le_sum (s := F) (fun x _ => thin x)
  have lb : H.card * (2*d+1) ≤ F.card * d := by
    have step : (∑ _i ∈ H, (2*d+1)) ≤ ∑ i ∈ H, (F ∩ A i).card :=
      sum_le_sum fun i hi => (mem_filter.mp hi).2
    simp only [sum_const,smul_eq_mul] at step
    exact step.trans ((sum_le_sum_of_subset (subset_univ H)).trans ub)
  change H.card + 1 < F.card
  by_contra bad
  have bot : F.card ≤ H.card + 1 := by omega
  have hp : 0 < H.card := by omega
  nlinarith

theorem floatCount (u : X → ℚ) (box : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (len : ∃ z : ℤ, ∑ x, u x = z) (ne : (floats u).Nonempty) :
    2 ≤ (floats u).card := by
  by_contra bad
  obtain ⟨z,hz⟩ := len
  obtain ⟨x,only⟩ := card_eq_one.mp (show (floats u).card = 1 by
    have := card_pos.mpr ne
    omega)
  have b := (mem_filter.mp (show x ∈ floats u by simp [only])).2
  let n := ∑ y ∈ univ.erase x, (if u y = 0 then 0 else 1 : ℤ)
  have eq : (n : ℚ) = ∑ y ∈ univ.erase x, u y := by
    unfold n
    rw [Int.cast_sum]
    refine sum_congr rfl fun y hy => ?_
    by_cases zero : u y = 0
    · simp [zero]
    have h : y ∉ floats u := by simpa [only] using (mem_erase.mp hy).1
    have one : u y = 1 := by
      have nz : 0 < u y := lt_of_le_of_ne (box y).1 (Ne.symm zero)
      simp [floats,nz] at h
      exact le_antisymm (box y).2 h
    simp [one]
  rw [← add_sum_erase univ u (mem_univ x),← eq] at hz
  have first : n < z := by exact_mod_cast (by linarith : (n : ℚ) < z)
  have last : z < n+1 := by exact_mod_cast (by linarith : (z : ℚ) < n+1)
  omega

def CanRound (A : I → Finset X) (d : ℕ) (u b : X → ℚ) :=
  (∀ x, b x = 0 ∨ b x = 1) ∧ (∀ x, x ∉ floats u → b x = u x) ∧
  (∑ x, b x) = ∑ x, u x ∧ ∀ i, |mass b (A i) - mass u (A i)| ≤ (2*d : ℕ)

theorem boxLaw (A : I → Finset X) (d : ℕ) (dp : 0 < d)
    (thin : ∀ x, ∑ i, (if x ∈ A i then 1 else 0 : ℕ) ≤ d)
    (u : X → ℚ) (box : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (len : ∃ z : ℤ, ∑ x, u x = z) :
    Law u (CanRound A d u) := by
  classical
  by_cases ne : (floats u).Nonempty
  · let H := univ.filter fun i => 2*d < (floats u ∩ A i).card
    let J : Option ↥H → Finset X := fun j => match j with
      | none => univ
      | some i => A i.val
    have lt : Fintype.card (Option ↥H) < (floats u).card := by
      rw [Fintype.card_option,Fintype.card_coe]
      exact fewHeavy A _ d dp thin (floatCount u box len ne)

    obtain ⟨v,w,r,s,vstep,wstep,pr,ps,sum,eq⟩ := splitLawUnit u box J lt
    have transfer (v : X → ℚ) (step : Step u J v) (b : X → ℚ)
        (hb : CanRound A d v b) : CanRound A d u b := by
      obtain ⟨_,off,_,fixed⟩ := step
      obtain ⟨zero,off',sum,err⟩ := hb
      have eq : ∑ x, v x = ∑ x, u x := fixed none
      have same (x) (hx : x ∉ floats u) : b x = u x := by
        rw [off',off x hx]
        simp only [floats,mem_filter,off x hx]
        simpa only [floats,mem_filter] using hx
      refine ⟨zero,same,sum.trans eq,fun i => ?_⟩
      by_cases large : i ∈ H
      · have keep : mass v (A i) = mass u (A i) := fixed (some ⟨i,large⟩)
        rw [← keep]
        exact err i
      have cap : (floats u ∩ A i).card ≤ 2*d := le_of_not_gt fun g =>
        large (mem_filter.mpr ⟨mem_univ _,g⟩)
      unfold mass
      rw [← sum_sub_distrib]
      have rest : ∑ x ∈ floats u ∩ A i, (b x - u x) = ∑ x ∈ A i, (b x - u x) :=
        sum_subset inter_subset_right fun x hx nh =>
          sub_eq_zero.mpr (same x (fun m => nh (mem_inter.mpr ⟨m,hx⟩)))
      rw [← rest]
      apply (abs_sum_le_sum_abs _ _).trans
      have one (x) : |b x - u x| ≤ 1 := by
        have := box x
        rcases zero x with h|h <;> rw [abs_le] <;> constructor <;> linarith
      apply (sum_le_sum (fun x _ => one x)).trans
      simpa using (show ((floats u ∩ A i).card : ℚ) ≤ ↑(2*d) by exact_mod_cast cap)
    have lo (v : X → ℚ) (a : Step u J v) : ∃ z : ℤ, ∑ x, v x = z := by
      rw [show ∑ x, v x = ∑ x, u x from a.2.2.2 none]
      exact len
    have lv := boxLaw A d dp thin v vstep.1 (lo v vstep)
    have lw := boxLaw A d dp thin w wstep.1 (lo w wstep)
    have out := (lv.change (transfer v vstep)).mix (lw.change (transfer w wstep)) r s pr ps sum
    rw [eq] at out
    exact out
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => u,by simp,by simp,fun _ => ?_,by simp⟩
  refine ⟨fun x => ?_,by simp,rfl,by simp⟩
  by_cases z : u x = 0
  · exact Or.inl z
  have nz : 0 < u x := lt_of_le_of_ne (box x).1 (Ne.symm z)
  exact Or.inr (le_antisymm (box x).2 (le_of_not_gt (fun h =>
    ne ⟨x,mem_filter.mpr ⟨mem_univ _,nz,h⟩⟩)))
termination_by (floats u).card
decreasing_by
  · exact vstep.2.2.1
  · exact wstep.2.2.1

theorem sparseLaw (A : I → Finset X) (d : ℕ) (dp : 0 < d)
    (thin : ∀ x, ∑ i, (if x ∈ A i then 1 else 0 : ℕ) ≤ d)
    (w : X → ℚ) (nn : ∀ x, 0 ≤ w x) (t : ℕ) (len : ∑ x, w x = t) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℚ) (b : Ω → X → ℕ),
      (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧ (∀ x, ∑ ω, p ω * b ω x = w x) ∧
      ∀ ω, (∀ x, w x = 0 → b ω x = 0) ∧ (∑ x, b ω x) = t ∧
        ∀ i, |(↑(∑ x ∈ A i, b ω x) : ℚ) - mass w (A i)| ≤ (2*d : ℕ) := by
  let c x := ⌊w x⌋₊
  let u x := w x - (c x : ℚ)
  have box (x) : 0 ≤ u x ∧ u x ≤ 1 := by
    have a : (c x : ℚ) ≤ w x := Nat.floor_le (nn x)
    have b : w x < (c x : ℚ) + 1 := Nat.lt_floor_add_one _
    unfold u; constructor <;> linarith
  have integral : ∑ x, u x = ((t : ℤ) - ↑(∑ x, c x) : ℤ) := by
    simp [u,sum_sub_distrib,len]

  obtain ⟨Ω,fin,p,b,np,sp,good,mean⟩ := boxLaw A d dp thin u box ⟨_,integral⟩
  refine ⟨Ω,fin,p,fun ω x => c x + ⌊b ω x⌋₊,np,sp,?_,?_⟩
  · intro x
    have val (ω) : ((c x + ⌊b ω x⌋₊ : ℕ) : ℚ) = (c x : ℚ) + b ω x := by
      rcases (good ω).1 x with h|h <;> simp [h]
    simp only [val,mul_add,sum_add_distrib,← sum_mul,sp,mean,u]
    ring
  intro ω
  let v := b ω
  obtain ⟨binary,off,sum,err⟩ := (show CanRound A d u v from good ω)
  let b x := c x + ⌊v x⌋₊
  have val (x) : (b x : ℚ) = (c x : ℚ) + v x := by
    rcases binary x with h|h <;> simp [b,h]
  change (∀ x, w x = 0 → b x = 0) ∧ (∑ x, b x) = t ∧
    ∀ i, |(↑(∑ x ∈ A i, b x) : ℚ) - mass w (A i)| ≤ (2*d : ℕ)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have uz : u x = 0 := by simp [u,c,hx]
    have vz := off x (by simp [floats,uz])
    simp [b,vz,uz,c,hx]
  · apply Nat.cast_injective (R := ℚ)
    simp only [Nat.cast_sum,val,sum_add_distrib,sum,u,sum_sub_distrib,len]
    ring
  · intro i
    have h := err i
    unfold mass u at h
    simp only [sum_sub_distrib] at h
    unfold mass
    simp only [Nat.cast_sum,val,sum_add_distrib]
    rw [show (∑ x ∈ A i, (c x : ℚ)) + (∑ x ∈ A i, v x) - (∑ x ∈ A i, w x) =
        (∑ x ∈ A i, v x) - ((∑ x ∈ A i, w x) - ∑ x ∈ A i, (c x : ℚ)) by ring]
    exact h

theorem roundBox (A : I → Finset X) (d : ℕ) (dp : 0 < d)
    (thin : ∀ x, ∑ i, (if x ∈ A i then 1 else 0 : ℕ) ≤ d)
    (u : X → ℚ) (box : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (len : ∃ z : ℤ, ∑ x, u x = z) :
    ∃ b : X → ℚ, (∀ x, b x = 0 ∨ b x = 1) ∧ (∀ x, x ∉ floats u → b x = u x) ∧
      (∑ x, b x) = ∑ x, u x ∧ ∀ i, |mass b (A i) - mass u (A i)| ≤ (2*d : ℕ) := by
  obtain ⟨Ω,fin,p,b,_,sp,good,_⟩ := boxLaw A d dp thin u box len
  have ne : Nonempty Ω := by
    by_contra! bad
    simp at sp
  exact ⟨_,good (Classical.choice ne)⟩

/-- Sparse incidence rounding with the length held fixed. -/
theorem roundSparse (A : I → Finset X) (d : ℕ) (dp : 0 < d)
    (thin : ∀ x, ∑ i, (if x ∈ A i then 1 else 0 : ℕ) ≤ d)
    (w : X → ℚ) (nn : ∀ x, 0 ≤ w x) (t : ℕ) (len : ∑ x, w x = t) :
    ∃ b : X → ℕ, (∀ x, w x = 0 → b x = 0) ∧ (∑ x, b x) = t ∧
      ∀ i, |(↑(∑ x ∈ A i, b x) : ℚ) - mass w (A i)| ≤ (2*d : ℕ) := by
  obtain ⟨Ω,fin,p,b,_,sp,_,good⟩ := sparseLaw A d dp thin w nn t len
  have ne : Nonempty Ω := by
    by_contra! bad
    simp at sp
  exact ⟨_,good (Classical.choice ne)⟩

end Repetition
