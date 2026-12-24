module
public import RotaRectangular.Trades

public import Mathlib.Data.Rat.Floor
/-! Reserve arbitrary rainbow bases at polynomial cost after splitting
along tight rank tests. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ σ : Finset E → ℕ} {B : Fin n → Finset E}

def splitRank (ρ : Finset E → ℕ) (A T : Finset E) :=
  ρ (T ∩ A) + (ρ (T ∪ A) - ρ A)

omit [Fintype E] in
theorem splitLe (law : RankLaw ρ) (A T : Finset E) : splitRank ρ A T ≤ ρ T := by
  have := law.sub T A
  have := law.mono (show A ⊆ T ∪ A from subset_union_right)
  unfold splitRank
  omega

omit [Fintype E] in
theorem splitLaw (law : RankLaw ρ) (A : Finset E) : RankLaw (splitRank ρ A) := by
  constructor
  · exact fun T => (splitLe law A T).trans (law.bound T)
  · intro S T sub
    exact Nat.add_le_add (law.mono (inter_subset_inter sub Subset.rfl))
      (Nat.sub_le_sub_right (law.mono (union_subset_union sub Subset.rfl)) _)
  · intro S T
    have h₁ := law.sub (S ∩ A) (T ∩ A)
    have h₂ := (residual_law law A).sub S T
    unfold splitRank
    have eq (U : Finset E) : ρ (U ∪ A) - ρ A = residual ρ A U := by
      rw [union_comm]; rfl
    simp only [eq]
    rw [show S ∩ A ∩ (T ∩ A) = S ∩ T ∩ A by ext; simp only [mem_inter]; tauto,
      ← union_inter_distrib_right] at h₁
    omega

theorem splitSquare (h : Square ρ B) (A : Finset E) (tight : A.card = n * ρ A) :
    Square (splitRank ρ A) B := by
  have le (i) (_ : i ∈ univ) : (A ∩ B i).card ≤ ρ A := by
    rw [← indep_subset h.law ((h.base i).trans (h.size i).symm)
      (show A ∩ B i ⊆ B i from inter_subset_right)]
    exact h.law.mono inter_subset_left
  have all : (∑ i, (A ∩ B i).card) = ∑ _i : Fin n, ρ A := by
    rw [h.sep.sum_inter (by rw [h.cover]; exact subset_univ _)]
    simp [tight]
  refine ⟨splitLaw h.law A,h.sep,h.cover,h.size,?_,?_⟩
  · intro i
    have eq := (sum_eq_sum_iff_of_le le).mp all i (mem_univ _)
    have top := h.law.mono (show B i ⊆ B i ∪ A from subset_union_left)
    rw [h.base] at top
    have high := (splitLe h.law A (B i)).trans_eq (h.base i)
    unfold splitRank at high ⊢
    rw [inter_comm,indep_subset h.law ((h.base i).trans (h.size i).symm) inter_subset_right]
    rw [inter_comm,indep_subset h.law ((h.base i).trans (h.size i).symm) inter_subset_right] at high
    omega
  · have le := (h.law.mono (subset_univ A)).trans_eq h.full
    simp [splitRank,h.full,Nat.add_sub_of_le le]

def Saturated (ρ : Finset E → ℕ) (B : Fin n → Finset E) : Prop :=
  ∀ A, A.card = n * ρ A → ∀ R, Rep ρ B R → (A ∩ R).card = ρ A

theorem refinement (h : Square ρ B) :
    ∃ σ, Square σ B ∧ (∀ U, σ U ≤ ρ U) ∧ Saturated σ B := by
  classical
  let good (f : Finset E → Fin (n+1)) := Square (fun U => (f U).val) B ∧
    ∀ U, (f U).val ≤ ρ U
  let F := univ.filter good
  have bound (A : Finset E) : ρ A < n+1 :=
    Nat.lt_succ_of_le ((h.law.mono (subset_univ A)).trans_eq h.full)
  have start : F.Nonempty :=
    ⟨fun U => ⟨ρ U,bound U⟩,mem_filter.mpr ⟨mem_univ _,h,fun _ => le_rfl⟩⟩
  obtain ⟨f,mem,least⟩ := exists_min_image F (fun f => ∑ U, (f U).val) start
  let σ (U : Finset E) := (f U).val
  obtain ⟨sq,le⟩ : Square σ B ∧ ∀ U, σ U ≤ ρ U := (mem_filter.mp mem).2
  refine ⟨σ,sq,le,?_⟩
  intro A tight R hr
  have spl := splitSquare sq A tight
  have smaller := splitLe sq.law A
  have low (U) := (smaller U).trans (le U)
  let g (U : Finset E) : Fin (n+1) := ⟨splitRank σ A U,(low U).trans_lt (bound U)⟩
  have mg : g ∈ F := mem_filter.mpr ⟨mem_univ _,spl,low⟩
  have eq : (∑ U, splitRank σ A U) = ∑ U, σ U :=
    le_antisymm (sum_le_sum fun U _ => smaller U) (least g mg)
  have same := (sum_eq_sum_iff_of_le (fun U _ => smaller U)).mp eq R (mem_univ _)
  have card : R.card = n := by
    rw [← sq.sep.sum_inter hr.sub]
    simp [inter_comm R,hr.one]
  have full := hr.indep.trans card
  have lo := sq.law.mono (show R ⊆ R ∪ A from subset_union_left)
  have hi := (sq.law.mono (subset_univ (R ∪ A))).trans_eq sq.full
  have sa := (sq.law.mono (subset_univ A)).trans_eq sq.full
  unfold splitRank at same
  rw [inter_comm,indep_subset sq.law hr.indep inter_subset_right] at same
  omega


def usage (c : Finset E → ℕ) (e : E) := ∑ U, c U * occurs e U

theorem usage_sum (c : Finset E → ℕ) (A : Finset E) :
    (∑ e ∈ A, usage c e) = ∑ U, c U * (A ∩ U).card := by
  unfold usage
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [← mul_sum]
  simp [occurs]

theorem exactOn {c : Finset E → ℕ} (good : Valid ρ B c)
    {A : Finset E} {r : ℕ} (exact : ∀ U, Rep ρ B U → (A ∩ U).card = r) :
    (∑ e ∈ A, usage c e) = (∑ U, c U) * r := by
  rw [usage_sum,sum_mul]
  apply sum_congr rfl
  intro U _
  by_cases hc : c U = 0
  · simp [hc]
  rw [exact U (good U hc)]

theorem usage_le (c : Finset E → ℕ) (e : E) : usage c e ≤ ∑ U, c U := by
  apply sum_le_sum
  intro U _
  by_cases mem : e ∈ U <;> simp [occurs,mem]

/-- Reserve an arbitrary integral list on the refined rank law. At
most n units of multiplicity per reserved basis suffice for an exact
fractional completion on that same rank law. -/
theorem reserve (h : Square ρ B) (sat : Saturated ρ B) (pos : 0 < n)
    {c : Finset E → ℕ} (good : Valid ρ B c) (k : ℕ)
    (cap : n * (∑ U, c U) ≤ k) :
    ∃ w : Finset E → ℚ, (∀ U, 0 ≤ w U) ∧ (∑ U, w U) = ↑(k*n - ∑ U, c U) ∧
      (∀ U, w U ≠ 0 → Rep ρ B U) ∧
      ∀ e, (∑ U, w U * indicator U e) = ↑(k - usage c e) := by
  let m := ∑ U, c U
  have low : m ≤ k := (Nat.le_mul_of_pos_left m pos).trans cap
  have le (e : E) : usage c e ≤ k := (usage_le c e).trans low
  let z (e : E) : ℚ := ↑(k - usage c e)
  have balance (A : Finset E) :
      mass z A = ↑((A.card*k) - ∑ e ∈ A, usage c e) := by
    have total : (∑ e ∈ A, usage c e) ≤ A.card*k := by
      simpa using sum_le_sum (s := A) (fun e _ => le e)
    unfold mass z
    rw [Nat.cast_sub total]
    simp [Nat.cast_sub (le _),sum_sub_distrib]
  apply remainder h z (↑(k*n-m : ℕ)) (Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
  · intro i
    rw [balance,h.size,exactOn good (r := 1) (fun U hu => hu.one i),Nat.mul_one,mul_comm]
  · intro A
    rw [balance,← Nat.cast_mul]
    apply Nat.cast_le.mpr
    by_cases tight : A.card = n * ρ A
    · rw [exactOn good (sat A tight),tight,Nat.sub_mul]
      simp [m,mul_comm,mul_left_comm]
    · have strict : A.card + 1 ≤ n * ρ A := lt_of_le_of_ne (h.count A) tight
      have step := Nat.mul_le_mul_right k strict
      rw [add_mul,one_mul,mul_right_comm,mul_comm n k] at step
      have cap' : m * ρ A ≤ k := by
        rw [mul_comm]
        exact (Nat.mul_le_mul_right m ((h.law.mono (subset_univ A)).trans_eq h.full)).trans cap
      rw [Nat.sub_mul]
      omega


def support (w : Finset E → ℚ) := univ.filter fun U => 0 < w U

/-- Sparse positive representation preserving the same tokens, by eliminating
a rational null direction at each step. -/
theorem sparse (w : Finset E → ℚ) (nn : ∀ U, 0 ≤ w U) :
    ∃ v : Finset E → ℚ, (∀ U, 0 ≤ v U) ∧ support v ⊆ support w ∧
      (support v).card ≤ Fintype.card E ∧
      ∀ e, (∑ U, v U * indicator U e) = ∑ U, w U * indicator U e := by
  classical
  by_cases small : (support w).card ≤ Fintype.card E
  · exact ⟨w,nn,Subset.rfl,small,fun _ => rfl⟩
  let A (e : E) := univ.filter (fun U : Finset E => e ∈ U)
  obtain ⟨d,⟨R,hr,ne⟩,off,zero⟩ := null_direction A
    (F := support w) (lt_of_not_ge small)
  let D (U) := if 0 < d R then d U else -d U
  have z (e) : (∑ U, D U * indicator U e) = 0 := by
    have eq : (∑ U, d U * indicator U e) = 0 := by
      simpa [mass,A,indicator,sum_filter] using zero e
    by_cases sign : 0 < d R
    · simpa [D,sign] using eq
    simp [D,sign,eq]
  let S := univ.filter (fun U => 0 < D U)
  have incl : S ⊆ support w := by
    intro U hu
    have pos := (mem_filter.mp hu).2
    by_contra bad
    simp [D,off U bad] at pos
  have mem : R ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold D
    split <;> rcases ne.lt_or_gt with h | h <;> linarith
  obtain ⟨T,ht,least⟩ := exists_min_image S (fun U => w U / D U) ⟨R,mem⟩
  let a := w T / D T
  have dt := (mem_filter.mp ht).2
  have pa : 0 < a := div_pos (mem_filter.mp (incl ht)).2 dt
  let u (U) := w U - a*D U
  have low (U) : 0 ≤ u U := by
    apply sub_nonneg.mpr
    by_cases pd : 0 < D U
    · exact (le_div_iff₀ pd).mp (least U (mem_filter.mpr ⟨mem_univ _,pd⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos pa.le (le_of_not_gt pd)).trans (nn U)
  have sub : support u ⊆ support w := by
    intro U hu
    by_contra bad
    have pos := (mem_filter.mp hu).2
    have nd : w U ≤ 0 := le_of_not_gt (fun p => bad (mem_filter.mpr ⟨mem_univ _,p⟩))
    simp [u,D,off U bad,not_lt.mpr nd] at pos
  have lt : (support u).card < (support w).card := by
    apply card_lt_card
    refine ⟨sub,fun rev => ?_⟩
    have pos := (mem_filter.mp (rev (incl ht))).2
    simp [u,a,div_mul_cancel₀ _ dt.ne'] at pos
  obtain ⟨v,pv,vs,sz,eq⟩ := sparse u low
  refine ⟨v,pv,vs.trans sub,sz,fun e => ?_⟩
  rw [eq]
  simp only [u,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,z,mul_zero,sub_zero]
termination_by (support w).card
decreasing_by exact lt


theorem usage_cast (c : Finset E → ℕ) (e : E) :
    (∑ U, (c U : ℚ) * indicator U e) = (usage c e : ℚ) := by
  simp [usage,indicator,occurs]

/-- Rounding any integer marginal vector in the fractional cone leaves
a residual vector of row length at most |E| with all rank inequalities. -/
theorem roundResidual (h : Square ρ B) (pos : 0 < n)
    (z : E → ℕ) (w : Finset E → ℚ) (nn : ∀ U, 0 ≤ w U)
    (valid : ∀ U, w U ≠ 0 → Rep ρ B U)
    (eq : ∀ e, (∑ U, w U * indicator U e) = (z e : ℚ)) :
    ∃ (c : Finset E → ℕ) (y : E → ℕ) (t : ℕ), Valid ρ B c ∧
      (∀ e, usage c e + y e = z e) ∧ t ≤ Fintype.card E ∧
      (∀ i, (∑ e ∈ B i, y e) = t) ∧ (∀ A, (∑ e ∈ A, y e) ≤ t * ρ A) := by
  obtain ⟨v,nv,sub,sz,ve⟩ := sparse w nn
  let c (U) := ⌊v U⌋₊
  let u (U) : ℚ := v U - c U
  have nu (U) : 0 ≤ u U := sub_nonneg.mpr (Nat.floor_le (nv U))
  have good (U) (p : 0 < v U) : Rep ρ B U :=
    valid U (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,p⟩))).2.ne'
  have ok : Valid ρ B c := by
    intro U nonzero
    exact good U (lt_of_le_of_ne (nv U) (fun zero => nonzero (by simp [c,← zero])))
  have supp (U) (ne : u U ≠ 0) : Rep ρ B U := by
    apply good
    have lo : 0 ≤ (c U : ℚ) := Nat.cast_nonneg _
    have strict := lt_of_le_of_ne (nu U) ne.symm
    unfold u at strict
    linarith
  have thin : ∑ U, u U ≤ (Fintype.card E : ℚ) := by
    have suble (U) (_ : U ∈ univ) : u U ≤ indicator (support v) U := by
      by_cases pv : 0 < v U
      · have lt : v U < (c U : ℚ) + 1 := Nat.lt_floor_add_one _
        simp [indicator,support,pv,u]
        linarith
      have low : 0 ≤ (c U : ℚ) := Nat.cast_nonneg _
      have non : 0 ≤ indicator (support v) U := by unfold indicator; split <;> norm_num
      unfold u
      linarith
    apply (sum_le_sum suble).trans
    simpa [indicator] using (show ((support v).card : ℚ) ≤ Fintype.card E by exact_mod_cast sz)
  let y (e) := z e - usage c e
  have rem (e) : (∑ U, u U * indicator U e) = (z e : ℚ) - usage c e := by
    simp only [u,sub_mul,sum_sub_distrib,usage_cast,ve,eq]
  have le (e) : usage c e ≤ z e := by
    have non : 0 ≤ ∑ U, u U * indicator U e :=
      sum_nonneg fun U _ => mul_nonneg (nu U) (by unfold indicator; split <;> norm_num)
    rw [rem] at non
    exact_mod_cast (sub_nonneg.mp non)
  have test (A : Finset E) :
      ((∑ e ∈ A, y e : ℕ) : ℚ) = ∑ U, u U * (A ∩ U).card := by
    simp only [y,Nat.cast_sum,Nat.cast_sub (le _),← rem]
    rw [sum_comm]
    refine sum_congr rfl fun U _ => ?_
    rw [← mul_sum]
    exact congrArg (u U * ·) (mass_indicator U A)
  have rows (i) : ((∑ e ∈ B i, y e : ℕ) : ℚ) = ∑ U, u U := by
    rw [test]
    apply sum_congr rfl
    intro U _
    by_cases zero : u U = 0
    · simp [zero]
    simp [(supp U zero).one]
  let t := ∑ e ∈ B ⟨0,pos⟩, y e
  have len : (t : ℚ) = ∑ U, u U := rows _
  refine ⟨c,y,t,ok,fun e => Nat.add_sub_of_le (le e),?_,fun i => ?_,fun A => ?_⟩
  · exact_mod_cast len.trans_le thin
  · exact_mod_cast (rows i).trans len.symm
  · apply Nat.cast_le (α := ℚ) |>.mp
    rw [test,Nat.cast_mul,len,sum_mul]
    apply sum_le_sum
    intro U _
    by_cases zero : u U = 0
    · simp [zero]
    apply mul_le_mul_of_nonneg_left _ (nu U)
    rw [← indep_subset h.law (supp U zero).indep
      (show A ∩ U ⊆ U from inter_subset_right)]
    exact_mod_cast h.law.mono (show A ∩ U ⊆ A from inter_subset_left)

/-- The rank refinement is chosen before the reserve. Every feasible
reserve on this refinement extends to an integral partial decomposition
with a balanced residual of length at most n². -/
theorem reserveAndRound (h : Square ρ B) (pos : 0 < n) :
    ∃ σ, Square σ B ∧ (∀ U, σ U ≤ ρ U) ∧
      (∀ U, Rep σ B U → Rep ρ B U) ∧
      ∀ c, Valid σ B c → ∀ k : ℕ, n * (∑ U, c U) ≤ k →
        ∃ (b : Finset E → ℕ) (y : E → ℕ) (t : ℕ), Valid σ B b ∧
          (∀ e, usage c e + usage b e + y e = k) ∧ t ≤ n*n ∧
          (∀ i, (∑ e ∈ B i, y e) = t) ∧ (∀ A, (∑ e ∈ A, y e) ≤ t * σ A) := by
  obtain ⟨σ,sq,le,sat⟩ := refinement h
  refine ⟨σ,sq,le,fun U hu => ⟨hu.sub,hu.one,
    le_antisymm (h.law.bound U) (hu.indep.symm.trans_le (le U))⟩,?_⟩
  intro c good k cap
  obtain ⟨w,nn,_,valid,eq⟩ := reserve sq sat pos good k cap
  obtain ⟨b,y,t,v,bal,sz,rows,tests⟩ := roundResidual sq pos
    (fun e => k - usage c e) w nn valid eq
  have card : Fintype.card E = n*n := by
    rw [← card_univ,← h.cover,card_biUnion (h.sep.pairwise _)]
    simp [h.size]
  refine ⟨b,y,t,v,fun e => ?_,sz.trans_eq card,rows,tests⟩
  rw [add_assoc,bal]
  exact Nat.add_sub_of_le ((usage_le c e).trans ((Nat.le_mul_of_pos_left _ pos).trans cap))

end Repetition
