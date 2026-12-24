module
public import RotaRepetitions.Concentration
public import RotaRepetitions.Quartic
public import RotaRepetitions.Spare

@[expose] public section
noncomputable section
open Finset Real RotaAllocation RotaPacking
open scoped RealInnerProductSpace
namespace Repetition.Walk

variable {X Q : Type*} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] {n : ℕ}

def margin (n : ℕ) : ℕ := ⌈49 * √(levels n) * √(2*(n:ℝ))⌉₊

theorem union_cost (n : ℕ) :
    ((n*n+n*n : ℕ) : ℝ) * (exp (45 * levels n) + exp (45 * levels n)) ≤
      exp (49 * levels n) := by
  have two : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  let l : ℝ := Nat.clog 2 n
  have top : (n : ℝ)*n ≤ exp l * exp l := mul_self_le_mul_self (Nat.cast_nonneg _) (rank_le n)
  rw [Nat.cast_add,Nat.cast_mul,← two_mul,← two_mul]
  apply (mul_le_mul (mul_le_mul two top (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right two (exp_pos _).le) (by positivity) (by positivity)).trans
  rw [← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
  unfold levels l
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]

omit [Fintype X] [DecidableEq X] [DecidableEq Q] in
theorem sparse_extract (a : Sample X) (err : X → Q → ℝ) (hn : 0 < n)
    (card : Fintype.card Q = n*n+n*n)
    (mgf : ∀ q (u : ℝ), a.avg (fun x => exp (err x q * (u / √(2*(n:ℝ))))) ≤
      exp (45 * u^2)) :
    ∃ ω, ∀ q, |err (a.val ω) q| ≤ margin n := by
  let d : ℝ := √(2*(n:ℝ))
  let l := √(levels n)
  have dh : 0 < d := by unfold d; positivity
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
  rw [sum_const,card_univ,card,nsmul_eq_mul] at cap
  refine ⟨ω,fun q => ?_⟩
  have single : g (a.val ω) q ≤ exp (49 * levels n) :=
    (single_le_sum (f := g (a.val ω)) (fun u _ => by unfold g; positivity)
      (mem_univ q)).trans (cap.trans (union_cost n))
  unfold g at single
  have lo := exp_le_exp.mp ((le_add_of_nonneg_left (exp_pos _).le).trans single)
  have hi := exp_le_exp.mp ((le_add_of_nonneg_right (exp_pos _).le).trans single)
  have bd (x : ℝ) (le : x * (l/d) ≤ 49 * levels n) : x ≤ 49*l*d := by
    rw [← mul_div_assoc,div_le_iff₀ dh,← ls] at le
    apply le_of_mul_le_mul_right _ lh
    linarith
  apply le_trans _ (Nat.le_ceil _)
  apply abs_le.mpr
  refine ⟨neg_le.mp (bd _ ?_),bd _ hi⟩
  rwa [neg_mul,← mul_neg,← neg_div]

def entryVec (A : Q → Finset X) (n : ℕ) (x : X) : EuclideanSpace ℝ Q :=
  WithLp.toLp 2 fun q => if x ∈ A q then (√(2*(n:ℝ)))⁻¹ else 0

omit [Fintype X] [DecidableEq Q] in
theorem entry_unit (A : Q → Finset X) (hn : 0 < n)
    (thin : ∀ x, ∑ q, (if x ∈ A q then 1 else 0 : ℕ) ≤ 2*n) (x) :
    ‖entryVec A n x‖ ≤ 1 := by
  have h : (∑ q, (if x ∈ A q then 1 else 0 : ℝ)) ≤ 2*(n:ℝ) := by exact_mod_cast thin x
  have b : ‖entryVec A n x‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hh := (div_le_one (by positivity : 0 < 2*(n:ℝ))).mpr h
    rw [sum_div] at hh
    apply le_trans _ hh
    apply sum_le_sum
    intro q _
    change (if x ∈ A q then (√(2*(n:ℝ)))⁻¹ else 0)^2 ≤ _
    split
    · rw [inv_pow,Real.sq_sqrt (by positivity),one_div]
    · simp
  nlinarith

theorem roundFeatures (A : Q → Finset X) (hn : 0 < n) (card : Fintype.card Q = n*n+n*n)
    (thin : ∀ x, ∑ q, (if x ∈ A q then 1 else 0 : ℕ) ≤ 2*n)
    (w : X → ℚ) (nn : ∀ x, 0 ≤ w x) (t : ℕ) (len : ∑ x, w x = t) :
    ∃ b : X → ℕ, (∀ x, w x = 0 → b x = 0) ∧ (∑ x, b x) = t ∧
      ∀ q, |(↑(∑ x ∈ A q, b x) : ℚ) - mass w (A q)| ≤ margin n := by
  classical
  by_cases zero : t = 0
  · have wz (x : X) : w x = 0 := by
      refine le_antisymm ?_ (nn x)
      apply (single_le_sum (f := w) (fun i _ => nn i) (mem_univ x)).trans
      simp [len,zero]
    exact ⟨fun _ => 0,by simp [zero,mass,wz]⟩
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
  let V (_ : Fin t) (j : J) := entryVec A n j.1
  obtain ⟨a,_,_,mgf⟩ := grouped V (fun i j => entry_unit A hn thin _) univ
    (by rw [card_univ,size]; exact Nat.mul_pos dp (Nat.pos_of_ne_zero zero))
  let count (y : Fin t → J) (x : X) : ℕ := ∑ i, if (y i).1 = x then 1 else 0
  let err (y : Fin t → J) (q : Q) :=
    (↑(∑ x ∈ A q, count y x) : ℝ) - (mass w (A q) : ℝ)
  have coord (q) (u : ℝ) :
      a.avg (fun y => exp (err y q * (u / √(2*(n:ℝ))))) ≤ exp (45*u^2) := by
    let z := EuclideanSpace.single q u
    let r := u / √(2*(n:ℝ))
    have test (i) (j : J) : ⟪V i j, z⟫ = if j.1 ∈ A q then r else 0 := by
      rw [EuclideanSpace.inner_single_right]
      simp [V,entryVec,r,div_eq_mul_inv,mul_ite]
    have cost : ‖z‖^2 = u^2 := by simp [z]
    have readout (y : Fin t → J) : score V y z = (↑(∑ x ∈ A q, count y x) : ℝ) * r := by
      simp only [score,test,count,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [ite_mul]
    have pre : center V univ z = (mass w (A q) : ℝ)*r := by
      simp only [center,uniform,test,card_univ,size,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hs : (∑ j : J, if j.1 ∈ A q then r else 0) =
          (d : ℝ) * (mass w (A q) : ℝ)*r := by
        rw [Fintype.sum_sigma]
        have eq (x) : (m x : ℝ) = (d : ℝ) * (w x : ℝ) := by exact_mod_cast hm x
        change (∑ x, ∑ _ : Fin (m x), if x ∈ A q then r else 0) = _
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eq,mul_ite,mul_zero]
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,← mul_sum]
        simp [mass]
      rw [hs,Nat.cast_mul]
      have tp : 0 < t := Nat.pos_of_ne_zero zero
      field_simp
    have moment := mgf z
    simp only [readout,pre,cost,← sub_mul] at moment
    exact moment
  obtain ⟨ω,ok⟩ := sparse_extract a err hn card coord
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
  · intro q
    have h := ok q
    unfold err at h
    exact_mod_cast h

end Repetition.Walk

namespace Repetition
open Finset RotaAllocation RotaPacking
variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E}

theorem reserveLocal (h : Square ρ B) (sat : Saturated ρ B)
    {R : Finset E} (cheap : ∀ A, A.card + ρ A ≤ n * ρ A + (A ∩ R).card)
    {c : Finset E → ℕ} (good : Valid ρ B c) (locality : LocalStock R c) (k : ℕ)
    (cap : 4 * (∑ U, c U) ≤ k) :
    ∃ w : Finset E → ℚ, (∀ U, 0 ≤ w U) ∧ (∑ U, w U) = ↑(k*n - ∑ U, c U) ∧
      (∀ U, w U ≠ 0 → Rep ρ B U) ∧
      ∀ e, (∑ U, w U * indicator U e) = ↑(k - usage c e) := by
  let m := ∑ U, c U
  have low : m ≤ k := by unfold m; omega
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
      have cost : m * (A ∩ R).card ≤ (∑ e ∈ A, usage c e) + 3*m := locality A
      have a := Nat.mul_le_mul_left m (cheap A)
      have b := Nat.mul_le_mul_left (k - m) strict
      have d : m ≤ k*n := low.trans (Nat.le_mul_of_pos_right _ (by
        by_contra! hz; have : n = 0 := by omega
        simp [this] at strict))
      rw [Nat.sub_mul]
      simp only [Nat.sub_mul,Nat.mul_add,mul_one] at b
      have slack := Nat.mul_le_mul_left m (h.count A)
      have slack' := Nat.mul_le_mul_left k (h.count A)
      have upper := Nat.mul_le_mul_right (ρ A) d
      have lo1 := Nat.mul_le_mul_right (A.card+1) low
      have lo2 := Nat.mul_le_mul_right (n*ρ A) low
      change 4*m ≤ k at cap
      simp only [Nat.mul_add,mul_one,Nat.mul_assoc] at a upper lo1 lo2
      rw [mul_comm A.card,Nat.mul_assoc k n]
      omega

/-- The sparse instruction matrix has at most 2n ones in each column. Its
Euclidean norm suffices to round the whole fractional residual in one step. -/
theorem featureBound (h : Square ρ B) (pos : 0 < n) (k : ℕ)
    (large : 864 * n^2 * (Walk.margin n + 1) ≤ k) : Decomposition ρ B k := by
  obtain ⟨σ,sq,le,sat⟩ := refinement h
  have lift (U) (hu : Rep σ B U) : Rep ρ B U :=
    ⟨hu.sub,hu.one,le_antisymm (h.law.bound U) (hu.indep.symm.trans_le (le U))⟩
  let p : Fin n := ⟨0,pos⟩
  obtain ⟨R,hr,cheap⟩ := spareReference sq p
  obtain ⟨F⟩ := featuresExist sq hr p
  obtain ⟨c,ok,cap,locality,add⟩ := F.reserveTrades (Walk.margin n + 1)
  have card : Fintype.card E = n*n := by
    rw [← card_univ,← h.cover,card_biUnion (h.sep.pairwise _)]
    simp [h.size]
  have upper : 4 * (∑ U, c U) ≤ k := by
    apply (Nat.mul_le_mul_left 4 cap).trans
    unfold Instr
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card]
    exact le_trans (le_of_eq (by ring : 4 * ((n*n+n*n) * ((Walk.margin n + 1)*108)) = 864*n^2*(Walk.margin n + 1))) large
  obtain ⟨a,nn,len,valid,target⟩ := reserveLocal sq sat cheap ok locality k upper
  obtain ⟨b,d,v,bound,eq⟩ := F.signedRoundWith (Walk.margin n) a nn valid _ len _ target
    (Walk.roundFeatures F.C pos (by simp [Instr,card]) F.thin a nn _ len)
  obtain ⟨w,good,u⟩ := add d bound
  have used (e) : usage (w+b) e = k := by
    have hsum := u e
    rw [eq] at hsum
    have le : usage c e ≤ k := (usage_le c e).trans (by omega)
    rw [usageAdd]
    omega
  refine ⟨w+b,?_,fun U ne => lift U (validAdd good v U ne),fun e => ?_⟩
  · have total := exactOn (validAdd good v) (A := B p) (r := 1) (fun U hu => hu.one p)
    simp only [used,sum_const,smul_eq_mul,h.size,mul_one] at total
    rw [← total,mul_comm]
  · simpa [usage,occurs] using used e

/-- Input bases may overlap. Distinguish every occurrence and take k copies. -/
theorem matroidFeatureBound {α : Type*} (M : Matroid α) (lab : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => lab (i,j)))
    (k : ℕ) (large : 864*n^2*(Walk.margin n + 1) ≤ k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn lab ↑U ∧ M.IsBase (lab '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  have sq := matroidSquare M lab hn rank rows
  exact liftCounts M lab rank sq (featureBound sq hn k large)

end Repetition
