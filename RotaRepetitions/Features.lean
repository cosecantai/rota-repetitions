module
public import RotaRepetitions.Transport
public import RotaRepetitions.Stock
public import RotaRepetitions.Discrepancy

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}

abbrev Instr (E : Type*) (n : ℕ) := E ⊕ (Fin n × Fin n)

structure Features (ρ : Finset E → ℕ) (B : Fin n → Finset E) (R : Finset E) where
  D : Instr E n → (E → ℤ) → ℤ
  v : Fin n → (E → ℤ) → ℤ
  f : E → Fin n
  C : Instr E n → Finset (Finset E)
  trade : ∀ q, Trade ρ B R 54 (D q)
  thin : ∀ T, ∑ q, (if T ∈ C q then 1 else 0 : ℕ) ≤ 2*n
  left : ∀ T, Rep ρ B T → ∀ e, (if T ∈ C (.inl e) then 1 else 0 : ℕ) = occurs e T
  row : ∀ T, Rep ρ B T → ∀ i, (∑ j, (if T ∈ C (.inr (i,j)) then 1 else 0 : ℕ)) =
    ∑ e, if f e = i then occurs e T else 0
  col : ∀ T, Rep ρ B T → ∀ j, ∑ i, (if T ∈ C (.inr (i,j)) then 1 else 0 : ℕ) = 1
  price : ∀ i j, (C (.inr (i,j))).Nonempty → ∀ φ, D (.inr (i,j)) φ = v j φ - v i φ
  total : ∀ T, Rep ρ B T → ∀ e, (∑ q, if T ∈ C q then D q (atPoint e) else 0) =
    (occurs e T : ℤ) - occurs e R

theorem featuresExist (h : Square ρ B) (hr : Rep ρ B R) (p : Fin n) :
    Nonempty (Features ρ B R) := by
  classical
  obtain ⟨D,v,f,trade,run⟩ := priceSystem h hr p
  have count (T A : Finset E) : ∑ e ∈ A, occurs e T = (A ∩ T).card := by
    unfold occurs
    rw [← sum_filter,filter_mem_eq_inter]; simp
  have chooseM (T) (ht : Rep ρ B T) := run (fun e => occurs e T) 1
    (fun i => (count T _).trans (ht.one i)) (fun A => by
      rw [count,one_mul,← indep_subset h.law ht.indep (show A ∩ T ⊆ T from inter_subset_right)]
      exact h.law.mono inter_subset_left)
  choose! m cap left row col price eq using chooseM
  let C (q) := univ.filter fun T => Rep ρ B T ∧ m T q ≠ 0
  have test T (ht : Rep ρ B T) q : (if T ∈ C q then 1 else 0 : ℕ) = m T q := by
    have := cap T ht q
    simp [C,ht]
    split <;> omega
  refine ⟨⟨D,v,f,C,trade,?_,?_,?_,?_,?_,?_⟩⟩
  · intro T
    by_cases ht : Rep ρ B T
    · rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp only [test T ht,left T ht]
      rw [count,univ_inter,repSize h ht]
      rw [sum_comm]; simp [col T ht]; omega
    simp [C,ht]
  · intro T ht e; rw [test T ht,left T ht]
  · intro T ht i; simpa only [test T ht] using row T ht i
  · intro T ht j; simpa only [test T ht] using col T ht j
  · rintro i j ⟨T,hT⟩
    obtain ⟨ht,ne⟩ := (mem_filter.mp hT).2
    exact price T ht i j ne
  · intro T ht e
    have z := eq T ht (atPoint e)
    simp only [pointScore,Nat.cast_one,one_mul] at z
    have pt : (∑ x, (occurs x T : ℤ) * atPoint e x) = occurs e T := by simp [atPoint]
    rw [pt] at z
    refine Eq.trans ?_ z
    refine sum_congr rfl fun q _ => ?_
    rw [← test T ht]
    simp

theorem Features.evaluate (F : Features ρ B R) (w : Finset E → ℚ)
    (valid : ∀ T, w T ≠ 0 → Rep ρ B T) (t : ℕ) (len : ∑ T, w T = t)
    (z : E → ℕ) (target : ∀ e, ∑ T, w T * indicator T e = z e) :
    (∀ e, mass w (F.C (.inl e)) = z e) ∧
    (∀ i, ∑ j, mass w (F.C (.inr (i,j))) = ↑(∑ e, if F.f e = i then z e else 0)) ∧
    (∀ j, ∑ i, mass w (F.C (.inr (i,j))) = t) ∧
    ∀ e, ∑ q, mass w (F.C q) * (F.D q (atPoint e) : ℚ) =
      (z e : ℚ) - t * (occurs e R : ℚ) := by
  have wt q : mass w (F.C q) = ∑ T, w T * (if T ∈ F.C q then 1 else 0 : ℚ) := by
    simp [mass,mul_ite]
  have cast (T : Finset E) (e) : (occurs e T : ℚ) = indicator T e := by simp [occurs,indicator]
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    rw [wt,← target]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : w T = 0
    · simp [h]
    rw [← cast]
    exact congrArg (w T * ·) (by exact_mod_cast F.left T (valid _ h) e)
  · intro i
    simp only [wt,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,← target,ite_sum_zero]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : w T = 0
    · simp [h]
    simp only [← mul_ite_zero,← mul_sum,← cast]
    exact congrArg (w T * ·) (by exact_mod_cast F.row T (valid _ h) i)
  · intro j
    simp only [wt]
    rw [sum_comm,← len]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : w T = 0
    · simp [h]
    rw [← mul_sum]
    have eq : ∑ i, (if T ∈ F.C (.inr (i,j)) then 1 else 0 : ℚ) = 1 := by
      exact_mod_cast F.col T (valid _ h) j
    rw [eq,mul_one]
  · intro e
    simp only [wt,sum_mul,mul_assoc]
    rw [sum_comm,← target,← len,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : w T = 0
    · simp [h]
    rw [← mul_sum,← mul_sub,← cast]
    apply congrArg (w T * ·)
    simp only [ite_mul,one_mul,zero_mul]
    exact_mod_cast F.total T (valid _ h) e

theorem Features.integral (F : Features ρ B R) (w : Finset E → ℚ) (nn : ∀ T, 0 ≤ w T)
    (valid : ∀ T, w T ≠ 0 → Rep ρ B T) (t : ℕ) (len : ∑ T, w T = t)
    (z : E → ℕ) (target : ∀ e, ∑ T, w T * indicator T e = z e) :
    ∃ m : Instr E n → ℕ, (∀ q, |(m q : ℚ) - mass w (F.C q)| ≤ 1) ∧
      ∀ e, ∑ q, (m q : ℚ) * (F.D q (atPoint e) : ℚ) =
      (z e : ℚ) - t * (occurs e R : ℚ) := by
  obtain ⟨left,rows,cols,eq⟩ := F.evaluate w valid t len z target
  let x i j := mass w (F.C (.inr (i,j)))
  let r i := ∑ e, if F.f e = i then z e else 0
  obtain ⟨m,off,sr,sc,near⟩ := closeTransport x (fun i j => sum_nonneg fun T _ => nn T)
    r (fun _ => t) rows cols
  refine ⟨Sum.elim z (fun q => m q.1 q.2),?_,?_⟩
  · rintro (e|⟨i,j⟩)
    · simp [left]
    exact near i j
  intro e
  let v i : ℚ := F.v i (atPoint e)
  have prices (a : Fin n → Fin n → ℚ) (zero : ∀ i j, x i j = 0 → a i j = 0)
      (ar : ∀ i, ∑ j, a i j = r i) (ac : ∀ j, ∑ i, a i j = t) :
      (∑ i, ∑ j, a i j * (F.D (.inr (i,j)) (atPoint e) : ℚ)) =
        (∑ j, t * v j) - ∑ i, r i * v i := by
    have step i j : a i j * (F.D (.inr (i,j)) (atPoint e) : ℚ) =
        a i j * v j - a i j * v i := by
      by_cases non : (F.C (.inr (i,j))).Nonempty
      · rw [F.price i j non,Int.cast_sub,mul_sub]
      have z : x i j = 0 := by simp [x,mass,not_nonempty_iff_eq_empty.mp non]
      simp [zero i j z]
    simp only [step,sum_sub_distrib,← sum_mul,ar]
    rw [sum_comm]
    simp only [← sum_mul,ac]
  rw [← eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,left]
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact (prices (fun i j => m i j) (fun i j h => by simp [off i j h])
    (by simpa only [← Nat.cast_sum] using fun i => congrArg Nat.cast (sr i))
    (by simpa only [← Nat.cast_sum] using fun j => congrArg Nat.cast (sc j))).trans
    (prices x (fun _ _ h => h) rows cols).symm

/-- Turn a rounded list into integral instructions at a cost of one extra
unit per coordinate. The margin constraints are imposed by transportation. -/
theorem Features.signedRoundWith (F : Features ρ B R) (H : ℕ)
    (w : Finset E → ℚ) (nn : ∀ T, 0 ≤ w T)
    (valid : ∀ T, w T ≠ 0 → Rep ρ B T) (t : ℕ) (len : ∑ T, w T = t)
    (z : E → ℕ) (target : ∀ e, ∑ T, w T * indicator T e = z e)
    (round : ∃ b : Finset E → ℕ, (∀ x, w x = 0 → b x = 0) ∧ (∑ x, b x) = t ∧
      ∀ q, |(↑(∑ x ∈ F.C q, b x) : ℚ) - mass w (F.C q)| ≤ H) :
    ∃ (b : Finset E → ℕ) (d : Instr E n → ℤ), Valid ρ B b ∧
      (∀ q, |d q| ≤ (H+1 : ℕ)) ∧
      ∀ e, ∑ q, d q * F.D q (atPoint e) = (z e : ℤ) - usage b e := by
  obtain ⟨m,near,eq⟩ := F.integral w nn valid t len z target
  obtain ⟨b,off,blen,err⟩ := round
  have good : Valid ρ B b :=
    fun T ne => valid T (fun h => ne (off T h))
  obtain ⟨_,_,_,total⟩ := F.evaluate (fun T => b T)
    (fun T ne => good T (by simpa using ne)) t (by exact_mod_cast blen) (usage b) (usage_cast b)
  let a q := ∑ T ∈ F.C q, b T
  refine ⟨b,fun q => (m q : ℤ) - a q,good,?_,?_⟩
  · intro q
    have x := abs_le.mp (near q)
    have y : |(a q : ℚ) - mass w (F.C q)| ≤ (H : ℕ) := err q
    rw [abs_le] at y
    have lim : |(m q : ℚ) - a q| ≤ (H+1 : ℕ) := by
      push_cast; rw [abs_le]; constructor <;> linarith
    exact_mod_cast lim
  · intro e
    have y : ∑ q, (a q : ℚ) * (F.D q (atPoint e) : ℚ) =
        (usage b e : ℚ) - t * (occurs e R : ℚ) := by
      simpa only [a,Nat.cast_sum,mass] using total e
    have x : ∑ q, ((m q : ℚ) - a q) * (F.D q (atPoint e) : ℚ) =
        (z e : ℚ) - usage b e := by
      simp only [sub_mul,sum_sub_distrib,eq,y]
      ring
    exact_mod_cast x

/-- Preserve the exact length. Realize the discrepancy by signed trades
with each coefficient bounded by five times the rank. -/
theorem Features.signedRound (F : Features ρ B R) (pos : 0 < n)
    (w : Finset E → ℚ) (nn : ∀ T, 0 ≤ w T)
    (valid : ∀ T, w T ≠ 0 → Rep ρ B T) (t : ℕ) (len : ∑ T, w T = t)
    (z : E → ℕ) (target : ∀ e, ∑ T, w T * indicator T e = z e) :
    ∃ (b : Finset E → ℕ) (d : Instr E n → ℤ), Valid ρ B b ∧
      (∀ q, |d q| ≤ (5*n : ℕ)) ∧
      ∀ e, ∑ q, d q * F.D q (atPoint e) = (z e : ℤ) - usage b e := by
  obtain ⟨b,d,good,bd,eq⟩ := F.signedRoundWith (2*(2*n)) w nn valid t len z target
    (roundSparse F.C (2*n) (by omega) F.thin w nn t len)
  refine ⟨b,d,good,fun q => ?_,eq⟩
  have := bd q
  omega

end Repetition
