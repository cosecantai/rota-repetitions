module
public import RotaRepetitions.Assign
public import RotaRepetitions.Walk

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}

def stock : List (Finset E) → Finset E → ℕ
  | [] => fun _ => 0
  | T :: l => fun U => (if T = U then 1 else 0) + stock l U

omit [Fintype E] in
theorem stockValid (L : List (Finset E)) (h : ∀ T ∈ L, Rep ρ B T) :
    Valid ρ B (stock L) := by
  induction L with
  | nil => simp [Valid,stock]
  | cons T l ih =>
    intro U non
    by_cases eq : T = U
    · subst U; exact h T (by simp)
    exact ih (fun V hv => h V (by simp [hv])) U (by simpa [stock,eq] using non)

theorem stockMass (L : List (Finset E)) : (∑ U, stock L U) = L.length := by
  induction L with
  | nil => simp [stock]
  | cons T l ih => simp [stock,sum_add_distrib,ih,add_comm]

def atPoint (e x : E) : ℤ := if e = x then 1 else 0

omit [Fintype E] in
theorem pointScore (e : E) (T : Finset E) :
    score (atPoint e) T = (occurs e T : ℤ) := by simp [score,atPoint,occurs]

theorem stockUsage (L : List (Finset E)) (e : E) :
    (usage (stock L) e : ℤ) = (L.map (score (atPoint e))).sum := by
  induction L with
  | nil => simp [stock,usage]
  | cons T l ih =>
    have step : usage (stock (T :: l)) e = occurs e T + usage (stock l) e := by
      simp [usage,stock,add_mul,sum_add_distrib]
    rw [step,Nat.cast_add,ih]
    simp [pointScore]

theorem Trade.parts {d : (E → ℤ) → ℤ} {m : ℕ} (h : Trade ρ B R m d) :
    ∃ u v, Valid ρ B u ∧ Valid ρ B v ∧ (∑ U, v U) ≤ m ∧
      ∀ e, (usage u e : ℤ) - usage v e = d (atPoint e) := by
  obtain ⟨U,V,a,b,_,le,_,_,eq⟩ := h
  exact ⟨stock U,stock V,stockValid U a,stockValid V b,(stockMass V).trans_le le,
    fun e => by rw [stockUsage,stockUsage,eq]⟩

variable {I : Type*} [Fintype I]

def combine (m : I → ℕ) (f : I → Finset E → ℕ) (T : Finset E) := ∑ q, m q * f q T

omit [Fintype E] in
theorem combineValid (m : I → ℕ) {f : I → Finset E → ℕ} (good : ∀ q, Valid ρ B (f q)) :
    Valid ρ B (combine m f) := by
  intro T non
  by_contra bad
  apply non
  apply sum_eq_zero
  intro q _
  have zero : f q T = 0 := by
    by_contra ne
    exact bad (good q T ne)
  rw [zero,mul_zero]

theorem usageCombine (m : I → ℕ) (f : I → Finset E → ℕ) (e : E) :
    usage (combine m f) e = ∑ q, m q * usage (f q) e := by
  simp only [usage,combine,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Fintype E] in
theorem validAdd {u v : Finset E → ℕ} (a : Valid ρ B u) (b : Valid ρ B v) :
    Valid ρ B (u + v) := by
  intro U non
  by_cases z : u U = 0
  · exact b U (by simpa [z] using non)
  exact a U z

theorem usageAdd (u v : Finset E → ℕ) (e : E) :
    usage (u+v) e = usage u e + usage v e := by
  simp only [usage,Pi.add_apply,add_mul,sum_add_distrib]

/-- Hold L copies of the negative side of each elementary trade.
Any feasible residual of length at most L can be added to this stock. -/
theorem absorb (h : Square ρ B) (hr : Rep ρ B R) (p : Fin n) (L : ℕ) :
    ∃ c, Valid ρ B c ∧ (∑ U, c U) ≤ Fintype.card (E ⊕ (Fin n × Fin n)) * (L*54) ∧
      ∀ (y : E → ℕ) (t : ℕ), t ≤ L → (∀ i, ∑ e ∈ B i, y e = t) →
      (∀ A, ∑ e ∈ A, y e ≤ t * ρ A) →
      ∃ b, Valid ρ B b ∧ ∀ e, usage b e = usage c e + y e := by
  obtain ⟨D,inst,corr⟩ := corrections h hr p
  choose u v parts using fun q => Trade.parts (inst q)
  let c := combine (fun _ => L) v
  refine ⟨c,combineValid _ (fun q => (parts q).2.1),?_,?_⟩
  · unfold c combine
    rw [sum_comm]
    calc
      _ ≤ ∑ _q : E ⊕ (Fin n × Fin n), L * 54 := by
        apply sum_le_sum
        intro q _
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (parts q).2.2.1
      _ = _ := by simp
  intro y t small rows test
  obtain ⟨m,bound,eq⟩ := corr y t rows test
  let r (U : Finset E) := if R = U then t else 0
  have vr : Valid ρ B r := by
    intro U non
    by_cases hU : R = U
    · exact hU ▸ hr
    simp [r,hU] at non
  refine ⟨combine m u + combine (fun q => L-m q) v + r,
    validAdd (validAdd (combineValid _ (fun q => (parts q).1))
      (combineValid _ (fun q => (parts q).2.1))) vr, fun e => ?_⟩
  have ur : usage r e = t * occurs e R := by simp [usage,r]
  have hc := eq (atPoint e)
  have point : (∑ x, (y x : ℤ) * atPoint e x) = y e := by simp [atPoint]
  rw [point,pointScore] at hc
  have step (q) : ((m q * usage (u q) e + (L-m q)*usage (v q) e : ℕ) : ℤ) =
      ((L * usage (v q) e : ℕ) : ℤ) + (m q : ℤ) * D q (atPoint e) := by
    rw [← (parts q).2.2.2 e]
    push_cast [Nat.cast_sub ((bound q).trans small)]
    ring
  apply Int.ofNat_inj.mp
  unfold c
  rw [usageAdd,usageAdd,ur,usageCombine,usageCombine,usageCombine,← sum_add_distrib]
  simp only [Nat.cast_add,Nat.cast_sum] at step ⊢
  have whole := sum_congr (s₁ := univ) rfl (fun q _ => step q)
  rw [sum_add_distrib,sum_add_distrib,hc] at whole
  rw [sum_add_distrib,whole,Nat.cast_mul]
  ring

/-- Exact decomposition above a polynomial threshold, without a divisibility condition. -/
theorem polynomialBound (h : Square ρ B) (pos : 0 < n) (k : ℕ)
    (large : 108 * n^5 ≤ k) : Decomposition ρ B k := by
  obtain ⟨σ,sq,_,lift,run⟩ := reserveAndRound h pos
  have existsRep : ∃ R, Rep σ B R := by
    obtain ⟨c,len,val,_⟩ := factorialPeriod sq pos
    by_contra! fail
    have zero : (∑ U, c U) = 0 := by
      apply sum_eq_zero
      intro U _
      by_contra ne
      exact fail U (val U ne)
    exact (Nat.mul_pos (Nat.factorial_pos _) pos).ne' (len.symm.trans zero)
  obtain ⟨R,hr⟩ := existsRep
  let p : Fin n := ⟨0,pos⟩
  obtain ⟨c,ok,cap,add⟩ := absorb sq hr p (n*n)
  have card : Fintype.card E = n*n := by
    rw [← card_univ,← h.cover,card_biUnion (h.sep.pairwise _)]
    simp [h.size]
  have upper : n * (∑ U, c U) ≤ k := by
    apply (Nat.mul_le_mul_left n cap).trans
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card]
    exact le_trans (le_of_eq (by ring : n * ((n*n+n*n) * (n*n*54)) = 108*n^5)) large
  obtain ⟨b,y,t,v,bal,small,rows,test⟩ := run c ok k upper
  obtain ⟨w,good,u⟩ := add y t small rows test
  have used (e) : usage (w+b) e = k := by
    rw [usageAdd,u,add_right_comm,bal]
  refine ⟨w+b,?_,fun U ne => lift U (validAdd good v U ne),fun e => ?_⟩
  · have total := exactOn (validAdd good v) (A := B p) (r := 1) (fun U hu => hu.one p)
    simp only [used,sum_const,smul_eq_mul,h.size,mul_one] at total
    rw [← total,mul_comm]
  · simpa [usage,occurs] using used e

/-- Input bases may overlap. Distinguish every occurrence and take k copies. -/
theorem matroidPolynomialBound {α : Type*} (M : Matroid α) (π : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => π (i,j)))
    (k : ℕ) (large : 108*n^5 ≤ k) :
    ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn π ↑U ∧ M.IsBase (π '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  have sq := matroidSquare M π hn rank rows
  exact liftCounts M π rank sq (polynomialBound sq hn k large)

end Repetition
