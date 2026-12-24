module
public import RotaRectangular.Repetition

/-! A signed one-copy identity using only pair exchanges. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}

def score (φ : E → ℤ) (U : Finset E) := ∑ e ∈ U, φ e

def Hits (B : Fin n → Finset E) (R : Finset E) := ∀ i, (B i ∩ R).card = 1

theorem Square.rep (h : Square ρ B) (hit : Hits B R) (full : ρ R = n) : Rep ρ B R := by
  have sub : R ⊆ univ.biUnion B := by rw [h.cover]; exact subset_univ _
  refine ⟨sub,hit,?_⟩
  rw [← h.sep.sum_inter sub]
  unfold Hits at hit
  simp [inter_comm R,hit,full]

omit [Fintype E] in
theorem Hits.unique (hit : Hits B R) {i : Fin n} {a x : E}
    (ha : a ∈ R) (ai : a ∈ B i) (hx : x ∈ R) (xi : x ∈ B i) : x = a := by
  obtain ⟨b,hb⟩ := card_eq_one.mp (hit i)
  have h : x ∈ B i ∩ R := mem_inter.mpr ⟨xi,hx⟩
  have g : a ∈ B i ∩ R := mem_inter.mpr ⟨ai,ha⟩
  rw [hb,mem_singleton] at h g
  exact h.trans g.symm

theorem switch (h : Square ρ B) (hit : Hits B R) {i : Fin n} {a x : E}
    (ha : a ∈ R) (ai : a ∈ B i) (xi : x ∈ B i) :
    Hits B (insert x (R.erase a)) ∧ ∀ φ : E → ℤ,
      score φ (insert x (R.erase a)) - score φ R = φ x - φ a := by
  have out : x ∉ R.erase a := fun he =>
    (mem_erase.mp he).1 (hit.unique ha ai (mem_erase.mp he).2 xi)
  constructor
  · intro j
    by_cases eq : j = i
    · subst j
      have he : B i ∩ insert x (R.erase a) = {x} := by
        ext y
        simp only [mem_inter,mem_insert,mem_erase,mem_singleton]
        exact ⟨fun ⟨hy,h'⟩ => h'.resolve_right fun t =>
          t.1 (hit.unique ha ai t.2 hy),by rintro rfl; exact ⟨xi,Or.inl rfl⟩⟩
      rw [he,card_singleton]
    · have he : B j ∩ insert x (R.erase a) = B j ∩ R := by
        ext y
        simp only [mem_inter,mem_insert,mem_erase]
        have ne (hy : y ∈ B j) (b : E) (hb : b ∈ B i) : y ≠ b :=
          fun e => disjoint_left.mp (h.sep j i eq) hy (e.symm ▸ hb)
        exact ⟨fun ⟨hy,h'⟩ => ⟨hy,(h'.resolve_left (ne hy x xi)).2⟩,
          fun ⟨hy,h'⟩ => ⟨hy,Or.inr ⟨ne hy a ai,h'⟩⟩⟩
      rw [he,hit j]
  · intro φ
    unfold score
    rw [sum_insert out,← add_sum_erase R φ ha]
    omega

theorem fallback (h : Square ρ B) {A : Finset E} {a b x y : E}
    (hx : ρ (insert a (insert x A)) = n)
    (hy : ρ (insert b (insert y A)) = n)
    (bad : ρ (insert x (insert y A)) ≠ n) : ρ (insert a (insert y A)) = n := by
  have top (S : Finset E) := (h.law.mono (subset_univ S)).trans_eq h.full
  have near := h.law.sub {b} (insert y A)
  rw [singleton_union,hy] at near
  have one := h.law.bound {b}
  rw [card_singleton] at one
  have mono := h.law.mono (subset_insert x (insert y A))
  have le := top (insert x (insert y A))
  have tie : ρ (insert x (insert y A)) = ρ (insert y A) := by omega
  have eq := span_mono h.law tie (subset_insert a (insert y A))
  rw [insert_comm x a,insert_comm x y] at eq
  have bound := h.law.mono (insert_subset_insert
    (subset_insert y (insert x A)) (a := a))
  have := top (insert a (insert y A))
  omega


/-- Either the two opposite exchanges work together, or each replacement
works in its own row separately. In both cases the same two bases
give the identity for every test function. -/
theorem pair (h : Square ρ B) (hr : Rep ρ B R)
    {i j : Fin n} (ne : i ≠ j) {a b x y : E}
    (ha : a ∈ R) (hb : b ∈ R) (ai : a ∈ B i) (bj : b ∈ B j)
    (xi : x ∈ B i) (yj : y ∈ B j)
    (hx : ρ (insert x (R.erase b)) = n) (hy : ρ (insert y (R.erase a)) = n) :
    ∃ U V : Finset E, Rep ρ B U ∧ Rep ρ B V ∧ ∀ φ : E → ℤ,
      score φ U + score φ V - 2 * score φ R =
        (φ x - φ b) + (φ y - φ a) := by
  have ax : a ≠ b := fun e => disjoint_left.mp (h.sep i j ne) ai (e.symm ▸ bj)
  have xb : x ≠ b := fun e => disjoint_left.mp (h.sep i j ne) xi (e.symm ▸ bj)
  let A := (R.erase a).erase b
  have ea : insert a A = R.erase b := by
    unfold A
    rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨ax,ha⟩)]
  have eb : insert b A = R.erase a := insert_erase (mem_erase.mpr ⟨ax.symm,hb⟩)
  have hxa : ρ (insert a (insert x A)) = n := by rw [insert_comm,ea,hx]
  have hyb : ρ (insert b (insert y A)) = n := by rw [insert_comm,eb,hy]
  obtain ⟨tx,dx⟩ := switch h hr.one ha ai xi
  by_cases good : ρ (insert x (insert y A)) = n
  · have mem : b ∈ insert x (R.erase a) :=
      mem_insert_of_mem (mem_erase.mpr ⟨ax.symm,hb⟩)
    obtain ⟨both,dy⟩ := switch h tx mem bj yj
    refine ⟨_,R,h.rep both ?_,hr,fun φ => ?_⟩
    · rw [erase_insert_of_ne xb,insert_comm]
      exact good
    · have := dx φ
      have := dy φ
      omega
  · obtain ⟨ty,dy⟩ := switch h hr.one hb bj yj
    refine ⟨_,_,h.rep tx ?_,h.rep ty ?_,fun φ => ?_⟩
    · rw [← eb,insert_comm]
      apply fallback h hyb hxa
      rwa [insert_comm]
    · rw [← ea,insert_comm]
      exact fallback h hxa hyb good
    · have := dx φ
      have := dy φ
      omega

/-- Index the reference basis by rows and assign each row bijectively
to exchangeable slots, with the diagonal entry fixed. -/
theorem index (h : Square ρ B) (hr : Rep ρ B R) :
    ∃ (r : Fin n ≃ ↥R) (x : ∀ i, Fin n ≃ ↥(B i)),
      (∀ i, (r i).val ∈ B i) ∧ (∀ i, (x i i).val = (r i).val) ∧
      ∀ i j, ρ (insert (x i j).val (R.erase (r j).val)) = n := by
  have sz : R.card = n := by
    rw [← h.sep.sum_inter hr.sub]
    simp [inter_comm R,hr.one]
  choose f hf using fun i => card_eq_one.mp (hr.one i)
  have mem (i) : f i ∈ B i ∧ f i ∈ R :=
    mem_inter.mp (by rw [hf]; exact mem_singleton_self _)
  let g : Fin n → ↥R := fun i => ⟨f i,(mem i).2⟩
  have inj : Function.Injective g := by
    intro i j eq
    by_contra ne
    have same : f i = f j := congrArg Subtype.val eq
    exact disjoint_left.mp (h.sep i j ne) (mem i).1 (same.symm ▸ (mem j).1)
  let r := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj, by simp [sz]⟩)
  have ri (i) : (r i).val ∈ B i := (mem i).1
  choose e he using fun i => exchange h.law ((h.base i).trans (h.size i).symm)
    hr.indep ((h.size i).trans sz.symm)
    (fun U => (h.law.mono (subset_univ U)).trans_eq (h.full.trans sz.symm))
  let x (i) := r.trans (e i).symm
  have ex (i j) : ρ (insert (x i j).val (R.erase (r j).val)) = n := by
    simpa [x,sz] using he i (x i j)
  refine ⟨r,x,ri,?_,ex⟩
  intro i
  obtain ⟨j,hj⟩ := (x i).surjective ⟨(r i).val,ri i⟩
  have val : (x i j).val = (r i).val := congrArg Subtype.val hj
  suffices j = i by subst j; exact val
  by_contra ne
  have different : (r i).val ≠ (r j).val :=
    fun t => ne (r.injective (Subtype.ext t.symm))
  have ex' := ex i j
  rw [val,insert_eq_of_mem (mem_erase.mpr ⟨different,(r i).property⟩)] at ex'
  have := h.law.bound (R.erase (r j).val)
  have := card_erase_add_one (r j).property
  omega


omit [Fintype E] [DecidableEq E] in
theorem sumIndexed {U : Finset E} (f : Fin n ≃ ↥U) (φ : E → ℤ) :
    (∑ j, φ (f j).val) = score φ U := by
  rw [Equiv.sum_comp f (fun z => φ z.val)]
  exact sum_attach U φ

/-- Symmetrization converts pair trades into one copy of each token
plus n(n-1) copies of the reference basis. -/
theorem tradeArray (h : Square ρ B) (hr : Rep ρ B R) :
    ∃ T : Fin n → Fin n → Finset E, (∀ i j, Rep ρ B (T i j)) ∧
      ∀ φ : E → ℤ, (∑ i, ∑ j, score φ (T i j)) =
        score φ univ + (↑(n*(n-1)) : ℤ) * score φ R := by
  obtain ⟨r,x,ri,diag,ex⟩ := index h hr
  have all (i j : Fin n) : ∃ U V : Finset E, Rep ρ B U ∧ Rep ρ B V ∧
      ∀ φ : E → ℤ, score φ U + score φ V - 2 * score φ R =
        (φ (x i j).val - φ (r j).val) + (φ (x j i).val - φ (r i).val) := by
    by_cases eq : i = j
    · subst j
      exact ⟨R,R,hr,hr,fun φ => by rw [diag]; ring⟩
    exact pair h hr eq (r i).property (r j).property (ri i) (ri j)
      (x i j).property (x j i).property (ex i j) (ex j i)
  choose U V good using all
  let T (i j : Fin n) := if i = j then R else if i < j then U i j else V j i
  refine ⟨T,fun i j => ?_,fun φ => ?_⟩
  · unfold T
    split
    · exact hr
    split
    · exact (good i j).1
    · exact (good j i).2.1
  let δ (i j : Fin n) := φ (x i j).val - φ (r j).val
  have step (i j : Fin n) : score φ (T i j) + score φ (T j i) - 2 * score φ R =
      δ i j + δ j i := by
    rcases lt_trichotomy i j with lt|eq|gt
    · simpa [T,lt.ne,lt.ne',lt,lt.not_gt,δ] using (good i j).2.2 φ
    · subst j
      simp [T,δ,diag]
      ring
    · rw [add_comm,add_comm (δ i j)]
      simpa [T,gt.ne,gt.ne',gt,gt.not_gt,δ] using (good j i).2.2 φ
  have total : (∑ i, ∑ j, δ i j) = score φ univ - n * score φ R := by
    simp only [δ,sum_sub_distrib,sumIndexed,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    congr 1
    unfold score
    conv_rhs => rw [← h.cover, sum_biUnion (h.sep.pairwise _)]
  have combined := sum_congr (s₁ := univ) rfl (fun i _ =>
    sum_congr (s₁ := univ) rfl (fun j _ => step i j))
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at combined
  rw [sum_comm (f := fun i j => score φ (T j i)),
      sum_comm (f := fun i j => δ j i),total] at combined
  have cast : (↑(n*(n-1)) : ℤ) = (n:ℤ)*n - n := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.cast_sub (by nlinarith),Nat.cast_mul]
  rw [cast]
  linarith


def Valid (ρ : Finset E → ℕ) (B : Fin n → Finset E) (c : Finset E → ℕ) :=
  ∀ U, c U ≠ 0 → Rep ρ B U

def occurs (e : E) (U : Finset E) : ℕ := if e ∈ U then 1 else 0

theorem tradeCounts (h : Square ρ B) (hr : Rep ρ B R) :
    ∃ c, Valid ρ B c ∧ (∑ U, c U) = n*n ∧
      ∀ e, (∑ U, c U * occurs e U) = 1 + n*(n-1)*occurs e R := by
  obtain ⟨T,good,eq⟩ := tradeArray h hr
  let c (U : Finset E) := ∑ i, ∑ j, if T i j = U then 1 else 0
  have count (g : Finset E → ℕ) : (∑ U, c U * g U) = ∑ i, ∑ j, g (T i j) := by
    unfold c
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp
  refine ⟨c,?_,?_,fun e => ?_⟩
  · intro U hu
    by_contra bad
    exact hu (by simp [c,show ∀ i j, T i j ≠ U from
      fun i j he => bad (he ▸ good i j)])
  · simpa using count (fun _ => 1)
  · rw [count]
    let φ (x : E) : ℤ := if e = x then 1 else 0
    have mon (U) : score φ U = (occurs e U : ℤ) := by
      simp [score,φ,occurs]
    have ident := eq φ
    simp only [mon,show occurs e univ = 1 by simp [occurs]] at ident
    exact_mod_cast ident

/-- Choose any number of entries from a multiset, without expanding it. -/
theorem takeCounts {I : Type*} [Fintype I] (c : I → ℕ) (t : ℕ) (le : t ≤ ∑ i, c i) :
    ∃ f : I → ℕ, (∀ i, f i ≤ c i) ∧ (∑ i, f i) = t := by
  classical
  induction t with
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨f,bound,sum⟩ := ih (by omega)
    have choice : ∃ i, f i < c i := by
      by_contra! bad
      have := sum_le_sum (s := univ) (fun i _ => bad i)
      omega
    obtain ⟨i,hi⟩ := choice
    refine ⟨fun j => f j + if j = i then 1 else 0,fun j => ?_,?_⟩
    · by_cases eq : j = i
      · subst j
        simp [hi]
      simp [eq,bound]
    · rw [sum_add_distrib,sum]
      simp

/-- Any one feasible multiplicity d supplies an explicit eventual threshold.
Each selected column covers the debt of a single signed correction. -/
theorem extendPeriod (h : Square ρ B) (pos : 0 < n) {d : ℕ} (hd : 0 < d)
    (base : Decomposition ρ B d) (k : ℕ) (large : n*(n-1)*d ≤ k) :
    Decomposition ρ B k := by
  classical
  obtain ⟨c,len,valid,cover⟩ := base
  let a := n*(n-1)
  let q := k / d
  let t := k % d
  have order : a ≤ q := (Nat.le_div_iff_mul_le hd).mpr large
  have exactSize : q*d + t = k := by
    unfold q t
    rw [mul_comm,Nat.div_add_mod]
  have enough : t ≤ ∑ U, c U := by
    rw [len]
    exact (Nat.mod_lt k hd).le.trans (Nat.le_mul_of_pos_right d pos)
  obtain ⟨m,small,chosen⟩ := takeCounts c t enough
  have trades (R : Finset E) : ∃ u, Valid ρ B u ∧
      (m R ≠ 0 → (∑ U, u U) = n*n ∧
        ∀ e, (∑ U, u U * occurs e U) = 1 + a * occurs e R) := by
    by_cases zero : m R = 0
    · exact ⟨fun _ => 0,by simp [Valid],by simp [zero]⟩
    obtain ⟨u,ok,size,eff⟩ := tradeCounts h (valid R (by have := small R; omega))
    exact ⟨u,ok,fun _ => ⟨size,eff⟩⟩
  choose u gu using trades
  let out (U : Finset E) := q*c U - a*m U + ∑ R, m R * u R U
  have pay (U : Finset E) : out U + a*m U = q*c U + ∑ R, m R * u R U := by
    have := Nat.mul_le_mul order (small U)
    unfold out
    omega
  have transform (φ : Finset E → ℕ) (v : ℕ)
      (gain : ∀ R, m R ≠ 0 → (∑ U, u R U * φ U) = v + a * φ R) :
      (∑ U, out U * φ U) = q * (∑ U, c U * φ U) + t*v := by
    have sum := sum_congr (s₁ := univ) rfl
      (fun U _ => congrArg (fun w => w * φ U) (pay U))
    simp only [add_mul,sum_add_distrib,sum_mul,mul_assoc,← mul_sum] at sum
    have add : (∑ U, ∑ R, m R * (u R U * φ U)) =
        t*v + a * (∑ U, m U * φ U) := by
      rw [sum_comm, ← chosen,sum_mul,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro R _
      by_cases zero : m R = 0
      · simp [zero]
      rw [← mul_sum,gain R zero]
      ring
    rw [add] at sum
    omega
  refine ⟨out,?_,?_,fun e => ?_⟩
  · have h1 := transform (fun _ => 1) n (fun R ne => by
      simp only [mul_one,(gu R).2 ne |>.1]
      unfold a
      rw [Nat.mul_sub,Nat.mul_one]
      have : n ≤ n*n := Nat.le_mul_of_pos_right n pos
      omega)
    simp only [mul_one,len] at h1
    rw [← exactSize,add_mul,mul_assoc]
    exact h1
  · intro U hu
    by_contra bad
    have zero : c U = 0 := by_contra fun ne => bad (valid U ne)
    have empty (R) : u R U = 0 := by_contra fun ne => bad ((gu R).1 U ne)
    exact hu (by simp [out,zero,empty])
  · have val := transform (occurs e) 1 (fun R ne => ((gu R).2 ne).2 e)
    simpa [occurs,cover,exactSize] using val


theorem eventual (h : Square ρ B) (pos : 0 < n) :
    ∃ N : ℕ, ∀ k ≥ N, Decomposition ρ B k := by
  obtain ⟨d,hd,all⟩ := multiples h
  exact ⟨n*(n-1)*d,fun k hk => extendPeriod h pos hd (all d dvd_rfl) k hk⟩

/-- Unrestricted eventual existence, including overlapping bases. -/
theorem matroidEventual {α : Type*} (M : Matroid α) (π : Fin n × Fin n → α)
    (hn : 0 < n) (rank : M.eRank = n)
    (rows : ∀ i, M.IsBase (Set.range fun j => π (i,j))) :
    ∃ N : ℕ, ∀ k ≥ N,
      ∃ c : Finset (Fin n × Fin n) → ℕ, (∑ U, c U) = k * n ∧
        (∀ U, c U ≠ 0 → (∀ i, (row i ∩ U).card = 1) ∧
           Set.InjOn π ↑U ∧ M.IsBase (π '' (U : Set (Fin n × Fin n)))) ∧
        ∀ e, (∑ U, if e ∈ U then c U else 0) = k := by
  have sq := matroidSquare M π hn rank rows
  obtain ⟨N,all⟩ := eventual sq hn
  exact ⟨N,fun k le => liftCounts M π rank sq (all k le)⟩

end Repetition
