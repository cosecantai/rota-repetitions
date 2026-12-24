module
public import RotaRepetitions.Triangle

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
  {ρ : Finset E → ℕ} {B : Fin n → Finset E} {R : Finset E}


/-- Assign the t copies of each reference slot to actual residual
occurrences. A deficiency would violate the rank test on their support. -/
theorem assignSlots (h : Square ρ B) (hr : Rep ρ B R) (a : Fin n ≃ ↥R)
    (y : E → ℕ) (t : ℕ) (rows : ∀ i, ∑ e ∈ B i, y e = t)
    (test : ∀ A, ∑ e ∈ A, y e ≤ t * ρ A) :
    ∃ g : (Σ e, Fin (y e)) ≃ Fin n × Fin t,
      ∀ q, (a (g q).1).val ∈ partners ρ R q.1 := by
  let N (q : Σ e, Fin (y e)) :=
    (univ.filter fun j => (a j).val ∈ partners ρ R q.1) ×ˢ (univ : Finset (Fin t))
  have hall (S : Finset (Σ e, Fin (y e))) : S.card ≤ (S.biUnion N).card := by
    let A := S.image Sigma.fst
    let U := A.biUnion (partners ρ R)
    let J := univ.filter fun j => (a j).val ∈ U
    have cover : S ⊆ A.sigma (fun e => (univ : Finset (Fin (y e)))) :=
      fun q hq => mem_sigma.mpr ⟨mem_image_of_mem _ hq,mem_univ _⟩
    have rank : ρ A ≤ U.card := by
      have top (T : Finset E) := (h.law.mono (subset_univ T)).trans_eq (h.full.trans (repSize h hr).symm)
      have eq : ρ (A ∪ U) = ρ U := span_union h.law fun x hx =>
        span_mono h.law (partners_span h.law hr.indep top x) (fun z hz =>
          mem_biUnion.mpr ⟨x,hx,hz⟩)
      exact (h.law.mono subset_union_left).trans (eq.trans_le (h.law.bound U))
    have cj : U.card ≤ J.card := by
      have sub : U ⊆ J.image (fun j => (a j).val) := by
        intro u hu
        obtain ⟨x,_,hx⟩ := mem_biUnion.mp hu
        obtain ⟨j,hj⟩ := a.surjective ⟨u,(mem_filter.mp hx).1⟩
        have val : (a j).val = u := congrArg Subtype.val hj
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,val.symm ▸ hu⟩,val⟩
      exact (card_le_card sub).trans card_image_le
    have sub : J ×ˢ (univ : Finset (Fin t)) ⊆ S.biUnion N := by
      rintro ⟨j,k⟩ m
      obtain ⟨x,hx,hj⟩ := mem_biUnion.mp (mem_filter.mp (mem_product.mp m).1).2
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨q,hq,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,mem_univ _⟩⟩
    apply (card_le_card cover).trans
    apply le_trans _ (card_le_card sub)
    simp only [card_sigma,card_product,card_univ,Fintype.card_fin]
    rw [mul_comm]
    exact (test A).trans (Nat.mul_le_mul_left _ (rank.trans cj))
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have size : Fintype.card (Σ e, Fin (y e)) = Fintype.card (Fin n × Fin t) := by
    simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
    rw [← h.cover,sum_biUnion (h.sep.pairwise _)]
    simp [rows]
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,size⟩),
    fun q => (mem_filter.mp (mem_product.mp (mem q)).1).2⟩


/-- Choose all exchange instructions before seeing the residual. Each
possible residual is realized by at most t uses of each instruction. -/
theorem priceSystem (h : Square ρ B) (hr : Rep ρ B R) (p : Fin n) :
    ∃ (D : E ⊕ (Fin n × Fin n) → (E → ℤ) → ℤ) (v : Fin n → (E → ℤ) → ℤ) (f : E → Fin n), (∀ q, Trade ρ B R 54 (D q)) ∧
      ∀ (y : E → ℕ) (t : ℕ), (∀ i, ∑ e ∈ B i, y e = t) →
      (∀ A, ∑ e ∈ A, y e ≤ t * ρ A) →
      ∃ m : E ⊕ (Fin n × Fin n) → ℕ, (∀ q, m q ≤ t) ∧
        (∀ e, m (.inl e) = y e) ∧
        (∀ i, ∑ j, m (.inr (i,j)) = ∑ e, if f e = i then y e else 0) ∧
        (∀ j, ∑ i, m (.inr (i,j)) = t) ∧
        (∀ i j, m (.inr (i,j)) ≠ 0 → ∀ φ, D (.inr (i,j)) φ = v j φ - v i φ) ∧
        ∀ φ, (∑ q, (m q : ℤ) * D q φ) = (∑ e, (y e : ℤ) * φ e) - t * score φ R := by
  obtain ⟨a,v,ai,price⟩ := slotPrices h hr p
  have cov (e : E) : ∃ i, e ∈ B i := by
    obtain ⟨i,_,m⟩ := mem_biUnion.mp (show e ∈ univ.biUnion B by rw [h.cover]; simp)
    exact ⟨i,m⟩
  choose rowId mem using cov
  have row (i : Fin n) (e : E) (he : e ∈ B i) : rowId e = i := by
    by_contra ne
    exact disjoint_left.mp (h.sep _ _ ne) (mem e) he
  classical
  let hit (x : E) (j : Fin n) := (a j).val ∈ partners ρ R x
  let first (x : E) := if h : ∃ j, hit x j then h.choose else p
  let pair (i j : Fin n) := ∃ x, hit x i ∧ hit x j
  let delta (x : E) (j : Fin n) (φ : E → ℤ) :=
    φ x - φ (a (rowId x)).val + v j φ - v (rowId x) φ
  have short (x j) (m : hit x j) : Trade ρ B R 27 (delta x j) :=
    price (rowId x) j x (mem x) m
  let A (x : E) (φ : E → ℤ) := if hit x (first x) then delta x (first x) φ else 0
  let P (q : Fin n × Fin n) (φ : E → ℤ) := if pair q.1 q.2 then v q.2 φ - v q.1 φ else 0
  refine ⟨Sum.elim A P,v,first,?_,?_⟩
  · rintro (x|⟨i,j⟩)
    · by_cases hx : hit x (first x)
      · exact (short x _ hx).change (by decide) (fun φ => by simp [A,hx])
      exact ⟨[],[],by simp,by simp,rfl,Nat.zero_le _,by simp [LocalList],by simp [LocalList],by simp [A,hx]⟩
    by_cases hj : pair i j
    · obtain ⟨x,hi,hj'⟩ := hj
      have hpair : pair i j := ⟨x,hi,hj'⟩
      exact ((short x j hj').plus (short x i hi).neg).change le_rfl
        (fun φ => by simp [P,hpair,delta])
    exact ⟨[],[],by simp,by simp,rfl,Nat.zero_le _,by simp [LocalList],by simp [LocalList],by simp [P,hj]⟩
  intro y t rows test
  obtain ⟨g,slot⟩ := assignSlots h hr a y t rows test
  let Q := Σ e, Fin (y e)
  let dst := fun q : Q => (first q.1,(g q).1)
  let S := fun u => (univ : Finset Q).filter (fun q => dst q = u)
  have bound (u : Fin n × Fin n) : (S u).card ≤ t := by
    have sub : (S u).image g ⊆ ({u.2} : Finset (Fin n)) ×ˢ (univ : Finset (Fin t)) := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_singleton.mpr (congrArg Prod.snd (mem_filter.mp hq).2),mem_univ _⟩
    have le := card_le_card sub
    simpa [card_image_of_injective _ g.injective] using le
  have cap (x : E) : y x ≤ t :=
    (single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem x)).trans_eq (rows _)
  have over (w : Fin n × Fin n → ℕ) :
      (∑ i, ∑ j, (S (i,j)).card * w (i,j)) = ∑ q, w (dst q) := by
    rw [← Fintype.sum_prod_type (fun u => (S u).card * w u)]
    rw [← sum_fiberwise univ dst (fun q => w (dst q))]
    refine sum_congr rfl fun u _ => ?_
    have eq : ∑ q ∈ S u, w (dst q) = ∑ _q ∈ S u, w u :=
      sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
    exact (eq.trans (by simp)).symm
  refine ⟨Sum.elim y (fun u => (S u).card),?_,fun _ => rfl,?_,?_,?_,?_⟩
  · rintro (x|q)
    · exact cap x
    exact bound q
  · intro i
    have o := over (fun u => if u.1 = i then 1 else 0)
    rw [sum_comm,Fintype.sum_sigma] at o
    simpa [dst,mul_ite,apply_ite Finset.card] using o
  · intro j
    have o := over (fun u => if u.2 = j then 1 else 0)
    change _ = ∑ q, (if (g q).1 = j then 1 else 0 : ℕ) at o
    rw [Equiv.sum_comp g (fun z => if z.1 = j then (1 : ℕ) else 0),Fintype.sum_prod_type] at o
    simpa [mul_ite,apply_ite Finset.card] using o
  · intro i j ne φ
    obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero (show (S (i,j)).card ≠ 0 from ne))
    obtain ⟨hi,hj⟩ := Prod.mk.inj (show (first q.1,(g q).1) = (i,j) from (mem_filter.mp hq).2)
    subst i; subst j
    have ok : ∃ k, hit q.1 k := ⟨_,slot q⟩
    have hf : hit q.1 (first q.1) := by simpa [first,ok] using ok.choose_spec
    have hp : pair (first q.1) (g q).1 := ⟨q.1,hf,slot q⟩
    simp [P,hp]
  intro φ
  have split : (∑ u, ((S u).card:ℤ) * P u φ) = ∑ q, P (dst q) φ := by
    rw [← sum_fiberwise univ dst (fun q => P (dst q) φ)]
    refine sum_congr rfl fun u _ => ?_
    have f : ∑ q ∈ S u, P (dst q) φ = ∑ _q ∈ S u, P u φ :=
      sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
    exact (f.trans (by simp)).symm
  have orig (w : Fin n → ℤ) : ∑ q : Q, w (rowId q.1) = t * ∑ i, w i := by
    rw [Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    conv_lhs => rw [← h.cover,sum_biUnion (h.sep.pairwise _)]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← rows i,Nat.cast_sum,sum_mul]
    exact sum_congr rfl fun e he => by rw [row i e he]
  have target : (∑ q : Q, v (g q).1 φ) = t * ∑ j, v j φ := by
    rw [Equiv.sum_comp g (fun z => v z.1 φ), Fintype.sum_prod_type]
    simp [mul_sum]
  have all : (∑ q : Q, φ q.1) = ∑ e, (y e : ℤ)*φ e := by
    rw [Fintype.sum_sigma]; simp
  have left : (∑ x, (y x : ℤ) * A x φ) = ∑ q : Q, A q.1 φ := by
    rw [Fintype.sum_sigma]; simp
  have term (q : Q) : A q.1 φ + P (dst q) φ = delta q.1 (g q).1 φ := by
    have ok : ∃ j, hit q.1 j := ⟨_,slot q⟩
    have hf : hit q.1 (first q.1) := by simpa [first,ok] using ok.choose_spec
    have hp : pair (first q.1) (g q).1 := ⟨q.1,hf,slot q⟩
    simp [A,P,dst,hf,hp,delta]
    ring
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [left,split,← sum_add_distrib]
  simp only [term,delta,sum_sub_distrib,sum_add_distrib]
  rw [all,target,orig (fun i => φ (a i).val),orig (fun i => v i φ),sumIndexed a φ]
  ring

/-- Choose all exchange instructions before seeing the residual. Each
possible residual is realized by at most t uses of each instruction. -/
theorem corrections (h : Square ρ B) (hr : Rep ρ B R) (p : Fin n) :
    ∃ D : E ⊕ (Fin n × Fin n) → (E → ℤ) → ℤ, (∀ q, Trade ρ B R 54 (D q)) ∧
      ∀ (y : E → ℕ) (t : ℕ), (∀ i, ∑ e ∈ B i, y e = t) →
      (∀ A, ∑ e ∈ A, y e ≤ t * ρ A) →
      ∃ m : E ⊕ (Fin n × Fin n) → ℕ, (∀ q, m q ≤ t) ∧
        ∀ φ, (∑ q, (m q : ℤ) * D q φ) = (∑ e, (y e : ℤ) * φ e) - t * score φ R := by
  obtain ⟨D,_,_,trade,run⟩ := priceSystem h hr p
  refine ⟨D,trade,?_⟩
  intro y t rows test
  obtain ⟨m,cap,_,_,_,_,eq⟩ := run y t rows test
  exact ⟨m,cap,eq⟩

end Repetition
