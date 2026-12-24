module
public import RotaRepetitions.Assign

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaPacking
namespace Repetition

variable {n : ℕ}

theorem integralTransport {I : Type*} [Fintype I] [DecidableEq I] (x : I → I → ℚ) (nn : ∀ i j, 0 ≤ x i j)
    (r c : I → ℕ) (rows : ∀ i, ∑ j, x i j = r i) (cols : ∀ j, ∑ i, x i j = c j) :
    ∃ m : I → I → ℕ, (∀ i j, x i j = 0 → m i j = 0) ∧
      (∀ i, ∑ j, m i j = r i) ∧ ∀ j, ∑ i, m i j = c j := by
  classical
  let N (q : Σ i, Fin (r i)) := (univ.filter fun j => 0 < x q.1 j).sigma
    (fun j => (univ : Finset (Fin (c j))))
  have hall (S : Finset (Σ i, Fin (r i))) : S.card ≤ (S.biUnion N).card := by
    let I := S.image Sigma.fst
    let J := univ.filter fun j => ∃ i ∈ I, 0 < x i j
    have up : S ⊆ I.sigma (fun i => (univ : Finset (Fin (r i)))) :=
      fun q hq => mem_sigma.mpr ⟨mem_image_of_mem _ hq,mem_univ _⟩
    have down : J.sigma (fun j => (univ : Finset (Fin (c j)))) ⊆ S.biUnion N := by
      intro q hq
      obtain ⟨i,hi,hj⟩ := (mem_filter.mp (mem_sigma.mp hq).1).2
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨p,hp,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,mem_univ _⟩⟩
    apply (card_le_card up).trans
    apply le_trans _ (card_le_card down)
    simp only [card_sigma,card_univ,Fintype.card_fin]
    apply Nat.cast_le (α := ℚ) |>.mp
    simp only [Nat.cast_sum,← rows,← cols]
    have rest (i) (hi : i ∈ I) : ∑ j ∈ J, x i j = ∑ j, x i j := by
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      exact le_antisymm (le_of_not_gt (fun pos =>
        hj (mem_filter.mpr ⟨mem_univ _,i,hi,pos⟩))) (nn _ _)
    rw [← sum_congr (s₁ := I) rfl rest,sum_comm]
    exact sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i j)
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have size : Fintype.card (Σ i, Fin (r i)) = Fintype.card (Σ j, Fin (c j)) := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    apply Nat.cast_injective (R := ℚ)
    simp only [Nat.cast_sum,← rows,← cols]
    rw [sum_comm]
  let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩)
  let m (i j : I) := ∑ t : Fin (r i), if (g ⟨i,t⟩).1 = j then 1 else 0
  refine ⟨m,?_,?_,?_⟩
  · intro i j zero
    refine sum_eq_zero fun t _ => ite_eq_right ?_
    have h : 0 < x i (g ⟨i,t⟩).1 := (mem_filter.mp (mem_sigma.mp (hit ⟨i,t⟩)).1).2
    intro eq
    rw [eq,zero] at h
    exact lt_irrefl _ h
  · intro i
    unfold m
    rw [sum_comm]
    simp
  · intro j
    unfold m
    rw [← Fintype.sum_sigma (fun q => if (g q).1 = j then (1 : ℕ) else 0),
      Equiv.sum_comp g (fun q => if q.1 = j then (1 : ℕ) else 0), Fintype.sum_sigma]
    simp
    rw [sum_eq_single j]
    · simp
    · intro i _ h; simp [h]
    · simp

/-- Split each fractional entry through a capacity-one auxiliary vertex. -/
theorem unitTransport (x : Fin n → Fin n → ℚ) (nn : ∀ i j, 0 ≤ x i j)
    (cap : ∀ i j, x i j ≤ 1)
    (r c : Fin n → ℕ) (rows : ∀ i, ∑ j, x i j = r i) (cols : ∀ j, ∑ i, x i j = c j) :
    ∃ m : Fin n → Fin n → ℕ, (∀ i j, x i j = 0 → m i j = 0) ∧
      (∀ i, ∑ j, m i j = r i) ∧ (∀ j, ∑ i, m i j = c j) ∧ ∀ i j, m i j ≤ 1 := by
  let I := Fin n ⊕ (Fin n × Fin n)
  let y : I → I → ℚ
    | .inl _, .inl _ => 0
    | .inl i, .inr p => if p.1 = i then x p.1 p.2 else 0
    | .inr p, .inl j => if p.2 = j then x p.1 p.2 else 0
    | .inr p, .inr q => if p = q then 1 - x p.1 p.2 else 0
  have non : ∀ i j, 0 ≤ y i j := by
    rintro (i|p) (j|q) <;> simp only [y] <;> try exact le_rfl
    all_goals split <;> first | exact le_rfl | apply nn | exact sub_nonneg.mpr (cap _ _)
  have rs : ∀ i, ∑ j, y i j = (Sum.elim r (fun _ => 1) i : ℕ) := by
    rintro (i|p)
    · rw [Fintype.sum_sum_type,Fintype.sum_prod_type,sum_comm]
      simp [y,rows]
    · rw [Fintype.sum_sum_type]
      simp [y]
  have cs : ∀ j, ∑ i, y i j = (Sum.elim c (fun _ => 1) j : ℕ) := by
    rintro (j|q)
    · rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp [y,cols]
    · rw [Fintype.sum_sum_type]
      simp [y]
  obtain ⟨m,off,sr,sc⟩ := integralTransport y non _ _ rs cs
  have a (i j) : m (.inl i) (.inr (i,j)) + m (.inr (i,j)) (.inr (i,j)) = 1 := by
    have h := sc (.inr (i,j))
    rw [Fintype.sum_sum_type,sum_eq_single i,sum_eq_single (i,j)] at h
    · exact h
    · intro p _ ne; exact off _ _ (by simp [y,ne])
    · simp
    · intro l _ ne; exact off _ _ (by simp [y,Ne.symm ne])
    · simp
  have b (i j) : m (.inr (i,j)) (.inl j) + m (.inr (i,j)) (.inr (i,j)) = 1 := by
    have h := sr (.inr (i,j))
    rw [Fintype.sum_sum_type,sum_eq_single j,sum_eq_single (i,j)] at h
    · exact h
    · intro p _ ne; exact off _ _ (by simp [y,Ne.symm ne])
    · simp
    · intro l _ ne; exact off _ _ (by simp [y,Ne.symm ne])
    · simp
  refine ⟨fun i j => m (.inl i) (.inr (i,j)),?_,?_,?_,fun i j => Nat.le.intro (a i j)⟩
  · intro i j z
    exact off _ _ (by simp [y,z])
  · intro i
    have h := sr (.inl i)
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,sum_eq_zero (fun j _ => off _ _ rfl),zero_add,
      sum_eq_single i] at h
    · exact h
    · intro l _ ne; exact sum_eq_zero fun j _ => off _ _ (by simp [y,ne])
    · simp
  · intro j
    have h := sc (.inl j)
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,sum_eq_zero (fun i _ => off _ _ rfl),zero_add] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single j]
    · exact Nat.add_right_cancel ((a i j).trans (b i j).symm)
    · intro l _ ne; exact off _ _ (by simp [y,ne])
    · simp

theorem closeTransport (x : Fin n → Fin n → ℚ) (nn : ∀ i j, 0 ≤ x i j)
    (r c : Fin n → ℕ) (rows : ∀ i, ∑ j, x i j = r i) (cols : ∀ j, ∑ i, x i j = c j) :
    ∃ m : Fin n → Fin n → ℕ, (∀ i j, x i j = 0 → m i j = 0) ∧
      (∀ i, ∑ j, m i j = r i) ∧ (∀ j, ∑ i, m i j = c j) ∧
      ∀ i j, |(m i j : ℚ) - x i j| ≤ 1 := by
  let a i j := ⌊x i j⌋₊
  let u i j := x i j - (a i j : ℚ)
  have low i j : (a i j : ℚ) ≤ x i j := Nat.floor_le (nn i j)
  have nu i j : 0 ≤ u i j := sub_nonneg.mpr (low _ _)
  let b i := r i - ∑ j, a i j
  let d j := c j - ∑ i, a i j
  have br i : ∑ j, a i j ≤ r i := by
    apply Nat.cast_le (α := ℚ) |>.mp
    rw [Nat.cast_sum,← rows]
    exact sum_le_sum fun j _ => low i j
  have dc j : ∑ i, a i j ≤ c j := by
    apply Nat.cast_le (α := ℚ) |>.mp
    rw [Nat.cast_sum,← cols]
    exact sum_le_sum fun i _ => low i j
  have bsum i : ∑ j, u i j = b i := by
    simp only [u,b,sum_sub_distrib,rows,Nat.cast_sub (br i),Nat.cast_sum]
  have dsum j : ∑ i, u i j = d j := by
    simp only [u,d,sum_sub_distrib,cols,Nat.cast_sub (dc j),Nat.cast_sum]
  have cap i j : u i j ≤ 1 := by
    have : x i j < (a i j : ℚ) + 1 := Nat.lt_floor_add_one _
    unfold u; linarith
  obtain ⟨y,off,byr,dyc,one⟩ := unitTransport u nu cap b d bsum dsum
  refine ⟨fun i j => a i j + y i j,?_,?_,?_,?_⟩
  · intro i j zero
    change a i j + y i j = 0
    rw [off i j (by simp [u,a,zero])]
    simp [a,zero]
  · intro i
    rw [sum_add_distrib,byr]
    exact Nat.add_sub_of_le (br i)
  · intro j
    rw [sum_add_distrib,dyc]
    exact Nat.add_sub_of_le (dc j)
  · intro i j
    have hy : (y i j : ℚ) ≤ 1 := by exact_mod_cast one i j
    have le := cap i j
    unfold u at le
    rw [Nat.cast_add,abs_le]
    constructor <;> linarith [low i j,Nat.cast_nonneg (α := ℚ) (y i j)]

end Repetition
