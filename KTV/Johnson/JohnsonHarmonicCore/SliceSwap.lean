import KTV.Johnson.ScalarCount

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The `ell`-slice of the Boolean algebra on `E`. -/
abbrev Slice (E : Type*) [Fintype E] (ell : Nat) :=
  {L : Finset E // L.card = ell}

omit [DecidableEq E] in
theorem subsingleton_slice_zero :
    Subsingleton (Slice E 0) where
  allEq L M := by
    apply Subtype.ext
    have hL : L.1 = ∅ := Finset.card_eq_zero.mp L.2
    have hM : M.1 = ∅ := Finset.card_eq_zero.mp M.2
    rw [hL, hM]

omit [DecidableEq E] in
theorem subsingleton_slice_of_card_le {k : Nat}
    (hCard : Fintype.card E ≤ k) :
    Subsingleton (Slice E k) where
  allEq L M := by
    apply Subtype.ext
    have hLcard : (Finset.univ : Finset E).card ≤ L.1.card := by
      rw [Finset.card_univ, L.2]
      exact hCard
    have hMcard : (Finset.univ : Finset E).card ≤ M.1.card := by
      rw [Finset.card_univ, M.2]
      exact hCard
    have hL : L.1 = Finset.univ :=
      Finset.eq_of_subset_of_card_le (by intro x _hx; simp) hLcard
    have hM : M.1 = Finset.univ :=
      Finset.eq_of_subset_of_card_le (by intro x _hx; simp) hMcard
    rw [hL, hM]

omit [DecidableEq E] in
theorem subsingleton_slice_of_not_interior
    (k : Nat) (hnot : ¬ (0 < k ∧ k < Fintype.card E)) :
    Subsingleton (Slice E k) := by
  by_cases hk0 : k = 0
  · subst k
    exact subsingleton_slice_zero (E := E)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hCardLe : Fintype.card E ≤ k :=
      le_of_not_gt (fun hlt => hnot ⟨hkpos, hlt⟩)
    exact subsingleton_slice_of_card_le (E := E) (k := k) hCardLe

omit [DecidableEq E] in
theorem nonempty_slice_of_le_card {k : Nat}
    (hk : k ≤ Fintype.card E) :
    Nonempty (Slice E k) := by
  classical
  rcases Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset E)) (n := k)
      (by simpa [Finset.card_univ] using hk) with
    ⟨S, _hSsub, hScard⟩
  exact ⟨⟨S, hScard⟩⟩

/-- The concrete slice is equivalent to the `powersetCard` finset of the
universe. -/
def sliceEquivPowersetCard (k : Nat) :
    Slice E k ≃ {L : Finset E // L ∈ (Finset.univ : Finset E).powersetCard k} where
  toFun L := ⟨L.1, by
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ L.1, L.2⟩⟩
  invFun L := ⟨L.1, (Finset.mem_powersetCard.mp L.2).2⟩
  left_inv L := by
    cases L
    rfl
  right_inv L := by
    cases L
    rfl

omit [DecidableEq E] in
theorem card_slice (k : Nat) :
    Fintype.card (Slice E k) = Nat.choose (Fintype.card E) k := by
  classical
  calc
    Fintype.card (Slice E k)
        = Fintype.card {L : Finset E // L ∈ (Finset.univ : Finset E).powersetCard k} :=
          Fintype.card_congr (sliceEquivPowersetCard (E := E) k)
    _ = ((Finset.univ : Finset E).powersetCard k).card := by
          rw [Fintype.card_coe]
    _ = Nat.choose (Fintype.card E) k := by
          rw [Finset.card_powersetCard, Finset.card_univ]

omit [DecidableEq E] in
theorem finrank_slice_functions (k : Nat) :
    Module.finrank Rat (Slice E k → Rat) =
      Nat.choose (Fintype.card E) k := by
  classical
  rw [Module.finrank_pi, card_slice (E := E) k]

omit [Fintype E] [DecidableEq E] in
theorem activeSubtype_card (A : Finset E) :
    Fintype.card {x : E // x ∈ A} = A.card := by
  exact Fintype.card_of_subtype A (by intro x; rfl)

omit [Fintype E] [DecidableEq E] in
theorem subsingleton_activeSlice_of_not_interior
    (A : Finset E) (k : Nat)
    (hnot : ¬ (0 < k ∧ k < A.card)) :
    Subsingleton (Slice {x : E // x ∈ A} k) := by
  by_cases hk0 : k = 0
  · subst k
    exact subsingleton_slice_zero (E := {x : E // x ∈ A})
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hAle : A.card ≤ k := by
      exact le_of_not_gt (fun hlt => hnot ⟨hkpos, hlt⟩)
    apply subsingleton_slice_of_card_le
    simpa [activeSubtype_card (E := E) A] using hAle

/-- The value embedding from a subtype into its ambient type, kept local to avoid
depending on the imported name for this embedding. -/
def subtypeValEmbedding {α : Type*} (p : α → Prop) : Subtype p ↪ α :=
  ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩

@[simp]
theorem subtypeValEmbedding_apply {α : Type*} (p : α → Prop) (x : Subtype p) :
    subtypeValEmbedding p x = x := rfl

/-- A fixed-cardinality family of subsets of an active set `A` is the same state
space as the Johnson slice on the subtype of active columns. -/
noncomputable def fixedCardSubsetSliceEquiv (A : Finset E) (k : Nat) :
    {S : Finset E // S ⊆ A ∧ S.card = k} ≃ Slice {x : E // x ∈ A} k where
  toFun S := ⟨S.1.subtype (fun x => x ∈ A), by
    have hFilter : S.1.filter (fun x => x ∈ A) = S.1 := by
      ext x
      by_cases hxS : x ∈ S.1
      · have hxA : x ∈ A := S.2.1 hxS
        simp [hxS, hxA]
      · simp [hxS]
    simp [Finset.card_subtype, hFilter, S.2.2]⟩
  invFun L := ⟨L.1.map (subtypeValEmbedding (fun x : E => x ∈ A)), by
    constructor
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, _hy, rfl⟩
      exact y.2
    · simpa [Slice, subtypeValEmbedding] using L.2⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, hyx⟩
      rw [← hyx]
      exact Finset.mem_subtype.mp hy
    · intro hx
      refine Finset.mem_map.mpr ⟨⟨x, S.2.1 hx⟩, ?_, rfl⟩
      exact Finset.mem_subtype.mpr hx
  right_inv L := by
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hxmap :
          (x : E) ∈
            L.1.map (subtypeValEmbedding (fun x : E => x ∈ A)) :=
        Finset.mem_subtype.mp hx
      rcases Finset.mem_map.mp hxmap with ⟨y, hy, hyx⟩
      have hyx' : y = x := Subtype.ext hyx
      simpa [hyx'] using hy
    · intro hx
      exact Finset.mem_subtype.mpr
        (Finset.mem_map.mpr ⟨x, hx, rfl⟩)

omit [Fintype E] in
@[simp]
theorem fixedCardSubsetSliceEquiv_apply_coe
    (A : Finset E) (k : Nat)
    (S : {S : Finset E // S ⊆ A ∧ S.card = k}) :
    (fixedCardSubsetSliceEquiv (E := E) A k S).1 =
      S.1.subtype (fun x => x ∈ A) := rfl

omit [Fintype E] in
@[simp]
theorem fixedCardSubsetSliceEquiv_symm_apply_coe
    (A : Finset E) (k : Nat) (L : Slice {x : E // x ∈ A} k) :
    ((fixedCardSubsetSliceEquiv (E := E) A k).symm L).1 =
      L.1.map (subtypeValEmbedding (fun x : E => x ∈ A)) := rfl

omit [Fintype E] in
/-- Swapping two active subtype points commutes with forgetting to the ambient
ground set. -/
theorem subtype_swap_val
    (A : Finset E) {x₁ x₂ : E} (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A)
    (x : {x : E // x ∈ A}) :
    ((Equiv.swap (⟨x₁, hx₁⟩ : {x : E // x ∈ A}) ⟨x₂, hx₂⟩ x).1) =
      Equiv.swap x₁ x₂ x.1 := by
  let a₁ : {x : E // x ∈ A} := ⟨x₁, hx₁⟩
  let a₂ : {x : E // x ∈ A} := ⟨x₂, hx₂⟩
  by_cases h₁ : x = a₁
  · subst x
    simp [a₁]
  · by_cases h₂ : x = a₂
    · subst x
      simp [a₂]
    · have h₁val : x.1 ≠ x₁ := by
        intro h
        exact h₁ (Subtype.ext h)
      have h₂val : x.1 ≠ x₂ := by
        intro h
        exact h₂ (Subtype.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,
        Equiv.swap_apply_of_ne_of_ne h₁val h₂val]

/-- The moving Johnson transposition step on the `k`-slice of a finite set. -/
noncomputable def sliceOrderedDistinctSwapStep
    (k : Nat) (c : OrderedDistinctPair E) (L : Slice E k) :
    Slice E k :=
  if finsetPairCrosses L.1 c.1 then
    ⟨L.1.image (Equiv.swap c.1.1 c.1.2), by
      rw [Finset.card_image_of_injective]
      · exact L.2
      · exact (Equiv.swap c.1.1 c.1.2).injective⟩
  else
    L

theorem sliceOrderedDistinctSwapStep_coe_eq_insert_erase_of_left
    (k : Nat) (c : OrderedDistinctPair E) (L : Slice E k)
    (hLeft : c.1.1 ∈ L.1 ∧ c.1.2 ∉ L.1) :
    (sliceOrderedDistinctSwapStep (E := E) k c L).1 =
      insert c.1.2 (L.1.erase c.1.1) := by
  unfold sliceOrderedDistinctSwapStep
  have hCross : finsetPairCrosses L.1 c.1 := Or.inl hLeft
  rw [if_pos hCross]
  exact finset_image_swap_eq_insert_erase_of_mem_not_mem
    (A := L.1) hLeft.1 hLeft.2

theorem sliceOrderedDistinctSwapStep_coe_eq_insert_erase_of_right
    (k : Nat) (c : OrderedDistinctPair E) (L : Slice E k)
    (hRight : c.1.1 ∉ L.1 ∧ c.1.2 ∈ L.1) :
    (sliceOrderedDistinctSwapStep (E := E) k c L).1 =
      insert c.1.1 (L.1.erase c.1.2) := by
  unfold sliceOrderedDistinctSwapStep
  have hCross : finsetPairCrosses L.1 c.1 := Or.inr hRight
  rw [if_pos hCross]
  change L.1.image (Equiv.swap c.1.1 c.1.2) =
    insert c.1.1 (L.1.erase c.1.2)
  rw [Equiv.swap_comm c.1.1 c.1.2]
  exact finset_image_swap_eq_insert_erase_of_mem_not_mem
    (A := L.1) hRight.2 hRight.1

/-- The normalized moving Johnson walk on a slice, averaging only over ordered
pairs crossing the current set. -/
noncomputable def sliceCrossingOrderedDistinctSwapOperator
    (k : Nat) :
    (Slice E k → Rat) → (Slice E k → Rat) :=
  fun f L =>
    (∑ c ∈
      ((Finset.univ : Finset (OrderedDistinctPair E)).filter
        (fun c => finsetPairCrosses L.1 c.1)),
        f (sliceOrderedDistinctSwapStep (E := E) k c L)) /
      ((2 * k * (Fintype.card E - k) : Nat) : Rat)

/-- Linear-map version of the normalized moving Johnson crossing walk. -/
noncomputable def sliceCrossingOrderedDistinctSwapLinear
    (k : Nat) :
    (Slice E k → Rat) →ₗ[Rat] (Slice E k → Rat) where
  toFun := sliceCrossingOrderedDistinctSwapOperator (E := E) k
  map_add' f g := by
    funext L
    unfold sliceCrossingOrderedDistinctSwapOperator
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib]
    ring_nf
  map_smul' c f := by
    funext L
    unfold sliceCrossingOrderedDistinctSwapOperator
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    simp only [RingHom.id_apply]
    ring_nf

@[simp]
theorem sliceCrossingOrderedDistinctSwapLinear_apply
    (k : Nat) (f : Slice E k → Rat) :
    sliceCrossingOrderedDistinctSwapLinear (E := E) k f =
      sliceCrossingOrderedDistinctSwapOperator (E := E) k f := rfl

omit [Fintype E] in
theorem finset_image_swap_image_swap (S : Finset E) (a b : E) :
    (S.image (Equiv.swap a b)).image (Equiv.swap a b) = S := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
    rcases Finset.mem_image.mp hy with ⟨z, hz, hzy⟩
    have hxz : x = z := by
      rw [← hyx, ← hzy]
      simp
    simpa [hxz]
  · intro hx
    refine Finset.mem_image.mpr ?_
    refine ⟨Equiv.swap a b x, ?_, by simp⟩
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

omit [Fintype E] in
theorem finsetPairCrosses_image_swap_self_iff
    (S : Finset E) (c : OrderedDistinctPair E) :
    finsetPairCrosses (S.image (Equiv.swap c.1.1 c.1.2)) c.1 ↔
      finsetPairCrosses S c.1 := by
  classical
  rcases c with ⟨⟨a, b⟩, hab⟩
  have hMemA : a ∈ S.image (Equiv.swap a b) ↔ b ∈ S := by
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨x, hx, hximg⟩
      have hxb : x = b := by
        have h := congrArg (Equiv.swap a b) hximg
        simpa [hab] using h
      simpa [hxb] using hx
    · intro hb
      exact Finset.mem_image.mpr ⟨b, hb, by simp⟩
  have hMemB : b ∈ S.image (Equiv.swap a b) ↔ a ∈ S := by
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨x, hx, hximg⟩
      have hxa : x = a := by
        have h := congrArg (Equiv.swap a b) hximg
        simpa [hab] using h
      simpa [hxa] using hx
    · intro ha
      exact Finset.mem_image.mpr ⟨a, ha, by simp⟩
  unfold finsetPairCrosses
  rw [hMemA, hMemB]
  tauto

theorem sliceOrderedDistinctSwapStep_involutive
    (k : Nat) (c : OrderedDistinctPair E) (L : Slice E k) :
    sliceOrderedDistinctSwapStep (E := E) k c
        (sliceOrderedDistinctSwapStep (E := E) k c L) = L := by
  classical
  unfold sliceOrderedDistinctSwapStep
  by_cases hCross : finsetPairCrosses L.1 c.1
  · rw [if_pos hCross]
    have hCross' :
        finsetPairCrosses
          (L.1.image (Equiv.swap c.1.1 c.1.2)) c.1 := by
      exact (finsetPairCrosses_image_swap_self_iff
        (E := E) L.1 c).mpr hCross
    rw [if_pos hCross']
    apply Subtype.ext
    exact finset_image_swap_image_swap (E := E) L.1 c.1.1 c.1.2
  · rw [if_neg hCross]
    rw [if_neg hCross]

theorem finsetPairCrosses_sliceOrderedDistinctSwapStep_iff
    (k : Nat) (c : OrderedDistinctPair E) (L : Slice E k) :
    finsetPairCrosses
        (sliceOrderedDistinctSwapStep (E := E) k c L).1 c.1 ↔
      finsetPairCrosses L.1 c.1 := by
  classical
  unfold sliceOrderedDistinctSwapStep
  by_cases hCross : finsetPairCrosses L.1 c.1
  · rw [if_pos hCross]
    exact finsetPairCrosses_image_swap_self_iff (E := E) L.1 c
  · rw [if_neg hCross]

noncomputable def sliceOrderedDistinctSwapEquiv
    (k : Nat) (c : OrderedDistinctPair E) : Slice E k ≃ Slice E k where
  toFun := sliceOrderedDistinctSwapStep (E := E) k c
  invFun := sliceOrderedDistinctSwapStep (E := E) k c
  left_inv := sliceOrderedDistinctSwapStep_involutive (E := E) k c
  right_inv := sliceOrderedDistinctSwapStep_involutive (E := E) k c

theorem sum_slice_crossing_swap_mul_eq_sum_slice_crossing_mul_swap
    (k : Nat) (c : OrderedDistinctPair E) (f g : Slice E k → Rat) :
    (∑ L : Slice E k,
        if finsetPairCrosses L.1 c.1 then
          f L * g (sliceOrderedDistinctSwapStep (E := E) k c L)
        else 0) =
      ∑ L : Slice E k,
        if finsetPairCrosses L.1 c.1 then
          f (sliceOrderedDistinctSwapStep (E := E) k c L) * g L
        else 0 := by
  classical
  let step := sliceOrderedDistinctSwapStep (E := E) k c
  let term : Slice E k → Rat :=
    fun L =>
      if finsetPairCrosses L.1 c.1 then f L * g (step L) else 0
  have hsum :
      (∑ L : Slice E k, term L) =
        ∑ L : Slice E k, term ((sliceOrderedDistinctSwapEquiv (E := E) k c) L) := by
    exact (Equiv.sum_comp (sliceOrderedDistinctSwapEquiv (E := E) k c) term).symm
  rw [hsum]
  apply Finset.sum_congr rfl
  intro L _
  dsimp [term, step, sliceOrderedDistinctSwapEquiv]
  have hCrossIff :=
    finsetPairCrosses_sliceOrderedDistinctSwapStep_iff (E := E) k c L
  by_cases hCross : finsetPairCrosses L.1 c.1
  · have hCrossStep :
        finsetPairCrosses
          (sliceOrderedDistinctSwapStep (E := E) k c L).1 c.1 :=
      hCrossIff.mpr hCross
    simp [hCross, hCrossStep,
      sliceOrderedDistinctSwapStep_involutive (E := E) k c L]
  · have hCrossStep :
        ¬ finsetPairCrosses
          (sliceOrderedDistinctSwapStep (E := E) k c L).1 c.1 := by
      intro h
      exact hCross (hCrossIff.mp h)
    simp [hCross, hCrossStep]

theorem sliceCrossingOrderedDistinctSwapOperator_selfAdjoint
    (k : Nat) (f g : Slice E k → Rat) :
    finiteInner f (sliceCrossingOrderedDistinctSwapOperator (E := E) k g) =
      finiteInner (sliceCrossingOrderedDistinctSwapOperator (E := E) k f) g := by
  classical
  let D : Rat := ((2 * k * (Fintype.card E - k) : Nat) : Rat)
  let step := sliceOrderedDistinctSwapStep (E := E) k
  let cross : Slice E k → OrderedDistinctPair E → Prop :=
    fun L c => finsetPairCrosses L.1 c.1
  have hLeft :
      finiteInner f (sliceCrossingOrderedDistinctSwapOperator (E := E) k g) =
        (∑ L : Slice E k,
            ∑ c : OrderedDistinctPair E,
              if cross L c then f L * g (step c L) else 0) / D := by
    unfold finiteInner sliceCrossingOrderedDistinctSwapOperator
    dsimp [D, step, cross]
    calc
      (∑ L : Slice E k,
          f L *
            ((∑ c ∈
              ((Finset.univ : Finset (OrderedDistinctPair E)).filter
                (fun c => finsetPairCrosses L.1 c.1)),
                g (sliceOrderedDistinctSwapStep (E := E) k c L)) / D))
          =
        ∑ L : Slice E k,
          (∑ c ∈
            ((Finset.univ : Finset (OrderedDistinctPair E)).filter
              (fun c => finsetPairCrosses L.1 c.1)),
              f L * g (sliceOrderedDistinctSwapStep (E := E) k c L)) / D := by
            apply Finset.sum_congr rfl
            intro L _
            calc
              f L *
                  ((∑ c ∈
                    ((Finset.univ : Finset (OrderedDistinctPair E)).filter
                      (fun c => finsetPairCrosses L.1 c.1)),
                      g (sliceOrderedDistinctSwapStep (E := E) k c L)) / D)
                  =
                (f L *
                  (∑ c ∈
                    ((Finset.univ : Finset (OrderedDistinctPair E)).filter
                      (fun c => finsetPairCrosses L.1 c.1)),
                      g (sliceOrderedDistinctSwapStep (E := E) k c L))) / D := by
                    ring
              _ =
                (∑ c ∈
                  ((Finset.univ : Finset (OrderedDistinctPair E)).filter
                    (fun c => finsetPairCrosses L.1 c.1)),
                    f L * g (sliceOrderedDistinctSwapStep (E := E) k c L)) / D := by
                    rw [Finset.mul_sum]
      _ =
        (∑ L : Slice E k,
          ∑ c ∈
            ((Finset.univ : Finset (OrderedDistinctPair E)).filter
              (fun c => finsetPairCrosses L.1 c.1)),
              f L * g (sliceOrderedDistinctSwapStep (E := E) k c L)) / D := by
            rw [Finset.sum_div]
      _ =
        (∑ L : Slice E k,
            ∑ c : OrderedDistinctPair E,
              if finsetPairCrosses L.1 c.1 then
                f L * g (sliceOrderedDistinctSwapStep (E := E) k c L)
              else 0) / D := by
            congr 1
            apply Finset.sum_congr rfl
            intro L _
            rw [Finset.sum_filter]
  have hRight :
      finiteInner (sliceCrossingOrderedDistinctSwapOperator (E := E) k f) g =
        (∑ L : Slice E k,
            ∑ c : OrderedDistinctPair E,
              if cross L c then f (step c L) * g L else 0) / D := by
    unfold finiteInner sliceCrossingOrderedDistinctSwapOperator
    dsimp [D, step, cross]
    calc
      (∑ L : Slice E k,
          ((∑ c ∈
              ((Finset.univ : Finset (OrderedDistinctPair E)).filter
                (fun c => finsetPairCrosses L.1 c.1)),
                f (sliceOrderedDistinctSwapStep (E := E) k c L)) / D) *
            g L)
          =
        ∑ L : Slice E k,
          (∑ c ∈
            ((Finset.univ : Finset (OrderedDistinctPair E)).filter
              (fun c => finsetPairCrosses L.1 c.1)),
              f (sliceOrderedDistinctSwapStep (E := E) k c L) * g L) / D := by
            apply Finset.sum_congr rfl
            intro L _
            calc
              ((∑ c ∈
                    ((Finset.univ : Finset (OrderedDistinctPair E)).filter
                      (fun c => finsetPairCrosses L.1 c.1)),
                    f (sliceOrderedDistinctSwapStep (E := E) k c L)) / D) *
                  g L
                  =
                ((∑ c ∈
                    ((Finset.univ : Finset (OrderedDistinctPair E)).filter
                      (fun c => finsetPairCrosses L.1 c.1)),
                    f (sliceOrderedDistinctSwapStep (E := E) k c L)) * g L) / D := by
                    ring
              _ =
                (∑ c ∈
                  ((Finset.univ : Finset (OrderedDistinctPair E)).filter
                    (fun c => finsetPairCrosses L.1 c.1)),
                    f (sliceOrderedDistinctSwapStep (E := E) k c L) * g L) / D := by
                    rw [Finset.sum_mul]
      _ =
        (∑ L : Slice E k,
          ∑ c ∈
            ((Finset.univ : Finset (OrderedDistinctPair E)).filter
              (fun c => finsetPairCrosses L.1 c.1)),
              f (sliceOrderedDistinctSwapStep (E := E) k c L) * g L) / D := by
            rw [Finset.sum_div]
      _ =
        (∑ L : Slice E k,
            ∑ c : OrderedDistinctPair E,
              if finsetPairCrosses L.1 c.1 then
                f (sliceOrderedDistinctSwapStep (E := E) k c L) * g L
              else 0) / D := by
            congr 1
            apply Finset.sum_congr rfl
            intro L _
            rw [Finset.sum_filter]
  rw [hLeft, hRight]
  congr 1
  calc
    (∑ L : Slice E k,
        ∑ c : OrderedDistinctPair E,
          if cross L c then f L * g (step c L) else 0)
        =
      ∑ c : OrderedDistinctPair E,
        ∑ L : Slice E k,
          if cross L c then f L * g (step c L) else 0 := by
          rw [Finset.sum_comm]
    _ =
      ∑ c : OrderedDistinctPair E,
        ∑ L : Slice E k,
          if cross L c then f (step c L) * g L else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          exact
            sum_slice_crossing_swap_mul_eq_sum_slice_crossing_mul_swap
              (E := E) k c f g
    _ =
      ∑ L : Slice E k,
        ∑ c : OrderedDistinctPair E,
          if cross L c then f (step c L) * g L else 0 := by
          rw [Finset.sum_comm]

/-- Direct active-subtype slice version of the fixed-card ordered-distinct swap
step.  It performs the corresponding active subtype transposition exactly when
the ambient ordered pair is active and crosses the current slice element. -/
noncomputable def activeSliceOrderedDistinctSwapStep
    (A : Finset E) (k : Nat) (c : OrderedDistinctPair E)
    (L : Slice {x : E // x ∈ A} k) :
    Slice {x : E // x ∈ A} k :=
  if hA : c.1.1 ∈ A ∧ c.1.2 ∈ A then
    let a₁ : {x : E // x ∈ A} := ⟨c.1.1, hA.1⟩
    let a₂ : {x : E // x ∈ A} := ⟨c.1.2, hA.2⟩
    if (a₁ ∈ L.1 ∧ a₂ ∉ L.1) ∨ (a₁ ∉ L.1 ∧ a₂ ∈ L.1) then
      ⟨L.1.image (Equiv.swap a₁ a₂), by
        rw [Finset.card_image_of_injective]
        · exact L.2
        · exact (Equiv.swap a₁ a₂).injective⟩
    else
      L
  else
    L

noncomputable def activeSliceOrderedDistinctSwapOperator
    (A : Finset E) (k : Nat) :
    (Slice {x : E // x ∈ A} k → Rat) →
      (Slice {x : E // x ∈ A} k → Rat) :=
  averageOperator
    (fun c : OrderedDistinctPair E =>
      fun f L => f (activeSliceOrderedDistinctSwapStep (E := E) A k c L))

omit [Fintype E] in
theorem activeSubtypePairCrosses_filter_card
    (A : Finset E) (k : Nat) (L : Slice {x : E // x ∈ A} k) :
    ((Finset.univ :
        Finset ({x : E // x ∈ A} × {x : E // x ∈ A})).filter
          (finsetPairCrosses L.1)).card =
      2 * k * (A.card - k) := by
  rw [finsetPairCrosses_filter_card {x : E // x ∈ A} L.1]
  rw [L.2, activeSubtype_card (E := E) A]

def activeSliceValSet
    (A : Finset E) (k : Nat) (L : Slice {x : E // x ∈ A} k) : Finset E :=
  L.1.map (subtypeValEmbedding (fun x : E => x ∈ A))

omit [Fintype E] [DecidableEq E] in
theorem mem_activeSliceValSet_iff_of_mem
    (A : Finset E) (k : Nat) (L : Slice {x : E // x ∈ A} k)
    {x : E} (hx : x ∈ A) :
    x ∈ activeSliceValSet (E := E) A k L ↔
      (⟨x, hx⟩ : {x : E // x ∈ A}) ∈ L.1 := by
  unfold activeSliceValSet
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨y, hy, hyx⟩
    have hyEq : y = (⟨x, hx⟩ : {x : E // x ∈ A}) := Subtype.ext hyx
    simpa [hyEq] using hy
  · intro h
    exact Finset.mem_map.mpr ⟨⟨x, hx⟩, h, rfl⟩

def activeOrderedPairCrosses
    (A : Finset E) (k : Nat) (L : Slice {x : E // x ∈ A} k)
    (c : OrderedDistinctPair E) : Prop :=
  c.1.1 ∈ A ∧ c.1.2 ∈ A ∧
    finsetPairCrosses (activeSliceValSet (E := E) A k L) c.1

instance activeOrderedPairCrosses_decidablePred
    (A : Finset E) (k : Nat) (L : Slice {x : E // x ∈ A} k) :
    DecidablePred (activeOrderedPairCrosses (E := E) A k L) := by
  intro c
  unfold activeOrderedPairCrosses
  infer_instance

theorem activeOrderedPairCrosses_filter_card
    (A : Finset E) (k : Nat) (L : Slice {x : E // x ∈ A} k) :
    ((Finset.univ : Finset (OrderedDistinctPair E)).filter
        (activeOrderedPairCrosses (E := E) A k L)).card =
      2 * k * (A.card - k) := by
  classical
  let S :=
    ((Finset.univ : Finset (OrderedDistinctPair E)).filter
      (activeOrderedPairCrosses (E := E) A k L))
  let T :=
    ((Finset.univ :
      Finset ({x : E // x ∈ A} × {x : E // x ∈ A})).filter
        (finsetPairCrosses L.1))
  have hcard : S.card = T.card := by
    refine Finset.card_bij'
      (s := S) (t := T)
      (i := fun c hc =>
        let hP := (Finset.mem_filter.mp hc).2
        ((⟨c.1.1, hP.1⟩ : {x : E // x ∈ A}),
          (⟨c.1.2, hP.2.1⟩ : {x : E // x ∈ A})))
      (j := fun p hp =>
        let hCross := (Finset.mem_filter.mp hp).2
        ⟨(p.1.1, p.2.1), by
          intro hEq
          have hpEq : p.1 = p.2 := Subtype.ext hEq
          rcases hCross with hCross | hCross
          · exact hCross.2 (by simpa [hpEq] using hCross.1)
          · exact hCross.1 (by simpa [hpEq] using hCross.2)⟩)
      ?_ ?_ ?_ ?_
    · intro c hc
      have hP := (Finset.mem_filter.mp hc).2
      have hCross := hP.2.2
      have hmem₁ :
          c.1.1 ∈ activeSliceValSet (E := E) A k L ↔
            (⟨c.1.1, hP.1⟩ : {x : E // x ∈ A}) ∈ L.1 :=
        mem_activeSliceValSet_iff_of_mem (E := E) A k L hP.1
      have hmem₂ :
          c.1.2 ∈ activeSliceValSet (E := E) A k L ↔
            (⟨c.1.2, hP.2.1⟩ : {x : E // x ∈ A}) ∈ L.1 :=
        mem_activeSliceValSet_iff_of_mem (E := E) A k L hP.2.1
      refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
      rcases hCross with hCross | hCross
      · left
        exact ⟨hmem₁.mp hCross.1, fun h => hCross.2 (hmem₂.mpr h)⟩
      · right
        exact ⟨fun h => hCross.1 (hmem₁.mpr h), hmem₂.mp hCross.2⟩
    · intro p hp
      have hCross := (Finset.mem_filter.mp hp).2
      have hmem₁ :
          p.1.1 ∈ activeSliceValSet (E := E) A k L ↔ p.1 ∈ L.1 :=
        mem_activeSliceValSet_iff_of_mem (E := E) A k L p.1.2
      have hmem₂ :
          p.2.1 ∈ activeSliceValSet (E := E) A k L ↔ p.2 ∈ L.1 :=
        mem_activeSliceValSet_iff_of_mem (E := E) A k L p.2.2
      refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
      refine ⟨p.1.2, p.2.2, ?_⟩
      rcases hCross with hCross | hCross
      · left
        exact ⟨hmem₁.mpr hCross.1, fun h => hCross.2 (hmem₂.mp h)⟩
      · right
        exact ⟨fun h => hCross.1 (hmem₁.mp h), hmem₂.mpr hCross.2⟩
    · intro c hc
      apply Subtype.ext
      rfl
    · intro p hp
      ext <;> rfl
  rw [show
    ((Finset.univ : Finset (OrderedDistinctPair E)).filter
        (activeOrderedPairCrosses (E := E) A k L)).card = S.card by rfl]
  rw [hcard]
  exact activeSubtypePairCrosses_filter_card (E := E) A k L

noncomputable def activeSliceCrossingOrderedDistinctSwapOperator
    (A : Finset E) (k : Nat) :
    (Slice {x : E // x ∈ A} k → Rat) →
      (Slice {x : E // x ∈ A} k → Rat) :=
  fun f L =>
    (∑ c ∈
      ((Finset.univ : Finset (OrderedDistinctPair E)).filter
        (activeOrderedPairCrosses (E := E) A k L)),
        f (activeSliceOrderedDistinctSwapStep (E := E) A k c L)) /
      ((2 * k * (A.card - k) : Nat) : Rat)

omit [Fintype E] in
theorem activeSliceOrderedDistinctSwapStep_eq_sliceOrderedDistinctSwapStep
    (A : Finset E) (k : Nat) (L : Slice {x : E // x ∈ A} k)
    (c : OrderedDistinctPair E)
    (hc : activeOrderedPairCrosses (E := E) A k L c) :
    activeSliceOrderedDistinctSwapStep (E := E) A k c L =
      sliceOrderedDistinctSwapStep
        (E := {x : E // x ∈ A}) k
        ⟨((⟨c.1.1, hc.1⟩ : {x : E // x ∈ A}),
          (⟨c.1.2, hc.2.1⟩ : {x : E // x ∈ A})), by
          intro hEq
          exact c.2 (congrArg Subtype.val hEq)⟩ L := by
  unfold activeSliceOrderedDistinctSwapStep sliceOrderedDistinctSwapStep
  let a₁ : {x : E // x ∈ A} := ⟨c.1.1, hc.1⟩
  let a₂ : {x : E // x ∈ A} := ⟨c.1.2, hc.2.1⟩
  have hSub :
      finsetPairCrosses L.1 (a₁, a₂) := by
    have hmem₁ :
        c.1.1 ∈ activeSliceValSet (E := E) A k L ↔ a₁ ∈ L.1 :=
      mem_activeSliceValSet_iff_of_mem (E := E) A k L hc.1
    have hmem₂ :
        c.1.2 ∈ activeSliceValSet (E := E) A k L ↔ a₂ ∈ L.1 :=
      mem_activeSliceValSet_iff_of_mem (E := E) A k L hc.2.1
    rcases hc.2.2 with hCross | hCross
    · left
      exact ⟨hmem₁.mp hCross.1, fun h => hCross.2 (hmem₂.mpr h)⟩
    · right
      exact ⟨fun h => hCross.1 (hmem₁.mpr h), hmem₂.mp hCross.2⟩
  have hA : c.1.1 ∈ A ∧ c.1.2 ∈ A := ⟨hc.1, hc.2.1⟩
  apply Subtype.ext
  ext x
  simp [hA, finsetPairCrosses]

theorem activeSliceCrossingOrderedDistinctSwapOperator_eq_sliceCrossing
    (A : Finset E) (k : Nat) :
    activeSliceCrossingOrderedDistinctSwapOperator (E := E) A k =
      sliceCrossingOrderedDistinctSwapOperator
        (E := {x : E // x ∈ A}) k := by
  funext f L
  classical
  let SA : Finset (OrderedDistinctPair E) :=
    (Finset.univ : Finset (OrderedDistinctPair E)).filter
      (activeOrderedPairCrosses (E := E) A k L)
  let SS : Finset (OrderedDistinctPair {x : E // x ∈ A}) :=
    (Finset.univ : Finset (OrderedDistinctPair {x : E // x ∈ A})).filter
      (fun c => finsetPairCrosses L.1 c.1)
  let toSub :
      ∀ c : OrderedDistinctPair E, c ∈ SA →
        OrderedDistinctPair {x : E // x ∈ A} :=
    fun c hc =>
      let hP := (Finset.mem_filter.mp hc).2
      ⟨((⟨c.1.1, hP.1⟩ : {x : E // x ∈ A}),
        (⟨c.1.2, hP.2.1⟩ : {x : E // x ∈ A})), by
        intro hEq
        exact c.2 (congrArg Subtype.val hEq)⟩
  let toAmb :
      ∀ c : OrderedDistinctPair {x : E // x ∈ A}, c ∈ SS →
        OrderedDistinctPair E :=
    fun c _hc =>
      ⟨(c.1.1.1, c.1.2.1), by
        intro hEq
        exact c.2 (Subtype.ext hEq)⟩
  have hmem_toSub : ∀ c hc, toSub c hc ∈ SS := by
    intro c hc
    have hP := (Finset.mem_filter.mp hc).2
    have hSubCross :
        finsetPairCrosses L.1 (toSub c hc).1 := by
      dsimp [toSub]
      have hmem₁ :
          c.1.1 ∈ activeSliceValSet (E := E) A k L ↔
            (⟨c.1.1, hP.1⟩ : {x : E // x ∈ A}) ∈ L.1 :=
        mem_activeSliceValSet_iff_of_mem (E := E) A k L hP.1
      have hmem₂ :
          c.1.2 ∈ activeSliceValSet (E := E) A k L ↔
            (⟨c.1.2, hP.2.1⟩ : {x : E // x ∈ A}) ∈ L.1 :=
        mem_activeSliceValSet_iff_of_mem (E := E) A k L hP.2.1
      rcases hP.2.2 with hCross | hCross
      · left
        exact ⟨hmem₁.mp hCross.1, fun h => hCross.2 (hmem₂.mpr h)⟩
      · right
        exact ⟨fun h => hCross.1 (hmem₁.mpr h), hmem₂.mp hCross.2⟩
    exact Finset.mem_filter.mpr ⟨by simp, hSubCross⟩
  have hmem_toAmb : ∀ c hc, toAmb c hc ∈ SA := by
    intro c hc
    have hCross := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    refine ⟨c.1.1.2, c.1.2.2, ?_⟩
    have hmem₁ :
        c.1.1.1 ∈ activeSliceValSet (E := E) A k L ↔ c.1.1 ∈ L.1 :=
      mem_activeSliceValSet_iff_of_mem (E := E) A k L c.1.1.2
    have hmem₂ :
        c.1.2.1 ∈ activeSliceValSet (E := E) A k L ↔ c.1.2 ∈ L.1 :=
      mem_activeSliceValSet_iff_of_mem (E := E) A k L c.1.2.2
    rcases hCross with hCross | hCross
    · left
      exact ⟨hmem₁.mpr hCross.1, fun h => hCross.2 (hmem₂.mp h)⟩
    · right
      exact ⟨fun h => hCross.1 (hmem₁.mp h), hmem₂.mpr hCross.2⟩
  have hleft : ∀ c hc, toAmb (toSub c hc) (hmem_toSub c hc) = c := by
    intro c hc
    apply Subtype.ext
    rfl
  have hright : ∀ c hc, toSub (toAmb c hc) (hmem_toAmb c hc) = c := by
    intro c hc
    apply Subtype.ext
    ext <;> rfl
  have hsum :
      (∑ c ∈ SA, f (activeSliceOrderedDistinctSwapStep (E := E) A k c L)) =
        ∑ c ∈ SS, f (sliceOrderedDistinctSwapStep
          (E := {x : E // x ∈ A}) k c L) := by
    refine Finset.sum_bij'
      (s := SA) (t := SS)
      (f := fun c => f (activeSliceOrderedDistinctSwapStep (E := E) A k c L))
      (g := fun c => f (sliceOrderedDistinctSwapStep
        (E := {x : E // x ∈ A}) k c L))
      toSub toAmb hmem_toSub hmem_toAmb hleft hright ?_
    intro c hc
    have hP := (Finset.mem_filter.mp hc).2
    rw [activeSliceOrderedDistinctSwapStep_eq_sliceOrderedDistinctSwapStep
      (E := E) A k L c hP]
  unfold activeSliceCrossingOrderedDistinctSwapOperator
    sliceCrossingOrderedDistinctSwapOperator
  rw [show
      ((Finset.univ : Finset (OrderedDistinctPair E)).filter
        (activeOrderedPairCrosses (E := E) A k L)) = SA by rfl]
  rw [show
      ((Finset.univ : Finset (OrderedDistinctPair {x : E // x ∈ A})).filter
        (fun c => finsetPairCrosses L.1 c.1)) = SS by rfl]
  rw [hsum]
  have hcard : Fintype.card {x : E // x ∈ A} = A.card :=
    activeSubtype_card (E := E) A
  rw [hcard]

omit [Fintype E] in
theorem activeSliceOrderedDistinctSwapStep_eq_self_of_not_activeOrderedPairCrosses
    (A : Finset E) (k : Nat) (L : Slice {x : E // x ∈ A} k)
    (c : OrderedDistinctPair E)
    (hnot : ¬ activeOrderedPairCrosses (E := E) A k L c) :
    activeSliceOrderedDistinctSwapStep (E := E) A k c L = L := by
  unfold activeSliceOrderedDistinctSwapStep
  by_cases hA : c.1.1 ∈ A ∧ c.1.2 ∈ A
  · let a₁ : {x : E // x ∈ A} := ⟨c.1.1, hA.1⟩
    let a₂ : {x : E // x ∈ A} := ⟨c.1.2, hA.2⟩
    have hSubFalse :
        ¬ ((a₁ ∈ L.1 ∧ a₂ ∉ L.1) ∨ (a₁ ∉ L.1 ∧ a₂ ∈ L.1)) := by
      intro hSub
      apply hnot
      refine ⟨hA.1, hA.2, ?_⟩
      have hmem₁ :
          c.1.1 ∈ activeSliceValSet (E := E) A k L ↔ a₁ ∈ L.1 :=
        mem_activeSliceValSet_iff_of_mem (E := E) A k L hA.1
      have hmem₂ :
          c.1.2 ∈ activeSliceValSet (E := E) A k L ↔ a₂ ∈ L.1 :=
        mem_activeSliceValSet_iff_of_mem (E := E) A k L hA.2
      rcases hSub with hSub | hSub
      · left
        exact ⟨hmem₁.mpr hSub.1, fun h => hSub.2 (hmem₂.mp h)⟩
      · right
        exact ⟨fun h => hSub.1 (hmem₁.mp h), hmem₂.mpr hSub.2⟩
    simp [hA, a₁, a₂, hSubFalse]
  · simp [hA]

theorem activeSliceOrderedDistinctSwapOperator_eq_crossing_lazyMixture
    (A : Finset E) (k : Nat) (hk0 : 0 < k) (hkA : k < A.card)
    (f : Slice {x : E // x ∈ A} k → Rat) :
    activeSliceOrderedDistinctSwapOperator (E := E) A k f =
      operatorConvexCombination
        (Ω := Slice {x : E // x ∈ A} k)
        (((k : Rat) * ((A.card : Rat) - (k : Rat))) /
          ((Fintype.card E).choose 2 : Rat))
        (activeSliceCrossingOrderedDistinctSwapOperator (E := E) A k) f := by
  funext L
  classical
  let P : OrderedDistinctPair E → Prop :=
    activeOrderedPairCrosses (E := E) A k L
  let S : Finset (OrderedDistinctPair E) :=
    (Finset.univ : Finset (OrderedDistinctPair E)).filter P
  let Snot : Finset (OrderedDistinctPair E) :=
    (Finset.univ : Finset (OrderedDistinctPair E)).filter (fun c => ¬ P c)
  let stepF : OrderedDistinctPair E → Rat :=
    fun c => f (activeSliceOrderedDistinctSwapStep (E := E) A k c L)
  let B : Rat := ∑ c ∈ S, stepF c
  let stay : Rat := f L
  let N : Rat := (Fintype.card (OrderedDistinctPair E) : Rat)
  let M : Rat := ((2 * k * (A.card - k) : Nat) : Rat)
  have hS_card_nat : S.card = 2 * k * (A.card - k) := by
    simpa [S, P] using activeOrderedPairCrosses_filter_card (E := E) A k L
  have hS_card : (S.card : Rat) = M := by
    simp [M, hS_card_nat]
  have hSplit :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (OrderedDistinctPair E)))
      (p := P) (f := stepF)
  have hNotSum : (∑ c ∈ Snot, stepF c) = (Snot.card : Rat) * stay := by
    calc
      (∑ c ∈ Snot, stepF c) = ∑ _c ∈ Snot, stay := by
          apply Finset.sum_congr rfl
          intro c hc
          have hcnot : ¬ P c := (Finset.mem_filter.mp hc).2
          simp [stepF, stay,
            activeSliceOrderedDistinctSwapStep_eq_self_of_not_activeOrderedPairCrosses
              (E := E) A k L c hcnot]
      _ = (Snot.card : Rat) * stay := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hCardSplitNat :
      S.card + Snot.card = Fintype.card (OrderedDistinctPair E) := by
    simpa [S, Snot, P] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (OrderedDistinctPair E))) (p := P))
  have hSnot_card : (Snot.card : Rat) = N - M := by
    have hRat : (S.card : Rat) + (Snot.card : Rat) = N := by
      have hRat0 :
          ((S.card + Snot.card : Nat) : Rat) =
            (Fintype.card (OrderedDistinctPair E) : Rat) := by
        exact_mod_cast hCardSplitNat
      rw [← Nat.cast_add]
      simpa [N] using hRat0
    linarith
  have hSumTotal :
      (∑ c : OrderedDistinctPair E, stepF c) = B + (N - M) * stay := by
    calc
      (∑ c : OrderedDistinctPair E, stepF c) =
          (∑ c ∈ S, stepF c) + ∑ c ∈ Snot, stepF c := by
            simpa [S, Snot, P] using hSplit.symm
      _ = B + (N - M) * stay := by
            rw [hNotSum, hSnot_card]
  have hk_le_A : k ≤ A.card := le_of_lt hkA
  have hDiffPosNat : 0 < A.card - k := Nat.sub_pos_of_lt hkA
  have hM_pos_nat : 0 < 2 * k * (A.card - k) := by
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hk0) hDiffPosNat
  have hM_ne : M ≠ 0 := by
    have hM_ne0 : (((2 * k * (A.card - k) : Nat) : Rat) ≠ 0) := by
      exact_mod_cast (Nat.ne_of_gt hM_pos_nat)
    simpa [M] using hM_ne0
  have hA_card_two : 2 ≤ A.card := by
    have hk_one : 1 ≤ k := Nat.succ_le_of_lt hk0
    have hA_gt_one : 1 < A.card := lt_of_le_of_lt hk_one hkA
    exact Nat.succ_le_of_lt hA_gt_one
  have hA_le_E : A.card ≤ Fintype.card E := by
    have hsubset : A ⊆ (Finset.univ : Finset E) := by
      intro x _hx
      simp
    simpa [Finset.card_univ] using Finset.card_le_card hsubset
  have hE_card_two : 2 ≤ Fintype.card E := le_trans hA_card_two hA_le_E
  have hChoose_pos_nat : 0 < (Fintype.card E).choose 2 :=
    Nat.choose_pos hE_card_two
  have hChoose_ne : (((Fintype.card E).choose 2 : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hChoose_pos_nat)
  have hN_eq : N = (2 : Rat) * ((Fintype.card E).choose 2 : Rat) := by
    simpa [N] using orderedDistinctPair_card_rat_eq_two_mul_choose E
  have hN_ne : N ≠ 0 := by
    rw [hN_eq]
    exact mul_ne_zero (by norm_num) hChoose_ne
  have hM_eq :
      M = (2 : Rat) * ((k : Rat) * ((A.card : Rat) - (k : Rat))) := by
    have hsub : ((A.card - k : Nat) : Rat) = (A.card : Rat) - (k : Rat) := by
      exact Nat.cast_sub hk_le_A
    simp [M, hsub]
    ring
  have hScale_eq :
      (((k : Rat) * ((A.card : Rat) - (k : Rat))) /
          ((Fintype.card E).choose 2 : Rat)) = M / N := by
    rw [hM_eq, hN_eq]
    field_simp [hChoose_ne]
  unfold activeSliceOrderedDistinctSwapOperator averageOperator
    activeSliceCrossingOrderedDistinctSwapOperator operatorConvexCombination
  change
    (∑ c : OrderedDistinctPair E, stepF c) / N =
      ((1 : Rat) -
          (((k : Rat) * ((A.card : Rat) - (k : Rat))) /
            ((Fintype.card E).choose 2 : Rat))) *
          stay +
        (((k : Rat) * ((A.card : Rat) - (k : Rat))) /
            ((Fintype.card E).choose 2 : Rat)) *
          (B / M)
  rw [hSumTotal, hScale_eq]
  field_simp [hN_ne, hM_ne]
  ring

omit [Fintype E] in
/-- Under the fixed-card/subtype-slice equivalence, the concrete fixed-card step
is exactly the direct active-subtype slice step. -/
theorem fixedCardSubsetSliceEquiv_activeSliceOrderedDistinctSwapStep_conjugates
    (A : Finset E) (k : Nat) :
    StepConjugates
      (fixedCardSubsetSliceEquiv (E := E) A k)
      (fun c : OrderedDistinctPair E => fixedCardSubsetSwapStep A k c)
      (fun c : OrderedDistinctPair E => activeSliceOrderedDistinctSwapStep (E := E) A k c) := by
  intro c S
  apply Subtype.ext
  ext x
  change
    x ∈ (activeSliceOrderedDistinctSwapStep (E := E) A k c
        (fixedCardSubsetSliceEquiv (E := E) A k S)).1 ↔
      x ∈ (fixedCardSubsetSwapFinset A c S.1).subtype (fun x => x ∈ A)
  unfold activeSliceOrderedDistinctSwapStep fixedCardSubsetSwapFinset
  by_cases hA : c.1.1 ∈ A ∧ c.1.2 ∈ A
  · let a₁ : {x : E // x ∈ A} := ⟨c.1.1, hA.1⟩
    let a₂ : {x : E // x ∈ A} := ⟨c.1.2, hA.2⟩
    have hCrossIff :
        ((a₁ ∈ (fixedCardSubsetSliceEquiv (E := E) A k S).1 ∧
              a₂ ∉ (fixedCardSubsetSliceEquiv (E := E) A k S).1) ∨
            (a₁ ∉ (fixedCardSubsetSliceEquiv (E := E) A k S).1 ∧
              a₂ ∈ (fixedCardSubsetSliceEquiv (E := E) A k S).1)) ↔
          ((c.1.1 ∈ S.1 ∧ c.1.2 ∉ S.1) ∨
            (c.1.1 ∉ S.1 ∧ c.1.2 ∈ S.1)) := by
      simp [a₁, a₂]
    by_cases hCross :
        (c.1.1 ∈ S.1 ∧ c.1.2 ∉ S.1) ∨
          (c.1.1 ∉ S.1 ∧ c.1.2 ∈ S.1)
    · have hCrossSubtype :
          (a₁ ∈ (fixedCardSubsetSliceEquiv (E := E) A k S).1 ∧
              a₂ ∉ (fixedCardSubsetSliceEquiv (E := E) A k S).1) ∨
            (a₁ ∉ (fixedCardSubsetSliceEquiv (E := E) A k S).1 ∧
              a₂ ∈ (fixedCardSubsetSliceEquiv (E := E) A k S).1) :=
        hCrossIff.mpr hCross
      rw [dif_pos hA, if_pos hCrossSubtype,
        if_pos ⟨hA.1, hA.2, hCross⟩]
      constructor
      · intro hx
        have hx' :
            (Equiv.swap a₁ a₂ x) ∈ S.1.subtype (fun x => x ∈ A) := by
          exact (mem_image_swap_iff
            (S.1.subtype (fun x => x ∈ A)) a₁ a₂ x).mp hx
        have hxS : (Equiv.swap c.1.1 c.1.2 x.1) ∈ S.1 := by
          have hxS' :
              ((Equiv.swap a₁ a₂ x).1) ∈ S.1 :=
            Finset.mem_subtype.mp hx'
          simpa [a₁, a₂, subtype_swap_val A hA.1 hA.2 x] using hxS'
        exact Finset.mem_subtype.mpr
          ((mem_image_swap_iff S.1 c.1.1 c.1.2 x.1).mpr hxS)
      · intro hx
        have hxS :
            (Equiv.swap c.1.1 c.1.2 x.1) ∈ S.1 :=
          (mem_image_swap_iff S.1 c.1.1 c.1.2 x.1).mp
            (Finset.mem_subtype.mp hx)
        have hxSubtype :
            (Equiv.swap a₁ a₂ x) ∈ S.1.subtype (fun x => x ∈ A) := by
          exact Finset.mem_subtype.mpr
            (by
              simpa [a₁, a₂, subtype_swap_val A hA.1 hA.2 x] using hxS)
        exact (mem_image_swap_iff
          (S.1.subtype (fun x => x ∈ A)) a₁ a₂ x).mpr hxSubtype
    · have hCrossSubtype :
          ¬ ((a₁ ∈ (fixedCardSubsetSliceEquiv (E := E) A k S).1 ∧
                a₂ ∉ (fixedCardSubsetSliceEquiv (E := E) A k S).1) ∨
              (a₁ ∉ (fixedCardSubsetSliceEquiv (E := E) A k S).1 ∧
                a₂ ∈ (fixedCardSubsetSliceEquiv (E := E) A k S).1)) :=
        fun h => hCross (hCrossIff.mp h)
      have hCondFalse :
          ¬ (c.1.1 ∈ A ∧ c.1.2 ∈ A ∧
              ((c.1.1 ∈ S.1 ∧ c.1.2 ∉ S.1) ∨
                (c.1.1 ∉ S.1 ∧ c.1.2 ∈ S.1))) := by
        intro h
        exact hCross h.2.2
      rw [dif_pos hA, if_neg hCrossSubtype, if_neg hCondFalse]
      rfl
  · have hCondFalse :
        ¬ (c.1.1 ∈ A ∧ c.1.2 ∈ A ∧
            ((c.1.1 ∈ S.1 ∧ c.1.2 ∉ S.1) ∨
              (c.1.1 ∉ S.1 ∧ c.1.2 ∈ S.1))) := by
      intro h
      exact hA ⟨h.1, h.2.1⟩
    rw [dif_neg hA, if_neg hCondFalse]
    rfl

/-- The direct active-subtype slice operator is the transport of the fixed-card
subset operator. -/
theorem transportOperator_fixedCardSubsetOrderedDistinctSwapOperator_activeSlice
    (A : Finset E) (k : Nat) :
    transportOperator (fixedCardSubsetSliceEquiv (E := E) A k)
        (fixedCardSubsetOrderedDistinctSwapOperator A k) =
      activeSliceOrderedDistinctSwapOperator (E := E) A k := by
  unfold fixedCardSubsetOrderedDistinctSwapOperator activeSliceOrderedDistinctSwapOperator
  exact
    transportOperator_stepAverage_of_conjugates
      (fixedCardSubsetSliceEquiv (E := E) A k)
      (fixedCardSubsetSliceEquiv_activeSliceOrderedDistinctSwapStep_conjugates
        (E := E) A k)

/-- The ordered-distinct fixed-card swap operator transported to the standard
Johnson slice on the active subtype. -/
noncomputable def fixedCardSubsetSliceOrderedDistinctSwapOperator
    (A : Finset E) (k : Nat) :
    (Slice {x : E // x ∈ A} k → Rat) →
      (Slice {x : E // x ∈ A} k → Rat) :=
  transportOperator (fixedCardSubsetSliceEquiv (E := E) A k)
    (fixedCardSubsetOrderedDistinctSwapOperator A k)

theorem transportOperator_fixedCardSubsetOrderedDistinctSwapOperator_slice
    (A : Finset E) (k : Nat) :
    transportOperator (fixedCardSubsetSliceEquiv (E := E) A k)
        (fixedCardSubsetOrderedDistinctSwapOperator A k) =
      fixedCardSubsetSliceOrderedDistinctSwapOperator (E := E) A k := rfl

theorem fixedCardSubsetSliceOrderedDistinctSwapOperator_eq_activeSlice
    (A : Finset E) (k : Nat) :
    fixedCardSubsetSliceOrderedDistinctSwapOperator (E := E) A k =
      activeSliceOrderedDistinctSwapOperator (E := E) A k := by
  unfold fixedCardSubsetSliceOrderedDistinctSwapOperator
  exact transportOperator_fixedCardSubsetOrderedDistinctSwapOperator_activeSlice
    (E := E) A k

/-- Any gap proved on the active-subtype Johnson slice transfers back to the
fixed-card subset model used by the two-row fibers. -/
theorem fixedCardSubsetOrderedDistinctSwapGap_of_sliceGap
    (A : Finset E) (k : Nat) {gamma : Rat}
    (hSlice :
      OperatorSpectralGapAtLeast
        (Ω := Slice {x : E // x ∈ A} k)
        (fixedCardSubsetSliceOrderedDistinctSwapOperator (E := E) A k)
        gamma) :
    OperatorSpectralGapAtLeast
      (Ω := {S : Finset E // S ⊆ A ∧ S.card = k})
      (fixedCardSubsetOrderedDistinctSwapOperator A k)
      gamma :=
  operatorSpectralGapAtLeast_untransport
    (fixedCardSubsetSliceEquiv (E := E) A k)
    (by
      simpa [fixedCardSubsetSliceOrderedDistinctSwapOperator] using hSlice)

/-- Any gap proved for the direct active-subtype slice swap operator transfers
back to the fixed-card subset model used by the two-row fibers. -/
theorem fixedCardSubsetOrderedDistinctSwapGap_of_activeSliceGap
    (A : Finset E) (k : Nat) {gamma : Rat}
    (hActive :
      OperatorSpectralGapAtLeast
        (Ω := Slice {x : E // x ∈ A} k)
        (activeSliceOrderedDistinctSwapOperator (E := E) A k)
        gamma) :
    OperatorSpectralGapAtLeast
      (Ω := {S : Finset E // S ⊆ A ∧ S.card = k})
      (fixedCardSubsetOrderedDistinctSwapOperator A k)
      gamma :=
  operatorSpectralGapAtLeast_untransport
    (fixedCardSubsetSliceEquiv (E := E) A k)
    (by
      rw [transportOperator_fixedCardSubsetOrderedDistinctSwapOperator_activeSlice
        (E := E) A k]
      exact hActive)


end KTV.Johnson
