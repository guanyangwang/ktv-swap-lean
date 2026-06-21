import KTV.Johnson.JohnsonHarmonicCore.SliceSwap

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]
/-- The lower-shadow sum over all `ell`-sets containing `T`. -/
noncomputable def lowerShadowSum (ell : Nat) (h : Slice E ell → Rat) (T : Finset E) : Rat :=
  ∑ L : Slice E ell, if T ⊆ L.1 then h L else 0

/-- Johnson harmonic condition: every lower shadow below level `ell` vanishes. -/
def LowerShadowZero (ell : Nat) (h : Slice E ell → Rat) : Prop :=
  ∀ T : Finset E, T.card < ell → lowerShadowSum ell h T = 0

/-- Lift an `ell`-slice function to a function on all subsets by summing over
`ell`-subsets contained in the input set. -/
noncomputable def lift (ell : Nat) (h : Slice E ell → Rat) (A : Finset E) : Rat :=
  ∑ L : Slice E ell, if L.1 ⊆ A then h L else 0

/-- The lower-shadow functional as a linear map. -/
noncomputable def lowerShadowLinear (ell : Nat) (T : Finset E) :
    (Slice E ell → Rat) →ₗ[Rat] Rat where
  toFun h := lowerShadowSum ell h T
  map_add' := by
    intro f g
    unfold lowerShadowSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L _
    by_cases hSub : T ⊆ L.1 <;> simp [hSub]
  map_smul' := by
    intro a f
    unfold lowerShadowSum
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro L _
    by_cases hSub : T ⊆ L.1 <;> simp [hSub]

@[simp]
theorem lowerShadowLinear_apply {ell : Nat} (T : Finset E) (h : Slice E ell → Rat) :
    lowerShadowLinear (E := E) ell T h = lowerShadowSum ell h T := rfl

/-- The one-step lower-shadow map from level `ell` to level `ell - 1`.

The original harmonic condition is stated against every lower set `T` with
`T.card < ell`.  This map isolates the adjacent-level shadow used in the
rank-nullity proof of the Johnson harmonic decomposition. -/
noncomputable def lowerShadowSliceLinear (ell : Nat) :
    (Slice E ell → Rat) →ₗ[Rat] (Slice E (ell - 1) → Rat) where
  toFun h := fun T => lowerShadowSum ell h T.1
  map_add' := by
    intro f g
    funext T
    unfold lowerShadowSum
    change (∑ L : Slice E ell, if T.1 ⊆ L.1 then f L + g L else 0) =
      (∑ L : Slice E ell, if T.1 ⊆ L.1 then f L else 0) +
        (∑ L : Slice E ell, if T.1 ⊆ L.1 then g L else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L _
    by_cases hSub : T.1 ⊆ L.1 <;> simp [hSub]
  map_smul' := by
    intro a f
    funext T
    unfold lowerShadowSum
    change (∑ L : Slice E ell, if T.1 ⊆ L.1 then a * f L else 0) =
      a * (∑ L : Slice E ell, if T.1 ⊆ L.1 then f L else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro L _
    by_cases hSub : T.1 ⊆ L.1 <;> simp [hSub]

@[simp]
theorem lowerShadowSliceLinear_apply {ell : Nat}
    (h : Slice E ell → Rat) (T : Slice E (ell - 1)) :
    lowerShadowSliceLinear (E := E) ell h T =
      lowerShadowSum (E := E) ell h T.1 := rfl

theorem lowerShadowSliceLinear_eq_zero_of_lowerShadowZero {ell : Nat}
    (hEll : 0 < ell) {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h) :
    lowerShadowSliceLinear (E := E) ell h = 0 := by
  funext T
  have hT : T.1.card < ell := by
    rw [T.2]
    omega
  exact hh T.1 hT

/-- Lifting to a fixed subset `A` as a linear functional. -/
noncomputable def liftLinear (ell : Nat) (A : Finset E) :
    (Slice E ell → Rat) →ₗ[Rat] Rat where
  toFun h := lift ell h A
  map_add' := by
    intro f g
    unfold lift
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L _
    by_cases hSub : L.1 ⊆ A <;> simp [hSub]
  map_smul' := by
    intro a f
    unfold lift
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro L _
    by_cases hSub : L.1 ⊆ A <;> simp [hSub]

@[simp]
theorem liftLinear_apply {ell : Nat} (A : Finset E) (h : Slice E ell → Rat) :
    liftLinear (E := E) ell A h = lift ell h A := rfl

/-- Lifting from the `ell`-slice to the `a`-slice as a linear map. -/
noncomputable def liftToSliceLinear (ell a : Nat) :
    (Slice E ell → Rat) →ₗ[Rat] (Slice E a → Rat) where
  toFun h := fun A => lift ell h A.1
  map_add' := by
    intro f g
    funext A
    unfold lift
    change (∑ L : Slice E ell, if L.1 ⊆ A.1 then f L + g L else 0) =
      (∑ L : Slice E ell, if L.1 ⊆ A.1 then f L else 0) +
        (∑ L : Slice E ell, if L.1 ⊆ A.1 then g L else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro L _
    by_cases hSub : L.1 ⊆ A.1 <;> simp [hSub]
  map_smul' := by
    intro c f
    funext A
    unfold lift
    change (∑ L : Slice E ell, if L.1 ⊆ A.1 then c • f L else 0) =
      c • (∑ L : Slice E ell, if L.1 ⊆ A.1 then f L else 0)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro L _
    by_cases hSub : L.1 ⊆ A.1 <;> simp [hSub]

@[simp]
theorem liftToSliceLinear_apply {ell a : Nat} (h : Slice E ell → Rat) (A : Slice E a) :
    liftToSliceLinear (E := E) ell a h A = lift ell h A.1 := rfl

theorem finiteInner_lowerShadowSliceLinear_eq_liftToSliceLinear
    {ell : Nat} (h : Slice E ell → Rat) (f : Slice E (ell - 1) → Rat) :
    finiteInner (lowerShadowSliceLinear (E := E) ell h) f =
      finiteInner h (liftToSliceLinear (E := E) (ell - 1) ell f) := by
  classical
  unfold finiteInner lowerShadowSliceLinear lowerShadowSum liftToSliceLinear lift
  calc
    (∑ T : Slice E (ell - 1),
        (∑ L : Slice E ell, if T.1 ⊆ L.1 then h L else 0) * f T)
        =
      ∑ T : Slice E (ell - 1),
        ∑ L : Slice E ell, (if T.1 ⊆ L.1 then h L else 0) * f T := by
        apply Finset.sum_congr rfl
        intro T _
        rw [Finset.sum_mul]
    _ =
      ∑ L : Slice E ell,
        ∑ T : Slice E (ell - 1), (if T.1 ⊆ L.1 then h L else 0) * f T := by
        rw [Finset.sum_comm]
    _ =
      ∑ L : Slice E ell,
        h L * ∑ T : Slice E (ell - 1), if T.1 ⊆ L.1 then f T else 0 := by
        apply Finset.sum_congr rfl
        intro L _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T _
        by_cases hSub : T.1 ⊆ L.1 <;> simp [hSub]
    _ =
      ∑ L : Slice E ell,
        h L * (∑ x : Slice E (ell - 1), if x.1 ⊆ L.1 then f x else 0) := by
        rfl

theorem lowerShadowSliceLinear_surjective_of_downUp_injective {ell : Nat}
    (hInj :
      Function.Injective
        ((lowerShadowSliceLinear (E := E) ell).comp
          (liftToSliceLinear (E := E) (ell - 1) ell))) :
    Function.Surjective (lowerShadowSliceLinear (E := E) ell) := by
  classical
  have hSurj :
      Function.Surjective
        ((lowerShadowSliceLinear (E := E) ell).comp
          (liftToSliceLinear (E := E) (ell - 1) ell)) :=
    LinearMap.surjective_of_injective hInj
  intro f
  rcases hSurj f with ⟨g, hg⟩
  exact ⟨liftToSliceLinear (E := E) (ell - 1) ell g, hg⟩

theorem liftToSliceLinear_sliceOrderedDistinctSwapStep_eq_lift_insert_erase_of_left
    {ell k : Nat} (h : Slice E ell → Rat)
    (c : OrderedDistinctPair E) (L : Slice E k)
    (hLeft : c.1.1 ∈ L.1 ∧ c.1.2 ∉ L.1) :
    liftToSliceLinear (E := E) ell k h
        (sliceOrderedDistinctSwapStep (E := E) k c L) =
      lift ell h (insert c.1.2 (L.1.erase c.1.1)) := by
  rw [liftToSliceLinear_apply]
  rw [sliceOrderedDistinctSwapStep_coe_eq_insert_erase_of_left
    (E := E) k c L hLeft]

theorem liftToSliceLinear_sliceOrderedDistinctSwapStep_eq_lift_insert_erase_of_right
    {ell k : Nat} (h : Slice E ell → Rat)
    (c : OrderedDistinctPair E) (L : Slice E k)
    (hRight : c.1.1 ∉ L.1 ∧ c.1.2 ∈ L.1) :
    liftToSliceLinear (E := E) ell k h
        (sliceOrderedDistinctSwapStep (E := E) k c L) =
      lift ell h (insert c.1.1 (L.1.erase c.1.2)) := by
  rw [liftToSliceLinear_apply]
  rw [sliceOrderedDistinctSwapStep_coe_eq_insert_erase_of_right
    (E := E) k c L hRight]

noncomputable def sliceUnorderedExchangeLiftSum
    {k : Nat} (ell : Nat) (h : Slice E ell → Rat) (L : Slice E k) : Rat :=
  ∑ p ∈ L.1.product L.1ᶜ,
    lift ell h (insert p.2 (L.1.erase p.1))

theorem orderedCrossingLiftSum_eq_two_mul_unorderedExchangeLiftSum
    {ell k : Nat} (h : Slice E ell → Rat) (L : Slice E k) :
    (∑ c ∈
      ((Finset.univ : Finset (OrderedDistinctPair E)).filter
        (fun c => finsetPairCrosses L.1 c.1)),
        liftToSliceLinear (E := E) ell k h
          (sliceOrderedDistinctSwapStep (E := E) k c L)) =
      (2 : Rat) * sliceUnorderedExchangeLiftSum (E := E) ell h L := by
  classical
  let S : Finset (OrderedDistinctPair E) :=
    (Finset.univ : Finset (OrderedDistinctPair E)).filter
      (fun c => finsetPairCrosses L.1 c.1)
  let leftPred : OrderedDistinctPair E → Prop :=
    fun c => c.1.1 ∈ L.1 ∧ c.1.2 ∉ L.1
  let rightPred : OrderedDistinctPair E → Prop :=
    fun c => c.1.1 ∉ L.1 ∧ c.1.2 ∈ L.1
  let SL : Finset (OrderedDistinctPair E) := S.filter leftPred
  let SR : Finset (OrderedDistinctPair E) := S.filter rightPred
  let F : OrderedDistinctPair E → Rat :=
    fun c =>
      liftToSliceLinear (E := E) ell k h
        (sliceOrderedDistinctSwapStep (E := E) k c L)
  let G : E × E → Rat :=
    fun p => lift ell h (insert p.2 (L.1.erase p.1))
  have hSplit :
      (∑ c ∈ S, F c) = (∑ c ∈ SL, F c) + (∑ c ∈ SR, F c) := by
    have hRaw :=
      Finset.sum_filter_add_sum_filter_not
        (s := S) (p := leftPred) (f := F)
    have hNot :
        S.filter (fun c => ¬ leftPred c) = SR := by
      ext c
      simp only [SR, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hc
        rcases hc with ⟨hCross, hNotLeft⟩
        rcases hCross with hCross | hCross
        · exact False.elim (hNotLeft hCross)
        · exact ⟨Or.inr hCross, hCross⟩
      · intro hc
        exact ⟨hc.1, fun hLeft => hc.2.1 hLeft.1⟩
    simpa [SL, hNot] using hRaw.symm
  have hLeftSum :
      (∑ c ∈ SL, F c) = ∑ p ∈ L.1.product L.1ᶜ, G p := by
    refine Finset.sum_bij'
      (s := SL) (t := L.1.product L.1ᶜ)
      (f := F) (g := G)
      (i := fun c _ => c.1)
      (j := fun p hp =>
        ⟨p, by
          have hpMem := Finset.mem_product.mp hp
          have hpNot : p.2 ∉ L.1 := by simpa using hpMem.2
          intro hEq
          exact hpNot (by simpa [hEq] using hpMem.1)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro c hc
      have hcLeft : leftPred c := (Finset.mem_filter.mp hc).2
      exact Finset.mem_product.mpr ⟨hcLeft.1, by simpa using hcLeft.2⟩
    · intro p hp
      have hpMem := Finset.mem_product.mp hp
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
        exact Or.inl ⟨hpMem.1, by simpa using hpMem.2⟩
      · exact ⟨hpMem.1, by simpa using hpMem.2⟩
    · intro c hc
      apply Subtype.ext
      rfl
    · intro p hp
      rfl
    · intro c hc
      have hcLeft : leftPred c := (Finset.mem_filter.mp hc).2
      dsimp [F, G]
      rw [sliceOrderedDistinctSwapStep_coe_eq_insert_erase_of_left
        (E := E) k c L hcLeft]
  have hRightSum :
      (∑ c ∈ SR, F c) = ∑ p ∈ L.1.product L.1ᶜ, G p := by
    refine Finset.sum_bij'
      (s := SR) (t := L.1.product L.1ᶜ)
      (f := F) (g := G)
      (i := fun c _ => (c.1.2, c.1.1))
      (j := fun p hp =>
        ⟨(p.2, p.1), by
          have hpMem := Finset.mem_product.mp hp
          have hpNot : p.2 ∉ L.1 := by simpa using hpMem.2
          intro hEq
          have hEq' : p.2 = p.1 := by simpa using hEq
          have hpIn : p.2 ∈ L.1 := by
            rw [hEq']
            exact hpMem.1
          exact hpNot hpIn⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro c hc
      have hcRight : rightPred c := (Finset.mem_filter.mp hc).2
      exact Finset.mem_product.mpr ⟨hcRight.2, by simpa using hcRight.1⟩
    · intro p hp
      have hpMem := Finset.mem_product.mp hp
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
        exact Or.inr ⟨by simpa using hpMem.2, hpMem.1⟩
      · exact ⟨by simpa using hpMem.2, hpMem.1⟩
    · intro c hc
      apply Subtype.ext
      rfl
    · intro p hp
      cases p
      rfl
    · intro c hc
      have hcRight : rightPred c := (Finset.mem_filter.mp hc).2
      dsimp [F, G]
      rw [sliceOrderedDistinctSwapStep_coe_eq_insert_erase_of_right
        (E := E) k c L hcRight]
  calc
    (∑ c ∈
      ((Finset.univ : Finset (OrderedDistinctPair E)).filter
        (fun c => finsetPairCrosses L.1 c.1)), F c)
        = (∑ c ∈ S, F c) := by rfl
    _ = (∑ c ∈ SL, F c) + (∑ c ∈ SR, F c) := hSplit
    _ = (∑ p ∈ L.1.product L.1ᶜ, G p) +
          (∑ p ∈ L.1.product L.1ᶜ, G p) := by
          rw [hLeftSum, hRightSum]
    _ = (2 : Rat) * sliceUnorderedExchangeLiftSum (E := E) ell h L := by
          simp [sliceUnorderedExchangeLiftSum, G, two_mul]

omit [Fintype E] [DecidableEq E] in
theorem sum_powersetCard_one_eq_sum_singleton
    (U : Finset E) (F : Finset E → Rat) :
    (∑ C ∈ U.powersetCard 1, F C) =
      ∑ x ∈ U, F {x} := by
  classical
  refine Finset.sum_bij'
    (s := U.powersetCard 1) (t := U)
    (f := F) (g := fun x => F {x})
    (i := fun C hC =>
      Classical.choose
        (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hC).2))
    (j := fun x _ => {x})
    ?_ ?_ ?_ ?_ ?_
  · intro C hC
    have hCmem := Finset.mem_powersetCard.mp hC
    let x : E :=
      Classical.choose (Finset.card_eq_one.mp hCmem.2)
    have hxEq : C = {x} :=
      Classical.choose_spec (Finset.card_eq_one.mp hCmem.2)
    have hxC : x ∈ C := by
      rw [hxEq]
      simp
    exact hCmem.1 hxC
  · intro x hx
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro y hy
      have hyx : y = x := by simpa using hy
      simpa [hyx] using hx
    · simp
  · intro C hC
    have hCmem := Finset.mem_powersetCard.mp hC
    let x : E :=
      Classical.choose (Finset.card_eq_one.mp hCmem.2)
    have hxEq : C = {x} :=
      Classical.choose_spec (Finset.card_eq_one.mp hCmem.2)
    simpa [x] using hxEq.symm
  · intro x hx
    let hSingleton : {x} ∈ U.powersetCard 1 := by
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro y hy
        have hyx : y = x := by simpa using hy
        simpa [hyx] using hx
      · simp
    let y : E :=
      Classical.choose
        (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hSingleton).2)
    have hyEq : ({x} : Finset E) = {y} :=
      Classical.choose_spec
        (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hSingleton).2)
    have hyMem : y ∈ ({x} : Finset E) := by
      rw [hyEq]
      simp
    exact Finset.mem_singleton.mp hyMem
  · intro C hC
    have hCmem := Finset.mem_powersetCard.mp hC
    let x : E :=
      Classical.choose (Finset.card_eq_one.mp hCmem.2)
    have hxEq : C = {x} :=
      Classical.choose_spec (Finset.card_eq_one.mp hCmem.2)
    simpa [x] using congrArg F hxEq

theorem compl_erase_eq_insert_compl (A : Finset E) (x : E) :
    (A.erase x)ᶜ = insert x Aᶜ := by
  ext y
  by_cases hyx : y = x
  · subst y
    simp
  · simp [hyx]

omit [Fintype E] in
theorem erase_union_singleton_eq_self_of_mem
    (A : Finset E) {x : E} (hx : x ∈ A) :
    A.erase x ∪ {x} = A := by
  ext y
  by_cases hyx : y = x
  · subst y
    simp [hx]
  · simp [hyx]

theorem sum_lift_over_erase_eq_sum_powersetCard_pred
    {ell k : Nat} (hk0 : 0 < k) (h : Slice E ell → Rat)
    (A : Finset E) (hAcard : A.card = k) :
    (∑ x ∈ A, lift ell h (A.erase x)) =
      ∑ B ∈ A.powersetCard (k - 1), lift ell h B := by
  classical
  refine Finset.sum_bij'
    (s := A) (t := A.powersetCard (k - 1))
    (f := fun x => lift ell h (A.erase x))
    (g := fun B => lift ell h B)
    (i := fun x _ => A.erase x)
    (j := fun B hB =>
      Classical.choose
        (Finset.card_eq_one.mp
          (by
            have hBmem := Finset.mem_powersetCard.mp hB
            rw [Finset.card_sdiff_of_subset hBmem.1, hAcard, hBmem.2]
            omega)))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset x A, ?_⟩
    rw [Finset.card_erase_of_mem hx, hAcard]
  · intro B hB
    have hBmem := Finset.mem_powersetCard.mp hB
    have hDiffCard : (A \ B).card = 1 := by
      rw [Finset.card_sdiff_of_subset hBmem.1, hAcard, hBmem.2]
      omega
    let x : E := Classical.choose (Finset.card_eq_one.mp hDiffCard)
    have hxEq : A \ B = {x} :=
      Classical.choose_spec (Finset.card_eq_one.mp hDiffCard)
    have hxDiff : x ∈ A \ B := by
      rw [hxEq]
      simp
    exact (Finset.mem_sdiff.mp hxDiff).1
  · intro x hx
    have hDiff : A \ A.erase x = {x} := by
      ext y
      by_cases hyx : y = x
      · subst y
        simp [hx]
      · simp [Finset.mem_sdiff, hyx]
    have hDiffCard : (A \ A.erase x).card = 1 := by
      rw [hDiff]
      simp
    let y : E := Classical.choose (Finset.card_eq_one.mp hDiffCard)
    have hyEq : A \ A.erase x = {y} :=
      Classical.choose_spec (Finset.card_eq_one.mp hDiffCard)
    have hyMem : y ∈ ({x} : Finset E) := by
      rw [← hDiff, hyEq]
      simp
    exact Finset.mem_singleton.mp hyMem
  · intro B hB
    have hBmem := Finset.mem_powersetCard.mp hB
    have hDiffCard : (A \ B).card = 1 := by
      rw [Finset.card_sdiff_of_subset hBmem.1, hAcard, hBmem.2]
      omega
    let x : E := Classical.choose (Finset.card_eq_one.mp hDiffCard)
    have hxEq : A \ B = {x} :=
      Classical.choose_spec (Finset.card_eq_one.mp hDiffCard)
    have hxDiff : x ∈ A \ B := by
      rw [hxEq]
      simp
    have hxA : x ∈ A := (Finset.mem_sdiff.mp hxDiff).1
    have hxNotB : x ∉ B := (Finset.mem_sdiff.mp hxDiff).2
    have hSub : B ⊆ A.erase x := by
      intro y hyB
      have hyA : y ∈ A := hBmem.1 hyB
      have hyNe : y ≠ x := by
        intro hyx
        exact hxNotB (by simpa [hyx] using hyB)
      simp [hyA, hyNe]
    have hEraseCard : (A.erase x).card = k - 1 := by
      rw [Finset.card_erase_of_mem hxA, hAcard]
    have hCardLe : (A.erase x).card ≤ B.card := by
      rw [hEraseCard, hBmem.2]
    exact (Finset.eq_of_subset_of_card_le hSub hCardLe).symm
  · intro x hx
    rfl

/-- A permutation of the ground set induces a permutation of each Johnson slice. -/
def permuteSliceEquiv (σ : Equiv.Perm E) (ell : Nat) : Slice E ell ≃ Slice E ell where
  toFun L := ⟨L.1.image σ, by
    rw [Finset.card_image_of_injective]
    exact L.2
    exact σ.injective⟩
  invFun L := ⟨L.1.image σ.symm, by
    rw [Finset.card_image_of_injective]
    exact L.2
    exact σ.symm.injective⟩
  left_inv L := by
    apply Subtype.ext
    ext x
    simp
  right_inv L := by
    apply Subtype.ext
    ext x
    simp

@[simp]
theorem permuteSliceEquiv_apply_coe {ell : Nat} (σ : Equiv.Perm E) (L : Slice E ell) :
    (permuteSliceEquiv (E := E) σ ell L).1 = L.1.image σ := rfl

@[simp]
theorem permuteSliceEquiv_symm_apply_apply {ell : Nat} (σ : Equiv.Perm E) (L : Slice E ell) :
    (permuteSliceEquiv (E := E) σ.symm ell)
        ((permuteSliceEquiv (E := E) σ ell) L) = L := by
  apply Subtype.ext
  ext x
  simp [permuteSliceEquiv]

@[simp]
theorem permuteSliceEquiv_apply_symm_apply {ell : Nat} (σ : Equiv.Perm E) (L : Slice E ell) :
    (permuteSliceEquiv (E := E) σ ell)
        ((permuteSliceEquiv (E := E) σ.symm ell) L) = L := by
  apply Subtype.ext
  ext x
  simp [permuteSliceEquiv]

@[simp]
theorem permuteSliceEquiv_one {ell : Nat} :
    permuteSliceEquiv (E := E) (1 : Equiv.Perm E) ell = Equiv.refl (Slice E ell) := by
  apply Equiv.ext
  intro L
  apply Subtype.ext
  ext x
  simp [permuteSliceEquiv]

theorem permuteSliceEquiv_mul {ell : Nat} (σ τ : Equiv.Perm E) :
    permuteSliceEquiv (E := E) (σ * τ) ell =
      (permuteSliceEquiv (E := E) τ ell).trans
        (permuteSliceEquiv (E := E) σ ell) := by
  apply Equiv.ext
  intro L
  apply Subtype.ext
  ext x
  simp [permuteSliceEquiv]

/-- Pullback action of a ground-set permutation on functions on a Johnson slice. -/
noncomputable def slicePullLinearEquiv (σ : Equiv.Perm E) (ell : Nat) :
    (Slice E ell → Rat) ≃ₗ[Rat] (Slice E ell → Rat) where
  toFun h := fun L => h ((permuteSliceEquiv (E := E) σ.symm ell) L)
  invFun h := fun L => h ((permuteSliceEquiv (E := E) σ ell) L)
  left_inv h := by
    funext L
    have hL :
        (permuteSliceEquiv (E := E) σ.symm ell)
            ((permuteSliceEquiv (E := E) σ ell) L) = L := by
      apply Subtype.ext
      ext x
      simp [permuteSliceEquiv]
    change h ((permuteSliceEquiv (E := E) σ.symm ell)
            ((permuteSliceEquiv (E := E) σ ell) L)) = h L
    rw [hL]
  right_inv h := by
    funext L
    have hL :
        (permuteSliceEquiv (E := E) σ ell)
            ((permuteSliceEquiv (E := E) σ.symm ell) L) = L := by
      apply Subtype.ext
      ext x
      simp [permuteSliceEquiv]
    change h ((permuteSliceEquiv (E := E) σ ell)
            ((permuteSliceEquiv (E := E) σ.symm ell) L)) = h L
    rw [hL]
  map_add' f g := by
    funext L
    rfl
  map_smul' c f := by
    funext L
    rfl

@[simp]
theorem slicePullLinearEquiv_apply {ell : Nat} (σ : Equiv.Perm E)
    (h : Slice E ell → Rat) (L : Slice E ell) :
    slicePullLinearEquiv (E := E) σ ell h L =
      h ((permuteSliceEquiv (E := E) σ.symm ell) L) := rfl

@[simp]
theorem slicePullLinearEquiv_one {ell : Nat} :
    slicePullLinearEquiv (E := E) (1 : Equiv.Perm E) ell =
      LinearEquiv.refl Rat (Slice E ell → Rat) := by
  ext h L
  have hL : (permuteSliceEquiv (E := E) (Equiv.refl E) ell) L = L := by
    apply Subtype.ext
    ext x
    simp [permuteSliceEquiv]
  change h ((permuteSliceEquiv (E := E) (Equiv.refl E) ell) L) = h L
  rw [hL]

theorem slicePullLinearEquiv_mul {ell : Nat} (σ τ : Equiv.Perm E) :
    slicePullLinearEquiv (E := E) (σ * τ) ell =
      (slicePullLinearEquiv (E := E) τ ell).trans
        (slicePullLinearEquiv (E := E) σ ell) := by
  ext h L
  have hPoint : ∀ a : E, (Equiv.symm (σ * τ)) a = τ.symm (σ.symm a) := by
    intro a
    apply (σ * τ).injective
    simp [Equiv.Perm.mul_apply]
  have hL :
      (permuteSliceEquiv (E := E) (σ * τ).symm ell) L =
        (permuteSliceEquiv (E := E) τ.symm ell)
          ((permuteSliceEquiv (E := E) σ.symm ell) L) := by
    apply Subtype.ext
    ext x
    simp [permuteSliceEquiv, hPoint]
  change h ((permuteSliceEquiv (E := E) (σ * τ).symm ell) L) =
    h ((permuteSliceEquiv (E := E) τ.symm ell)
      ((permuteSliceEquiv (E := E) σ.symm ell) L))
  rw [hL]

@[simp]
theorem slicePullLinearEquiv_symm_apply_apply {ell : Nat} (σ : Equiv.Perm E)
    (h : Slice E ell → Rat) :
    slicePullLinearEquiv (E := E) σ.symm ell
        (slicePullLinearEquiv (E := E) σ ell h) = h := by
  funext L
  change h ((permuteSliceEquiv (E := E) σ.symm ell)
      ((permuteSliceEquiv (E := E) σ ell) L)) = h L
  simp

@[simp]
theorem slicePullLinearEquiv_apply_symm_apply {ell : Nat} (σ : Equiv.Perm E)
    (h : Slice E ell → Rat) :
    slicePullLinearEquiv (E := E) σ ell
        (slicePullLinearEquiv (E := E) σ.symm ell h) = h := by
  simpa using
    (slicePullLinearEquiv_symm_apply_apply (E := E) σ.symm (ell := ell) h)

omit [Fintype E] in
theorem subset_image_perm_iff (σ : Equiv.Perm E) {s t : Finset E} :
    s ⊆ t.image σ ↔ s.image σ.symm ⊆ t := by
  constructor
  · intro hs x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
    rcases Finset.mem_image.mp (hs hy) with ⟨z, hz, hzy⟩
    rw [← hxy]
    rw [← hzy]
    simpa using hz
  · intro hs x hx
    have hx' : σ.symm x ∈ s.image σ.symm :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    refine Finset.mem_image.mpr ⟨σ.symm x, hs hx', ?_⟩
    simp

omit [Fintype E] in
theorem image_perm_subset_iff (σ : Equiv.Perm E) {s t : Finset E} :
    s.image σ ⊆ t ↔ s ⊆ t.image σ.symm := by
  simpa using ((subset_image_perm_iff (E := E) σ.symm (s := s) (t := t)).symm)

theorem lowerShadowSum_slicePull {ell : Nat} (σ : Equiv.Perm E)
    (h : Slice E ell → Rat) (T : Finset E) :
    lowerShadowSum (E := E) ell (slicePullLinearEquiv (E := E) σ ell h) T =
      lowerShadowSum (E := E) ell h (T.image σ.symm) := by
  unfold lowerShadowSum
  let e := permuteSliceEquiv (E := E) σ ell
  have hReindex :
      (∑ K : Slice E ell, if T.image σ.symm ⊆ K.1 then h K else 0) =
        (∑ L : Slice E ell,
          if T ⊆ L.1 then h ((permuteSliceEquiv (E := E) σ.symm ell) L) else 0) := by
    refine Fintype.sum_equiv e
      (fun K : Slice E ell => if T.image σ.symm ⊆ K.1 then h K else 0)
      (fun L : Slice E ell =>
        if T ⊆ L.1 then h ((permuteSliceEquiv (E := E) σ.symm ell) L) else 0)
      ?_
    intro K
    have hCondRaw : T ⊆ K.1.image σ ↔ T.image σ.symm ⊆ K.1 := by
      simpa using (subset_image_perm_iff (E := E) σ (s := T) (t := K.1))
    by_cases hSub : T.image σ.symm ⊆ K.1
    · have hSubRaw : T ⊆ K.1.image σ := hCondRaw.mpr hSub
      simp [e, hSub, hSubRaw]
    · have hSubRaw : ¬ T ⊆ K.1.image σ := fun hTK =>
        hSub (hCondRaw.mp hTK)
      simp [e, hSub, hSubRaw]
  simpa [slicePullLinearEquiv_apply] using hReindex.symm

theorem lowerShadowZero_slicePull {ell : Nat} (σ : Equiv.Perm E)
    {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h) :
    LowerShadowZero (E := E) ell (slicePullLinearEquiv (E := E) σ ell h) := by
  intro T hT
  rw [lowerShadowSum_slicePull]
  apply hh
  rw [Finset.card_image_of_injective]
  · exact hT
  · exact σ.symm.injective

theorem lift_slicePull {ell : Nat} (σ : Equiv.Perm E)
    (h : Slice E ell → Rat) (A : Finset E) :
    lift ell (slicePullLinearEquiv (E := E) σ ell h) A =
      lift ell h (A.image σ.symm) := by
  unfold lift
  let e := permuteSliceEquiv (E := E) σ ell
  have hReindex :
      (∑ K : Slice E ell, if K.1 ⊆ A.image σ.symm then h K else 0) =
        (∑ L : Slice E ell,
          if L.1 ⊆ A then h ((permuteSliceEquiv (E := E) σ.symm ell) L) else 0) := by
    refine Fintype.sum_equiv e
      (fun K : Slice E ell => if K.1 ⊆ A.image σ.symm then h K else 0)
      (fun L : Slice E ell =>
        if L.1 ⊆ A then h ((permuteSliceEquiv (E := E) σ.symm ell) L) else 0)
      ?_
    intro K
    have hCondRaw : K.1.image σ ⊆ A ↔ K.1 ⊆ A.image σ.symm := by
      simpa using (image_perm_subset_iff (E := E) σ (s := K.1) (t := A))
    by_cases hSub : K.1 ⊆ A.image σ.symm
    · have hSubRaw : K.1.image σ ⊆ A := hCondRaw.mpr hSub
      simp [e, hSub, hSubRaw]
    · have hSubRaw : ¬ K.1.image σ ⊆ A := fun hKA =>
        hSub (hCondRaw.mp hKA)
      simp [e, hSub, hSubRaw]
  simpa [slicePullLinearEquiv_apply] using hReindex.symm

theorem liftToSliceLinear_slicePull {ell a : Nat} (σ : Equiv.Perm E)
    (h : Slice E ell → Rat) :
    liftToSliceLinear (E := E) ell a (slicePullLinearEquiv (E := E) σ ell h) =
      slicePullLinearEquiv (E := E) σ a
        (liftToSliceLinear (E := E) ell a h) := by
  funext A
  simp [lift_slicePull]

theorem lowerShadowSum_eq_single_of_card_eq {ell : Nat} (h : Slice E ell → Rat)
    {T : Finset E} (hT : T.card = ell) :
    lowerShadowSum (E := E) ell h T = h ⟨T, hT⟩ := by
  unfold lowerShadowSum
  calc
    (∑ L : Slice E ell, if T ⊆ L.1 then h L else 0)
        = (if T ⊆ (⟨T, hT⟩ : Slice E ell).1 then h ⟨T, hT⟩ else 0) := by
          refine Finset.sum_eq_single (s := Finset.univ)
            (f := fun L : Slice E ell => if T ⊆ L.1 then h L else 0)
            (a := (⟨T, hT⟩ : Slice E ell)) ?_ ?_
          · intro L _ hNe
            have hNotSub : ¬ T ⊆ L.1 := by
              intro hSub
              have hEq : L.1 = T := by
                exact (Finset.eq_of_subset_of_card_le hSub (by rw [L.2, hT])).symm
              exact hNe (Subtype.ext hEq)
            simp [hNotSub]
          · intro hNotMem
            simp at hNotMem
    _ = h ⟨T, hT⟩ := by
          simp

theorem lowerShadowSum_eq_zero_of_card_gt {ell : Nat} (h : Slice E ell → Rat)
    {T : Finset E} (hT : ell < T.card) :
    lowerShadowSum (E := E) ell h T = 0 := by
  unfold lowerShadowSum
  apply Finset.sum_eq_zero
  intro L _
  have hNotSub : ¬ T ⊆ L.1 := by
    intro hSub
    have hCard : T.card ≤ ell := by
      have hTL : T.card ≤ L.1.card := Finset.card_le_card hSub
      omega
    omega
  simp [hNotSub]

theorem lowerShadowSum_eq_zero_of_card_ne {ell : Nat} {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h) {T : Finset E} (hNe : T.card ≠ ell) :
    lowerShadowSum (E := E) ell h T = 0 := by
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · exact hh T hLt
  · exact lowerShadowSum_eq_zero_of_card_gt (E := E) h hGt

/-- The part of an `ell`-lift supported on sets disjoint from `A`.  This is the
left-hand unnormalised sum in the disjointness-averaging lemma. -/
noncomputable def disjointLiftSum (ell : Nat) (h : Slice E ell → Rat) (A : Finset E) : Rat :=
  ∑ L : Slice E ell, if Disjoint L.1 A then h L else 0

theorem lift_compl_eq_disjointLiftSum {ell : Nat} (h : Slice E ell → Rat)
    (A : Finset E) :
    lift ell h Aᶜ = disjointLiftSum (E := E) ell h A := by
  unfold lift disjointLiftSum
  apply Finset.sum_congr rfl
  intro L _
  by_cases hSub : L.1 ⊆ Aᶜ
  · have hDis : Disjoint L.1 A :=
      Finset.subset_compl_iff_disjoint_right.mp hSub
    simp [hSub, hDis]
  · have hDis : ¬ Disjoint L.1 A := fun hDis =>
      hSub (Finset.subset_compl_iff_disjoint_right.mpr hDis)
    simp [hSub, hDis]

theorem disjointLiftSum_eq_lift_compl {ell : Nat} (h : Slice E ell → Rat)
    (A : Finset E) :
    disjointLiftSum (E := E) ell h A = lift ell h Aᶜ :=
  (lift_compl_eq_disjointLiftSum (E := E) h A).symm

theorem lift_univ_eq_lowerShadowSum_empty {ell : Nat} (h : Slice E ell → Rat) :
    lift ell h (Finset.univ : Finset E) =
      lowerShadowSum (E := E) ell h ∅ := by
  unfold lift lowerShadowSum
  apply Finset.sum_congr rfl
  intro L _
  simp

theorem lift_univ_eq_zero_of_lowerShadowZero {ell : Nat} {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h) (hPos : 0 < ell) :
    lift ell h (Finset.univ : Finset E) = 0 := by
  rw [lift_univ_eq_lowerShadowSum_empty]
  exact hh ∅ hPos

theorem sum_lift_over_family_eq_count_mul_lift {ell : Nat}
    (h : Slice E ell → Rat) (S : Finset (Finset E)) (U : Finset E) (c : Rat)
    (hS : ∀ B ∈ S, B ⊆ U)
    (hCount : ∀ L : Slice E ell, L.1 ⊆ U →
      (∑ B ∈ S, if L.1 ⊆ B then (1 : Rat) else 0) = c) :
    (∑ B ∈ S, lift ell h B) = c * lift ell h U := by
  unfold lift
  calc
    (∑ B ∈ S, ∑ L : Slice E ell, if L.1 ⊆ B then h L else 0)
        = ∑ L : Slice E ell, ∑ B ∈ S, if L.1 ⊆ B then h L else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ L : Slice E ell, c * (if L.1 ⊆ U then h L else 0) := by
          apply Finset.sum_congr rfl
          intro L _
          by_cases hLU : L.1 ⊆ U
          · have hCoeff := hCount L hLU
            calc
              (∑ B ∈ S, if L.1 ⊆ B then h L else 0)
                  = (∑ B ∈ S, if L.1 ⊆ B then (1 : Rat) else 0) * h L := by
                    rw [Finset.sum_mul]
                    apply Finset.sum_congr rfl
                    intro B _
                    by_cases hLB : L.1 ⊆ B <;> simp [hLB]
              _ = c * h L := by
                    rw [hCoeff]
              _ = c * (if L.1 ⊆ U then h L else 0) := by
                    simp [hLU]
          · have hNo : ∀ B ∈ S, ¬ L.1 ⊆ B := by
              intro B hB hLB
              exact hLU (hLB.trans (hS B hB))
            calc
              (∑ B ∈ S, if L.1 ⊆ B then h L else 0) = 0 := by
                    apply Finset.sum_eq_zero
                    intro B hB
                    simp [hNo B hB]
              _ = c * (if L.1 ⊆ U then h L else 0) := by
                    simp [hLU]
    _ = c * ∑ L : Slice E ell, if L.1 ⊆ U then h L else 0 := by
          rw [← Finset.mul_sum]

theorem sum_lift_over_powersetCard_eq_choose_mul_lift {ell b : Nat}
    (hEllB : ell ≤ b) (h : Slice E ell → Rat) (U : Finset E) :
    (∑ B ∈ U.powersetCard b, lift ell h B) =
      (Nat.choose (U.card - ell) (b - ell) : Rat) * lift ell h U := by
  apply sum_lift_over_family_eq_count_mul_lift
  · intro B hB
    exact (Finset.mem_powersetCard.mp hB).1
  · intro L hLU
    have hCard :
        ((U.powersetCard b).filter fun B => L.1 ⊆ B).card =
          Nat.choose (U.card - ell) (b - ell) := by
      have hRaw := Finset.card_filter_powersetCard_subset L.1 U b hLU (by
        rw [L.2]
        exact hEllB)
      simpa [L.2] using hRaw
    calc
      (∑ B ∈ U.powersetCard b, if L.1 ⊆ B then (1 : Rat) else 0)
          = ∑ B ∈ (U.powersetCard b).filter (fun B => L.1 ⊆ B), (1 : Rat) := by
            rw [← Finset.sum_filter]
      _ = (((U.powersetCard b).filter fun B => L.1 ⊆ B).card : Rat) := by
            simp
      _ = (Nat.choose (U.card - ell) (b - ell) : Rat) := by
            rw [hCard]

/-- Subsets of a fixed set `A` with cardinality `ell`, written either as
slice elements contained in `A` or as plain finsets with both properties. -/
def sliceSubsetEquiv (ell : Nat) (A : Finset E) :
    {L : Slice E ell // L.1 ⊆ A} ≃
      {J : Finset E // J ⊆ A ∧ J.card = ell} where
  toFun L := ⟨L.1.1, L.2, L.1.2⟩
  invFun J := ⟨⟨J.1, J.2.2⟩, J.2.1⟩
  left_inv L := by
    cases L
    rfl
  right_inv J := by
    cases J
    rfl

theorem lift_eq_sliceSubset_sum {ell : Nat} (h : Slice E ell → Rat) (A : Finset E) :
    lift ell h A = ∑ L : {L : Slice E ell // L.1 ⊆ A}, h L.1 := by
  unfold lift
  rw [← Finset.sum_filter]
  simpa using
    (Finset.sum_subtype
      (s := (Finset.univ.filter fun L : Slice E ell => L.1 ⊆ A))
      (h := by intro L; simp)
      (f := h))

theorem lift_eq_powersetSubtype_sum {ell : Nat} (h : Slice E ell → Rat)
    (A : Finset E) :
    lift ell h A =
      ∑ J : {J : Finset E // J ⊆ A ∧ J.card = ell}, h ⟨J.1, J.2.2⟩ := by
  rw [lift_eq_sliceSubset_sum]
  exact Fintype.sum_equiv (sliceSubsetEquiv (E := E) ell A)
    (fun L : {L : Slice E ell // L.1 ⊆ A} => h L.1)
    (fun J : {J : Finset E // J ⊆ A ∧ J.card = ell} => h ⟨J.1, J.2.2⟩)
    (by intro L; rfl)

theorem lift_eq_powersetMemSubtype_sum {ell : Nat} (h : Slice E ell → Rat)
    (A : Finset E) :
    lift ell h A =
      ∑ J : {J : Finset E // J ∈ A.powerset ∧ J.card = ell}, h ⟨J.1, J.2.2⟩ := by
  rw [lift_eq_powersetSubtype_sum]
  let e : {J : Finset E // J ⊆ A ∧ J.card = ell} ≃
      {J : Finset E // J ∈ A.powerset ∧ J.card = ell} :=
    Equiv.subtypeEquivRight (fun J => by
      constructor
      · intro hJ
        exact ⟨Finset.mem_powerset.mpr hJ.1, hJ.2⟩
      · intro hJ
        exact ⟨Finset.mem_powerset.mp hJ.1, hJ.2⟩)
  exact Fintype.sum_equiv e
    (fun J : {J : Finset E // J ⊆ A ∧ J.card = ell} => h ⟨J.1, J.2.2⟩)
    (fun J : {J : Finset E // J ∈ A.powerset ∧ J.card = ell} => h ⟨J.1, J.2.2⟩)
    (by intro J; rfl)

theorem lift_eq_self_of_card_eq {ell : Nat} (h : Slice E ell → Rat)
    (A : Finset E) (hA : A.card = ell) :
    lift ell h A = h ⟨A, hA⟩ := by
  classical
  rw [lift_eq_powersetSubtype_sum]
  let target : {J : Finset E // J ⊆ A ∧ J.card = ell} :=
    ⟨A, Finset.Subset.refl A, hA⟩
  apply Finset.sum_eq_single target
  · intro J _ hJne
    have hCardLe : A.card ≤ J.1.card := by
      rw [hA, J.2.2]
    have hEq : J.1 = A :=
      Finset.eq_of_subset_of_card_le J.2.1 hCardLe
    exact (hJne (Subtype.ext hEq)).elim
  · intro hnot
    exact (hnot (Finset.mem_univ target)).elim

theorem lift_eq_powersetAttach_sum {ell : Nat} (h : Slice E ell → Rat)
    (A : Finset E) :
    lift ell h A =
      ∑ J ∈ (A.powerset.filter fun J => J.card = ell).attach,
        h ⟨J.1, (Finset.mem_filter.mp J.2).2⟩ := by
  rw [lift_eq_powersetMemSubtype_sum]
  let e : {J : Finset E // J ∈ A.powerset ∧ J.card = ell} ≃
      ↥(A.powerset.filter fun J => J.card = ell) :=
    { toFun := fun J => ⟨J.1, Finset.mem_filter.mpr J.2⟩
      invFun := fun J => ⟨J.1, Finset.mem_filter.mp J.2⟩
      left_inv := by
        intro J
        cases J
        rfl
      right_inv := by
        intro J
        cases J
        rfl }
  calc
    (∑ J : {J : Finset E // J ∈ A.powerset ∧ J.card = ell}, h ⟨J.1, J.2.2⟩)
        = ∑ J : ↥(A.powerset.filter fun J => J.card = ell),
            h ⟨J.1, (Finset.mem_filter.mp J.2).2⟩ := by
          exact Fintype.sum_equiv e
            (fun J : {J : Finset E // J ∈ A.powerset ∧ J.card = ell} =>
              h ⟨J.1, J.2.2⟩)
            (fun J : ↥(A.powerset.filter fun J => J.card = ell) =>
              h ⟨J.1, (Finset.mem_filter.mp J.2).2⟩)
            (by intro J; rfl)
    _ = ∑ J ∈ (A.powerset.filter fun J => J.card = ell).attach,
            h ⟨J.1, (Finset.mem_filter.mp J.2).2⟩ := by
          rw [← Finset.univ_eq_attach (A.powerset.filter fun J => J.card = ell)]

omit [Fintype E] in
theorem sum_powerset_neg_one_pow (s : Finset E) :
    (∑ J ∈ s.powerset, (-1 : Rat) ^ J.card) = if s = ∅ then 1 else 0 := by
  have h := Finset.sum_pow_mul_eq_add_pow (a := (-1 : Rat)) (b := 1) s
  simp at h
  by_cases hs : s = ∅
  · simp [hs]
  · have hpos : 0 < s.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    rw [h]
    simp [hs]

omit [Fintype E] in
theorem powerset_filter_subset_eq_inter (A L : Finset E) :
    A.powerset.filter (fun J => J ⊆ L) = (A ∩ L).powerset := by
  ext J
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro h x hx
    exact Finset.mem_inter.mpr ⟨h.1 hx, h.2 hx⟩
  · intro h
    exact ⟨fun x hx => (Finset.mem_inter.mp (h hx)).1,
      fun x hx => (Finset.mem_inter.mp (h hx)).2⟩

omit [Fintype E] in
theorem powerset_subset_neg_one_sum (A L : Finset E) :
    (∑ J ∈ A.powerset, if J ⊆ L then (-1 : Rat) ^ J.card else 0) =
      if Disjoint A L then 1 else 0 := by
  rw [← Finset.sum_filter]
  rw [powerset_filter_subset_eq_inter]
  rw [sum_powerset_neg_one_pow]
  by_cases hDis : Disjoint A L
  · have hInter : A ∩ L = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hDis
    simp [hDis, hInter]
  · have hInter : A ∩ L ≠ ∅ := by
      intro hEmpty
      exact hDis (Finset.disjoint_iff_inter_eq_empty.mpr hEmpty)
    simp [hDis, hInter]

theorem powerset_card_eq_mul_lift {ell : Nat} (h : Slice E ell → Rat)
    (A : Finset E) (c : Rat) :
    (∑ J ∈ A.powerset, if hJ : J.card = ell then c * h ⟨J, hJ⟩ else 0) =
      c * lift ell h A := by
  rw [lift_eq_powersetAttach_sum]
  rw [Finset.sum_dite]
  simp
  rw [Finset.mul_sum]

theorem disjointLiftSum_inclusionExpansion {ell : Nat}
    (h : Slice E ell → Rat) (A : Finset E) :
    disjointLiftSum (E := E) ell h A =
      ∑ J ∈ A.powerset,
        (-1 : Rat) ^ J.card * lowerShadowSum (E := E) ell h J := by
  unfold disjointLiftSum lowerShadowSum
  calc
    (∑ L : Slice E ell, if Disjoint L.1 A then h L else 0)
        = ∑ L : Slice E ell,
            (∑ J ∈ A.powerset, if J ⊆ L.1 then (-1 : Rat) ^ J.card else 0) * h L := by
          apply Finset.sum_congr rfl
          intro L _
          rw [powerset_subset_neg_one_sum (E := E) A L.1]
          by_cases hDis : Disjoint L.1 A
          · have hDis' : Disjoint A L.1 := disjoint_comm.mp hDis
            simp [hDis, hDis']
          · have hDis' : ¬ Disjoint A L.1 := fun h => hDis (disjoint_comm.mp h)
            simp [hDis, hDis']
    _ = ∑ L : Slice E ell,
            ∑ J ∈ A.powerset,
              (if J ⊆ L.1 then (-1 : Rat) ^ J.card else 0) * h L := by
          apply Finset.sum_congr rfl
          intro L _
          rw [Finset.sum_mul]
    _ = ∑ J ∈ A.powerset,
            ∑ L : Slice E ell,
              (if J ⊆ L.1 then (-1 : Rat) ^ J.card else 0) * h L := by
          rw [Finset.sum_comm]
    _ = ∑ J ∈ A.powerset,
            (-1 : Rat) ^ J.card *
              ∑ L : Slice E ell, if J ⊆ L.1 then h L else 0 := by
          apply Finset.sum_congr rfl
          intro J _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro L _
          by_cases hSub : J ⊆ L.1 <;> simp [hSub]

theorem disjointLiftSum_eq_sign_lift_of_lowerShadowZero {ell : Nat}
    {h : Slice E ell → Rat} (hh : LowerShadowZero (E := E) ell h)
    (A : Finset E) :
    disjointLiftSum (E := E) ell h A = (-1 : Rat) ^ ell * lift ell h A := by
  rw [disjointLiftSum_inclusionExpansion]
  calc
    (∑ J ∈ A.powerset,
        (-1 : Rat) ^ J.card * lowerShadowSum (E := E) ell h J)
        = ∑ J ∈ A.powerset,
            if hJ : J.card = ell then (-1 : Rat) ^ ell * h ⟨J, hJ⟩ else 0 := by
          apply Finset.sum_congr rfl
          intro J _
          by_cases hJ : J.card = ell
          · rw [lowerShadowSum_eq_single_of_card_eq (E := E) h hJ]
            simp [hJ]
          · rw [lowerShadowSum_eq_zero_of_card_ne (E := E) hh hJ]
            simp [hJ]
    _ = (-1 : Rat) ^ ell * lift ell h A := by
          exact powerset_card_eq_mul_lift (E := E) h A ((-1 : Rat) ^ ell)

theorem lift_compl_eq_sign_lift_of_lowerShadowZero {ell : Nat}
    {h : Slice E ell → Rat} (hh : LowerShadowZero (E := E) ell h)
    (A : Finset E) :
    lift ell h Aᶜ = (-1 : Rat) ^ ell * lift ell h A := by
  rw [lift_compl_eq_disjointLiftSum]
  exact disjointLiftSum_eq_sign_lift_of_lowerShadowZero (E := E) hh A

theorem sum_lift_over_compl_powersetCard_eq_choose_sign_lift {ell b : Nat}
    (hEllB : ell ≤ b) {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h) (A : Finset E) :
    (∑ B ∈ Aᶜ.powersetCard b, lift ell h B) =
      (Nat.choose (Aᶜ.card - ell) (b - ell) : Rat) *
        ((-1 : Rat) ^ ell * lift ell h A) := by
  rw [sum_lift_over_powersetCard_eq_choose_mul_lift (E := E) hEllB h Aᶜ]
  rw [lift_compl_eq_sign_lift_of_lowerShadowZero (E := E) hh A]

/-- A Johnson harmonic is determined by any supported lifted slice.  This is the
basic injectivity fact behind coherent harmonic labels: if the degree-`ell`
harmonic lift vanishes on the `k`-slice and `ell ≤ k, ell ≤ |E|-k`, then the
original harmonic is zero. -/
theorem liftToSliceLinear_eq_zero_of_lowerShadowZero_of_supported {ell k : Nat}
    {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h)
    (hEllK : ell ≤ k) (hKCard : k ≤ Fintype.card E)
    (hEllComp : ell ≤ Fintype.card E - k)
    (hLift : liftToSliceLinear (E := E) ell k h = 0) :
    h = 0 := by
  classical
  funext L
  have hSumFormula :=
    sum_lift_over_compl_powersetCard_eq_choose_sign_lift
      (E := E) (ell := ell) (b := k) hEllK (h := h) hh L.1
  have hSumZero :
      (∑ B ∈ L.1ᶜ.powersetCard k, lift ell h B) = 0 := by
    apply Finset.sum_eq_zero
    intro B hB
    have hBcard : B.card = k := (Finset.mem_powersetCard.mp hB).2
    have hAt := congrFun hLift ⟨B, hBcard⟩
    simpa [liftToSliceLinear_apply] using hAt
  rw [hSumZero] at hSumFormula
  have hCardCompl : L.1ᶜ.card = Fintype.card E - ell := by
    rw [Finset.card_compl, L.2]
  have hChooseLe : k - ell ≤ L.1ᶜ.card - ell := by
    have hkLe : k ≤ Fintype.card E - ell := by
      omega
    have hsub := Nat.sub_le_sub_right hkLe ell
    simpa [hCardCompl] using hsub
  have hCoeffNe :
      (Nat.choose (L.1ᶜ.card - ell) (k - ell) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero hChooseLe)
  have hSignNe : (-1 : Rat) ^ ell ≠ 0 := by
    exact pow_ne_zero ell (by norm_num)
  have hProdZero :
      (Nat.choose (L.1ᶜ.card - ell) (k - ell) : Rat) *
          ((-1 : Rat) ^ ell * lift ell h L.1) = 0 := by
    exact hSumFormula.symm
  have hSignedZero : (-1 : Rat) ^ ell * lift ell h L.1 = 0 :=
    (mul_eq_zero.mp hProdZero).resolve_left hCoeffNe
  have hLiftZero : lift ell h L.1 = 0 :=
    (mul_eq_zero.mp hSignedZero).resolve_left hSignNe
  simpa [lift_eq_self_of_card_eq (E := E) h L.1 L.2] using hLiftZero

theorem liftToSliceLinear_injective_on_lowerShadowZero_of_supported {ell k : Nat}
    (hEllK : ell ≤ k) (hKCard : k ≤ Fintype.card E)
    (hEllComp : ell ≤ Fintype.card E - k) :
    Function.Injective
      (fun h : {h : Slice E ell → Rat // LowerShadowZero (E := E) ell h} =>
        liftToSliceLinear (E := E) ell k h.1) := by
  classical
  intro h g hEq
  apply Subtype.ext
  have hDiffShadow : LowerShadowZero (E := E) ell (h.1 - g.1) := by
    intro T hT
    have hhT := h.2 T hT
    have hgT := g.2 T hT
    unfold lowerShadowSum at hhT hgT ⊢
    change
      (∑ x : Slice E ell, if T ⊆ x.1 then h.1 x - g.1 x else 0) = 0
    calc
      (∑ x : Slice E ell, if T ⊆ x.1 then h.1 x - g.1 x else 0)
          =
        ∑ x : Slice E ell,
          ((if T ⊆ x.1 then h.1 x else 0) -
            (if T ⊆ x.1 then g.1 x else 0)) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : T ⊆ x.1 <;> simp [hx]
      _ =
        (∑ x : Slice E ell, if T ⊆ x.1 then h.1 x else 0) -
          (∑ x : Slice E ell, if T ⊆ x.1 then g.1 x else 0) := by
          rw [Finset.sum_sub_distrib]
      _ = 0 := by
          rw [hhT, hgT]
          ring
  have hLiftZero :
      liftToSliceLinear (E := E) ell k (h.1 - g.1) = 0 := by
    change
      liftToSliceLinear (E := E) ell k h.1 =
        liftToSliceLinear (E := E) ell k g.1 at hEq
    rw [map_sub, hEq]
    simp
  have hDiffZero :
      h.1 - g.1 = 0 :=
    liftToSliceLinear_eq_zero_of_lowerShadowZero_of_supported
      (E := E) (ell := ell) (k := k)
      hDiffShadow hEllK hKCard hEllComp hLiftZero
  funext L
  have hAt := congrFun hDiffZero L
  simpa using sub_eq_zero.mp hAt

theorem choose_sub_pred_eq_sub {u ell : Nat}
    (hu : 0 < u) (hEll : ell ≤ u - 1) :
    Nat.choose (u - ell) (u - 1 - ell) = u - ell := by
  have hEllLt : ell < u := Nat.lt_of_le_pred hu hEll
  have hArg : u - 1 - ell = (u - ell) - 1 := by omega
  rw [hArg]
  have hPos : 0 < u - ell := by omega
  cases h : u - ell with
  | zero => omega
  | succ n => simp [Nat.choose_succ_self_right]

theorem sum_univ_powersetCard_pred_if_subset_subset_eq_sub
    {ell : Nat} (hEll : 0 < ell) {T : Finset E}
    (hT : T.card < ell) (L : Slice E ell) :
    (∑ U ∈ (Finset.univ : Finset E).powersetCard (ell - 1),
        if T ⊆ U ∧ U ⊆ L.1 then (1 : Rat) else 0) =
      if T ⊆ L.1 then ((ell - T.card : Nat) : Rat) else 0 := by
  classical
  by_cases hTL : T ⊆ L.1
  · have hFilterEq :
        (((Finset.univ : Finset E).powersetCard (ell - 1)).filter
            (fun U => T ⊆ U ∧ U ⊆ L.1)) =
          ((L.1.powersetCard (ell - 1)).filter fun U => T ⊆ U) := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · intro hU
        exact ⟨⟨hU.2.2, hU.1.2⟩, hU.2.1⟩
      · intro hU
        exact ⟨⟨by intro x _; simp, hU.1.2⟩, hU.2, hU.1.1⟩
    have hCardRaw :=
      Finset.card_filter_powersetCard_subset T L.1 (ell - 1) hTL (by omega)
    have hCard :
        (((L.1.powersetCard (ell - 1)).filter fun U => T ⊆ U).card : Rat) =
          ((ell - T.card : Nat) : Rat) := by
      have hChoose :
          Nat.choose (L.1.card - T.card) (ell - 1 - T.card) =
            ell - T.card := by
        rw [L.2]
        exact choose_sub_pred_eq_sub (u := ell) (ell := T.card) hEll (by omega)
      rw [show
          ((L.1.powersetCard (ell - 1)).filter fun U => T ⊆ U).card =
            Nat.choose (L.1.card - T.card) (ell - 1 - T.card) by
        exact hCardRaw]
      rw [hChoose]
    calc
      (∑ U ∈ (Finset.univ : Finset E).powersetCard (ell - 1),
          if T ⊆ U ∧ U ⊆ L.1 then (1 : Rat) else 0)
          = ∑ U ∈
              (((Finset.univ : Finset E).powersetCard (ell - 1)).filter
                (fun U => T ⊆ U ∧ U ⊆ L.1)), (1 : Rat) := by
              rw [← Finset.sum_filter]
      _ = (((((Finset.univ : Finset E).powersetCard (ell - 1)).filter
              (fun U => T ⊆ U ∧ U ⊆ L.1)).card : Nat) : Rat) := by
              simp
      _ = (((L.1.powersetCard (ell - 1)).filter fun U => T ⊆ U).card : Rat) := by
              rw [hFilterEq]
      _ = ((ell - T.card : Nat) : Rat) := hCard
      _ = (if T ⊆ L.1 then ((ell - T.card : Nat) : Rat) else 0) := by
              simp [hTL]
  · have hFilterEmpty :
        (((Finset.univ : Finset E).powersetCard (ell - 1)).filter
            (fun U => T ⊆ U ∧ U ⊆ L.1)) = ∅ := by
      ext U
      constructor
      · intro hU
        have hMem := Finset.mem_filter.mp hU
        exact False.elim (hTL (hMem.2.1.trans hMem.2.2))
      · intro hU
        have hFalse : False := by
          simp at hU
        exact False.elim hFalse
    calc
      (∑ U ∈ (Finset.univ : Finset E).powersetCard (ell - 1),
          if T ⊆ U ∧ U ⊆ L.1 then (1 : Rat) else 0)
          = ∑ U ∈
              (((Finset.univ : Finset E).powersetCard (ell - 1)).filter
                (fun U => T ⊆ U ∧ U ⊆ L.1)), (1 : Rat) := by
              rw [← Finset.sum_filter]
      _ = 0 := by
              rw [hFilterEmpty]
              simp
      _ = (if T ⊆ L.1 then ((ell - T.card : Nat) : Rat) else 0) := by
              simp [hTL]

theorem sum_lowerShadowSum_over_powersetCard_pred_superset_eq_sub_mul
    {ell : Nat} (hEll : 0 < ell) {T : Finset E}
    (hT : T.card < ell) (h : Slice E ell → Rat) :
    (∑ U ∈ (Finset.univ : Finset E).powersetCard (ell - 1),
        if T ⊆ U then lowerShadowSum (E := E) ell h U else 0) =
      ((ell - T.card : Nat) : Rat) *
        lowerShadowSum (E := E) ell h T := by
  classical
  let c : Rat := ((ell - T.card : Nat) : Rat)
  unfold lowerShadowSum
  calc
    (∑ U ∈ (Finset.univ : Finset E).powersetCard (ell - 1),
        if T ⊆ U then
          ∑ L : Slice E ell, if U ⊆ L.1 then h L else 0
        else 0)
        = ∑ U ∈ (Finset.univ : Finset E).powersetCard (ell - 1),
            ∑ L : Slice E ell,
              if T ⊆ U ∧ U ⊆ L.1 then h L else 0 := by
            apply Finset.sum_congr rfl
            intro U _
            by_cases hTU : T ⊆ U
            · simp [hTU]
            · have hNo : ∀ L : Slice E ell, ¬ (T ⊆ U ∧ U ⊆ L.1) := by
                intro L hBoth
                exact hTU hBoth.1
              simp [hTU]
    _ = ∑ L : Slice E ell,
          ∑ U ∈ (Finset.univ : Finset E).powersetCard (ell - 1),
            if T ⊆ U ∧ U ⊆ L.1 then h L else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ L : Slice E ell,
          (∑ U ∈ (Finset.univ : Finset E).powersetCard (ell - 1),
            if T ⊆ U ∧ U ⊆ L.1 then (1 : Rat) else 0) * h L := by
            apply Finset.sum_congr rfl
            intro L _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro U _
            by_cases hCond : T ⊆ U ∧ U ⊆ L.1 <;> simp [hCond]
    _ = ∑ L : Slice E ell,
          (if T ⊆ L.1 then c else 0) * h L := by
            apply Finset.sum_congr rfl
            intro L _
            rw [sum_univ_powersetCard_pred_if_subset_subset_eq_sub
              (E := E) (ell := ell) hEll hT L]
    _ = c * ∑ L : Slice E ell, if T ⊆ L.1 then h L else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro L _
            by_cases hTL : T ⊆ L.1 <;> simp [c, hTL]

theorem lowerShadowZero_of_lowerShadowSliceLinear_eq_zero {ell : Nat}
    {h : Slice E ell → Rat}
    (hStep : lowerShadowSliceLinear (E := E) ell h = 0) :
    LowerShadowZero (E := E) ell h := by
  classical
  intro T hT
  by_cases hEll : 0 < ell
  · have hSum :=
      sum_lowerShadowSum_over_powersetCard_pred_superset_eq_sub_mul
        (E := E) (ell := ell) hEll (T := T) hT h
    have hLeftZero :
        (∑ U ∈ (Finset.univ : Finset E).powersetCard (ell - 1),
            if T ⊆ U then lowerShadowSum (E := E) ell h U else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro U hU
      by_cases hTU : T ⊆ U
      · have hUcard : U.card = ell - 1 :=
          (Finset.mem_powersetCard.mp hU).2
        have hAt := congrFun hStep ⟨U, hUcard⟩
        simpa [hTU, lowerShadowSliceLinear_apply] using hAt
      · simp [hTU]
    have hCoeffPos : 0 < ((ell - T.card : Nat) : Rat) := by
      exact_mod_cast (by omega : 0 < ell - T.card)
    have hCoeffNe : ((ell - T.card : Nat) : Rat) ≠ 0 := ne_of_gt hCoeffPos
    have hProdZero :
        ((ell - T.card : Nat) : Rat) *
          lowerShadowSum (E := E) ell h T = 0 := by
      rw [← hSum]
      exact hLeftZero
    exact (mul_eq_zero.mp hProdZero).resolve_left hCoeffNe
  · omega

theorem lowerShadowSliceLinear_eq_zero_iff_lowerShadowZero {ell : Nat}
    (hEll : 0 < ell) {h : Slice E ell → Rat} :
    lowerShadowSliceLinear (E := E) ell h = 0 ↔
      LowerShadowZero (E := E) ell h :=
  ⟨lowerShadowZero_of_lowerShadowSliceLinear_eq_zero (E := E) (ell := ell),
    lowerShadowSliceLinear_eq_zero_of_lowerShadowZero (E := E) (ell := ell) hEll⟩

theorem lowerShadowZero_eq_zero_of_complement_lt_degree {ell : Nat}
    {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h)
    (hCompLt : Fintype.card E - ell < ell) :
    h = 0 := by
  classical
  funext L
  have hLiftComplZero : lift ell h L.1ᶜ = 0 := by
    unfold lift
    apply Finset.sum_eq_zero
    intro S _
    by_cases hSub : S.1 ⊆ L.1ᶜ
    · have hComplCard : L.1ᶜ.card = Fintype.card E - ell := by
        rw [Finset.card_compl, L.2]
      have hCardLe : ell ≤ Fintype.card E - ell := by
        have hLe := Finset.card_le_card hSub
        rw [S.2, hComplCard] at hLe
        exact hLe
      exact False.elim ((not_le_of_gt hCompLt) hCardLe)
    · simp [hSub]
  have hSign :=
    lift_compl_eq_sign_lift_of_lowerShadowZero
      (E := E) (ell := ell) (h := h) hh L.1ᶜ
  have hComplCompl : L.1ᶜᶜ = L.1 := by
    ext x
    simp
  rw [hComplCompl, hLiftComplZero] at hSign
  have hLiftZero : lift ell h L.1 = 0 := by
    simpa using hSign
  simpa [lift_eq_self_of_card_eq (E := E) h L.1 L.2] using hLiftZero

theorem lowerShadowSum_complementFunction_eq_lift_compl
    {ell : Nat} (hEllCard : ell ≤ Fintype.card E)
    (h : Slice E ell → Rat) (T : Finset E) :
    lowerShadowSum (E := E) (Fintype.card E - ell)
        (fun C : Slice E (Fintype.card E - ell) =>
          h ⟨C.1ᶜ, by
            rw [Finset.card_compl, C.2]
            omega⟩) T =
      lift ell h Tᶜ := by
  classical
  unfold lowerShadowSum lift
  refine Finset.sum_bij'
    (s := (Finset.univ : Finset (Slice E (Fintype.card E - ell))))
    (t := (Finset.univ : Finset (Slice E ell)))
    (f := fun C =>
      if T ⊆ C.1 then
        h ⟨C.1ᶜ, by
          rw [Finset.card_compl, C.2]
          omega⟩
      else 0)
    (g := fun L => if L.1 ⊆ Tᶜ then h L else 0)
    (i := fun C _ =>
      ⟨C.1ᶜ, by
        rw [Finset.card_compl, C.2]
        omega⟩)
    (j := fun L _ =>
      ⟨L.1ᶜ, by
        rw [Finset.card_compl, L.2]⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro C _
    simp
  · intro L _
    simp
  · intro C _
    apply Subtype.ext
    ext x
    simp
  · intro L _
    apply Subtype.ext
    ext x
    simp
  · intro C _
    dsimp
    have hIff : T ⊆ C.1 ↔ C.1ᶜ ⊆ Tᶜ := by
      constructor
      · intro hTC x hxC
        have hxNotT : x ∉ T := by
          intro hxT
          have hxNotC : x ∉ C.1 := by simpa using hxC
          exact hxNotC (hTC hxT)
        simpa using hxNotT
      · intro hComp x hxT
        by_contra hxC
        have hxCcomp : x ∈ C.1ᶜ := by simpa using hxC
        have hxTcomp : x ∈ Tᶜ := hComp hxCcomp
        have hxNotT : x ∉ T := by simpa using hxTcomp
        exact hxNotT hxT
    by_cases hTC : T ⊆ C.1
    · have hSub : C.1ᶜ ⊆ Tᶜ := hIff.mp hTC
      have hSlice :
          (⟨C.1ᶜ, by
            rw [Finset.card_compl, C.2]
            omega⟩ : Slice E ell) =
            ⟨C.1ᶜ, by
              rw [Finset.card_compl, C.2]
              omega⟩ := rfl
      simp [hTC, hSub]
    · have hSub : ¬ C.1ᶜ ⊆ Tᶜ := fun hSub => hTC (hIff.mpr hSub)
      simp [hTC, hSub]

theorem liftToSliceLinear_succ_injective_of_degree_lt_complement {ell : Nat}
    (hEllComp : ell < Fintype.card E - ell) :
    Function.Injective (liftToSliceLinear (E := E) ell (ell + 1)) := by
  classical
  have hEllCard : ell ≤ Fintype.card E := by omega
  intro f g hfg
  let d : Slice E ell → Rat := f - g
  have hLiftZero : liftToSliceLinear (E := E) ell (ell + 1) d = 0 := by
    dsimp [d]
    rw [map_sub, hfg]
    simp
  let hComp : Slice E (Fintype.card E - ell) → Rat :=
    fun C =>
      d ⟨C.1ᶜ, by
        rw [Finset.card_compl, C.2]
        omega⟩
  have hShadowStep :
      lowerShadowSliceLinear (E := E) (Fintype.card E - ell) hComp = 0 := by
    funext T
    rw [lowerShadowSliceLinear_apply]
    dsimp [hComp]
    rw [lowerShadowSum_complementFunction_eq_lift_compl
      (E := E) (ell := ell) hEllCard d T.1]
    have hTcard : T.1ᶜ.card = ell + 1 := by
      rw [Finset.card_compl, T.2]
      omega
    have hAt := congrFun hLiftZero ⟨T.1ᶜ, hTcard⟩
    simpa [liftToSliceLinear_apply] using hAt
  have hDegreePos : 0 < Fintype.card E - ell := by omega
  have hCompLower :
      LowerShadowZero (E := E) (Fintype.card E - ell) hComp :=
    lowerShadowZero_of_lowerShadowSliceLinear_eq_zero
      (E := E) (ell := Fintype.card E - ell) hShadowStep
  have hHighZero : hComp = 0 :=
    lowerShadowZero_eq_zero_of_complement_lt_degree
      (E := E) (ell := Fintype.card E - ell)
      hCompLower (by omega)
  have hd0 : d = 0 := by
    funext L
    have hAt :=
      congrFun hHighZero
        (⟨L.1ᶜ, by
          rw [Finset.card_compl, L.2]⟩ :
          Slice E (Fintype.card E - ell))
    dsimp [hComp, d] at hAt
    change f L - g L = 0
    simpa using hAt
  funext L
  have hAt := congrFun hd0 L
  dsimp [d] at hAt
  exact sub_eq_zero.mp hAt

theorem lowerShadowSliceLinear_comp_liftToSliceLinear_injective_of_liftToSliceLinear_injective
    {ell : Nat}
    (hLiftInj :
      Function.Injective (liftToSliceLinear (E := E) (ell - 1) ell)) :
    Function.Injective
      ((lowerShadowSliceLinear (E := E) ell).comp
        (liftToSliceLinear (E := E) (ell - 1) ell)) := by
  classical
  intro f g hfg
  let U := liftToSliceLinear (E := E) (ell - 1) ell
  let D := (lowerShadowSliceLinear (E := E) ell).comp U
  let d : Slice E (ell - 1) → Rat := f - g
  have hD0 : D d = 0 := by
    dsimp [d]
    rw [map_sub]
    exact sub_eq_zero.mpr hfg
  have hEnergy :=
    finiteInner_lowerShadowSliceLinear_eq_liftToSliceLinear
      (E := E) (ell := ell) (U d) d
  have hLiftNormZero : finiteInner (Ω := Slice E ell) (U d) (U d) = 0 := by
    rw [← hEnergy]
    have hD0' : lowerShadowSliceLinear (E := E) ell (U d) = 0 := by
      exact hD0
    rw [hD0']
    simp [finiteInner]
  have hUd0 : U d = 0 :=
    (finiteInner_self_eq_zero_iff (Ω := Slice E ell) (U d)).mp hLiftNormZero
  have hd0 : d = 0 := hLiftInj (by simpa [U] using hUd0)
  funext L
  have hAt := congrFun hd0 L
  exact sub_eq_zero.mp hAt

theorem lowerShadowSliceLinear_surjective_of_liftToSliceLinear_injective
    {ell : Nat}
    (hLiftInj :
      Function.Injective (liftToSliceLinear (E := E) (ell - 1) ell)) :
    Function.Surjective (lowerShadowSliceLinear (E := E) ell) :=
  lowerShadowSliceLinear_surjective_of_downUp_injective
    (E := E) (ell := ell)
    (lowerShadowSliceLinear_comp_liftToSliceLinear_injective_of_liftToSliceLinear_injective
      (E := E) (ell := ell) hLiftInj)

theorem lowerShadowSliceLinear_surjective_of_pred_lt_complement {ell : Nat}
    (hEll : 0 < ell)
    (hPredComp : ell - 1 < Fintype.card E - (ell - 1)) :
    Function.Surjective (lowerShadowSliceLinear (E := E) ell) := by
  cases ell with
  | zero =>
      omega
  | succ r =>
      have hPredComp' : r < Fintype.card E - r := by
        simpa using hPredComp
      have hLiftInj :
          Function.Injective (liftToSliceLinear (E := E) r (r + 1)) :=
        liftToSliceLinear_succ_injective_of_degree_lt_complement
          (E := E) (ell := r) hPredComp'
      simpa using
        (lowerShadowSliceLinear_surjective_of_liftToSliceLinear_injective
          (E := E) (ell := r + 1) hLiftInj)

theorem neg_one_pow_mul_self_rat (ell : Nat) :
    ((-1 : Rat) ^ ell) * ((-1 : Rat) ^ ell) = 1 := by
  rw [← pow_add]
  have hEven : Even (ell + ell) := ⟨ell, by omega⟩
  rw [Even.neg_one_pow hEven]

theorem compl_union_eq_compl_sdiff (A B : Finset E) :
    (A ∪ B)ᶜ = Aᶜ \ B := by
  ext x
  simp

theorem sum_lift_over_powersetCard_pred_eq_sub_mul_lift {ell k : Nat}
    (hk0 : 0 < k) (hEllK : ell ≤ k) (h : Slice E ell → Rat)
    (A : Finset E) (hAcard : A.card = k) :
    (∑ B ∈ A.powersetCard (k - 1), lift ell h B) =
      ((k - ell : Nat) : Rat) * lift ell h A := by
  by_cases hLt : ell < k
  · have hEllPred : ell ≤ k - 1 := by omega
    rw [sum_lift_over_powersetCard_eq_choose_mul_lift (E := E) hEllPred h A]
    have hChoose :
        Nat.choose (A.card - ell) (k - 1 - ell) = k - ell := by
      rw [hAcard]
      exact choose_sub_pred_eq_sub (u := k) (ell := ell) hk0 hEllPred
    rw [hChoose]
  · have hEq : ell = k := le_antisymm hEllK (le_of_not_gt hLt)
    subst ell
    have hSumZero :
        (∑ B ∈ A.powersetCard (k - 1), lift k h B) = 0 := by
      apply Finset.sum_eq_zero
      intro B hB
      have hBcard : B.card = k - 1 := (Finset.mem_powersetCard.mp hB).2
      unfold lift
      apply Finset.sum_eq_zero
      intro L _
      have hNotSub : ¬ L.1 ⊆ B := by
        intro hSub
        have hCardLe : L.1.card ≤ B.card := Finset.card_le_card hSub
        rw [L.2, hBcard] at hCardLe
        omega
      simp [hNotSub]
    rw [hSumZero]
    simp

theorem lift_eq_sum_lift_over_erase_of_card_succ
    {ell : Nat} (h : Slice E ell → Rat)
    (A : Finset E) (hAcard : A.card = ell + 1) :
    lift ell h A = ∑ x ∈ A, lift ell h (A.erase x) := by
  classical
  have hErase :=
    sum_lift_over_erase_eq_sum_powersetCard_pred
      (E := E) (ell := ell) (k := ell + 1) (by omega) h A hAcard
  have hPow :=
    sum_lift_over_powersetCard_eq_choose_mul_lift
      (E := E) (ell := ell) (b := ell) (by omega) h A
  have hChoose :
      Nat.choose (A.card - ell) (ell - ell) = 1 := by
    rw [hAcard]
    simp
  rw [hChoose] at hPow
  simp at hPow
  have hPred : ell + 1 - 1 = ell := by omega
  rw [hPred] at hErase
  exact hPow.symm.trans hErase.symm

theorem lift_insert_eq_lift_add_sum_erase
    {ell : Nat} (h : Slice E ell → Rat)
    (A : Finset E) (hAcard : A.card = ell) {x : E} (hx : x ∉ A) :
    lift ell h (insert x A) =
      lift ell h A +
        ∑ y ∈ A, lift ell h (insert x (A.erase y)) := by
  classical
  have hCardInsert : (insert x A).card = ell + 1 := by
    simp [hx, hAcard]
  have hErase :=
    lift_eq_sum_lift_over_erase_of_card_succ
      (E := E) (ell := ell) h (insert x A) hCardInsert
  rw [hErase]
  have hxErase : (insert x A).erase x = A := by
    ext z
    by_cases hzx : z = x
    · subst z
      simp [hx]
    · simp [hzx]
  have hEraseY :
      ∀ y ∈ A, (insert x A).erase y = insert x (A.erase y) := by
    intro y hy
    ext z
    by_cases hzy : z = y
    · subst z
      have hxy : x ≠ y := fun hxy => hx (by simpa [hxy] using hy)
      have hyx : y ≠ x := fun hyx => hxy hyx.symm
      simp [hyx]
    · simp [hzy]
  rw [Finset.sum_insert]
  · rw [hxErase]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    rw [hEraseY y hy]
  · exact hx

theorem sum_lift_over_singleton_compl_sdiff_eq_pred_powerset {ell : Nat}
    (h : Slice E ell → Rat) (U : Finset E) (hUpos : 0 < U.card) :
    (∑ C ∈ U.powersetCard 1, lift ell h (U \ C)) =
      ∑ D ∈ U.powersetCard (U.card - 1), lift ell h D := by
  refine Finset.sum_bij'
    (s := U.powersetCard 1) (t := U.powersetCard (U.card - 1))
    (f := fun C => lift ell h (U \ C))
    (g := fun D => lift ell h D)
    (i := fun C _ => U \ C)
    (j := fun D _ => U \ D)
    ?_ ?_ ?_ ?_ ?_
  · intro C hC
    have hCmem := Finset.mem_powersetCard.mp hC
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hCmem.1, hCmem.2]
  · intro D hD
    have hDmem := Finset.mem_powersetCard.mp hD
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hDmem.1, hDmem.2]
    omega
  · intro C hC
    have hCmem := Finset.mem_powersetCard.mp hC
    exact Finset.sdiff_sdiff_eq_self hCmem.1
  · intro D hD
    have hDmem := Finset.mem_powersetCard.mp hD
    exact Finset.sdiff_sdiff_eq_self hDmem.1
  · intro C hC
    rfl

theorem sum_lift_over_onePointExtensions_eq_sub_mul_lift {ell : Nat}
    {h : Slice E ell → Rat} (hh : LowerShadowZero (E := E) ell h)
    (B : Finset E) (hCompPos : 0 < Bᶜ.card)
    (hEllCompPred : ell ≤ Bᶜ.card - 1) :
    (∑ C ∈ Bᶜ.powersetCard 1, lift ell h (B ∪ C)) =
      ((Bᶜ.card - ell : Nat) : Rat) * lift ell h B := by
  let U : Finset E := Bᶜ
  have hToSdiff :
      (∑ C ∈ U.powersetCard 1, lift ell h (B ∪ C)) =
        (-1 : Rat) ^ ell *
          (∑ C ∈ U.powersetCard 1, lift ell h (U \ C)) := by
    calc
      (∑ C ∈ U.powersetCard 1, lift ell h (B ∪ C))
          = ∑ C ∈ U.powersetCard 1,
              (-1 : Rat) ^ ell * lift ell h ((B ∪ C)ᶜ) := by
            apply Finset.sum_congr rfl
            intro C _
            have hComp :=
              lift_compl_eq_sign_lift_of_lowerShadowZero (E := E)
                (ell := ell) (h := h) hh (B ∪ C)
            calc
              lift ell h (B ∪ C)
                  = ((-1 : Rat) ^ ell * (-1 : Rat) ^ ell) *
                      lift ell h (B ∪ C) := by
                    rw [neg_one_pow_mul_self_rat ell]
                    simp
              _ = (-1 : Rat) ^ ell *
                    (((-1 : Rat) ^ ell) * lift ell h (B ∪ C)) := by
                    ring
              _ = (-1 : Rat) ^ ell * lift ell h ((B ∪ C)ᶜ) := by
                    rw [hComp]
      _ = ∑ C ∈ U.powersetCard 1,
              (-1 : Rat) ^ ell * lift ell h (U \ C) := by
            apply Finset.sum_congr rfl
            intro C _
            rw [compl_union_eq_compl_sdiff (E := E) B C]
      _ = (-1 : Rat) ^ ell *
            (∑ C ∈ U.powersetCard 1, lift ell h (U \ C)) := by
            rw [← Finset.mul_sum]
  rw [hToSdiff]
  rw [sum_lift_over_singleton_compl_sdiff_eq_pred_powerset
    (E := E) (ell := ell) h U hCompPos]
  rw [sum_lift_over_powersetCard_eq_choose_mul_lift
    (E := E) (ell := ell) (b := U.card - 1) hEllCompPred h U]
  have hChoose :
      Nat.choose (U.card - ell) (U.card - 1 - ell) = U.card - ell :=
    choose_sub_pred_eq_sub (u := U.card) (ell := ell) hCompPos hEllCompPred
  rw [hChoose]
  rw [show U = Bᶜ by rfl]
  rw [lift_compl_eq_sign_lift_of_lowerShadowZero (E := E)
    (ell := ell) (h := h) hh B]
  calc
    (-1 : Rat) ^ ell *
        (((Bᶜ.card - ell : Nat) : Rat) *
          (((-1 : Rat) ^ ell) * lift ell h B))
        = ((Bᶜ.card - ell : Nat) : Rat) *
            ((((-1 : Rat) ^ ell) * ((-1 : Rat) ^ ell)) *
              lift ell h B) := by
          ring
    _ = ((Bᶜ.card - ell : Nat) : Rat) * lift ell h B := by
          rw [neg_one_pow_mul_self_rat ell]
          ring

/-- Two consecutive Johnson lifts collapse to a single lift, with the expected
unnormalized multiplicity.  On a `(k + 1)`-set, every degree-`ell` subset is
contained in exactly `k + 1 - ell` intermediate `k`-sets. -/
theorem liftToSliceLinear_liftToSliceLinear_succ_eq_scalar {ell k : Nat}
    (hEllK : ell ≤ k) (h : Slice E ell → Rat) (A : Slice E (k + 1)) :
    liftToSliceLinear (E := E) k (k + 1)
        (liftToSliceLinear (E := E) ell k h) A =
      ((k + 1 - ell : Nat) : Rat) *
        liftToSliceLinear (E := E) ell (k + 1) h A := by
  classical
  rw [liftToSliceLinear_apply, liftToSliceLinear_apply]
  have hPow :=
    sum_lift_over_powersetCard_eq_choose_mul_lift
      (E := E) (ell := ell) (b := k) hEllK h A.1
  have hLiftAsPow :
      lift k (liftToSliceLinear (E := E) ell k h) A.1 =
        ∑ B ∈ A.1.powersetCard k, lift ell h B := by
    let S : Finset (Finset E) := A.1.powersetCard k
    have hSubtypeToFinset :
        (∑ B : {B : Finset E // B ∈ S}, lift ell h B.1) =
          ∑ B ∈ A.1.powersetCard k, lift ell h B := by
      rw [Finset.univ_eq_attach S]
      change (∑ B ∈ S.attach, lift ell h B.1) =
        ∑ B ∈ A.1.powersetCard k, lift ell h B
      simpa [S] using
        (Finset.sum_attach S (fun B => lift ell h B))
    rw [lift_eq_powersetMemSubtype_sum]
    let e :
        {B : Finset E // B ∈ A.1.powerset ∧ B.card = k} ≃
          {B : Finset E // B ∈ S} :=
      Equiv.subtypeEquivRight (fun B => by
        simp [S, Finset.mem_powersetCard])
    calc
      (∑ B : {B : Finset E // B ∈ A.1.powerset ∧ B.card = k},
          liftToSliceLinear (E := E) ell k h ⟨B.1, B.2.2⟩)
          = ∑ B : {B : Finset E // B ∈ S}, lift ell h B.1 := by
            exact Fintype.sum_equiv e
              (fun B : {B : Finset E // B ∈ A.1.powerset ∧ B.card = k} =>
                liftToSliceLinear (E := E) ell k h ⟨B.1, B.2.2⟩)
              (fun B : {B : Finset E // B ∈ S} => lift ell h B.1)
              (by
                intro B
                simp [e, liftToSliceLinear_apply])
      _ = ∑ B ∈ A.1.powersetCard k, lift ell h B := hSubtypeToFinset
  have hChoose :
      Nat.choose (A.1.card - ell) (k - ell) = k + 1 - ell := by
    rw [A.2]
    exact choose_sub_pred_eq_sub (u := k + 1) (ell := ell) (by omega) hEllK
  calc
    lift k (liftToSliceLinear (E := E) ell k h) A.1
        = ∑ B ∈ A.1.powersetCard k, lift ell h B := hLiftAsPow
    _ = (Nat.choose (A.1.card - ell) (k - ell) : Rat) *
          lift ell h A.1 := hPow
    _ = ((k + 1 - ell : Nat) : Rat) * lift ell h A.1 := by
          rw [hChoose]

theorem sum_lift_over_downUp_eq_scalar_mul_lift {ell k : Nat}
    (hk0 : 0 < k) (hEllK : ell ≤ k) (hEllComp : ell ≤ Fintype.card E - k)
    {h : Slice E ell → Rat} (hh : LowerShadowZero (E := E) ell h)
    (A : Finset E) (hAcard : A.card = k) :
    (∑ B ∈ A.powersetCard (k - 1),
        ∑ C ∈ Bᶜ.powersetCard 1, lift ell h (B ∪ C)) =
      ((k - ell : Nat) : Rat) *
        (((Fintype.card E - k + 1 - ell : Nat) : Rat) * lift ell h A) := by
  have hInner :
      ∀ B ∈ A.powersetCard (k - 1),
        (∑ C ∈ Bᶜ.powersetCard 1, lift ell h (B ∪ C)) =
          ((Fintype.card E - k + 1 - ell : Nat) : Rat) * lift ell h B := by
    intro B hB
    have hA_le_univ : A.card ≤ Fintype.card E := by
      have hAuniv : A ⊆ (Finset.univ : Finset E) := by intro x _; simp
      simpa [Finset.card_univ] using Finset.card_le_card hAuniv
    have hk_le_card : k ≤ Fintype.card E := by
      rw [← hAcard]
      exact hA_le_univ
    have hBcard : B.card = k - 1 := (Finset.mem_powersetCard.mp hB).2
    have hBcardCompl : Bᶜ.card = Fintype.card E - k + 1 := by
      rw [Finset.card_compl, hBcard]
      omega
    have hCompPos : 0 < Bᶜ.card := by
      rw [hBcardCompl]
      omega
    have hEllCompPred : ell ≤ Bᶜ.card - 1 := by
      rw [hBcardCompl]
      omega
    rw [sum_lift_over_onePointExtensions_eq_sub_mul_lift
      (E := E) (ell := ell) (h := h) hh B hCompPos hEllCompPred]
    rw [hBcardCompl]
  calc
    (∑ B ∈ A.powersetCard (k - 1),
        ∑ C ∈ Bᶜ.powersetCard 1, lift ell h (B ∪ C))
        = ∑ B ∈ A.powersetCard (k - 1),
            ((Fintype.card E - k + 1 - ell : Nat) : Rat) * lift ell h B := by
          apply Finset.sum_congr rfl
          intro B hB
          exact hInner B hB
    _ = ((Fintype.card E - k + 1 - ell : Nat) : Rat) *
          (∑ B ∈ A.powersetCard (k - 1), lift ell h B) := by
          rw [← Finset.mul_sum]
    _ = ((Fintype.card E - k + 1 - ell : Nat) : Rat) *
          (((k - ell : Nat) : Rat) * lift ell h A) := by
          rw [sum_lift_over_powersetCard_pred_eq_sub_mul_lift
            (E := E) (ell := ell) (k := k) hk0 hEllK h A hAcard]
    _ = ((k - ell : Nat) : Rat) *
          (((Fintype.card E - k + 1 - ell : Nat) : Rat) * lift ell h A) := by
          ring

theorem sliceUnorderedExchangeLiftSum_eq_scalar_mul_lift
    {ell k : Nat} (hk0 : 0 < k) (hkE : k < Fintype.card E)
    (hEllK : ell ≤ k) (hEllComp : ell ≤ Fintype.card E - k)
    {h : Slice E ell → Rat} (hh : LowerShadowZero (E := E) ell h)
    (L : Slice E k) :
    sliceUnorderedExchangeLiftSum (E := E) ell h L =
      ((((Fintype.card E - k + 1 - ell : Nat) : Rat) *
          ((k - ell : Nat) : Rat)) - (k : Rat)) *
        lift ell h L.1 := by
  classical
  let coeff : Rat := ((Fintype.card E - k + 1 - ell : Nat) : Rat)
  have hInner :
      ∀ x ∈ L.1,
        (∑ y ∈ L.1ᶜ, lift ell h (insert y (L.1.erase x))) =
          coeff * lift ell h (L.1.erase x) - lift ell h L.1 := by
    intro x hx
    have hBcard : (L.1.erase x).card = k - 1 := by
      rw [Finset.card_erase_of_mem hx, L.2]
    have hBcardCompl : (L.1.erase x)ᶜ.card = Fintype.card E - k + 1 := by
      rw [Finset.card_compl, hBcard]
      omega
    have hCompPos : 0 < (L.1.erase x)ᶜ.card := by
      rw [hBcardCompl]
      omega
    have hEllCompPred : ell ≤ (L.1.erase x)ᶜ.card - 1 := by
      rw [hBcardCompl]
      omega
    have hOne :=
      sum_lift_over_onePointExtensions_eq_sub_mul_lift
        (E := E) (ell := ell) (h := h) hh
        (L.1.erase x) hCompPos hEllCompPred
    rw [hBcardCompl] at hOne
    have hOneElem :
        (∑ z ∈ (L.1.erase x)ᶜ,
            lift ell h ((L.1.erase x) ∪ {z})) =
          coeff * lift ell h (L.1.erase x) := by
      rw [← sum_powersetCard_one_eq_sum_singleton
        (E := E) (U := (L.1.erase x)ᶜ)
        (F := fun C => lift ell h ((L.1.erase x) ∪ C))]
      exact hOne
    rw [compl_erase_eq_insert_compl (E := E) L.1 x] at hOneElem
    have hxNotComp : x ∉ L.1ᶜ := by
      simpa using hx
    rw [Finset.sum_insert hxNotComp] at hOneElem
    have hEraseUnion : L.1.erase x ∪ {x} = L.1 :=
      erase_union_singleton_eq_self_of_mem (E := E) L.1 hx
    have hOneElem' :
        lift ell h L.1 +
            (∑ y ∈ L.1ᶜ, lift ell h (insert y (L.1.erase x))) =
          coeff * lift ell h (L.1.erase x) := by
      calc
        lift ell h L.1 +
            (∑ y ∈ L.1ᶜ, lift ell h (insert y (L.1.erase x)))
            = lift ell h L.1 +
                (∑ y ∈ L.1ᶜ, lift ell h (L.1.erase x ∪ {y})) := by
              congr 1
              apply Finset.sum_congr rfl
              intro y _
              have hSet : L.1.erase x ∪ {y} = insert y (L.1.erase x) := by
                ext z
                by_cases hzy : z = y
                · subst z
                  simp
                · simp [hzy]
              rw [hSet]
        _ = coeff * lift ell h (L.1.erase x) := by
              simpa [hEraseUnion] using hOneElem
    linarith
  unfold sliceUnorderedExchangeLiftSum
  change
    (∑ p ∈ L.1 ×ˢ L.1ᶜ,
        lift ell h (insert p.2 (L.1.erase p.1))) =
      ((((Fintype.card E - k + 1 - ell : Nat) : Rat) *
          ((k - ell : Nat) : Rat)) - (k : Rat)) *
        lift ell h L.1
  rw [Finset.sum_product]
  calc
    (∑ x ∈ L.1, ∑ y ∈ L.1ᶜ,
        lift ell h (insert y (L.1.erase x)))
        = ∑ x ∈ L.1,
            (coeff * lift ell h (L.1.erase x) - lift ell h L.1) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hInner x hx
    _ = coeff * (∑ x ∈ L.1, lift ell h (L.1.erase x)) -
          (L.1.card : Rat) * lift ell h L.1 := by
          rw [Finset.sum_sub_distrib]
          rw [← Finset.mul_sum]
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = coeff *
          (∑ B ∈ L.1.powersetCard (k - 1), lift ell h B) -
          (k : Rat) * lift ell h L.1 := by
          rw [sum_lift_over_erase_eq_sum_powersetCard_pred
            (E := E) (ell := ell) (k := k) hk0 h L.1 L.2]
          rw [L.2]
    _ = coeff * (((k - ell : Nat) : Rat) * lift ell h L.1) -
          (k : Rat) * lift ell h L.1 := by
          rw [sum_lift_over_powersetCard_pred_eq_sub_mul_lift
            (E := E) (ell := ell) (k := k) hk0 hEllK h L.1 L.2]
    _ = (coeff * ((k - ell : Nat) : Rat) - (k : Rat)) *
          lift ell h L.1 := by
          ring
    _ = ((((Fintype.card E - k + 1 - ell : Nat) : Rat) *
          ((k - ell : Nat) : Rat)) - (k : Rat)) *
        lift ell h L.1 := by
          rfl

/-- The standard Johnson moving-walk eigenvalue on degree-`r` harmonics in the
`k`-slice of an `n`-point ground set. -/
noncomputable def johnsonMovingHarmonicEigenvalue (n k r : Nat) : Rat :=
  1 - ((r : Rat) * ((n : Rat) + 1 - (r : Rat))) /
    ((k : Rat) * ((n : Rat) - (k : Rat)))

theorem johnsonDegreeQuadratic_lt_of_lt_of_sum_le
    {n r s : Nat} (hrs : r < s) (hsum : r + s ≤ n) :
    (r : Rat) * ((n : Rat) + 1 - (r : Rat)) <
      (s : Rat) * ((n : Rat) + 1 - (s : Rat)) := by
  have hdiff : 0 < (s : Rat) - (r : Rat) := by
    exact sub_pos.mpr (by exact_mod_cast hrs)
  have hsumLt : (r + s : Nat) < n + 1 := Nat.lt_succ_of_le hsum
  have hsumRat : (r : Rat) + (s : Rat) < (n : Rat) + 1 := by
    have h : ((r + s : Nat) : Rat) < ((n + 1 : Nat) : Rat) := by
      exact_mod_cast hsumLt
    simpa [Nat.cast_add] using h
  have hsecond : 0 < (n : Rat) + 1 - ((r : Rat) + (s : Rat)) := by
    linarith
  have hprod :
      0 <
        ((s : Rat) - (r : Rat)) *
          ((n : Rat) + 1 - ((r : Rat) + (s : Rat))) :=
    mul_pos hdiff hsecond
  have hdiffEq :
      (s : Rat) * ((n : Rat) + 1 - (s : Rat)) -
          (r : Rat) * ((n : Rat) + 1 - (r : Rat)) =
        ((s : Rat) - (r : Rat)) *
          ((n : Rat) + 1 - ((r : Rat) + (s : Rat))) := by
    ring
  nlinarith

theorem johnsonMovingHarmonicEigenvalue_ne_of_degree_ne_of_supported
    {n k r s : Nat} (hk0 : 0 < k) (hkn : k < n)
    (hrk : r ≤ k) (_hrcomp : r ≤ n - k)
    (_hsk : s ≤ k) (hscomp : s ≤ n - k)
    (hrs : r ≠ s) :
    johnsonMovingHarmonicEigenvalue n k r ≠
      johnsonMovingHarmonicEigenvalue n k s := by
  have hkRatPos : 0 < (k : Rat) := by exact_mod_cast hk0
  have hknRat : (k : Rat) < (n : Rat) := by exact_mod_cast hkn
  have hdenPos :
      0 < (k : Rat) * ((n : Rat) - (k : Rat)) :=
    mul_pos hkRatPos (sub_pos.mpr hknRat)
  rcases lt_or_gt_of_ne hrs with hrsLt | hsrLt
  · have hsum : r + s ≤ n := by omega
    have hq :=
      johnsonDegreeQuadratic_lt_of_lt_of_sum_le
        (n := n) (r := r) (s := s) hrsLt hsum
    have hdiv :
        ((r : Rat) * ((n : Rat) + 1 - (r : Rat))) /
            ((k : Rat) * ((n : Rat) - (k : Rat))) <
          ((s : Rat) * ((n : Rat) + 1 - (s : Rat))) /
            ((k : Rat) * ((n : Rat) - (k : Rat))) :=
      div_lt_div_of_pos_right hq hdenPos
    have hLam :
        johnsonMovingHarmonicEigenvalue n k s <
          johnsonMovingHarmonicEigenvalue n k r := by
      unfold johnsonMovingHarmonicEigenvalue
      linarith
    exact ne_of_gt hLam
  · have hsum : s + r ≤ n := by omega
    have hq :=
      johnsonDegreeQuadratic_lt_of_lt_of_sum_le
        (n := n) (r := s) (s := r) hsrLt hsum
    have hdiv :
        ((s : Rat) * ((n : Rat) + 1 - (s : Rat))) /
            ((k : Rat) * ((n : Rat) - (k : Rat))) <
          ((r : Rat) * ((n : Rat) + 1 - (r : Rat))) /
            ((k : Rat) * ((n : Rat) - (k : Rat))) :=
      div_lt_div_of_pos_right hq hdenPos
    have hLam :
        johnsonMovingHarmonicEigenvalue n k r <
          johnsonMovingHarmonicEigenvalue n k s := by
      unfold johnsonMovingHarmonicEigenvalue
      linarith
    exact ne_of_lt hLam

theorem sliceCrossingOrderedDistinctSwapOperator_liftToSliceLinear_apply
    {ell k : Nat} (hk0 : 0 < k) (hkE : k < Fintype.card E)
    (hEllK : ell ≤ k) (hEllComp : ell ≤ Fintype.card E - k)
    {h : Slice E ell → Rat} (hh : LowerShadowZero (E := E) ell h)
    (L : Slice E k) :
    sliceCrossingOrderedDistinctSwapOperator (E := E) k
        (liftToSliceLinear (E := E) ell k h) L =
      johnsonMovingHarmonicEigenvalue (Fintype.card E) k ell *
        liftToSliceLinear (E := E) ell k h L := by
  classical
  unfold sliceCrossingOrderedDistinctSwapOperator
  rw [orderedCrossingLiftSum_eq_two_mul_unorderedExchangeLiftSum
    (E := E) h L]
  rw [sliceUnorderedExchangeLiftSum_eq_scalar_mul_lift
    (E := E) (ell := ell) (k := k) hk0 hkE hEllK hEllComp
    (h := h) hh L]
  rw [liftToSliceLinear_apply]
  unfold johnsonMovingHarmonicEigenvalue
  have hkRatPos : 0 < (k : Rat) := by exact_mod_cast hk0
  have hkERat : (k : Rat) < (Fintype.card E : Rat) := by exact_mod_cast hkE
  have hkRatNe : (k : Rat) ≠ 0 := ne_of_gt hkRatPos
  have hDiffPos : 0 < (Fintype.card E : Rat) - (k : Rat) :=
    sub_pos.mpr hkERat
  have hDiffNe : (Fintype.card E : Rat) - (k : Rat) ≠ 0 :=
    ne_of_gt hDiffPos
  have hDenNe :
      (k : Rat) * ((Fintype.card E : Rat) - (k : Rat)) ≠ 0 :=
    mul_ne_zero hkRatNe hDiffNe
  have hDenTwoNe :
      (2 : Rat) * (k : Rat) *
          ((Fintype.card E : Rat) - (k : Rat)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hkRatNe) hDiffNe
  have hCastDen :
      (((2 * k * (Fintype.card E - k) : Nat) : Rat)) =
        (2 : Rat) * (k : Rat) *
          ((Fintype.card E : Rat) - (k : Rat)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hkE)]
    ring
  have hCastK :
      ((k - ell : Nat) : Rat) = (k : Rat) - (ell : Rat) := by
    exact Nat.cast_sub hEllK
  have hCastCoeff :
      ((Fintype.card E - k + 1 - ell : Nat) : Rat) =
        (Fintype.card E : Rat) - (k : Rat) + 1 - (ell : Rat) := by
    have hEllLe : ell ≤ Fintype.card E - k + 1 := by omega
    rw [Nat.cast_sub hEllLe]
    rw [Nat.cast_add]
    rw [Nat.cast_sub (le_of_lt hkE)]
    ring
  rw [hCastDen, hCastK, hCastCoeff]
  field_simp [hDenTwoNe, hDenNe, hkRatNe, hDiffNe]
  ring

/-- Average of a function over the `b`-subsets of `U`. Lean's total division
gives the zero-denominator convention automatically. -/
noncomputable def powersetCardAverage (b : Nat) (U : Finset E)
    (F : Finset E → Rat) : Rat :=
  (∑ B ∈ U.powersetCard b, F B) / (Nat.choose U.card b : Rat)

section ProductAverage

variable {P Q : Type*}

/-- Average over independent choices of an `a`-subset of `UP` and a `b`-subset
of `UQ`. -/
noncomputable def productPowersetCardAverage (a b : Nat)
    (UP : Finset P) (UQ : Finset Q) (F : Finset P → Finset Q → Rat) : Rat :=
  (∑ A ∈ UP.powersetCard a, ∑ B ∈ UQ.powersetCard b, F A B) /
    ((Nat.choose UP.card a : Rat) * (Nat.choose UQ.card b : Rat))

theorem productPowersetCardAverage_mul {a b : Nat}
    {UP : Finset P} {UQ : Finset Q} (hA : a ≤ UP.card) (hB : b ≤ UQ.card)
    (f : Finset P → Rat) (g : Finset Q → Rat) :
    productPowersetCardAverage (P := P) (Q := Q) a b UP UQ
        (fun A B => f A * g B) =
      powersetCardAverage (E := P) a UP f *
        powersetCardAverage (E := Q) b UQ g := by
  unfold productPowersetCardAverage powersetCardAverage
  have hSum :
      (∑ A ∈ UP.powersetCard a, ∑ B ∈ UQ.powersetCard b, f A * g B) =
        (∑ A ∈ UP.powersetCard a, f A) *
          (∑ B ∈ UQ.powersetCard b, g B) := by
    calc
      (∑ A ∈ UP.powersetCard a, ∑ B ∈ UQ.powersetCard b, f A * g B)
          = ∑ A ∈ UP.powersetCard a,
              f A * (∑ B ∈ UQ.powersetCard b, g B) := by
              apply Finset.sum_congr rfl
              intro A _
              rw [Finset.mul_sum]
      _ = (∑ A ∈ UP.powersetCard a, f A) *
            (∑ B ∈ UQ.powersetCard b, g B) := by
              rw [Finset.sum_mul]
  rw [hSum]
  have hChooseA : (Nat.choose UP.card a : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero hA)
  have hChooseB : (Nat.choose UQ.card b : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero hB)
  field_simp [hChooseA, hChooseB]

theorem completionWeight_mul_productPowersetCardAverage_eq_sum {a b : Nat}
    {UP : Finset P} {UQ : Finset Q}
    (hA : a ≤ UP.card) (hB : b ≤ UQ.card)
    (F : Finset P → Finset Q → Rat) :
    ((Nat.choose UP.card a : Rat) * (Nat.choose UQ.card b : Rat)) *
        productPowersetCardAverage (P := P) (Q := Q) a b UP UQ F =
      ∑ A ∈ UP.powersetCard a, ∑ B ∈ UQ.powersetCard b, F A B := by
  unfold productPowersetCardAverage
  have hChooseA : (Nat.choose UP.card a : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero hA)
  have hChooseB : (Nat.choose UQ.card b : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero hB)
  field_simp [hChooseA, hChooseB]

theorem completionWeight_mul_productPowersetCardAverage_eq_sum_all {a b : Nat}
    {UP : Finset P} {UQ : Finset Q}
    (F : Finset P → Finset Q → Rat) :
    ((Nat.choose UP.card a : Rat) * (Nat.choose UQ.card b : Rat)) *
        productPowersetCardAverage (P := P) (Q := Q) a b UP UQ F =
      ∑ A ∈ UP.powersetCard a, ∑ B ∈ UQ.powersetCard b, F A B := by
  by_cases hA : a ≤ UP.card
  · by_cases hB : b ≤ UQ.card
    · exact completionWeight_mul_productPowersetCardAverage_eq_sum
        (P := P) (Q := Q) (a := a) (b := b)
        (UP := UP) (UQ := UQ) hA hB F
    · have hBlt : UQ.card < b := Nat.lt_of_not_ge hB
      have hChooseB : (Nat.choose UQ.card b : Rat) = 0 := by
        exact_mod_cast Nat.choose_eq_zero_of_lt hBlt
      have hPowB : UQ.powersetCard b = ∅ := by
        exact (Finset.powersetCard_eq_empty).mpr hBlt
      simp [productPowersetCardAverage, hChooseB, hPowB]
  · have hAlt : UP.card < a := Nat.lt_of_not_ge hA
    have hChooseA : (Nat.choose UP.card a : Rat) = 0 := by
      exact_mod_cast Nat.choose_eq_zero_of_lt hAlt
    have hPowA : UP.powersetCard a = ∅ := by
      exact (Finset.powersetCard_eq_empty).mpr hAlt
    simp [productPowersetCardAverage, hChooseA, hPowA]

end ProductAverage

theorem choose_ratio_eq_descFactorial_ratio {N b ell : Nat}
    (hEllB : ell ≤ b) (hB : b ≤ N) :
    ((Nat.choose (N - ell) (b - ell) : Rat) / (Nat.choose N b : Rat)) =
      ((b.descFactorial ell : Rat) / (N.descFactorial ell : Rat)) := by
  have hEllN : ell ≤ N := hEllB.trans hB
  have hChooseRat :
      (Nat.choose N b : Rat) * (Nat.choose b ell : Rat) =
        (Nat.choose N ell : Rat) * (Nat.choose (N - ell) (b - ell) : Rat) := by
    exact_mod_cast (Nat.choose_mul (n := N) (k := b) (s := ell) hEllB)
  have hDescB :
      (b.descFactorial ell : Rat) =
        (Nat.factorial ell : Rat) * (Nat.choose b ell : Rat) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose b ell)
  have hDescN :
      (N.descFactorial ell : Rat) =
        (Nat.factorial ell : Rat) * (Nat.choose N ell : Rat) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N ell)
  have hChooseNb : (Nat.choose N b : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero hB)
  have hChooseNell : (Nat.choose N ell : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_ne_zero hEllN)
  have hFact : (Nat.factorial ell : Rat) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero ell)
  rw [hDescB, hDescN]
  field_simp [hChooseNb, hChooseNell, hFact]
  ring_nf at hChooseRat ⊢
  exact hChooseRat.symm

theorem powersetCardAverage_lift_compl_eq_choose_ratio_sign_lift {ell b : Nat}
    (hEllB : ell ≤ b) {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h) (A : Finset E) :
    powersetCardAverage (E := E) b Aᶜ (fun B => lift ell h B) =
      ((Nat.choose (Aᶜ.card - ell) (b - ell) : Rat) /
          (Nat.choose Aᶜ.card b : Rat)) *
        ((-1 : Rat) ^ ell * lift ell h A) := by
  unfold powersetCardAverage
  rw [sum_lift_over_compl_powersetCard_eq_choose_sign_lift (E := E)
    (ell := ell) (b := b) hEllB (h := h) hh A]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem powersetCardAverage_lift_compl_eq_descFactorial_ratio_sign_lift
    {ell b : Nat} (hEllB : ell ≤ b) {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h) (A : Finset E)
    (hB : b ≤ Aᶜ.card) :
    powersetCardAverage (E := E) b Aᶜ (fun B => lift ell h B) =
      ((b.descFactorial ell : Rat) / (Aᶜ.card.descFactorial ell : Rat)) *
        ((-1 : Rat) ^ ell * lift ell h A) := by
  rw [powersetCardAverage_lift_compl_eq_choose_ratio_sign_lift (E := E)
    (ell := ell) (b := b) hEllB (h := h) hh A]
  rw [choose_ratio_eq_descFactorial_ratio (N := Aᶜ.card)
    (b := b) (ell := ell) hEllB hB]

section ProductAverageLift

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

theorem productPowersetCardAverage_lift_compl_eq_descFactorial_ratio
    {ell m a b : Nat} (hEllA : ell ≤ a) (hMB : m ≤ b)
    {h : Slice P ell → Rat} (hh : LowerShadowZero (E := P) ell h)
    {g : Slice Q m → Rat} (hg : LowerShadowZero (E := Q) m g)
    (A : Finset P) (B : Finset Q) (ha : a ≤ Aᶜ.card) (hb : b ≤ Bᶜ.card) :
    productPowersetCardAverage (P := P) (Q := Q) a b Aᶜ Bᶜ
        (fun A' B' => lift ell h A' * lift m g B') =
      (((a.descFactorial ell : Rat) / (Aᶜ.card.descFactorial ell : Rat)) *
          ((b.descFactorial m : Rat) / (Bᶜ.card.descFactorial m : Rat))) *
        (((-1 : Rat) ^ (ell + m)) * (lift ell h A * lift m g B)) := by
  rw [productPowersetCardAverage_mul (P := P) (Q := Q)
    (a := a) (b := b) (UP := Aᶜ) (UQ := Bᶜ) ha hb
    (fun A' => lift ell h A') (fun B' => lift m g B')]
  rw [powersetCardAverage_lift_compl_eq_descFactorial_ratio_sign_lift (E := P)
    (ell := ell) (b := a) hEllA (h := h) hh A ha]
  rw [powersetCardAverage_lift_compl_eq_descFactorial_ratio_sign_lift (E := Q)
    (ell := m) (b := b) hMB (h := g) hg B hb]
  rw [pow_add]
  ring

end ProductAverageLift

/-- Falling factorial with the recurrence used in the manuscript. -/
def fall : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * fall (n - 1) k

theorem fall_eq_descFactorial (n k : Nat) : fall n k = n.descFactorial k := by
  induction k generalizing n with
  | zero =>
      simp [fall, Nat.descFactorial_zero]
  | succ k ih =>
      cases n with
      | zero =>
          simp [fall]
      | succ n =>
          rw [fall, Nat.succ_sub_one]
          rw [Nat.succ_descFactorial_succ]
          rw [ih]

theorem fall_mono_left {k a b : Nat} (h : a ≤ b) :
    fall a k ≤ fall b k := by
  induction k generalizing a b with
  | zero =>
      simp [fall]
  | succ k ih =>
      simp [fall]
      exact Nat.mul_le_mul h (ih (Nat.pred_le_pred h))

theorem fall_superadd_pos {k x y : Nat} (hk : k ≠ 0) :
    fall x k + fall y k ≤ fall (x + y) k := by
  cases k with
  | zero =>
      contradiction
  | succ k =>
      simp [fall]
      let F := fall (x + y - 1) k
      have hx : fall (x - 1) k ≤ F := by
        exact fall_mono_left (Nat.sub_le_sub_right (Nat.le_add_right x y) 1)
      have hy : fall (y - 1) k ≤ F := by
        exact fall_mono_left (Nat.sub_le_sub_right (Nat.le_add_left y x) 1)
      calc
        x * fall (x - 1) k + y * fall (y - 1) k
            ≤ x * F + y * F := by
              exact Nat.add_le_add
                (Nat.mul_le_mul_left x hx)
                (Nat.mul_le_mul_left y hy)
        _ = (x + y) * F := by
              exact (Nat.add_mul x y F).symm

theorem diagonalProductLe (a b c d : Nat) :
    a * c + b * d ≤ (a + b) * (c + d) := by
  have h1 : a * c ≤ a * (c + d) := by
    exact Nat.mul_le_mul_left a (Nat.le_add_right c d)
  have h2 : b * d ≤ b * (c + d) := by
    exact Nat.mul_le_mul_left b (Nat.le_add_left d c)
  have h := Nat.add_le_add h1 h2
  simpa [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem fallingPairRowBound {x y u v ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0) :
    fall x ell * fall u m + fall y ell * fall v m
      ≤ fall (x + y) ell * fall (u + v) m := by
  by_cases hell : ell = 0
  · subst ell
    have hm : m ≠ 0 := by
      cases hNonScalar with
      | inl h => contradiction
      | inr h => exact h
    simpa [fall] using fall_superadd_pos (x := u) (y := v) hm
  · by_cases hm : m = 0
    · subst m
      simpa [fall, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        fall_superadd_pos (x := x) (y := y) hell
    ·
      let A := fall x ell
      let B := fall y ell
      let C := fall u m
      let D := fall v m
      have hDiag : A * C + B * D ≤ (A + B) * (C + D) :=
        diagonalProductLe A B C D
      have hEll : A + B ≤ fall (x + y) ell :=
        fall_superadd_pos (x := x) (y := y) hell
      have hM : C + D ≤ fall (u + v) m :=
        fall_superadd_pos (x := u) (y := v) hm
      exact Nat.le_trans hDiag (Nat.mul_le_mul hEll hM)

theorem descFactorial_pair_row_bound {x y u v ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0) :
    x.descFactorial ell * u.descFactorial m + y.descFactorial ell * v.descFactorial m
      ≤ (x + y).descFactorial ell * (u + v).descFactorial m := by
  simpa [← fall_eq_descFactorial] using
    (fallingPairRowBound (x := x) (y := y) (u := u) (v := v)
      (ell := ell) (m := m) hNonScalar)

theorem descFactorial_pair_row_bound_rat {x y u v ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0) :
    (x.descFactorial ell : Rat) * (u.descFactorial m : Rat) +
        (y.descFactorial ell : Rat) * (v.descFactorial m : Rat) ≤
      ((x + y).descFactorial ell : Rat) * ((u + v).descFactorial m : Rat) := by
  exact_mod_cast
    (descFactorial_pair_row_bound (x := x) (y := y) (u := u) (v := v)
      (ell := ell) (m := m) hNonScalar)

theorem descFactorial_pair_ratio_sum_le_one {x y u v ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hEll : ell ≤ x + y) (hM : m ≤ u + v) :
    ((x.descFactorial ell : Rat) / ((x + y).descFactorial ell : Rat)) *
        ((u.descFactorial m : Rat) / ((u + v).descFactorial m : Rat)) +
      ((y.descFactorial ell : Rat) / ((x + y).descFactorial ell : Rat)) *
        ((v.descFactorial m : Rat) / ((u + v).descFactorial m : Rat)) ≤ 1 := by
  have hBound :
      x.descFactorial ell * u.descFactorial m +
          y.descFactorial ell * v.descFactorial m ≤
        (x + y).descFactorial ell * (u + v).descFactorial m :=
    descFactorial_pair_row_bound (x := x) (y := y) (u := u) (v := v)
      (ell := ell) (m := m) hNonScalar
  have hBoundRat :
      ((x.descFactorial ell * u.descFactorial m +
          y.descFactorial ell * v.descFactorial m : Nat) : Rat) ≤
        (((x + y).descFactorial ell * (u + v).descFactorial m : Nat) : Rat) := by
    exact_mod_cast hBound
  have hEllPosNat : 0 < (x + y).descFactorial ell :=
    Nat.descFactorial_pos.mpr hEll
  have hMPosNat : 0 < (u + v).descFactorial m :=
    Nat.descFactorial_pos.mpr hM
  have hEllPos : 0 < (((x + y).descFactorial ell : Nat) : Rat) := by
    exact_mod_cast hEllPosNat
  have hMPos : 0 < (((u + v).descFactorial m : Nat) : Rat) := by
    exact_mod_cast hMPosNat
  have hDenPos :
      0 < (((x + y).descFactorial ell : Nat) : Rat) *
        (((u + v).descFactorial m : Nat) : Rat) :=
    mul_pos hEllPos hMPos
  calc
    ((x.descFactorial ell : Rat) / ((x + y).descFactorial ell : Rat)) *
        ((u.descFactorial m : Rat) / ((u + v).descFactorial m : Rat)) +
      ((y.descFactorial ell : Rat) / ((x + y).descFactorial ell : Rat)) *
        ((v.descFactorial m : Rat) / ((u + v).descFactorial m : Rat))
        = ((x.descFactorial ell * u.descFactorial m +
              y.descFactorial ell * v.descFactorial m : Nat) : Rat) /
            (((x + y).descFactorial ell * (u + v).descFactorial m : Nat) : Rat) := by
          field_simp [ne_of_gt hEllPos, ne_of_gt hMPos]
          norm_num [Nat.cast_mul, Nat.cast_add]
          ring
    _ ≤ 1 := by
          rw [div_le_iff₀]
          · simpa using hBoundRat
          · simpa using hDenPos

/-- The pointwise two-row ratio appearing in Section 5.3.2 coefficient-matrix step. -/
noncomputable def twoRowDescRatio (x y u v ell m : Nat) : Rat :=
  ((x.descFactorial ell : Rat) / ((x + y).descFactorial ell : Rat)) *
      ((u.descFactorial m : Rat) / ((u + v).descFactorial m : Rat)) +
    ((y.descFactorial ell : Rat) / ((x + y).descFactorial ell : Rat)) *
      ((v.descFactorial m : Rat) / ((u + v).descFactorial m : Rat))

theorem twoRowDescRatio_le_one {x y u v ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hEll : ell ≤ x + y) (hM : m ≤ u + v) :
    twoRowDescRatio x y u v ell m ≤ 1 := by
  simpa [twoRowDescRatio] using
    descFactorial_pair_ratio_sum_le_one (x := x) (y := y) (u := u) (v := v)
      (ell := ell) (m := m) hNonScalar hEll hM

theorem weighted_sum_le_one_of_nonneg_of_le_one {ι : Type*} {S : Finset ι}
    (w r : ι → Rat)
    (hw : ∀ a ∈ S, 0 ≤ w a) (hr : ∀ a ∈ S, r a ≤ 1)
    (hwsum : (∑ a ∈ S, w a) ≤ 1) :
    (∑ a ∈ S, w a * r a) ≤ 1 := by
  calc
    (∑ a ∈ S, w a * r a) ≤ ∑ a ∈ S, w a := by
      apply Finset.sum_le_sum
      intro a ha
      simpa using mul_le_mul_of_nonneg_left (hr a ha) (hw a ha)
    _ ≤ 1 := hwsum

theorem weighted_twoRowDescRatio_sum_le_one {ι : Type*} {S : Finset ι}
    (w : ι → Rat) (x y u v : ι → Nat) {ell m : Nat}
    (hw : ∀ a ∈ S, 0 ≤ w a) (hwsum : (∑ a ∈ S, w a) ≤ 1)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hEll : ∀ a ∈ S, ell ≤ x a + y a)
    (hM : ∀ a ∈ S, m ≤ u a + v a) :
    (∑ a ∈ S, w a * twoRowDescRatio (x a) (y a) (u a) (v a) ell m) ≤ 1 :=
  weighted_sum_le_one_of_nonneg_of_le_one w
    (fun a => twoRowDescRatio (x a) (y a) (u a) (v a) ell m)
    hw
    (fun a ha => twoRowDescRatio_le_one (x := x a) (y := y a)
      (u := u a) (v := v a) (ell := ell) (m := m)
      hNonScalar (hEll a ha) (hM a ha))
    hwsum


end KTV.Johnson
