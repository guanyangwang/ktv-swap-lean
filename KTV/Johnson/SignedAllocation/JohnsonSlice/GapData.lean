import KTV.Johnson.SignedAllocation.ProjectionResolution

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- Remaining Johnson-slice input for the final Section 3 fiber assembly,
stated uniformly over active subsets of an ambient finite column set. -/
structure ActiveSliceJohnsonGapData
    (E : Type*) [Fintype E] [DecidableEq E] (colCount : Nat) where
  col_pair_pos : 0 < (colCount.choose 2 : Rat)
  active_slice_gap :
    ∀ A : Finset E, ∀ k : Nat,
      OperatorSpectralGapAtLeast
        (Ω := Slice {x : E // x ∈ A} k)
        (activeSliceOrderedDistinctSwapOperator A k)
        ((1 : Rat) / (colCount.choose 2 : Rat))

/-- It is enough to prove the active-slice Johnson gap in the genuine interior
case `0 < k < |A|`; the empty/full/overfull slices are subsingletons, hence
their Poincare inequality is automatic. -/
structure ActiveSliceJohnsonInteriorGapData
    (E : Type*) [Fintype E] [DecidableEq E] (colCount : Nat) where
  col_pair_pos : 0 < (colCount.choose 2 : Rat)
  interior_active_slice_gap :
    ∀ A : Finset E, ∀ k : Nat,
      0 < k → k < A.card →
        OperatorSpectralGapAtLeast
          (Ω := Slice {x : E // x ∈ A} k)
          (activeSliceOrderedDistinctSwapOperator A k)
          ((1 : Rat) / (colCount.choose 2 : Rat))

noncomputable def ActiveSliceJohnsonInteriorGapData.toGapData
    (E : Type*) [Fintype E] [DecidableEq E] (colCount : Nat)
    (J : ActiveSliceJohnsonInteriorGapData E colCount) :
    ActiveSliceJohnsonGapData E colCount where
  col_pair_pos := J.col_pair_pos
  active_slice_gap := by
    intro A k
    by_cases hInt : 0 < k ∧ k < A.card
    · exact J.interior_active_slice_gap A k hInt.1 hInt.2
    · letI : Subsingleton (Slice {x : E // x ∈ A} k) :=
        subsingleton_activeSlice_of_not_interior (E := E) A k hInt
      exact operatorSpectralGapAtLeast_of_subsingleton
        (Ω := Slice {x : E // x ∈ A} k)
        (activeSliceOrderedDistinctSwapOperator (E := E) A k)
        ((1 : Rat) / (colCount.choose 2 : Rat))

/-- The card-normalized active-slice Johnson input, using the actual ambient
column count. -/
structure ActiveSliceJohnsonCardGapData
    (E : Type*) [Fintype E] [DecidableEq E] where
  active_slice_gap :
    ∀ A : Finset E, ∀ k : Nat,
      OperatorSpectralGapAtLeast
        (Ω := Slice {x : E // x ∈ A} k)
        (activeSliceOrderedDistinctSwapOperator A k)
        ((1 : Rat) / ((Fintype.card E).choose 2 : Rat))

/-- Card-normalized active-slice Johnson input restricted to the genuine
interior case. -/
structure ActiveSliceJohnsonCardInteriorGapData
    (E : Type*) [Fintype E] [DecidableEq E] where
  interior_active_slice_gap :
    ∀ A : Finset E, ∀ k : Nat,
      0 < k → k < A.card →
        OperatorSpectralGapAtLeast
          (Ω := Slice {x : E // x ∈ A} k)
          (activeSliceOrderedDistinctSwapOperator A k)
          ((1 : Rat) / ((Fintype.card E).choose 2 : Rat))

noncomputable def ActiveSliceJohnsonCardInteriorGapData.toInteriorData
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (J : ActiveSliceJohnsonCardInteriorGapData E) :
    ActiveSliceJohnsonInteriorGapData E (Fintype.card E) where
  col_pair_pos := choose_two_pos_of_nonempty_orderedDistinctPair E
  interior_active_slice_gap := J.interior_active_slice_gap

noncomputable def ActiveSliceJohnsonCardInteriorGapData.toCardGapData
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (J : ActiveSliceJohnsonCardInteriorGapData E) :
    ActiveSliceJohnsonCardGapData E where
  active_slice_gap :=
    (ActiveSliceJohnsonInteriorGapData.toGapData E (Fintype.card E)
      (ActiveSliceJohnsonCardInteriorGapData.toInteriorData E J)).active_slice_gap

/-- Interior active-slice Johnson input in the standard active-walk form.  This
is sharper than directly assuming the lazy ordered-distinct active-slice gap:
one supplies the genuinely moving Johnson operator, its standard gap
`|A|/(k(|A|-k))`, and the exact Dirichlet scaling from the ambient
ordered-distinct proposal. -/
structure ActiveSliceJohnsonInteriorWalkData
    (E : Type*) [Fintype E] [DecidableEq E] (colCount : Nat) where
  col_pair_pos : 0 < (colCount.choose 2 : Rat)
  active_operator :
    ∀ A : Finset E, ∀ k : Nat,
      0 < k → k < A.card →
        (Slice {x : E // x ∈ A} k → Rat) →
          (Slice {x : E // x ∈ A} k → Rat)
  dirichlet_scaling :
    ∀ A : Finset E, ∀ k : Nat, ∀ hk0 : 0 < k, ∀ hkA : k < A.card,
      ∀ f : Slice {x : E // x ∈ A} k → Rat,
        finiteOperatorDirichlet
            (activeSliceOrderedDistinctSwapOperator (E := E) A k) f =
          (((k : Rat) * ((A.card : Rat) - (k : Rat))) /
              (colCount.choose 2 : Rat)) *
            finiteOperatorDirichlet (active_operator A k hk0 hkA) f
  active_gap :
    ∀ A : Finset E, ∀ k : Nat, ∀ hk0 : 0 < k, ∀ hkA : k < A.card,
      OperatorSpectralGapAtLeast
        (Ω := Slice {x : E // x ∈ A} k)
        (active_operator A k hk0 hkA)
        ((A.card : Rat) /
          ((k : Rat) * ((A.card : Rat) - (k : Rat))))

/-- The active-walk formulation implies the interior active-slice gap required
by the final Section 5.3/5.4 harmonic-sector assembly. -/
noncomputable def ActiveSliceJohnsonInteriorWalkData.toInteriorGapData
    (E : Type*) [Fintype E] [DecidableEq E] (colCount : Nat)
    (W : ActiveSliceJohnsonInteriorWalkData E colCount) :
    ActiveSliceJohnsonInteriorGapData E colCount where
  col_pair_pos := W.col_pair_pos
  interior_active_slice_gap := by
    intro A k hk0 hkA
    have hkRatPos : 0 < (k : Rat) := by exact_mod_cast hk0
    have hkARat : (k : Rat) < (A.card : Rat) := by exact_mod_cast hkA
    have hDiffPos : 0 < (A.card : Rat) - (k : Rat) := by linarith
    have hDen :
        (k : Rat) * ((A.card : Rat) - (k : Rat)) ≠ 0 := by
      exact mul_ne_zero (ne_of_gt hkRatPos) (ne_of_gt hDiffPos)
    have hApos : 0 < A.card := lt_trans hk0 hkA
    have hAone : (1 : Rat) ≤ (A.card : Rat) := by
      exact_mod_cast (Nat.succ_le_of_lt hApos)
    have hScaleNonneg :
        0 ≤
          ((k : Rat) * ((A.card : Rat) - (k : Rat))) /
            (colCount.choose 2 : Rat) := by
      exact div_nonneg
        (mul_nonneg (le_of_lt hkRatPos) (le_of_lt hDiffPos))
        (le_of_lt W.col_pair_pos)
    exact
      (LocalJohnsonActiveWalkData.ofJohnsonParameters
        (Ω := Slice {x : E // x ∈ A} k)
        (Tactive := W.active_operator A k hk0 hkA)
        (Tlazy := activeSliceOrderedDistinctSwapOperator (E := E) A k)
        (t := (A.card : Rat)) (k := (k : Rat))
        (colPairCount := (colCount.choose 2 : Rat))
        W.col_pair_pos hDen hAone hScaleNonneg
        (W.dirichlet_scaling A k hk0 hkA)
        (W.active_gap A k hk0 hkA)).lazy_gap

/-- Interior active-slice Johnson input in pointwise lazy-mixture form.  This
is one layer closer to the concrete kernel than the Dirichlet-scaling form:
the Dirichlet identity follows from `finiteOperatorDirichlet_operatorConvexCombination`. -/
structure ActiveSliceJohnsonInteriorMixtureData
    (E : Type*) [Fintype E] [DecidableEq E] (colCount : Nat) where
  col_pair_pos : 0 < (colCount.choose 2 : Rat)
  active_operator :
    ∀ A : Finset E, ∀ k : Nat,
      0 < k → k < A.card →
        (Slice {x : E // x ∈ A} k → Rat) →
          (Slice {x : E // x ∈ A} k → Rat)
  lazy_mixture :
    ∀ A : Finset E, ∀ k : Nat, ∀ hk0 : 0 < k, ∀ hkA : k < A.card,
      ∀ f : Slice {x : E // x ∈ A} k → Rat,
        activeSliceOrderedDistinctSwapOperator (E := E) A k f =
          operatorConvexCombination
            (Ω := Slice {x : E // x ∈ A} k)
            (((k : Rat) * ((A.card : Rat) - (k : Rat))) /
              (colCount.choose 2 : Rat))
            (active_operator A k hk0 hkA) f
  active_gap :
    ∀ A : Finset E, ∀ k : Nat, ∀ hk0 : 0 < k, ∀ hkA : k < A.card,
      OperatorSpectralGapAtLeast
        (Ω := Slice {x : E // x ∈ A} k)
        (active_operator A k hk0 hkA)
        ((A.card : Rat) /
          ((k : Rat) * ((A.card : Rat) - (k : Rat))))

noncomputable def ActiveSliceJohnsonInteriorMixtureData.toWalkData
    (E : Type*) [Fintype E] [DecidableEq E] (colCount : Nat)
    (M : ActiveSliceJohnsonInteriorMixtureData E colCount) :
    ActiveSliceJohnsonInteriorWalkData E colCount where
  col_pair_pos := M.col_pair_pos
  active_operator := M.active_operator
  dirichlet_scaling := by
    intro A k hk0 hkA f
    exact
      finiteOperatorDirichlet_eq_scaled_of_operator_eq_convexCombination
        (Ω := Slice {x : E // x ∈ A} k)
        (scale :=
          (((k : Rat) * ((A.card : Rat) - (k : Rat))) /
            (colCount.choose 2 : Rat)))
        (Tactive := M.active_operator A k hk0 hkA)
        (Tlazy := activeSliceOrderedDistinctSwapOperator (E := E) A k)
        (M.lazy_mixture A k hk0 hkA) f
  active_gap := M.active_gap

noncomputable def ActiveSliceJohnsonInteriorMixtureData.toInteriorGapData
    (E : Type*) [Fintype E] [DecidableEq E] (colCount : Nat)
    (M : ActiveSliceJohnsonInteriorMixtureData E colCount) :
    ActiveSliceJohnsonInteriorGapData E colCount :=
  ActiveSliceJohnsonInteriorWalkData.toInteriorGapData E colCount
    (ActiveSliceJohnsonInteriorMixtureData.toWalkData E colCount M)

/-- Card-normalized version of the interior active-walk Johnson input. -/
structure ActiveSliceJohnsonCardInteriorWalkData
    (E : Type*) [Fintype E] [DecidableEq E] where
  active_operator :
    ∀ A : Finset E, ∀ k : Nat,
      0 < k → k < A.card →
        (Slice {x : E // x ∈ A} k → Rat) →
          (Slice {x : E // x ∈ A} k → Rat)
  dirichlet_scaling :
    ∀ A : Finset E, ∀ k : Nat, ∀ hk0 : 0 < k, ∀ hkA : k < A.card,
      ∀ f : Slice {x : E // x ∈ A} k → Rat,
        finiteOperatorDirichlet
            (activeSliceOrderedDistinctSwapOperator (E := E) A k) f =
          (((k : Rat) * ((A.card : Rat) - (k : Rat))) /
              ((Fintype.card E).choose 2 : Rat)) *
            finiteOperatorDirichlet (active_operator A k hk0 hkA) f
  active_gap :
    ∀ A : Finset E, ∀ k : Nat, ∀ hk0 : 0 < k, ∀ hkA : k < A.card,
      OperatorSpectralGapAtLeast
        (Ω := Slice {x : E // x ∈ A} k)
        (active_operator A k hk0 hkA)
        ((A.card : Rat) /
          ((k : Rat) * ((A.card : Rat) - (k : Rat))))

noncomputable def ActiveSliceJohnsonCardInteriorWalkData.toInteriorWalkData
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (W : ActiveSliceJohnsonCardInteriorWalkData E) :
    ActiveSliceJohnsonInteriorWalkData E (Fintype.card E) where
  col_pair_pos := choose_two_pos_of_nonempty_orderedDistinctPair E
  active_operator := W.active_operator
  dirichlet_scaling := W.dirichlet_scaling
  active_gap := W.active_gap

noncomputable def ActiveSliceJohnsonCardInteriorWalkData.toInteriorGapData
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (W : ActiveSliceJohnsonCardInteriorWalkData E) :
    ActiveSliceJohnsonCardInteriorGapData E where
  interior_active_slice_gap :=
    let J :=
      ActiveSliceJohnsonInteriorWalkData.toInteriorGapData E (Fintype.card E)
        (ActiveSliceJohnsonCardInteriorWalkData.toInteriorWalkData E W)
    J.interior_active_slice_gap

theorem ActiveSliceJohnsonCardInteriorWalkData.interior_active_slice_gap_two
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (W : ActiveSliceJohnsonCardInteriorWalkData E)
    (A : Finset E) (k : Nat) (hk0 : 0 < k) (hkA : k < A.card) :
    OperatorSpectralGapAtLeast
      (Ω := Slice {x : E // x ∈ A} k)
      (activeSliceOrderedDistinctSwapOperator (E := E) A k)
      ((2 : Rat) / ((Fintype.card E).choose 2 : Rat)) := by
  have hCol : 0 < ((Fintype.card E).choose 2 : Rat) :=
    choose_two_pos_of_nonempty_orderedDistinctPair E
  have hkRatPos : 0 < (k : Rat) := by exact_mod_cast hk0
  have hkARat : (k : Rat) < (A.card : Rat) := by exact_mod_cast hkA
  have hDiffPos : 0 < (A.card : Rat) - (k : Rat) := by linarith
  have hDen :
      (k : Rat) * ((A.card : Rat) - (k : Rat)) ≠ 0 := by
    exact mul_ne_zero (ne_of_gt hkRatPos) (ne_of_gt hDiffPos)
  have hkOne : 1 ≤ k := Nat.succ_le_of_lt hk0
  have hAgtOne : 1 < A.card := lt_of_le_of_lt hkOne hkA
  have hAtwoNat : 2 ≤ A.card := Nat.succ_le_of_lt hAgtOne
  have hAtwo : (2 : Rat) ≤ (A.card : Rat) := by exact_mod_cast hAtwoNat
  have hScaleNonneg :
      0 ≤
        ((k : Rat) * ((A.card : Rat) - (k : Rat))) /
          ((Fintype.card E).choose 2 : Rat) := by
    exact div_nonneg
      (mul_nonneg (le_of_lt hkRatPos) (le_of_lt hDiffPos))
      (le_of_lt hCol)
  exact
    (LocalJohnsonActiveWalkData.ofJohnsonParametersTwo
      (Ω := Slice {x : E // x ∈ A} k)
      (Tactive := W.active_operator A k hk0 hkA)
      (Tlazy := activeSliceOrderedDistinctSwapOperator (E := E) A k)
      (t := (A.card : Rat)) (k := (k : Rat))
      (colPairCount := ((Fintype.card E).choose 2 : Rat))
      hCol hDen hAtwo hScaleNonneg
      (W.dirichlet_scaling A k hk0 hkA)
      (W.active_gap A k hk0 hkA)).lazy_gap

theorem ActiveSliceJohnsonCardInteriorWalkData.active_slice_gap_half_colPair
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (W : ActiveSliceJohnsonCardInteriorWalkData E)
    (A : Finset E) (k : Nat) :
    OperatorSpectralGapAtLeast
      (Ω := Slice {x : E // x ∈ A} k)
      (activeSliceOrderedDistinctSwapOperator (E := E) A k)
      ((1 : Rat) / (((Fintype.card E).choose 2 : Rat) / 2)) := by
  by_cases hInt : 0 < k ∧ k < A.card
  · have hTwo :=
      ActiveSliceJohnsonCardInteriorWalkData.interior_active_slice_gap_two
        E W A k hInt.1 hInt.2
    have hCol : 0 < ((Fintype.card E).choose 2 : Rat) :=
      choose_two_pos_of_nonempty_orderedDistinctPair E
    have hEq :
        (2 : Rat) / ((Fintype.card E).choose 2 : Rat) =
          (1 : Rat) / (((Fintype.card E).choose 2 : Rat) / 2) := by
      field_simp [ne_of_gt hCol]
    rwa [← hEq]
  · letI : Subsingleton (Slice {x : E // x ∈ A} k) :=
      subsingleton_activeSlice_of_not_interior (E := E) A k hInt
    exact operatorSpectralGapAtLeast_of_subsingleton
      (Ω := Slice {x : E // x ∈ A} k)
      (activeSliceOrderedDistinctSwapOperator (E := E) A k)
      ((1 : Rat) / (((Fintype.card E).choose 2 : Rat) / 2))

/-- Card-normalized pointwise lazy-mixture version of the interior active-slice
Johnson input. -/
structure ActiveSliceJohnsonCardInteriorMixtureData
    (E : Type*) [Fintype E] [DecidableEq E] where
  active_operator :
    ∀ A : Finset E, ∀ k : Nat,
      0 < k → k < A.card →
        (Slice {x : E // x ∈ A} k → Rat) →
          (Slice {x : E // x ∈ A} k → Rat)
  lazy_mixture :
    ∀ A : Finset E, ∀ k : Nat, ∀ hk0 : 0 < k, ∀ hkA : k < A.card,
      ∀ f : Slice {x : E // x ∈ A} k → Rat,
        activeSliceOrderedDistinctSwapOperator (E := E) A k f =
          operatorConvexCombination
            (Ω := Slice {x : E // x ∈ A} k)
            (((k : Rat) * ((A.card : Rat) - (k : Rat))) /
              ((Fintype.card E).choose 2 : Rat))
            (active_operator A k hk0 hkA) f
  active_gap :
    ∀ A : Finset E, ∀ k : Nat, ∀ hk0 : 0 < k, ∀ hkA : k < A.card,
      OperatorSpectralGapAtLeast
        (Ω := Slice {x : E // x ∈ A} k)
        (active_operator A k hk0 hkA)
        ((A.card : Rat) /
          ((k : Rat) * ((A.card : Rat) - (k : Rat))))

set_option linter.unusedVariables false in
/-- Concrete card-normalized active-slice input: the only gap assumed is for
the normalized moving active-crossing Johnson operator.  The lazy mixture with
the ambient ordered-distinct proposal is proved by
`activeSliceOrderedDistinctSwapOperator_eq_crossing_lazyMixture`. -/
structure ActiveSliceJohnsonCardInteriorMovingGapData
    (E : Type*) [Fintype E] [DecidableEq E] where
  active_gap :
    ∀ A : Finset E, ∀ k : Nat, ∀ hk0 : 0 < k, ∀ hkA : k < A.card,
      OperatorSpectralGapAtLeast
        (Ω := Slice {x : E // x ∈ A} k)
        (activeSliceCrossingOrderedDistinctSwapOperator (E := E) A k)
        ((A.card : Rat) /
          ((k : Rat) * ((A.card : Rat) - (k : Rat))))

universe uSlice uJohnsonIdx

/-- Standard moving Johnson slice gap input over every finite ground type.
This is the non-active version: the ground type itself is the slice universe,
and the moving walk averages over ordered pairs crossing the current slice. -/
structure SliceJohnsonMovingGapData where
  moving_gap :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      0 < k → k < Fintype.card F →
        OperatorSpectralGapAtLeast
          (Ω := Slice F k)
          (sliceCrossingOrderedDistinctSwapOperator (E := F) k)
          ((Fintype.card F : Rat) /
            ((k : Rat) * ((Fintype.card F : Rat) - (k : Rat))))

theorem downUpMoving_lift_eq_johnsonMovingHarmonicEigenvalue_mul_lift
    {ell k : Nat} (hk0 : 0 < k) (hkE : k < Fintype.card E)
    (hEllK : ell ≤ k) (hEllComp : ell ≤ Fintype.card E - k)
    {h : Slice E ell → Rat} (hh : LowerShadowZero (E := E) ell h)
    (A : Finset E) (hAcard : A.card = k) :
    (((∑ B ∈ A.powersetCard (k - 1),
          ∑ C ∈ Bᶜ.powersetCard 1, lift ell h (B ∪ C)) -
        (k : Rat) * lift ell h A) /
        ((k : Rat) * ((Fintype.card E : Rat) - (k : Rat)))) =
      johnsonMovingHarmonicEigenvalue (Fintype.card E) k ell *
        lift ell h A := by
  have hDownUp :=
    sum_lift_over_downUp_eq_scalar_mul_lift (E := E)
      (ell := ell) (k := k) hk0 hEllK hEllComp
      (h := h) hh A hAcard
  rw [hDownUp]
  unfold johnsonMovingHarmonicEigenvalue
  have hkRatPos : 0 < (k : Rat) := by exact_mod_cast hk0
  have hkERat : (k : Rat) < (Fintype.card E : Rat) := by exact_mod_cast hkE
  have hDenNe :
      (k : Rat) * ((Fintype.card E : Rat) - (k : Rat)) ≠ 0 := by
    exact mul_ne_zero (ne_of_gt hkRatPos)
      (ne_of_gt (sub_pos.mpr hkERat))
  have hSubNe : (Fintype.card E : Rat) - (k : Rat) ≠ 0 :=
    ne_of_gt (sub_pos.mpr hkERat)
  have hSubNe' : -(k : Rat) + (Fintype.card E : Rat) ≠ 0 := by
    linarith
  have hCastK :
      ((k - ell : Nat) : Rat) = (k : Rat) - (ell : Rat) := by
    exact Nat.cast_sub hEllK
  have hCastN :
      ((Fintype.card E - k + 1 - ell : Nat) : Rat) =
        (Fintype.card E : Rat) - (k : Rat) + 1 - (ell : Rat) := by
    have hEllLe : ell ≤ Fintype.card E - k + 1 := by omega
    rw [Nat.cast_sub hEllLe]
    rw [Nat.cast_add]
    rw [Nat.cast_sub (le_of_lt hkE)]
    ring
  rw [hCastK, hCastN]
  field_simp [hDenNe, hSubNe, hSubNe']
  ring

theorem johnsonMovingHarmonicEigenvalue_le_degreeOneBound
    {n k r : Nat} (hk0 : 0 < k) (hkn : k < n)
    (hr0 : 0 < r) (hrn : r ≤ n) :
    johnsonMovingHarmonicEigenvalue n k r ≤
      1 - (n : Rat) / ((k : Rat) * ((n : Rat) - (k : Rat))) := by
  unfold johnsonMovingHarmonicEigenvalue
  have hkRatPos : 0 < (k : Rat) := by exact_mod_cast hk0
  have hknRat : (k : Rat) < (n : Rat) := by exact_mod_cast hkn
  have hdenPos :
      0 < (k : Rat) * ((n : Rat) - (k : Rat)) :=
    mul_pos hkRatPos (sub_pos.mpr hknRat)
  have hrGeOne : (1 : Rat) ≤ (r : Rat) := by
    exact_mod_cast Nat.succ_le_of_lt hr0
  have hrLeN : (r : Rat) ≤ (n : Rat) := by
    exact_mod_cast hrn
  have hprodNonneg :
      0 ≤ ((r : Rat) - 1) * ((n : Rat) - (r : Rat)) :=
    mul_nonneg (sub_nonneg.mpr hrGeOne) (sub_nonneg.mpr hrLeN)
  have hnum :
      (n : Rat) ≤ (r : Rat) * ((n : Rat) + 1 - (r : Rat)) := by
    nlinarith [hprodNonneg]
  have hdiv :
      (n : Rat) / ((k : Rat) * ((n : Rat) - (k : Rat))) ≤
        ((r : Rat) * ((n : Rat) + 1 - (r : Rat))) /
          ((k : Rat) * ((n : Rat) - (k : Rat))) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hdenPos)
  linarith

/-- Rayleigh-form version of the standard moving Johnson slice theorem.  This is
the natural output of a Johnson harmonic/orthogonal-decomposition proof: on the
mean-zero subspace the moving operator has quadratic form at most
`1 - |F|/(k(|F|-k))` times the norm. -/
structure SliceJohnsonMovingRayleighData where
  moving_rayleigh :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      0 < k → k < Fintype.card F →
        RayleighUpperOnMeanZero
          (Ω := Slice F k)
          (sliceCrossingOrderedDistinctSwapOperator (E := F) k)
          (1 -
            (Fintype.card F : Rat) /
              ((k : Rat) * ((Fintype.card F : Rat) - (k : Rat))))

/-- Spectral-decomposition version of the standard moving Johnson theorem.  This
is the interface expected from a first-principles Johnson harmonic proof: a
mean-zero Parseval decomposition for each slice, plus the standard eigenvalue
upper bound on the moving operator. -/
structure SliceJohnsonMovingSpectralData where
  Index : (F : Type uSlice) → Nat → Type*
  index_fintype :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      Fintype (Index F k)
  decomposition :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      0 < k → k < Fintype.card F →
        MeanZeroSpectralDecomposition
          (Ω := Slice F k)
          (sliceCrossingOrderedDistinctSwapOperator (E := F) k)
          (Index F k)
  eigen_upper :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      0 < k → k < Fintype.card F →
        EigenvalueUpperOnMeanZero
          (Ω := Slice F k)
          (sliceCrossingOrderedDistinctSwapOperator (E := F) k)
          (1 -
            (Fintype.card F : Rat) /
              ((k : Rat) * ((Fintype.card F : Rat) - (k : Rat))))

set_option linter.unusedVariables false in
/-- Johnson harmonic spectral interface with the actual degree formula.  Compared
with `SliceJohnsonMovingSpectralData`, this does not ask for an arbitrary
eigenfunction upper bound: it asks that each Parseval vector has the standard
Johnson harmonic degree `r` and eigenvalue `1 - r(n+1-r)/(k(n-k))`. -/
structure SliceJohnsonMovingHarmonicSpectralData where
  Index : (F : Type uSlice) → Nat → Type*
  index_fintype :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      Fintype (Index F k)
  degree : ∀ (F : Type uSlice) (k : Nat), Index F k → Nat
  decomposition :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      0 < k → k < Fintype.card F →
        MeanZeroSpectralDecomposition
          (Ω := Slice F k)
          (sliceCrossingOrderedDistinctSwapOperator (E := F) k)
          (Index F k)
  degree_pos :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k, 0 < degree F k a
  degree_le_card :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k, degree F k a ≤ Fintype.card F
  eigenvalue_eq :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k,
          (decomposition F k hk0 hkF).eigenvalue a =
            johnsonMovingHarmonicEigenvalue
              (Fintype.card F) k (degree F k a)

theorem scalar_eq_of_eq_mul_nonzero_function
    {Ω : Type*} {f : Ω → Rat} {α β : Rat}
    (hf : f ≠ 0)
    (h : (fun x => α * f x) = fun x => β * f x) :
    α = β := by
  classical
  have hExists : ∃ x, f x ≠ 0 := by
    by_contra hNo
    push Not at hNo
    apply hf
    funext x
    exact hNo x
  rcases hExists with ⟨x, hx⟩
  have hAt := congrFun h x
  have hMul : (α - β) * f x = 0 := by
    linarith
  have hSub : α - β = 0 := by
    exact (mul_eq_zero.mp hMul).resolve_right hx
  linarith

set_option linter.unusedVariables false in
/-- Lifted-harmonic version of the standard moving Johnson spectral input.
This is the bridge from the abstract Johnson `L^2` decomposition to the operator
interface used downstream: each mean-zero spectral vector is explicitly required
to lie in the lifted degree-`r` harmonic subspace on the `k`-slice.  The
moving-walk eigenvalue formula is then proved from the concrete Johnson
operator calculation, not assumed as a field. -/
structure SliceJohnsonMovingLiftedHarmonicSpectralData where
  Index : (F : Type uSlice) → Nat → Type*
  index_fintype :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      Fintype (Index F k)
  degree : ∀ (F : Type uSlice) (k : Nat), Index F k → Nat
  decomposition :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      0 < k → k < Fintype.card F →
        MeanZeroSpectralDecomposition
          (Ω := Slice F k)
          (sliceCrossingOrderedDistinctSwapOperator (E := F) k)
          (Index F k)
  vec_mem_lifted :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k,
          (decomposition F k hk0 hkF).vec a ∈
            liftedHarmonicSubmodule F (degree F k a) k
  degree_pos :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k, 0 < degree F k a
  degree_le_level :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k, degree F k a ≤ k
  degree_le_complement :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k, degree F k a ≤ Fintype.card F - k

noncomputable def SliceJohnsonMovingLiftedHarmonicSpectralData.toHarmonicSpectralData
    (G : SliceJohnsonMovingLiftedHarmonicSpectralData.{uSlice}) :
    SliceJohnsonMovingHarmonicSpectralData.{uSlice} where
  Index := G.Index
  index_fintype := G.index_fintype
  degree := G.degree
  decomposition := G.decomposition
  degree_pos := G.degree_pos
  degree_le_card := by
    intro F _instFintype _instDecidableEq k hk0 hkF a
    exact le_trans (G.degree_le_level F k hk0 hkF a) (Nat.le_of_lt hkF)
  eigenvalue_eq := by
    intro F _instFintype _instDecidableEq k hk0 hkF a
    classical
    letI : Fintype (G.Index F k) := G.index_fintype F k
    let D := G.decomposition F k hk0 hkF
    let lambda : Rat :=
      johnsonMovingHarmonicEigenvalue
        (Fintype.card F) k (G.degree F k a)
    change D.eigenvalue a = lambda
    have hMem := G.vec_mem_lifted F k hk0 hkF a
    rw [mem_liftedHarmonicSubmodule] at hMem
    rcases hMem with ⟨h, hhSub, hLiftEq⟩
    have hh : LowerShadowZero (E := F) (G.degree F k a) h :=
      (mem_harmonicSubmodule (E := F)).mp hhSub
    have hFormula :
        sliceCrossingOrderedDistinctSwapOperator (E := F) k (D.vec a) =
          fun L => lambda * D.vec a L := by
      rw [← hLiftEq]
      funext L
      exact
        sliceCrossingOrderedDistinctSwapOperator_liftToSliceLinear_apply
          (E := F) (ell := G.degree F k a) (k := k)
          hk0 hkF
          (G.degree_le_level F k hk0 hkF a)
          (G.degree_le_complement F k hk0 hkF a)
          (h := h) hh L
    have hScalar :
        (fun L => D.eigenvalue a * D.vec a L) =
          fun L => lambda * D.vec a L := by
      rw [← D.eigen a]
      exact hFormula
    exact scalar_eq_of_eq_mul_nonzero_function (D.vec_ne_zero a) hScalar

noncomputable def SliceJohnsonMovingHarmonicSpectralData.toRayleighData
    (G : SliceJohnsonMovingHarmonicSpectralData.{uSlice}) :
    SliceJohnsonMovingRayleighData.{uSlice} where
  moving_rayleigh := by
    intro F _instFintype _instDecidableEq k hk0 hkF
    letI : Fintype (G.Index F k) := G.index_fintype F k
    exact
      rayleighUpperOnMeanZero_of_meanZeroSpectralDecomposition_eigenvalue_le
        (Ω := Slice F k)
        (T := sliceCrossingOrderedDistinctSwapOperator (E := F) k)
        (bound :=
          1 -
            (Fintype.card F : Rat) /
              ((k : Rat) * ((Fintype.card F : Rat) - (k : Rat))))
        (G.decomposition F k hk0 hkF)
        (by
          intro a
          rw [G.eigenvalue_eq F k hk0 hkF a]
          exact johnsonMovingHarmonicEigenvalue_le_degreeOneBound
            hk0 hkF
            (G.degree_pos F k hk0 hkF a)
            (G.degree_le_card F k hk0 hkF a))

noncomputable def SliceJohnsonMovingSpectralData.toRayleighData
    (G : SliceJohnsonMovingSpectralData.{uSlice}) :
    SliceJohnsonMovingRayleighData.{uSlice} where
  moving_rayleigh := by
    intro F _instFintype _instDecidableEq k hk0 hkF
    letI : Fintype (G.Index F k) := G.index_fintype F k
    exact
      rayleighUpperOnMeanZero_of_meanZeroSpectralDecomposition
        (Ω := Slice F k)
        (T := sliceCrossingOrderedDistinctSwapOperator (E := F) k)
        (bound :=
          1 -
            (Fintype.card F : Rat) /
              ((k : Rat) * ((Fintype.card F : Rat) - (k : Rat))))
        (G.decomposition F k hk0 hkF)
        (G.eigen_upper F k hk0 hkF)

noncomputable def SliceJohnsonMovingRayleighData.toGapData
    (G : SliceJohnsonMovingRayleighData.{uSlice}) :
    SliceJohnsonMovingGapData.{uSlice} where
  moving_gap := by
    intro F _instFintype _instDecidableEq k hk0 hkF
    exact
      operatorSpectralGapAtLeast_of_rayleighUpperOnMeanZero
        (Ω := Slice F k)
        (T := sliceCrossingOrderedDistinctSwapOperator (E := F) k)
        (bound :=
          1 -
            (Fintype.card F : Rat) /
              ((k : Rat) * ((Fintype.card F : Rat) - (k : Rat))))
        (gap :=
          (Fintype.card F : Rat) /
            ((k : Rat) * ((Fintype.card F : Rat) - (k : Rat))))
        (by ring)
        (G.moving_rayleigh F k hk0 hkF)

noncomputable def SliceJohnsonMovingHarmonicSpectralData.toGapData
    (G : SliceJohnsonMovingHarmonicSpectralData.{uSlice}) :
    SliceJohnsonMovingGapData.{uSlice} :=
  SliceJohnsonMovingRayleighData.toGapData
    (SliceJohnsonMovingHarmonicSpectralData.toRayleighData G)

noncomputable def SliceJohnsonMovingLiftedHarmonicSpectralData.toRayleighData
    (G : SliceJohnsonMovingLiftedHarmonicSpectralData.{uSlice}) :
    SliceJohnsonMovingRayleighData.{uSlice} :=
  SliceJohnsonMovingHarmonicSpectralData.toRayleighData
    (SliceJohnsonMovingLiftedHarmonicSpectralData.toHarmonicSpectralData G)

noncomputable def SliceJohnsonMovingLiftedHarmonicSpectralData.toGapData
    (G : SliceJohnsonMovingLiftedHarmonicSpectralData.{uSlice}) :
    SliceJohnsonMovingGapData.{uSlice} :=
  SliceJohnsonMovingRayleighData.toGapData
    (SliceJohnsonMovingLiftedHarmonicSpectralData.toRayleighData G)

set_option linter.unusedVariables false in
/-- projection-resolution-form Johnson slice input: for every finite ground set and every
interior slice, the mean-zero functions have an orthogonal expansion by lifted
Johnson harmonic blocks.  This deliberately contains no moving-walk eigenvector
or eigenvalue field; those are derived from the concrete crossing-walk
calculation. -/
structure SliceJohnsonLiftedHarmonicOrthogonalData where
  Index : (F : Type uSlice) → Nat → Type*
  index_fintype :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      Fintype (Index F k)
  degree : ∀ (F : Type uSlice) (k : Nat), Index F k → Nat
  decomposition :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      0 < k → k < Fintype.card F →
        MeanZeroOrthogonalDecomposition
          (Ω := Slice F k) (Index F k)
  vec_mem_lifted :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k,
          (decomposition F k hk0 hkF).vec a ∈
            liftedHarmonicSubmodule F (degree F k a) k
  degree_pos :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k, 0 < degree F k a
  degree_le_level :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k, degree F k a ≤ k
  degree_le_complement :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ hk0 : 0 < k, ∀ hkF : k < Fintype.card F,
        ∀ a : Index F k, degree F k a ≤ Fintype.card F - k

/-- Full Johnson slice `L^2` decomposition input before removing constants.  This
is the direct formal target for a first-principles proof of the Johnson harmonic
decomposition: every block is labelled by a lifted harmonic degree, including the
degree-zero constant blocks. -/
structure SliceJohnsonFullLiftedHarmonicOrthogonalData where
  Index : (F : Type uSlice) → Nat → Type*
  index_fintype :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      Fintype (Index F k)
  degree : ∀ (F : Type uSlice) (k : Nat), Index F k → Nat
  decomposition :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      OrthogonalDecomposition (Ω := Slice F k) (Index F k)
  vec_mem_lifted :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ a : Index F k,
        (decomposition F k).vec a ∈
          liftedHarmonicSubmodule F (degree F k a) k
  degree_le_level :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ a : Index F k, degree F k a ≤ k
  degree_le_complement :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      k < Fintype.card F →
        ∀ a : Index F k, degree F k a ≤ Fintype.card F - k

/-- Basis-level form of the full Johnson lifted-harmonic slice decomposition.
This is one layer below `SliceJohnsonFullLiftedHarmonicOrthogonalData`: instead
of assuming an `OrthogonalDecomposition` object, it supplies the actual finite
orthogonal spanning family.  The orthogonal decomposition and the `ell ≤ k`
degree bound are then generated by linear algebra and the fact that
degree-`ell` lifts to a smaller `k`-slice vanish. -/
structure SliceJohnsonFullLiftedHarmonicOrthogonalBasisData where
  Index : (F : Type uSlice) → Nat → Type*
  index_fintype :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      Fintype (Index F k)
  degree : ∀ (F : Type uSlice) (k : Nat), Index F k → Nat
  vec :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      Index F k → Slice F k → Rat
  vec_mem_lifted :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ a : Index F k,
        vec F k a ∈ liftedHarmonicSubmodule F (degree F k a) k
  vec_ne_zero :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ a : Index F k, vec F k a ≠ 0
  vec_orthogonal :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ a b : Index F k, a ≠ b →
        finiteInner (vec F k a) (vec F k b) = 0
  span_top :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      letI : Fintype (Index F k) := index_fintype F k
      Submodule.span Rat (Set.range (vec F k)) = ⊤
  degree_le_complement :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      k < Fintype.card F →
        ∀ a : Index F k, degree F k a ≤ Fintype.card F - k

noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.toFullData
    (B : SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice} where
  Index := B.Index
  index_fintype := B.index_fintype
  degree := B.degree
  decomposition := by
    intro F _instFintype _instDecidableEq k
    classical
    letI : Fintype (B.Index F k) := B.index_fintype F k
    exact
      OrthogonalDecomposition.ofOrthogonalSpan
        (Ω := Slice F k)
        (vec := B.vec F k)
        (vec_ne_zero := B.vec_ne_zero F k)
        (vec_orthogonal := B.vec_orthogonal F k)
        (span_top := B.span_top F k)
  vec_mem_lifted := by
    intro F _instFintype _instDecidableEq k a
    exact B.vec_mem_lifted F k a
  degree_le_level := by
    intro F _instFintype _instDecidableEq k a
    exact
      degree_le_level_of_mem_liftedHarmonicSubmodule_ne_zero
        (E := F) (ell := B.degree F k a) (a := k)
        (g := B.vec F k a)
        (B.vec_mem_lifted F k a)
        (B.vec_ne_zero F k a)
  degree_le_complement := by
    intro F _instFintype _instDecidableEq k hk a
    exact B.degree_le_complement F k hk a

set_option linter.unusedVariables false in
/-- Degree-block form of the full Johnson lifted-harmonic slice decomposition.
This is the next lower layer toward a first-principles proof of projection-resolution:
instead of one global orthogonal basis, it supplies a basis for each lifted
degree block `ell`, pairwise orthogonality of the degree blocks, and the fact
that their sum is the whole slice function space.  The global basis package is
assembled internally by taking a dependent sigma over the finite degree range
`0, ..., k`.  Degrees outside the Johnson support are forced empty by the
span/nonzero fields together with the complement bound. -/
structure SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData where
  BlockIndex : ∀ (F : Type uSlice) (k : Nat), Fin (k + 1) → Type*
  blockIndex_fintype :
    ∀ (F : Type uSlice) (k : Nat), ∀ ell : Fin (k + 1),
      Fintype (BlockIndex F k ell)
  vec :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        BlockIndex F k ell → Slice F k → Rat
  vec_mem_lifted :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        ∀ a : BlockIndex F k ell,
          vec F k ell a ∈ liftedHarmonicSubmodule F ell.1 k
  vec_ne_zero :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        ∀ a : BlockIndex F k ell, vec F k ell a ≠ 0
  vec_orthogonal_same_degree :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        ∀ a b : BlockIndex F k ell, a ≠ b →
          finiteInner (vec F k ell a) (vec F k ell b) = 0
  vec_span_degree :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        Submodule.span Rat (Set.range (vec F k ell)) =
          liftedHarmonicSubmodule F ell.1 k
  degree_blocks_span_top :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      (⨆ ell : Fin (k + 1),
          liftedHarmonicSubmodule F ell.1 k) = ⊤
  degree_le_complement :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      k < Fintype.card F →
        ∀ ell : Fin (k + 1), ∀ a : BlockIndex F k ell,
          ell.1 ≤ Fintype.card F - k

set_option linter.unusedVariables false in
/-- Finrank form of the degree-block Johnson lifted-harmonic decomposition.
This is the same basis-level package as
`SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData`, except that the global
coverage field is generated internally from the proved cross-degree
orthogonality and the finite-dimensional dimension identity for lifted Johnson
degree blocks. -/
structure SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData where
  BlockIndex : ∀ (F : Type uSlice) (k : Nat), Fin (k + 1) → Type*
  blockIndex_fintype :
    ∀ (F : Type uSlice) (k : Nat), ∀ ell : Fin (k + 1),
      Fintype (BlockIndex F k ell)
  vec :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        BlockIndex F k ell → Slice F k → Rat
  vec_mem_lifted :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        ∀ a : BlockIndex F k ell,
          vec F k ell a ∈ liftedHarmonicSubmodule F ell.1 k
  vec_ne_zero :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        ∀ a : BlockIndex F k ell, vec F k ell a ≠ 0
  vec_orthogonal_same_degree :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        ∀ a b : BlockIndex F k ell, a ≠ b →
          finiteInner (vec F k ell a) (vec F k ell b) = 0
  vec_span_degree :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      ∀ ell : Fin (k + 1),
        Submodule.span Rat (Set.range (vec F k ell)) =
          liftedHarmonicSubmodule F ell.1 k
  degree_le_complement :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      k < Fintype.card F →
        ∀ ell : Fin (k + 1), ∀ a : BlockIndex F k ell,
          ell.1 ≤ Fintype.card F - k

noncomputable def
    SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.toDegreeBlockBasisData
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice} where
  BlockIndex := B.BlockIndex
  blockIndex_fintype := B.blockIndex_fintype
  vec := B.vec
  vec_mem_lifted := B.vec_mem_lifted
  vec_ne_zero := B.vec_ne_zero
  vec_orthogonal_same_degree := B.vec_orthogonal_same_degree
  vec_span_degree := B.vec_span_degree
  degree_blocks_span_top := by
    intro F _instFintype _instDecidableEq k
    exact
      liftedHarmonicSubmodule_degreeBlocks_span_top_of_finiteInner_orthogonal_finrank_sum
        (E := F) k
        (by
          intro ell m hne f hf g hg
          have hDegree : ell.1 ≠ m.1 := by
            intro hval
            exact hne (Fin.ext hval)
          exact liftedHarmonicSubmodule_degreeBlocks_orthogonal
            (E := F) hDegree f hf g hg)
        (liftedHarmonicSubmodule_degreeBlocks_finrank_sum (E := F) k)
  degree_le_complement := B.degree_le_complement

/-- Coherent global degree-basis form of the Johnson lifted-harmonic
decomposition.  Here the basis labels for degree `ell` depend only on the
ambient finite type and `ell`, not on the target slice level `k`.  The
slice-level degree-block basis is obtained by retaining exactly the supported
labels `ell ≤ k` and `ell ≤ |F| - k`; unsupported blocks are discharged by the
vanishing lemmas for lifted harmonics. -/
structure SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData where
  card : (F : Type uSlice) → Nat
  card_eq :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F],
      card F = Fintype.card F
  BlockIndex : (F : Type uSlice) → Nat → Type uSlice
  blockIndex_fintype :
    ∀ (F : Type uSlice) (ell : Nat), Fintype (BlockIndex F ell)
  harmonic :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ ell : Nat,
      BlockIndex F ell → Harmonic F ell
  harmonic_ne_zero :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ ell : Nat,
      ∀ a : BlockIndex F ell, (harmonic F ell a).toFun ≠ 0
  lift_orthogonal_same_degree :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k ell : Nat,
      k ≤ Fintype.card F → ell ≤ k → ell ≤ Fintype.card F - k →
        ∀ a b : BlockIndex F ell, a ≠ b →
          finiteInner
            (fun A : Slice F k => (harmonic F ell a).lift A.1)
            (fun A : Slice F k => (harmonic F ell b).lift A.1) = 0
  lift_span_degree :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k ell : Nat,
      k ≤ Fintype.card F → ell ≤ k → ell ≤ Fintype.card F - k →
        Submodule.span Rat
          (Set.range
            (fun a : BlockIndex F ell =>
              fun A : Slice F k => (harmonic F ell a).lift A.1)) =
          liftedHarmonicSubmodule F ell k
  degree_blocks_span_top :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k : Nat,
      (⨆ ell : Fin (k + 1),
          liftedHarmonicSubmodule F ell.1 k) = ⊤

/-- Coherent degree-basis package with global coverage generated from the
proved lifted Johnson degree-block dimension identity rather than supplied as
a primitive span-top field. -/
structure SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData where
  card : (F : Type uSlice) → Nat
  card_eq :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F],
      card F = Fintype.card F
  BlockIndex : (F : Type uSlice) → Nat → Type uSlice
  blockIndex_fintype :
    ∀ (F : Type uSlice) (ell : Nat), Fintype (BlockIndex F ell)
  harmonic :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ ell : Nat,
      BlockIndex F ell → Harmonic F ell
  harmonic_ne_zero :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ ell : Nat,
      ∀ a : BlockIndex F ell, (harmonic F ell a).toFun ≠ 0
  lift_orthogonal_same_degree :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k ell : Nat,
      k ≤ Fintype.card F → ell ≤ k → ell ≤ Fintype.card F - k →
        ∀ a b : BlockIndex F ell, a ≠ b →
          finiteInner
            (fun A : Slice F k => (harmonic F ell a).lift A.1)
            (fun A : Slice F k => (harmonic F ell b).lift A.1) = 0
  lift_span_degree :
    ∀ (F : Type uSlice) [Fintype F] [DecidableEq F], ∀ k ell : Nat,
      k ≤ Fintype.card F → ell ≤ k → ell ≤ Fintype.card F - k →
        Submodule.span Rat
          (Set.range
            (fun a : BlockIndex F ell =>
              fun A : Slice F k => (harmonic F ell a).lift A.1)) =
          liftedHarmonicSubmodule F ell k

noncomputable def
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toCoherentDegreeBlockBasisData
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice} where
  card := C.card
  card_eq := C.card_eq
  BlockIndex := C.BlockIndex
  blockIndex_fintype := C.blockIndex_fintype
  harmonic := C.harmonic
  harmonic_ne_zero := C.harmonic_ne_zero
  lift_orthogonal_same_degree := C.lift_orthogonal_same_degree
  lift_span_degree := C.lift_span_degree
  degree_blocks_span_top := by
    intro F _instFintype _instDecidableEq k
    exact
      liftedHarmonicSubmodule_degreeBlocks_span_top_of_finiteInner_orthogonal_finrank_sum
        (E := F) k
        (by
          intro ell m hne f hf g hg
          have hDegree : ell.1 ≠ m.1 := by
            intro hval
            exact hne (Fin.ext hval)
          exact liftedHarmonicSubmodule_degreeBlocks_orthogonal
            (E := F) hDegree f hf g hg)
        (liftedHarmonicSubmodule_degreeBlocks_finrank_sum (E := F) k)

set_option linter.unusedVariables false in
abbrev SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.SupportedBlockIndex
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (F : Type uSlice) (k : Nat) (ell : Fin (k + 1)) : Type uSlice :=
  {a : C.BlockIndex F ell.1 // k ≤ C.card F ∧ ell.1 ≤ C.card F - k}

noncomputable def SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toDegreeBlockBasisData
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice} where
  BlockIndex := fun F k ell =>
    C.SupportedBlockIndex F k ell
  blockIndex_fintype := by
    intro F k ell
    classical
    letI : Fintype (C.BlockIndex F ell.1) := C.blockIndex_fintype F ell.1
    infer_instance
  vec := by
    intro F _instFintype _instDecidableEq k ell a A
    exact (C.harmonic F ell.1 a.1).lift A.1
  vec_mem_lifted := by
    intro F _instFintype _instDecidableEq k ell a
    exact Harmonic.lift_mem_liftedHarmonicSubmodule
      (E := F) (ell := ell.1) (k := k) (C.harmonic F ell.1 a.1)
  vec_ne_zero := by
    intro F _instFintype _instDecidableEq k ell a hzero
    classical
    have hCardEq : C.card F = Fintype.card F := C.card_eq F
    have hKCard : k ≤ Fintype.card F := by
      simpa [hCardEq] using a.2.1
    have hEllK : ell.1 ≤ k := Nat.lt_succ_iff.mp ell.2
    have hEllComp : ell.1 ≤ Fintype.card F - k := by
      simpa [hCardEq] using a.2.2
    have hLiftZero :
        liftToSliceLinear (E := F) ell.1 k
          (C.harmonic F ell.1 a.1).toFun = 0 := by
      funext A
      have hA := congrFun hzero A
      simpa [Harmonic.lift, liftToSliceLinear_apply] using hA
    have hFunZero :
        (C.harmonic F ell.1 a.1).toFun = 0 :=
      liftToSliceLinear_eq_zero_of_lowerShadowZero_of_supported
        (E := F) (ell := ell.1) (k := k)
        (C.harmonic F ell.1 a.1).lowerShadow_zero
        hEllK hKCard hEllComp hLiftZero
    exact C.harmonic_ne_zero F ell.1 a.1 hFunZero
  vec_orthogonal_same_degree := by
    intro F _instFintype _instDecidableEq k ell a b hab
    classical
    have hCardEq : C.card F = Fintype.card F := C.card_eq F
    have hKCard : k ≤ Fintype.card F := by
      simpa [hCardEq] using a.2.1
    have hEllK : ell.1 ≤ k := Nat.lt_succ_iff.mp ell.2
    have hEllComp : ell.1 ≤ Fintype.card F - k := by
      simpa [hCardEq] using a.2.2
    have habVal : a.1 ≠ b.1 := by
      intro hval
      apply hab
      cases a
      cases b
      cases hval
      rfl
    exact
      C.lift_orthogonal_same_degree F k ell.1
        hKCard hEllK hEllComp a.1 b.1 habVal
  vec_span_degree := by
    intro F _instFintype _instDecidableEq k ell
    classical
    let fullVec : C.BlockIndex F ell.1 → Slice F k → Rat :=
      fun a A => (C.harmonic F ell.1 a).lift A.1
    let supportedVec :
        C.SupportedBlockIndex F k ell → Slice F k → Rat :=
      fun a A => (C.harmonic F ell.1 a.1).lift A.1
    by_cases hSupp : k ≤ C.card F ∧ ell.1 ≤ C.card F - k
    · have hCardEq : C.card F = Fintype.card F := C.card_eq F
      have hKCard : k ≤ Fintype.card F := by
        simpa [hCardEq] using hSupp.1
      have hEllK : ell.1 ≤ k := Nat.lt_succ_iff.mp ell.2
      have hEllComp : ell.1 ≤ Fintype.card F - k := by
        simpa [hCardEq] using hSupp.2
      have hSpanEq :
          Submodule.span Rat (Set.range supportedVec) =
            Submodule.span Rat (Set.range fullVec) := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          intro v hv
          rcases hv with ⟨a, rfl⟩
          exact Submodule.subset_span (show supportedVec a ∈ Set.range fullVec from
            ⟨a.1, rfl⟩)
        · refine Submodule.span_le.mpr ?_
          intro v hv
          rcases hv with ⟨a, rfl⟩
          exact Submodule.subset_span (show fullVec a ∈ Set.range supportedVec from
            ⟨⟨a, hSupp⟩, rfl⟩)
      rw [show
          Submodule.span Rat
              (Set.range
                (fun a : C.SupportedBlockIndex F k ell =>
                  fun A : Slice F k => (C.harmonic F ell.1 a.1).lift A.1)) =
            Submodule.span Rat (Set.range supportedVec) by rfl]
      rw [hSpanEq]
      exact C.lift_span_degree F k ell.1 hKCard hEllK hEllComp
    · have hLeft :
          Submodule.span Rat
              (Set.range
                (fun a : C.SupportedBlockIndex F k ell =>
                  fun A : Slice F k => (C.harmonic F ell.1 a.1).lift A.1)) =
            ⊥ := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          intro v hv
          rcases hv with ⟨a, rfl⟩
          exact False.elim (hSupp a.2)
        · exact bot_le
      have hRight :
          liftedHarmonicSubmodule F ell.1 k = ⊥ := by
        by_cases hKCardC : k ≤ C.card F
        · have hEllCompNot : ¬ ell.1 ≤ C.card F - k := by
            intro hEllCompC
            exact hSupp ⟨hKCardC, hEllCompC⟩
          have hCardEq : C.card F = Fintype.card F := C.card_eq F
          have hEllCompLt : Fintype.card F - k < ell.1 := by
            have hNot : ¬ ell.1 ≤ Fintype.card F - k := by
              simpa [hCardEq] using hEllCompNot
            exact Nat.lt_of_not_ge hNot
          exact liftedHarmonicSubmodule_eq_bot_of_complement_lt_degree
            (E := F) (ell := ell.1) (a := k) hEllCompLt
        · have hCardEq : C.card F = Fintype.card F := C.card_eq F
          have hKCardNot : ¬ k ≤ Fintype.card F := by
            simpa [hCardEq] using hKCardC
          have hCardLt : Fintype.card F < k :=
            Nat.lt_of_not_ge hKCardNot
          exact liftedHarmonicSubmodule_eq_bot_of_card_lt_level
            (E := F) (ell := ell.1) (a := k) hCardLt
      rw [hLeft, hRight]
  degree_blocks_span_top := by
    intro F _instFintype _instDecidableEq k
    exact C.degree_blocks_span_top F k
  degree_le_complement := by
    intro F _instFintype _instDecidableEq k _hk ell a
    have hCardEq : C.card F = Fintype.card F := C.card_eq F
    simpa [hCardEq] using a.2.2

noncomputable def SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toBasisData
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.{uSlice} where
  Index := fun F k =>
    Sigma fun ell : Fin (k + 1) => B.BlockIndex F k ell
  index_fintype := by
    intro F _instFintype _instDecidableEq k
    classical
    letI : ∀ ell : Fin (k + 1), Fintype (B.BlockIndex F k ell) :=
      fun ell => B.blockIndex_fintype F k ell
    infer_instance
  degree := fun F k a => a.1.1
  vec := by
    intro F _instFintype _instDecidableEq k a
    exact B.vec F k a.1 a.2
  vec_mem_lifted := by
    intro F _instFintype _instDecidableEq k a
    exact B.vec_mem_lifted F k a.1 a.2
  vec_ne_zero := by
    intro F _instFintype _instDecidableEq k a
    exact B.vec_ne_zero F k a.1 a.2
  vec_orthogonal := by
    intro F _instFintype _instDecidableEq k a b hab
    classical
    rcases a with ⟨ell, i⟩
    rcases b with ⟨m, j⟩
    by_cases hDegree : ell = m
    · subst m
      have hij : i ≠ j := by
        intro hij
        apply hab
        subst j
        rfl
      exact B.vec_orthogonal_same_degree F k ell i j hij
    · exact
        liftedHarmonicSubmodule_degreeBlocks_orthogonal
          (E := F)
          (by
            intro hval
            exact hDegree (Fin.ext hval))
          (B.vec F k ell i) (B.vec_mem_lifted F k ell i)
          (B.vec F k m j) (B.vec_mem_lifted F k m j)
  span_top := by
    intro F _instFintype _instDecidableEq k
    classical
    letI : ∀ ell : Fin (k + 1), Fintype (B.BlockIndex F k ell) :=
      fun ell => B.blockIndex_fintype F k ell
    let W : Submodule Rat (Slice F k → Rat) :=
      Submodule.span Rat
        (Set.range
          (fun a : Sigma fun ell : Fin (k + 1) => B.BlockIndex F k ell =>
              B.vec F k a.1 a.2))
    have hBlock_le :
        ∀ ell : Fin (k + 1),
          liftedHarmonicSubmodule F ell.1 k ≤ W := by
      intro ell f hf
      have hfSpan :
          f ∈ Submodule.span Rat (Set.range (B.vec F k ell)) := by
        rw [B.vec_span_degree F k ell]
        exact hf
      have hspan_le :
          Submodule.span Rat (Set.range (B.vec F k ell)) ≤ W := by
        refine Submodule.span_le.mpr ?_
        intro v hv
        rcases hv with ⟨i, rfl⟩
        exact
          Submodule.subset_span
            (show B.vec F k ell i ∈
              Set.range
                (fun a : Sigma fun ell : Fin (k + 1) =>
                    B.BlockIndex F k ell =>
                    B.vec F k a.1 a.2) from
              ⟨Sigma.mk ell i, rfl⟩)
      exact hspan_le hfSpan
    have hSup_le :
        (⨆ ell : Fin (k + 1),
            liftedHarmonicSubmodule F ell.1 k) ≤ W := by
      rw [iSup_le_iff]
      intro ell
      exact hBlock_le ell
    have hTop_le : (⊤ : Submodule Rat (Slice F k → Rat)) ≤ W := by
      rw [← B.degree_blocks_span_top F k]
      exact hSup_le
    exact le_antisymm le_top hTop_le
  degree_le_complement := by
    intro F _instFintype _instDecidableEq k hk a
    exact B.degree_le_complement F k hk a.1 a.2

noncomputable def SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toFullData
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.toFullData
    (SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toBasisData B)

noncomputable def
    SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.toBasisData
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toBasisData
    (SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.toDegreeBlockBasisData B)

noncomputable def
    SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.toFullData
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toFullData
    (SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.toDegreeBlockBasisData B)

noncomputable def SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toBasisData
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toBasisData
    (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toDegreeBlockBasisData C)

noncomputable def SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toFullData
    (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toDegreeBlockBasisData C)

noncomputable def
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toBasisData
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toBasisData
    (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toCoherentDegreeBlockBasisData C)

noncomputable def
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toFullData
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.{uSlice}) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData
    (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toCoherentDegreeBlockBasisData C)

/-- Canonical finite-dimensional degree-block form of the full Johnson
lifted-harmonic decomposition.  This packages the proved block finrank formula,
the orthogonal basis selected by finite-dimensional linear algebra, and the
proved block span identity into the Section 5.3.1 data interface. -/
noncomputable def canonicalSliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData :
    SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.{uSlice} where
  BlockIndex := fun F k ell =>
    canonicalLiftedHarmonicBlockBasisIndex F k ell.1
  blockIndex_fintype := by
    intro F k ell
    unfold canonicalLiftedHarmonicBlockBasisIndex
    infer_instance
  vec := by
    intro F _instFintype _instDecidableEq k ell i
    exact canonicalLiftedHarmonicBlockBasisVec F k ell.1 i
  vec_mem_lifted := by
    intro F _instFintype _instDecidableEq k ell i
    exact canonicalLiftedHarmonicBlockBasisVec_mem F k ell.1 i
  vec_ne_zero := by
    intro F _instFintype _instDecidableEq k ell i
    exact canonicalLiftedHarmonicBlockBasisVec_ne_zero F k ell.1 i
  vec_orthogonal_same_degree := by
    intro F _instFintype _instDecidableEq k ell i j hij
    exact canonicalLiftedHarmonicBlockBasisVec_orthogonal F k ell.1 hij
  vec_span_degree := by
    intro F _instFintype _instDecidableEq k ell
    exact canonicalLiftedHarmonicBlockBasisVec_span F k ell.1
  degree_le_complement := by
    intro F _instFintype _instDecidableEq k _hk ell i
    exact degree_le_complement_of_mem_liftedHarmonicSubmodule_ne_zero
      (E := F)
      (canonicalLiftedHarmonicBlockBasisVec_mem F k ell.1 i)
      (canonicalLiftedHarmonicBlockBasisVec_ne_zero F k ell.1 i)

/-- Canonical degree-block basis form of the full Johnson lifted-harmonic
decomposition. -/
noncomputable def canonicalSliceJohnsonFullLiftedHarmonicDegreeBlockBasisData :
    SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.toDegreeBlockBasisData
    canonicalSliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData

/-- Canonical orthogonal-basis form of the full Johnson lifted-harmonic
decomposition. -/
noncomputable def canonicalSliceJohnsonFullLiftedHarmonicOrthogonalBasisData :
    SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.toBasisData
    canonicalSliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData

/-- Canonical full Johnson lifted-harmonic orthogonal decomposition used by
the Section 5.3/5.4 harmonic-sector spectral bridge. -/
noncomputable def canonicalSliceJohnsonFullLiftedHarmonicOrthogonalData :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData.toFullData
    canonicalSliceJohnsonFullLiftedHarmonicDegreeBlockFinrankBasisData

/-- Canonical coherent finite-dimensional degree-block form of the full
Johnson lifted-harmonic decomposition.  The labels are degree-local harmonic
basis labels, independent of the target slice level `k`; support restriction is
handled by the coherent degree-block interface. -/
noncomputable def
    canonicalSliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData :
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.{uSlice} where
  card := fun F => Nat.card F
  card_eq := by
    intro F _instFintype _instDecidableEq
    exact Nat.card_eq_fintype_card (α := F)
  BlockIndex := fun F ell => ULift.{uSlice} (canonicalHarmonicBasisIndex F ell)
  blockIndex_fintype := by
    intro F ell
    classical
    infer_instance
  harmonic := by
    intro F _instFintype _instDecidableEq ell i
    exact canonicalHarmonicBasisVector F ell i.down
  harmonic_ne_zero := by
    intro F _instFintype _instDecidableEq ell i
    exact canonicalHarmonicBasisVector_ne_zero F ell i.down
  lift_orthogonal_same_degree := by
    intro F _instFintype _instDecidableEq k ell hKCard hEllK hEllComp i j hij
    have hdown : i.down ≠ j.down := by
      intro h
      apply hij
      cases i
      cases j
      cases h
      rfl
    exact canonicalHarmonicBasisVector_lift_orthogonal
      F hKCard hEllK hEllComp hdown
  lift_span_degree := by
    intro F _instFintype _instDecidableEq k ell hKCard hEllK hEllComp
    classical
    have hRange :
        Set.range
            (fun i : ULift.{uSlice} (canonicalHarmonicBasisIndex F ell) =>
              fun A : Slice F k =>
                (canonicalHarmonicBasisVector F ell i.down).lift A.1) =
          Set.range
            (fun i : canonicalHarmonicBasisIndex F ell =>
              fun A : Slice F k =>
                (canonicalHarmonicBasisVector F ell i).lift A.1) := by
      ext v
      constructor
      · intro hv
        rcases hv with ⟨i, rfl⟩
        exact ⟨i.down, rfl⟩
      · intro hv
        rcases hv with ⟨i, rfl⟩
        exact ⟨ULift.up i, rfl⟩
    rw [hRange]
    exact canonicalHarmonicBasisVector_lift_span F hKCard hEllK hEllComp

/-- Canonical coherent degree-block basis form of the full Johnson
lifted-harmonic decomposition. -/
noncomputable def
    canonicalSliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData :
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toCoherentDegreeBlockBasisData
    canonicalSliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData

/-- Canonical coherent orthogonal-basis form of the full Johnson
lifted-harmonic decomposition. -/
noncomputable def
    canonicalSliceJohnsonFullLiftedHarmonicCoherentOrthogonalBasisData :
    SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toBasisData
    canonicalSliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData

/-- Canonical coherent full Johnson lifted-harmonic orthogonal decomposition. -/
noncomputable def canonicalSliceJohnsonFullLiftedHarmonicCoherentOrthogonalData :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toFullData
    canonicalSliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData

set_option linter.unusedVariables false in
theorem SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.lift_mem_degree
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F]
    {ell k : Nat} (h : Harmonic F ell) :
    (fun A : Slice F k => h.lift A.1) ∈
      liftedHarmonicSubmodule F ell k := by
  classical
  rw [mem_liftedHarmonicSubmodule]
  refine ⟨h.toFun, (mem_harmonicSubmodule (E := F)).mpr h.lowerShadow_zero, ?_⟩
  funext A
  simp [Harmonic.lift]

set_option linter.unusedVariables false in
theorem SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.finiteInner_lift_eq_zero_of_degree_ne
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F]
    {ell ell' k : Nat}
    (h : Harmonic F ell) (h' : Harmonic F ell')
    (hEll : ell ≤ k) (hEll' : ell' ≤ k)
    (hdeg : ell ≠ ell') :
    finiteInner
        (fun A : Slice F k => h.lift A.1)
        (fun A : Slice F k => h'.lift A.1) = 0 := by
  exact
    liftedHarmonicSubmodule_degreeBlocks_orthogonal
      (E := F) hdeg
      (fun A : Slice F k => h.lift A.1)
      (SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.lift_mem_degree
        (B := B) F h)
      (fun A : Slice F k => h'.lift A.1)
      (SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.lift_mem_degree
        (B := B) F h')

theorem SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.finiteInner_product_lift_eq_zero_of_degree_ne
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    {ell ell' m m' a b : Nat}
    (h : Harmonic P ell) (h' : Harmonic P ell')
    (g : Harmonic Q m) (g' : Harmonic Q m')
    (hEll : ell ≤ a) (hEll' : ell' ≤ a)
    (hM : m ≤ b) (hM' : m' ≤ b)
    (hdeg : (ell, m) ≠ (ell', m')) :
    finiteInner
        (fun z : Slice P a × Slice Q b => h.lift z.1.1 * g.lift z.2.1)
        (fun z : Slice P a × Slice Q b => h'.lift z.1.1 * g'.lift z.2.1) = 0 := by
  classical
  change
    finiteInner
        (fun z : Slice P a × Slice Q b =>
          (fun A : Slice P a => h.lift A.1) z.1 *
            (fun B : Slice Q b => g.lift B.1) z.2)
        (fun z : Slice P a × Slice Q b =>
          (fun A : Slice P a => h'.lift A.1) z.1 *
            (fun B : Slice Q b => g'.lift B.1) z.2) = 0
  rw [finiteInner_prod_tensor
    (α := Slice P a) (β := Slice Q b)
    (f := fun A : Slice P a => h.lift A.1)
    (f' := fun A : Slice P a => h'.lift A.1)
    (g := fun B : Slice Q b => g.lift B.1)
    (g' := fun B : Slice Q b => g'.lift B.1)]
  by_cases hEllEq : ell = ell'
  · have hMNe : m ≠ m' := by
      intro hMEq
      exact hdeg (by simp [hEllEq, hMEq])
    rw [
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.finiteInner_lift_eq_zero_of_degree_ne
        (B := B) Q g g' hM hM' hMNe]
    ring
  · rw [
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.finiteInner_lift_eq_zero_of_degree_ne
        (B := B) P h h' hEll hEll' hEllEq]
    ring

def SliceJohnsonLiftedHarmonicOrthogonalData.interiorFullDegree
    (G : SliceJohnsonLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) (k : Nat) :
    Option (G.Index F k) → Nat
  | none => 0
  | some a => G.degree F k a

/-- Local interior form of the full Johnson `L^2` decomposition obtained from
the mean-zero projection-resolution package by adjoining the constant direction.  This is
the mathematically relevant full-space bridge; the global
`SliceJohnsonFullLiftedHarmonicOrthogonalData` structure additionally needs a
single type-family for all, including boundary, slices. -/
noncomputable def SliceJohnsonLiftedHarmonicOrthogonalData.interiorFullDecomposition
    (G : SliceJohnsonLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (hk0 : 0 < k) (hkF : k < Fintype.card F) :
    letI : Fintype (G.Index F k) := G.index_fintype F k
    OrthogonalDecomposition (Ω := Slice F k) (Option (G.Index F k)) := by
  classical
  letI : Fintype (G.Index F k) := G.index_fintype F k
  letI : Nonempty (Slice F k) :=
    nonempty_slice_of_le_card (E := F) (k := k) (Nat.le_of_lt hkF)
  exact
    MeanZeroOrthogonalDecomposition.toFullWithConstant
      (Ω := Slice F k) (G.decomposition F k hk0 hkF)

theorem SliceJohnsonLiftedHarmonicOrthogonalData.interiorFull_vec_mem_lifted
    (G : SliceJohnsonLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (hk0 : 0 < k) (hkF : k < Fintype.card F)
    (a : Option (G.Index F k)) :
    letI : Fintype (G.Index F k) := G.index_fintype F k
    (G.interiorFullDecomposition F k hk0 hkF).vec a ∈
      liftedHarmonicSubmodule F (G.interiorFullDegree F k a) k := by
  classical
  letI : Fintype (G.Index F k) := G.index_fintype F k
  cases a with
  | none =>
      change
        (fun _ : Slice F k => (1 : Rat)) ∈
          liftedHarmonicSubmodule F 0 k
      exact
        constant_mem_liftedHarmonicSubmodule_zero
          (E := F) (a := k) (g := fun _ : Slice F k => (1 : Rat))
          (by intro A B; rfl)
  | some a =>
      change
        (G.decomposition F k hk0 hkF).vec a ∈
          liftedHarmonicSubmodule F (G.degree F k a) k
      exact G.vec_mem_lifted F k hk0 hkF a

theorem SliceJohnsonLiftedHarmonicOrthogonalData.interiorFull_degree_le_level
    (G : SliceJohnsonLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (hk0 : 0 < k) (hkF : k < Fintype.card F)
    (a : Option (G.Index F k)) :
    G.interiorFullDegree F k a ≤ k := by
  cases a with
  | none =>
      simp [SliceJohnsonLiftedHarmonicOrthogonalData.interiorFullDegree]
  | some a =>
      simpa [SliceJohnsonLiftedHarmonicOrthogonalData.interiorFullDegree]
        using G.degree_le_level F k hk0 hkF a

theorem SliceJohnsonLiftedHarmonicOrthogonalData.interiorFull_degree_le_complement
    (G : SliceJohnsonLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (hk0 : 0 < k) (hkF : k < Fintype.card F)
    (a : Option (G.Index F k)) :
    G.interiorFullDegree F k a ≤ Fintype.card F - k := by
  cases a with
  | none =>
      simp [SliceJohnsonLiftedHarmonicOrthogonalData.interiorFullDegree]
  | some a =>
      simpa [SliceJohnsonLiftedHarmonicOrthogonalData.interiorFullDegree]
        using G.degree_le_complement F k hk0 hkF a

/-- Boundary full-space decomposition for a non-interior slice.  Such a slice is
subsingleton, so the coordinate-vector decomposition is already a degree-zero
lifted harmonic decomposition. -/
noncomputable def sliceBoundaryFullDecomposition
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (_hnot : ¬ (0 < k ∧ k < Fintype.card F)) :
    OrthogonalDecomposition (Ω := Slice F k) (Slice F k) :=
  OrthogonalDecomposition.piSingle (Ω := Slice F k)

theorem sliceBoundaryFullDecomposition_vec_mem_lifted
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (hnot : ¬ (0 < k ∧ k < Fintype.card F))
    (A : Slice F k) :
    (sliceBoundaryFullDecomposition F k hnot).vec A ∈
      liftedHarmonicSubmodule F 0 k := by
  classical
  letI : Subsingleton (Slice F k) :=
    subsingleton_slice_of_not_interior (E := F) k hnot
  change piSingleRat (Ω := Slice F k) A ∈ liftedHarmonicSubmodule F 0 k
  exact
    piSingle_mem_liftedHarmonicSubmodule_zero_of_subsingleton
      (E := F) (a := k) A

noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.toMeanZeroData
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice}) :
    SliceJohnsonLiftedHarmonicOrthogonalData.{uSlice} where
  Index := fun F k => {a : G.Index F k // 0 < G.degree F k a}
  index_fintype := by
    intro F _instFintype _instDecidableEq k
    classical
    letI : Fintype (G.Index F k) := G.index_fintype F k
    infer_instance
  degree := fun F k a => G.degree F k a.1
  decomposition := by
    intro F _instFintype _instDecidableEq k _hk0 hkF
    classical
    letI : Fintype (G.Index F k) := G.index_fintype F k
    exact
      OrthogonalDecomposition.toMeanZeroPositiveDegree
        (Ω := Slice F k) (G.decomposition F k) (G.degree F k)
        (by
          intro a hpos
          exact
            finiteMeanZero_of_mem_liftedHarmonicSubmodule_of_pos
              (E := F) (ell := G.degree F k a) (a := k) hpos
              (G.vec_mem_lifted F k a))
        (by
          intro a hzero
          exact
            liftedHarmonicSubmodule_zero_constant
              (E := F) (a := k)
              (by simpa [hzero] using G.vec_mem_lifted F k a))
  vec_mem_lifted := by
    intro F _instFintype _instDecidableEq k _hk0 _hkF a
    exact G.vec_mem_lifted F k a.1
  degree_pos := by
    intro F _instFintype _instDecidableEq k _hk0 _hkF a
    exact a.2
  degree_le_level := by
    intro F _instFintype _instDecidableEq k _hk0 _hkF a
    exact G.degree_le_level F k a.1
  degree_le_complement := by
    intro F _instFintype _instDecidableEq k _hk0 hkF a
    exact G.degree_le_complement F k hkF a.1

noncomputable def SliceJohnsonLiftedHarmonicOrthogonalData.toMovingLiftedHarmonicSpectralData
    (G : SliceJohnsonLiftedHarmonicOrthogonalData.{uSlice}) :
    SliceJohnsonMovingLiftedHarmonicSpectralData.{uSlice} where
  Index := G.Index
  index_fintype := G.index_fintype
  degree := G.degree
  decomposition := by
    intro F _instFintype _instDecidableEq k hk0 hkF
    classical
    letI : Fintype (G.Index F k) := G.index_fintype F k
    let D := G.decomposition F k hk0 hkF
    exact
      MeanZeroOrthogonalDecomposition.toMeanZeroSpectralDecomposition
        (Ω := Slice F k) D
        (sliceCrossingOrderedDistinctSwapLinear (E := F) k)
        (fun a =>
          johnsonMovingHarmonicEigenvalue
            (Fintype.card F) k (G.degree F k a))
        (by
          intro a
          have hMem := G.vec_mem_lifted F k hk0 hkF a
          rw [mem_liftedHarmonicSubmodule] at hMem
          rcases hMem with ⟨h, hhSub, hLiftEq⟩
          have hh : LowerShadowZero (E := F) (G.degree F k a) h :=
            (mem_harmonicSubmodule (E := F)).mp hhSub
          have hFormula :
              sliceCrossingOrderedDistinctSwapOperator (E := F) k (D.vec a) =
                fun L =>
                  johnsonMovingHarmonicEigenvalue
                      (Fintype.card F) k (G.degree F k a) *
                    D.vec a L := by
            rw [← hLiftEq]
            funext L
            exact
              sliceCrossingOrderedDistinctSwapOperator_liftToSliceLinear_apply
                (E := F) (ell := G.degree F k a) (k := k)
                hk0 hkF
                (G.degree_le_level F k hk0 hkF a)
                (G.degree_le_complement F k hk0 hkF a)
                (h := h) hh L
          simpa using hFormula)
  vec_mem_lifted := by
    intro F _instFintype _instDecidableEq k hk0 hkF a
    exact G.vec_mem_lifted F k hk0 hkF a
  degree_pos := G.degree_pos
  degree_le_level := G.degree_le_level
  degree_le_complement := G.degree_le_complement

noncomputable def SliceJohnsonLiftedHarmonicOrthogonalData.toGapData
    (G : SliceJohnsonLiftedHarmonicOrthogonalData.{uSlice}) :
    SliceJohnsonMovingGapData.{uSlice} :=
  SliceJohnsonMovingLiftedHarmonicSpectralData.toGapData
    (SliceJohnsonLiftedHarmonicOrthogonalData.toMovingLiftedHarmonicSpectralData G)

noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.toMovingLiftedHarmonicSpectralData
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice}) :
    SliceJohnsonMovingLiftedHarmonicSpectralData.{uSlice} :=
  SliceJohnsonLiftedHarmonicOrthogonalData.toMovingLiftedHarmonicSpectralData
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.toMeanZeroData G)

noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.toGapData
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice}) :
    SliceJohnsonMovingGapData.{uSlice} :=
  SliceJohnsonMovingLiftedHarmonicSpectralData.toGapData
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.toMovingLiftedHarmonicSpectralData G)

noncomputable def SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toMeanZeroData
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice}) :
    SliceJohnsonLiftedHarmonicOrthogonalData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.toMeanZeroData
    (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)

noncomputable def
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toMovingLiftedHarmonicSpectralData
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice}) :
    SliceJohnsonMovingLiftedHarmonicSpectralData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.toMovingLiftedHarmonicSpectralData
    (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)

noncomputable def SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toGapData
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice}) :
    SliceJohnsonMovingGapData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.toGapData
    (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)

end SignedAllocationState

end KTV.Johnson
