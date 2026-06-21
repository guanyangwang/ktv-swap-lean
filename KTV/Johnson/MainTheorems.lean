import KTV.Johnson.Connectivity
import KTV.Johnson.FiberSigned

open scoped BigOperators

namespace KTV.Johnson

universe uMain

theorem fixedMarginDistinctRowPairHeatBathGenerator_gap_card
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col) :
    GeneratorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator M)
      ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat)) :=
  fixedMarginDistinctRowPairHeatBathGenerator_gap_of_triple_nonempty_fiberOperatorGapCertificates_connected_card
    (M := M)
    (fun T hT _ hb =>
      (FixedMarginRowSetFiberMixedHarmonicSectorsCertificate.of_nonempty_auto
        (M := M) (T := T) hT hb).toOperatorGapCertificate)
    (fixedMarginOrderedDistinctRectangleStepConnected_canonical M)

theorem fixedMarginOrderedDistinctRectangleSwapOperator_gap_half_colPair_card
    {Row Col : Type uMain} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    OperatorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M)
      (((1 : Rat) / (((Fintype.card Col).choose 2 : Rat) / 2)) *
        ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat))) := by
  have hHeatGenerator :
      GeneratorSpectralGapAtLeast
        (Ω := FixedMarginState M)
        (fixedMarginDistinctRowPairHeatBathGenerator M)
        ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat)) :=
    fixedMarginDistinctRowPairHeatBathGenerator_gap_card M
  have hHeatOperator :
      OperatorSpectralGapAtLeast
        (Ω := FixedMarginState M)
        (fixedMarginDistinctRowPairHeatBathOperator M)
        ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat)) :=
    operatorSpectralGapAtLeast_of_generatorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator_relation M)
      hHeatGenerator
  let C :=
    SignedAllocationState.FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginCanonicalJohnsonHalfColumnPair
      (M := M)
  have hSwap :=
    operatorSwapGap_from_heatBathGap_and_swapDirichletComparisonOnMeanZero
      (Ω := FixedMarginState M) C hHeatOperator
  have hCcol :
      C.colPairCount = (((Fintype.card Col).choose 2 : Rat) / 2) := by
    simp [C,
      SignedAllocationState.FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginCanonicalJohnsonHalfColumnPair,
      FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedConcreteFiberwiseCenteredGap,
      FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedConcreteCenteredGap,
      FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedSelfAdjointCenteredGap,
      FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedComparisonData,
      FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedLocal,
      FiniteSwapDirichletComparisonOnMeanZeroData.ofAverageLocal]
  simpa [hCcol] using hSwap

theorem fixedMarginOrderedDistinctRectangleLazySwapOperator_gap_card
    {Row Col : Type uMain} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    OperatorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginOrderedDistinctRectangleLazySwapOperator M)
      (((1 : Rat) / ((Fintype.card Col).choose 2 : Rat)) *
        ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat))) := by
  let colPairCount : Rat := ((Fintype.card Col).choose 2 : Rat)
  let rowGap : Rat := (1 : Rat) / ((Fintype.card Row).choose 2 : Rat)
  have hActive :
      OperatorSpectralGapAtLeast
        (Ω := FixedMarginState M)
        (fixedMarginOrderedDistinctRectangleSwapOperator M)
        (((1 : Rat) / (colPairCount / 2)) * rowGap) := by
    simpa [colPairCount, rowGap] using
      fixedMarginOrderedDistinctRectangleSwapOperator_gap_half_colPair_card M
  refine
    operatorSpectralGapAtLeast_of_scaled_dirichlet
      (Ω := FixedMarginState M)
      (Tactive := fixedMarginOrderedDistinctRectangleSwapOperator M)
      (Tlazy := fixedMarginOrderedDistinctRectangleLazySwapOperator M)
      (scale := ((1 : Rat) / 2))
      (activeGap := (((1 : Rat) / (colPairCount / 2)) * rowGap))
      (targetGap := (((1 : Rat) / colPairCount) * rowGap))
      (by norm_num) ?_ ?_ hActive
  · have hColPos : 0 < colPairCount := by
      simpa [colPairCount] using choose_two_pos_of_nonempty_orderedDistinctPair Col
    have hColNe : colPairCount ≠ 0 := ne_of_gt hColPos
    have hEq :
        ((1 : Rat) / colPairCount) * rowGap =
          ((1 : Rat) / 2) * (((1 : Rat) / (colPairCount / 2)) * rowGap) := by
      field_simp [hColNe]
    rw [hEq]
  · intro f
    exact
      finiteOperatorDirichlet_eq_scaled_of_operator_eq_convexCombination
        (Ω := FixedMarginState M)
        (scale := ((1 : Rat) / 2))
        (Tactive := fixedMarginOrderedDistinctRectangleSwapOperator M)
        (Tlazy := fixedMarginOrderedDistinctRectangleLazySwapOperator M)
        (fixedMarginOrderedDistinctRectangleLazySwapOperator_apply_eq_operatorConvexCombination
          (M := M))
        f

end KTV.Johnson
