import KTV.Johnson.BinaryMatrix.HeatBath

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

section BinaryMatrixModel

variable {Row Col : Type*} [Fintype Row] [DecidableEq Row]
  [Fintype Col] [DecidableEq Col]

noncomputable def fixedMarginRowTripleHeatBathOperator
    {M : FixedMarginModel Row Col}
    (t : OrderedDistinctTriple Row) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  finiteCondExp (fixedMarginRowTripleOutsideKey (M := M) t)

theorem fixedMarginRowTripleHeatBathOperator_eq_zero_iff_fiber_sum_eq_zero
    {M : FixedMarginModel Row Col}
    (t : OrderedDistinctTriple Row) (g : FixedMarginState M → Rat) :
    fixedMarginRowTripleHeatBathOperator (M := M) t g = 0 ↔
      ∀ X : FixedMarginState M,
        (∑ Y ∈
          fiberFinset (fixedMarginRowTripleOutsideKey (M := M) t)
            (fixedMarginRowTripleOutsideKey (M := M) t X),
          g Y) = 0 := by
  unfold fixedMarginRowTripleHeatBathOperator
  exact
    finiteCondExp_eq_zero_iff_fiber_sum_eq_zero
      (Ω := FixedMarginState M)
      (key := fixedMarginRowTripleOutsideKey (M := M) t) g

noncomputable def fixedMarginRowTripleHeatBathGenerator
    {M : FixedMarginModel Row Col}
    (t : OrderedDistinctTriple Row) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  projectionGenerator (fixedMarginRowTripleOutsideKey (M := M) t)

noncomputable def fixedMarginDistinctRowPairHeatBathOperator
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  averageProjectionOperator
    (fun p : OrderedDistinctPair Row =>
      fixedMarginRowPairOutsideKey (M := M) p)

noncomputable def fixedMarginDistinctRowPairHeatBathGenerator
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  averageProjectionGenerator
    (fun p : OrderedDistinctPair Row =>
      fixedMarginRowPairOutsideKey (M := M) p)

noncomputable def fixedMarginDistinctRowTripleHeatBathOperator
    [Nonempty (OrderedDistinctTriple Row)]
    (M : FixedMarginModel Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  averageProjectionOperator
    (fun t : OrderedDistinctTriple Row =>
      fixedMarginRowTripleOutsideKey (M := M) t)

noncomputable def fixedMarginDistinctRowTripleHeatBathGenerator
    [Nonempty (OrderedDistinctTriple Row)]
    (M : FixedMarginModel Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  averageProjectionGenerator
    (fun t : OrderedDistinctTriple Row =>
      fixedMarginRowTripleOutsideKey (M := M) t)

theorem fixedMarginDistinctRowPairHeatBathGenerator_relation
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col) :
    OperatorGeneratorRelation
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginDistinctRowPairHeatBathGenerator M) :=
  averageProjectionGenerator_relation
    (Ω := FixedMarginState M)
    (fun p : OrderedDistinctPair Row =>
      fixedMarginRowPairOutsideKey (M := M) p)

theorem fixedMarginDistinctRowTripleHeatBathGenerator_relation
    [Nonempty (OrderedDistinctTriple Row)]
    (M : FixedMarginModel Row Col) :
    OperatorGeneratorRelation
      (fixedMarginDistinctRowTripleHeatBathOperator M)
      (fixedMarginDistinctRowTripleHeatBathGenerator M) :=
  averageProjectionGenerator_relation
    (Ω := FixedMarginState M)
    (fun t : OrderedDistinctTriple Row =>
      fixedMarginRowTripleOutsideKey (M := M) t)

theorem finiteGeneratorDirichlet_fixedMarginDistinctRowPairHeatBathGenerator
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat) :
    finiteGeneratorDirichlet
        (fixedMarginDistinctRowPairHeatBathGenerator M) f =
      (∑ p : OrderedDistinctPair Row,
          finiteOperatorDirichlet
            (fixedMarginRowPairHeatBathOperator (M := M) p) f) /
        (Fintype.card (OrderedDistinctPair Row) : Rat) := by
  unfold fixedMarginDistinctRowPairHeatBathGenerator
    fixedMarginRowPairHeatBathOperator
  exact
    finiteGeneratorDirichlet_averageProjectionGenerator
      (Ω := FixedMarginState M)
      (fun p : OrderedDistinctPair Row =>
        fixedMarginRowPairOutsideKey (M := M) p) f

theorem fixedMarginDistinctRowPairHeatBathGenerator_gap_of_scaled_sum_dirichlet_lower
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col) {rowPairCount : Rat}
    (hCountPos : 0 < rowPairCount)
    (hLower :
      ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
        ((Fintype.card (OrderedDistinctPair Row) : Rat) / rowPairCount) *
            finiteInner f f ≤
          ∑ p : OrderedDistinctPair Row,
            finiteOperatorDirichlet
              (fixedMarginRowPairHeatBathOperator (M := M) p) f) :
    GeneratorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator M)
      ((1 : Rat) / rowPairCount) := by
  unfold fixedMarginDistinctRowPairHeatBathGenerator
  refine
    generatorSpectralGapAtLeast_averageProjectionGenerator_of_scaled_sum_dirichlet_lower
      (Ω := FixedMarginState M)
      (fun p : OrderedDistinctPair Row =>
        fixedMarginRowPairOutsideKey (M := M) p)
      hCountPos ?_
  intro f hf0
  simpa [fixedMarginRowPairHeatBathOperator] using hLower f hf0

theorem fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_inner_lower
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col) {rowPairCount : Rat}
    (hCountPos : 0 < rowPairCount)
    (hLower :
      ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
        ((Fintype.card (OrderedDistinctPair Row) : Rat) / rowPairCount) *
            finiteInner f f ≤
          finiteInner f (fixedMarginRowPairHeatBathResidualSum M f)) :
    GeneratorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator M)
      ((1 : Rat) / rowPairCount) := by
  exact
    fixedMarginDistinctRowPairHeatBathGenerator_gap_of_scaled_sum_dirichlet_lower
      (M := M) hCountPos
      (by
        intro f hf0
        have h := hLower f hf0
        rw [fixedMarginRowPairHeatBathResidualSum_inner_eq_sum_dirichlet M f] at h
        exact h)

/-- Card-normalized row-pair heat-bath generator gap from a residual-sum
Poincare inequality.  This fixes the row-pair count to the unordered value
`choose |Row| 2`; the residual sum itself is still over ordered row pairs, so
the hypothesis carries the factor `card (OrderedDistinctPair Row) / choose`.
-/
theorem fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_inner_lower_card
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    (hLower :
      ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
        ((Fintype.card (OrderedDistinctPair Row) : Rat) /
            ((Fintype.card Row).choose 2 : Rat)) *
            finiteInner f f ≤
          finiteInner f (fixedMarginRowPairHeatBathResidualSum M f)) :
    GeneratorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator M)
      ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat)) :=
  fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_inner_lower
    (M := M)
    (rowPairCount := ((Fintype.card Row).choose 2 : Rat))
    (choose_two_pos_of_nonempty_orderedDistinctPair Row)
    hLower

noncomputable def FiniteTriangleReductionOperatorData.ofFixedMarginRowPairScaledDirichletLower
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    {L3 : (FixedMarginState M → Rat) → (FixedMarginState M → Rat)}
    {rowPairCount : Rat}
    (hCountPos : 0 < rowPairCount)
    (hLower :
      ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
        ((Fintype.card (OrderedDistinctPair Row) : Rat) / rowPairCount) *
            finiteInner f f ≤
          ∑ p : OrderedDistinctPair Row,
            finiteOperatorDirichlet
              (fixedMarginRowPairHeatBathOperator (M := M) p) f) :
    FiniteTriangleReductionOperatorData
      (Ω := FixedMarginState M) L3
      (fixedMarginDistinctRowPairHeatBathGenerator M) :=
  FiniteTriangleReductionOperatorData.ofHeatBathGeneratorGap
    (Ω := FixedMarginState M)
    (L3 := L3)
    (LH := fixedMarginDistinctRowPairHeatBathGenerator M)
    hCountPos
    (fixedMarginDistinctRowPairHeatBathGenerator_gap_of_scaled_sum_dirichlet_lower
      (M := M) hCountPos hLower)

noncomputable def FiniteTriangleReductionOperatorData.ofFixedMarginRowPairResidualSumLower
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    {L3 : (FixedMarginState M → Rat) → (FixedMarginState M → Rat)}
    {rowPairCount : Rat}
    (hCountPos : 0 < rowPairCount)
    (hLower :
      ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
        ((Fintype.card (OrderedDistinctPair Row) : Rat) / rowPairCount) *
            finiteInner f f ≤
          finiteInner f (fixedMarginRowPairHeatBathResidualSum M f)) :
    FiniteTriangleReductionOperatorData
      (Ω := FixedMarginState M) L3
      (fixedMarginDistinctRowPairHeatBathGenerator M) :=
  FiniteTriangleReductionOperatorData.ofHeatBathGeneratorGap
    (Ω := FixedMarginState M)
    (L3 := L3)
    (LH := fixedMarginDistinctRowPairHeatBathGenerator M)
    hCountPos
    (fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_inner_lower
      (M := M) hCountPos hLower)

/-- Card-normalized Section 4 operator data from a residual-sum Poincare
inequality.  This is the direct target for the all-row three-row reduction:
after proving the residual-sum lower bound with row-pair count
`choose |Row| 2`, the generic assembly can consume this certificate. -/
noncomputable def FiniteTriangleReductionOperatorData.ofFixedMarginRowPairResidualSumLower_card
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    {L3 : (FixedMarginState M → Rat) → (FixedMarginState M → Rat)}
    (hLower :
      ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
        ((Fintype.card (OrderedDistinctPair Row) : Rat) /
            ((Fintype.card Row).choose 2 : Rat)) *
            finiteInner f f ≤
          finiteInner f (fixedMarginRowPairHeatBathResidualSum M f)) :
    FiniteTriangleReductionOperatorData
      (Ω := FixedMarginState M) L3
      (fixedMarginDistinctRowPairHeatBathGenerator M) :=
  FiniteTriangleReductionOperatorData.ofHeatBathGeneratorGap
    (Ω := FixedMarginState M)
    (L3 := L3)
    (LH := fixedMarginDistinctRowPairHeatBathGenerator M)
    (choose_two_pos_of_nonempty_orderedDistinctPair Row)
    (fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_inner_lower_card
      (M := M) hLower)

/-- Card-normalized row-pair heat-bath generator gap from the real scaled
quadratic form for the ordered residual sum `Q = ∑_p (Id - E_p)`.

The ordered normalization is explicit: the real spectral bridge gives
`2 * ||f||^2 <= <f,Qf>`, and
`card (OrderedDistinctPair Row) / choose |Row| 2 = 2` rewrites this to the
Poincare inequality consumed by the heat-bath generator. -/
theorem fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_real_scaled_quadratic_card
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    (hQuadratic :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          (2 : ℝ) *
              finiteInnerEuclidean F
                (ratLinearMapEuclideanExtension
                  (Ω := FixedMarginState M)
                  (fixedMarginRowPairHeatBathResidualSumLinear M) F) ≤
            finiteInnerEuclidean
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F)
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F))
    (hNonneg :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          0 ≤ finiteInnerEuclidean F
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F))
    (hKer :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0 →
            F = 0) :
    GeneratorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator M)
      ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat)) := by
  classical
  refine
    fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_inner_lower_card
      (M := M) ?_
  intro f hf0
  have hRay :
      (2 : Rat) * finiteInner f f ≤
        finiteInner f (fixedMarginRowPairHeatBathResidualSumLinear M f) :=
    rayleighLowerOnMeanZero_of_canonicalEuclidean_scaled_quadratic_nonneg_kernel
      (Ω := FixedMarginState M)
      (T := fixedMarginRowPairHeatBathResidualSumLinear M)
      (bound := (2 : Rat))
      (fixedMarginRowPairHeatBathResidualSumLinear_selfAdjoint M)
      (fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_preserves_finiteMeanZero M)
      hQuadratic hNonneg hKer f hf0
  rw [fixedMarginRowPairHeatBathResidualSumLinear_apply] at hRay
  change
    ((Fintype.card (OrderedDistinctPair Row) : Rat) /
        ((Fintype.card Row).choose 2 : Rat)) *
        finiteInner f f ≤
      finiteInner f (fixedMarginRowPairHeatBathResidualSum M f)
  rw [orderedDistinctPair_card_rat_div_choose_eq_two Row]
  exact hRay

noncomputable def FiniteTriangleReductionOperatorData.ofFixedMarginRowPairResidualSumRealScaledQuadratic_card
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    {L3 : (FixedMarginState M → Rat) → (FixedMarginState M → Rat)}
    (hQuadratic :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          (2 : ℝ) *
              finiteInnerEuclidean F
                (ratLinearMapEuclideanExtension
                  (Ω := FixedMarginState M)
                  (fixedMarginRowPairHeatBathResidualSumLinear M) F) ≤
            finiteInnerEuclidean
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F)
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F))
    (hNonneg :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          0 ≤ finiteInnerEuclidean F
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F))
    (hKer :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0 →
            F = 0) :
    FiniteTriangleReductionOperatorData
      (Ω := FixedMarginState M) L3
      (fixedMarginDistinctRowPairHeatBathGenerator M) :=
  FiniteTriangleReductionOperatorData.ofHeatBathGeneratorGap
    (Ω := FixedMarginState M)
    (L3 := L3)
    (LH := fixedMarginDistinctRowPairHeatBathGenerator M)
    (choose_two_pos_of_nonempty_orderedDistinctPair Row)
    (fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_real_scaled_quadratic_card
      (M := M) hQuadratic hNonneg hKer)

/-- Same card-normalized Section 4 gap wrapper, but with positivity of the
ordered residual sum supplied by the residual-projection construction itself.
The remaining analytic inputs are the strong quadratic inequality and kernel
triviality on the mean-zero Euclidean subspace. -/
theorem fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_real_scaled_quadratic_kernel_card
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    (hQuadratic :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          (2 : ℝ) *
              finiteInnerEuclidean F
                (ratLinearMapEuclideanExtension
                  (Ω := FixedMarginState M)
                  (fixedMarginRowPairHeatBathResidualSumLinear M) F) ≤
            finiteInnerEuclidean
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F)
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F))
    (hKer :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0 →
            F = 0) :
    GeneratorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator M)
      ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat)) :=
  fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_real_scaled_quadratic_card
    (M := M)
    hQuadratic
    (fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_nonneg M)
    hKer

/-- Card-normalized Section 4 operator data from the real residual-sum
quadratic inequality and kernel triviality.  The nonnegativity input is no
longer external. -/
noncomputable def FiniteTriangleReductionOperatorData.ofFixedMarginRowPairResidualSumRealScaledQuadraticKernel_card
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    {L3 : (FixedMarginState M → Rat) → (FixedMarginState M → Rat)}
    (hQuadratic :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          (2 : ℝ) *
              finiteInnerEuclidean F
                (ratLinearMapEuclideanExtension
                  (Ω := FixedMarginState M)
                  (fixedMarginRowPairHeatBathResidualSumLinear M) F) ≤
            finiteInnerEuclidean
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F)
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F))
    (hKer :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0 →
            F = 0) :
    FiniteTriangleReductionOperatorData
      (Ω := FixedMarginState M) L3
      (fixedMarginDistinctRowPairHeatBathGenerator M) :=
  FiniteTriangleReductionOperatorData.ofHeatBathGeneratorGap
    (Ω := FixedMarginState M)
    (L3 := L3)
    (LH := fixedMarginDistinctRowPairHeatBathGenerator M)
    (choose_two_pos_of_nonempty_orderedDistinctPair Row)
    (fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_real_scaled_quadratic_kernel_card
      (M := M) hQuadratic hKer)

theorem fixedMarginDistinctRowPairHeatBathGenerator_gap_of_triple_local_eigenvalue_eq_zero_or_ge_kernel_card
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    (hLocalEig :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        ∀ μ : ℝ,
          Module.End.HasEigenvalue
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)) μ →
            μ = 0 ∨ (2 : ℝ) ≤ μ)
    (hKer :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        finiteMeanZeroEuclidean F →
          ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0 →
            F = 0) :
    GeneratorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator M)
      ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat)) :=
  fixedMarginDistinctRowPairHeatBathGenerator_gap_of_residualSum_real_scaled_quadratic_kernel_card
    (M := M)
    (fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_two_mul_inner_le_norm_of_triple_local_eigenvalue_eq_zero_or_ge
      (M := M) hLocalEig)
    hKer

theorem finiteGeneratorDirichlet_fixedMarginDistinctRowTripleHeatBathGenerator
    [Nonempty (OrderedDistinctTriple Row)]
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat) :
    finiteGeneratorDirichlet
        (fixedMarginDistinctRowTripleHeatBathGenerator M) f =
      (∑ t : OrderedDistinctTriple Row,
          finiteOperatorDirichlet
            (fixedMarginRowTripleHeatBathOperator (M := M) t) f) /
        (Fintype.card (OrderedDistinctTriple Row) : Rat) := by
  unfold fixedMarginDistinctRowTripleHeatBathGenerator
    fixedMarginRowTripleHeatBathOperator
  exact
    finiteGeneratorDirichlet_averageProjectionGenerator
      (Ω := FixedMarginState M)
      (fun t : OrderedDistinctTriple Row =>
        fixedMarginRowTripleOutsideKey (M := M) t) f

noncomputable def fixedMarginDistinctRectangleRowPairHeatBathOperator
    {M : FixedMarginModel Row Col}
    (i : OrderedDistinctRectangleIndex Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  fixedMarginRowPairHeatBathOperator (M := M) i.1

theorem fixedMarginDistinctRectangleRowPairHeatBathAverage_eq_rowPairHeatBath
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    averageOperator
        (fun i : OrderedDistinctRectangleIndex Row Col =>
          fixedMarginDistinctRectangleRowPairHeatBathOperator (M := M) i) =
      fixedMarginDistinctRowPairHeatBathOperator M := by
  unfold fixedMarginDistinctRectangleRowPairHeatBathOperator
    fixedMarginRowPairHeatBathOperator fixedMarginDistinctRowPairHeatBathOperator
  exact averageOperator_prod_left
    (Ω := FixedMarginState M)
    (T := fun p : OrderedDistinctPair Row =>
      finiteCondExp (fixedMarginRowPairOutsideKey (M := M) p))

noncomputable def fixedMarginRowPairOrderedDistinctColumnSwapOperator
    [Nonempty (OrderedDistinctPair Col)]
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  averageOperator
    (fun c : OrderedDistinctPair Col =>
      fixedMarginOrderedDistinctRectangleStepOperator (M := M) (p, c))

theorem fixedMarginOrderedDistinctRectangleSwapOperator_eq_average_rowPairColumnSwap
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    fixedMarginOrderedDistinctRectangleSwapOperator M =
      averageOperator
        (fun p : OrderedDistinctPair Row =>
          fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p) := by
  funext f
  calc
    fixedMarginOrderedDistinctRectangleSwapOperator M f =
        averageOperator
          (fun i : OrderedDistinctRectangleIndex Row Col =>
            fixedMarginOrderedDistinctRectangleStepOperator (M := M) i) f := by
          unfold fixedMarginOrderedDistinctRectangleStepOperator
          exact fixedMarginOrderedDistinctRectangleSwapKernel_apply_eq_averageOperator M f
    _ =
        averageOperator
          (fun p : OrderedDistinctPair Row =>
            fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p) f := by
          unfold fixedMarginRowPairOrderedDistinctColumnSwapOperator
          rw [averageOperator_prod_nested
            (Ω := FixedMarginState M)
            (T := fun p : OrderedDistinctPair Row =>
              fun c : OrderedDistinctPair Col =>
                fixedMarginOrderedDistinctRectangleStepOperator
                  (M := M) (p, c))]

theorem fixedMarginRowPairOutsideKey_stepOnState_orderedDistinctRectangle
    {M : FixedMarginModel Row Col}
    (i : OrderedDistinctRectangleIndex Row Col) (X : FixedMarginState M) :
    fixedMarginRowPairOutsideKey (M := M) i.1
        ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X) =
      fixedMarginRowPairOutsideKey (M := M) i.1 X := by
  funext r c
  unfold fixedMarginRowPairOutsideKey
  by_cases hrow : r = i.1.1.1 ∨ r = i.1.1.2
  · simp [hrow]
  · have hr₁ : r ≠ i.1.1.1 := fun h => hrow (Or.inl h)
    have hr₂ : r ≠ i.1.1.2 := fun h => hrow (Or.inr h)
    have hval :
        ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X).1 r c =
          swapStep X.1 i.1.1.1 i.1.1.2 i.2.1.1 i.2.1.2 r c := by
      rw [fixedMarginAllOrderedDistinctRectangles_stepOnState_val]
    simp [hrow, hval, swapStep_apply_of_row_ne X.1 hr₁ hr₂]

theorem fixedMarginRowPairHeatBathResidualSumLinear_real_eq_zero_preserves_orderedDistinctRectangle_step
    {M : FixedMarginModel Row Col}
    (F : FixedMarginState M → ℝ)
    (hQ :
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0)
    (i : OrderedDistinctRectangleIndex Row Col) (X : FixedMarginState M) :
    F ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X) =
      F X := by
  exact
    fixedMarginRowPairHeatBathResidualSumLinear_real_eq_zero_constant_on_rowPair_fiber
      (M := M) F hQ i.1
      (fixedMarginRowPairOutsideKey_stepOnState_orderedDistinctRectangle
        (M := M) i X)

noncomputable def fixedMarginOrderedDistinctRectangleStepList
    {M : FixedMarginModel Row Col} :
    List (OrderedDistinctRectangleIndex Row Col) →
      FixedMarginState M → FixedMarginState M
  | [], X => X
  | i :: steps, X =>
      fixedMarginOrderedDistinctRectangleStepList steps
        ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X)

theorem fixedMarginOrderedDistinctRectangleStepList_append
    {M : FixedMarginModel Row Col}
    (steps₁ steps₂ : List (OrderedDistinctRectangleIndex Row Col))
    (X : FixedMarginState M) :
    fixedMarginOrderedDistinctRectangleStepList (M := M) (steps₁ ++ steps₂) X =
      fixedMarginOrderedDistinctRectangleStepList (M := M) steps₂
        (fixedMarginOrderedDistinctRectangleStepList (M := M) steps₁ X) := by
  induction steps₁ generalizing X with
  | nil =>
      rfl
  | cons i steps₁ ih =>
      simp [fixedMarginOrderedDistinctRectangleStepList, ih]

def FixedMarginOrderedDistinctRectangleStepConnected
    (M : FixedMarginModel Row Col) : Prop :=
  ∀ X Y : FixedMarginState M,
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginOrderedDistinctRectangleStepList (M := M) steps X = Y

theorem fixedMarginOrderedDistinctRectangleStepConnected_of_decreasingMeasure
    {M : FixedMarginModel Row Col}
    (height : FixedMarginState M → FixedMarginState M → Nat)
    (hStep :
      ∀ X Y : FixedMarginState M, X ≠ Y →
        ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
          height
              (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
            height X Y) :
    FixedMarginOrderedDistinctRectangleStepConnected M := by
  intro X₀ Y
  let motive : Nat → Prop := fun n =>
    ∀ X : FixedMarginState M, height X Y = n →
      ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
        fixedMarginOrderedDistinctRectangleStepList (M := M) steps X = Y
  have hInd : ∀ n, motive n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih X hXn
    by_cases hXY : X = Y
    · subst X
      exact ⟨[], rfl⟩
    · rcases hStep X Y hXY with ⟨steps, hlt⟩
      let Z :=
        fixedMarginOrderedDistinctRectangleStepList (M := M) steps X
      have hlt' : height Z Y < n := by
        simpa [Z, hXn] using hlt
      rcases ih (height Z Y) hlt' Z rfl with ⟨tail, htail⟩
      refine ⟨steps ++ tail, ?_⟩
      rw [fixedMarginOrderedDistinctRectangleStepList_append]
      exact htail
  exact hInd (height X₀ Y) X₀ rfl

theorem fixedMarginRowPairHeatBathResidualSumLinear_real_eq_zero_preserves_orderedDistinctRectangle_stepList
    {M : FixedMarginModel Row Col}
    (F : FixedMarginState M → ℝ)
    (hQ :
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0)
    (steps : List (OrderedDistinctRectangleIndex Row Col))
    (X : FixedMarginState M) :
    F (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) = F X := by
  induction steps generalizing X with
  | nil =>
      rfl
  | cons i steps ih =>
      change
        F (fixedMarginOrderedDistinctRectangleStepList (M := M) steps
            ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X)) =
          F X
      calc
        F (fixedMarginOrderedDistinctRectangleStepList (M := M) steps
            ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X)) =
            F ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X) := by
              exact ih _
        _ = F X :=
            fixedMarginRowPairHeatBathResidualSumLinear_real_eq_zero_preserves_orderedDistinctRectangle_step
              (M := M) F hQ i X

theorem fixedMarginRowPairHeatBathResidualSumLinear_real_eq_zero_constant_of_orderedDistinctRectangle_connected
    {M : FixedMarginModel Row Col}
    (hConn : FixedMarginOrderedDistinctRectangleStepConnected M)
    (F : FixedMarginState M → ℝ)
    (hQ :
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0) :
    ∀ X Y : FixedMarginState M, F X = F Y := by
  intro X Y
  rcases hConn X Y with ⟨steps, hsteps⟩
  rw [← hsteps]
  exact
    (fixedMarginRowPairHeatBathResidualSumLinear_real_eq_zero_preserves_orderedDistinctRectangle_stepList
      (M := M) F hQ steps X).symm

theorem fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_kernel_trivial_of_orderedDistinctRectangle_connected
    {M : FixedMarginModel Row Col}
    (hConn : FixedMarginOrderedDistinctRectangleStepConnected M) :
    ∀ F : EuclideanSpace ℝ (FixedMarginState M),
      finiteMeanZeroEuclidean F →
        ratLinearMapEuclideanExtension
            (Ω := FixedMarginState M)
            (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0 →
          F = 0 := by
  intro F hF0 hQ
  let f : FixedMarginState M → ℝ := euclideanToFunction F
  have hQReal :
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) f = 0 := by
    calc
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) f =
          euclideanToFunction
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F) := by
            simpa [f] using
              (euclideanToFunction_ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F).symm
      _ = 0 := by
            rw [hQ]
            ext X
            simp [euclideanToFunction]
  have hConst :
      ∀ X Y : FixedMarginState M, f X = f Y :=
    fixedMarginRowPairHeatBathResidualSumLinear_real_eq_zero_constant_of_orderedDistinctRectangle_connected
      (M := M) hConn f hQReal
  have hf0 : finiteMeanZeroReal f :=
    finiteMeanZeroReal_euclideanToFunction (Ω := FixedMarginState M) hF0
  have hfzero : f = 0 := by
    by_contra hne
    rcases functionNonconstantReal_of_meanZero_ne_zero
        (Ω := FixedMarginState M) hf0 hne with ⟨X, Y, hXY⟩
    exact hXY (hConst X Y)
  ext X
  exact congrFun hfzero X

theorem fixedMarginDistinctRowPairHeatBathGenerator_gap_of_triple_local_eigenvalue_eq_zero_or_ge_connected_card
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    (hLocalEig :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        ∀ μ : ℝ,
          Module.End.HasEigenvalue
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)) μ →
            μ = 0 ∨ (2 : ℝ) ≤ μ)
    (hConn : FixedMarginOrderedDistinctRectangleStepConnected M) :
    GeneratorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator M)
      ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat)) :=
  fixedMarginDistinctRowPairHeatBathGenerator_gap_of_triple_local_eigenvalue_eq_zero_or_ge_kernel_card
    (M := M)
    hLocalEig
    (fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_kernel_trivial_of_orderedDistinctRectangle_connected
      (M := M) hConn)

theorem fixedMarginDistinctRowPairHeatBathGenerator_gap_of_triple_nonempty_fiberOperatorGapCertificates_connected_card
    [Nonempty (OrderedDistinctPair Row)]
    (M : FixedMarginModel Row Col)
    (hCert :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        ∀ b : Row → Col → Option Bool,
          (fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b).Nonempty →
            FixedMarginRowSetFiberOperatorGapCertificate M T b)
    (hConn : FixedMarginOrderedDistinctRectangleStepConnected M) :
    GeneratorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathGenerator M)
      ((1 : Rat) / ((Fintype.card Row).choose 2 : Rat)) :=
  fixedMarginDistinctRowPairHeatBathGenerator_gap_of_triple_local_eigenvalue_eq_zero_or_ge_connected_card
    (M := M)
    (fixedMarginRowPairHeatBathResidualSumOnRowSet_local_eigenvalue_eq_zero_or_ge_two_of_rowSet_centered_average_rayleigh
      (M := M)
      (by
        intro T hT
        exact
          fixedMarginRowSet_centered_average_rayleigh_of_fiberwise_gap
            (M := M) T
            (fixedMarginRowSet_fiberwise_gap_of_nonempty_fiberOperatorGapCertificates
              (M := M) T (hCert T hT))))
    hConn

noncomputable def fixedMarginRowPairFiberOrderedDistinctColumnSwapStep
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (c : OrderedDistinctPair Col) :
    {Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X} →
      {Y : FixedMarginState M //
        fixedMarginRowPairOutsideKey (M := M) p Y =
          fixedMarginRowPairOutsideKey (M := M) p X} :=
  fun Y =>
    ⟨(FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState
        (p, c) Y.1, by
      rw [fixedMarginRowPairOutsideKey_stepOnState_orderedDistinctRectangle
        (M := M) (i := (p, c)) Y.1]
      exact Y.2⟩

noncomputable def fixedMarginRowPairFiberOrderedDistinctColumnSwapStepList
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) :
    List (OrderedDistinctPair Col) →
      {Y : FixedMarginState M //
        fixedMarginRowPairOutsideKey (M := M) p Y =
          fixedMarginRowPairOutsideKey (M := M) p X} →
        {Y : FixedMarginState M //
          fixedMarginRowPairOutsideKey (M := M) p Y =
            fixedMarginRowPairOutsideKey (M := M) p X}
  | [], Y => Y
  | c :: steps, Y =>
      fixedMarginRowPairFiberOrderedDistinctColumnSwapStepList
        (M := M) p X steps
        (fixedMarginRowPairFiberOrderedDistinctColumnSwapStep (M := M) p X c Y)

def FixedMarginRowPairFiberOrderedDistinctColumnSwapStepConnected
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) : Prop :=
  ∀ Y Z : {Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X},
    ∃ steps : List (OrderedDistinctPair Col),
      fixedMarginRowPairFiberOrderedDistinctColumnSwapStepList
        (M := M) p X steps Y = Z

theorem fixedMarginRowPairFiberTopActiveFixedCardSubtype_step
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (c : OrderedDistinctPair Col)
    (Y : {Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X}) :
    fixedMarginRowPairFiberTopActiveFixedCardSubtype (M := M) p X
        (fixedMarginRowPairFiberOrderedDistinctColumnSwapStep
          (M := M) p X c Y) =
      fixedCardSubsetSwapStep
        (fixedMarginRowPairActiveColumns X.1 p)
        (fixedMarginRowPairTopActiveColumns X.1 p).card c
        (fixedMarginRowPairFiberTopActiveFixedCardSubtype (M := M) p X Y) := by
  apply Subtype.ext
  have hActive :
      fixedMarginRowPairActiveColumns Y.1.1 p =
        fixedMarginRowPairActiveColumns X.1 p :=
    fixedMarginRowPairActiveColumns_eq_of_outsideKey_eq
      (M := M) p Y.2
  simp [fixedMarginRowPairFiberTopActiveFixedCardSubtype,
    fixedMarginRowPairFiberOrderedDistinctColumnSwapStep,
    fixedCardSubsetSwapStep,
    fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
    fixedMarginRowPairTopActiveColumns_swapStep_eq_fixedCardSubsetSwapFinset,
    hActive]

theorem fixedMarginRowPairFiberOrderedDistinctColumnSwapStep_topActive_of_left_mem_right_not_mem
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (c : OrderedDistinctPair Col)
    (Y : {Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X})
    (hc₁A : c.1.1 ∈ fixedMarginRowPairActiveColumns X.1 p)
    (hc₂A : c.1.2 ∈ fixedMarginRowPairActiveColumns X.1 p)
    (hc₁Y : c.1.1 ∈ fixedMarginRowPairTopActiveColumns Y.1.1 p)
    (hc₂Y : c.1.2 ∉ fixedMarginRowPairTopActiveColumns Y.1.1 p) :
    fixedMarginRowPairTopActiveColumns
        (fixedMarginRowPairFiberOrderedDistinctColumnSwapStep
          (M := M) p X c Y).1.1 p =
      insert c.1.2
        ((fixedMarginRowPairTopActiveColumns Y.1.1 p).erase c.1.1) := by
  have hStep :=
    congrArg Subtype.val
      (fixedMarginRowPairFiberTopActiveFixedCardSubtype_step
        (M := M) p X c Y)
  have hSubsetStep :=
    fixedCardSubsetSwapStep_val_of_left_mem_right_not_mem
      (A := fixedMarginRowPairActiveColumns X.1 p)
      (k := (fixedMarginRowPairTopActiveColumns X.1 p).card)
      (c := c)
      (S := fixedMarginRowPairFiberTopActiveFixedCardSubtype
        (M := M) p X Y)
      hc₁A hc₂A hc₁Y hc₂Y
  simpa [fixedMarginRowPairFiberTopActiveFixedCardSubtype] using
    hStep.trans hSubsetStep

theorem fixedMarginRowPairFiberOrderedDistinctColumnSwapStep_topActive_of_right_mem_left_not_mem
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (c : OrderedDistinctPair Col)
    (Y : {Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X})
    (hc₁A : c.1.1 ∈ fixedMarginRowPairActiveColumns X.1 p)
    (hc₂A : c.1.2 ∈ fixedMarginRowPairActiveColumns X.1 p)
    (hc₁Y : c.1.1 ∉ fixedMarginRowPairTopActiveColumns Y.1.1 p)
    (hc₂Y : c.1.2 ∈ fixedMarginRowPairTopActiveColumns Y.1.1 p) :
    fixedMarginRowPairTopActiveColumns
        (fixedMarginRowPairFiberOrderedDistinctColumnSwapStep
          (M := M) p X c Y).1.1 p =
      insert c.1.1
        ((fixedMarginRowPairTopActiveColumns Y.1.1 p).erase c.1.2) := by
  have hStep :=
    congrArg Subtype.val
      (fixedMarginRowPairFiberTopActiveFixedCardSubtype_step
        (M := M) p X c Y)
  have hSubsetStep :=
    fixedCardSubsetSwapStep_val_of_right_mem_left_not_mem
      (A := fixedMarginRowPairActiveColumns X.1 p)
      (k := (fixedMarginRowPairTopActiveColumns X.1 p).card)
      (c := c)
      (S := fixedMarginRowPairFiberTopActiveFixedCardSubtype
        (M := M) p X Y)
      hc₁A hc₂A hc₁Y hc₂Y
  simpa [fixedMarginRowPairFiberTopActiveFixedCardSubtype] using
    hStep.trans hSubsetStep

theorem fixedMarginRowPairFiberTopActiveFixedCardEquiv_step_conjugates
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) :
    StepConjugates
      (fixedMarginRowPairFiberTopActiveFixedCardEquiv (M := M) p X)
      (fun c : OrderedDistinctPair Col =>
        fixedMarginRowPairFiberOrderedDistinctColumnSwapStep (M := M) p X c)
      (fun c : OrderedDistinctPair Col =>
        fixedCardSubsetSwapStep
          (fixedMarginRowPairActiveColumns X.1 p)
          (fixedMarginRowPairTopActiveColumns X.1 p).card c) := by
  intro c Y
  exact (fixedMarginRowPairFiberTopActiveFixedCardSubtype_step
    (M := M) p X c Y).symm

noncomputable def fixedMarginRowPairFiberOrderedDistinctColumnSwapOperator
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) :
    ({Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X} → Rat) →
      ({Y : FixedMarginState M //
        fixedMarginRowPairOutsideKey (M := M) p Y =
          fixedMarginRowPairOutsideKey (M := M) p X} → Rat) :=
  averageOperator
    (fun c : OrderedDistinctPair Col =>
      fun f Y =>
        f (fixedMarginRowPairFiberOrderedDistinctColumnSwapStep
          (M := M) p X c Y))

noncomputable def fixedCardSubsetOrderedDistinctSwapOperator
    (A : Finset Col) (k : Nat) :
    ({S : Finset Col // S ⊆ A ∧ S.card = k} → Rat) →
      ({S : Finset Col // S ⊆ A ∧ S.card = k} → Rat) :=
  averageOperator
    (fun c : OrderedDistinctPair Col =>
      fun f S => f (fixedCardSubsetSwapStep A k c S))

theorem transportOperator_fixedMarginRowPairFiberOrderedDistinctColumnSwapOperator
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) :
    transportOperator
        (fixedMarginRowPairFiberTopActiveFixedCardEquiv (M := M) p X)
        (fixedMarginRowPairFiberOrderedDistinctColumnSwapOperator (M := M) p X) =
      fixedCardSubsetOrderedDistinctSwapOperator
        (fixedMarginRowPairActiveColumns X.1 p)
        (fixedMarginRowPairTopActiveColumns X.1 p).card := by
  unfold fixedMarginRowPairFiberOrderedDistinctColumnSwapOperator
    fixedCardSubsetOrderedDistinctSwapOperator
  exact
    transportOperator_stepAverage_of_conjugates
      (Ω :=
        {Y : FixedMarginState M //
          fixedMarginRowPairOutsideKey (M := M) p Y =
            fixedMarginRowPairOutsideKey (M := M) p X})
      (Ω' :=
        {S : Finset Col //
          S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
            S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card})
      (fixedMarginRowPairFiberTopActiveFixedCardEquiv (M := M) p X)
      (fixedMarginRowPairFiberTopActiveFixedCardEquiv_step_conjugates
        (M := M) p X)

theorem fixedMarginRowPairOrderedDistinctColumnSwapOperator_eq_fiberOperator
    [Nonempty (OrderedDistinctPair Col)]
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (g : FixedMarginState M → Rat)
    (Y : {Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X}) :
    fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p g Y.1 =
      fixedMarginRowPairFiberOrderedDistinctColumnSwapOperator
        (M := M) p X (fun Z => g Z.1) Y := by
  rfl

theorem fixedMarginRowPair_fiberOperator_dirichlet_eq_sum
    [Nonempty (OrderedDistinctPair Col)]
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (g : FixedMarginState M → Rat) :
    finiteOperatorDirichlet
        (fixedMarginRowPairFiberOrderedDistinctColumnSwapOperator (M := M) p X)
        (fun Y : {Y : FixedMarginState M //
          fixedMarginRowPairOutsideKey (M := M) p Y =
            fixedMarginRowPairOutsideKey (M := M) p X} => g Y.1) =
      ∑ Y : {Y : FixedMarginState M //
          fixedMarginRowPairOutsideKey (M := M) p Y =
            fixedMarginRowPairOutsideKey (M := M) p X},
        (g Y.1 * g Y.1 -
          g Y.1 *
            fixedMarginRowPairOrderedDistinctColumnSwapOperator
              (M := M) p g Y.1) := by
  unfold finiteOperatorDirichlet finiteInner
  rw [Finset.sum_sub_distrib]
  congr 1

theorem fixedMarginRowPair_fiberwiseCenteredGap_of_fixedCardSubsetGap
    [Nonempty (OrderedDistinctPair Col)]
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) {gamma : Rat}
    (hLocal :
      ∀ X : FixedMarginState M,
        OperatorSpectralGapAtLeast
          (Ω := {S : Finset Col //
            S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
              S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card})
          (fixedCardSubsetOrderedDistinctSwapOperator
            (fixedMarginRowPairActiveColumns X.1 p)
            (fixedMarginRowPairTopActiveColumns X.1 p).card)
          gamma)
    (g : FixedMarginState M → Rat)
    (hg : fixedMarginRowPairHeatBathOperator (M := M) p g = 0)
    (b : Row → Col → Option Bool) :
    gamma *
        (∑ X ∈
          fiberFinset (fixedMarginRowPairOutsideKey (M := M) p) b,
          g X * g X) ≤
      ∑ X ∈
        fiberFinset (fixedMarginRowPairOutsideKey (M := M) p) b,
        (g X * g X -
          g X *
            fixedMarginRowPairOrderedDistinctColumnSwapOperator
              (M := M) p g X) := by
  classical
  let key : FixedMarginState M → Row → Col → Option Bool :=
    fixedMarginRowPairOutsideKey (M := M) p
  change
    gamma * (∑ X ∈ fiberFinset key b, g X * g X) ≤
      ∑ X ∈ fiberFinset key b,
        (g X * g X -
          g X *
            fixedMarginRowPairOrderedDistinctColumnSwapOperator
              (M := M) p g X)
  by_cases hb : (fiberFinset key b).Nonempty
  · rcases hb with ⟨X, hXmem⟩
    have hXkey : key X = b :=
      (mem_fiberFinset (key := key) (b := b) (x := X)).mp hXmem
    let ΩF :=
      {Y : FixedMarginState M // key Y = key X}
    let fF : ΩF → Rat := fun Y => g Y.1
    have hgCond : finiteCondExp key g = 0 := by
      simpa [fixedMarginRowPairHeatBathOperator, key] using hg
    have hMean : finiteMeanZero fF := by
      unfold finiteMeanZero
      change (∑ Y : ΩF, g Y.1) = 0
      rw [← sum_fiberFinset_eq_subtype key (key X) g]
      exact
        (finiteCondExp_eq_zero_iff_fiber_sum_eq_zero
          (Ω := FixedMarginState M) key g).mp hgCond X
    have hFiberGap :
        OperatorSpectralGapAtLeast
          (Ω := ΩF)
          (fixedMarginRowPairFiberOrderedDistinctColumnSwapOperator
            (M := M) p X)
          gamma := by
      exact
        operatorSpectralGapAtLeast_untransport
          (Ω := ΩF)
          (Ω' := {S : Finset Col //
            S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
              S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card})
          (fixedMarginRowPairFiberTopActiveFixedCardEquiv (M := M) p X)
          (by
            rw [transportOperator_fixedMarginRowPairFiberOrderedDistinctColumnSwapOperator]
            exact hLocal X)
    have hGapApplied :
        gamma * (∑ Y : ΩF, g Y.1 * g Y.1) ≤
          ∑ Y : ΩF,
            (g Y.1 * g Y.1 -
              g Y.1 *
                fixedMarginRowPairOrderedDistinctColumnSwapOperator
                  (M := M) p g Y.1) := by
      have h := hFiberGap fF hMean
      dsimp [fF] at h
      rw [fixedMarginRowPair_fiberOperator_dirichlet_eq_sum
        (M := M) p X g] at h
      unfold finiteInner at h
      exact h
    rw [← hXkey]
    rw [sum_fiberFinset_eq_subtype key (key X)
      (fun Z => g Z * g Z)]
    rw [sum_fiberFinset_eq_subtype key (key X)
      (fun Z =>
        g Z * g Z -
          g Z *
            fixedMarginRowPairOrderedDistinctColumnSwapOperator
              (M := M) p g Z)]
    exact hGapApplied
  · have hEmpty : fiberFinset key b = ∅ := by
      ext X
      constructor
      · intro hX
        exact (hb ⟨X, hX⟩).elim
      · intro hX
        simp at hX
    simp [hEmpty]

theorem fixedMarginOrderedDistinctRectangleStepOperator_fixes_rowPairFiberFunction
    {M : FixedMarginModel Row Col}
    (i : OrderedDistinctRectangleIndex Row Col)
    (f : FixedMarginState M → Rat)
    (F : (Row → Col → Option Bool) → Rat)
    (hf : ∀ X : FixedMarginState M,
      f X = F (fixedMarginRowPairOutsideKey (M := M) i.1 X)) :
    fixedMarginOrderedDistinctRectangleStepOperator (M := M) i f = f := by
  funext X
  unfold fixedMarginOrderedDistinctRectangleStepOperator
  rw [hf, hf]
  rw [fixedMarginRowPairOutsideKey_stepOnState_orderedDistinctRectangle]

theorem fixedMarginOrderedDistinctRectangleStepOperator_fixes_rowPairHeatBath
    {M : FixedMarginModel Row Col}
    (i : OrderedDistinctRectangleIndex Row Col)
    (f : FixedMarginState M → Rat) :
    fixedMarginOrderedDistinctRectangleStepOperator (M := M) i
        (fixedMarginDistinctRectangleRowPairHeatBathOperator (M := M) i f) =
      fixedMarginDistinctRectangleRowPairHeatBathOperator (M := M) i f := by
  funext X
  unfold fixedMarginOrderedDistinctRectangleStepOperator
    fixedMarginDistinctRectangleRowPairHeatBathOperator
    fixedMarginRowPairHeatBathOperator finiteCondExp
  rw [fixedMarginRowPairOutsideKey_stepOnState_orderedDistinctRectangle]

theorem fixedMarginRowPairOrderedDistinctColumnSwapOperator_fixes_rowPairHeatBath
    [Nonempty (OrderedDistinctPair Col)]
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p
        (fixedMarginRowPairHeatBathOperator (M := M) p f) =
      fixedMarginRowPairHeatBathOperator (M := M) p f := by
  funext X
  unfold fixedMarginRowPairOrderedDistinctColumnSwapOperator averageOperator
  have hCardPosNat : 0 < Fintype.card (OrderedDistinctPair Col) :=
    Fintype.card_pos_iff.mpr (inferInstance : Nonempty (OrderedDistinctPair Col))
  have hCardNe : (Fintype.card (OrderedDistinctPair Col) : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardPosNat
  have hStep :
      ∀ c : OrderedDistinctPair Col,
        fixedMarginOrderedDistinctRectangleStepOperator (M := M) (p, c)
            (fixedMarginRowPairHeatBathOperator (M := M) p f) X =
          fixedMarginRowPairHeatBathOperator (M := M) p f X := by
    intro c
    have h :=
      congrFun
        (fixedMarginOrderedDistinctRectangleStepOperator_fixes_rowPairHeatBath
          (M := M) (i := (p, c)) f) X
    simpa [fixedMarginDistinctRectangleRowPairHeatBathOperator] using h
  calc
    (∑ c : OrderedDistinctPair Col,
        fixedMarginOrderedDistinctRectangleStepOperator (M := M) (p, c)
          (fixedMarginRowPairHeatBathOperator (M := M) p f) X) /
        (Fintype.card (OrderedDistinctPair Col) : Rat) =
        (∑ _c : OrderedDistinctPair Col,
          fixedMarginRowPairHeatBathOperator (M := M) p f X) /
          (Fintype.card (OrderedDistinctPair Col) : Rat) := by
      apply congrArg (fun z => z / (Fintype.card (OrderedDistinctPair Col) : Rat))
      apply Finset.sum_congr rfl
      intro c _
      exact hStep c
    _ = fixedMarginRowPairHeatBathOperator (M := M) p f X := by
      rw [Finset.sum_const, Finset.card_univ]
      change
        ((Fintype.card (OrderedDistinctPair Col) : Rat) *
            fixedMarginRowPairHeatBathOperator (M := M) p f X) /
          (Fintype.card (OrderedDistinctPair Col) : Rat) =
            fixedMarginRowPairHeatBathOperator (M := M) p f X
      field_simp [hCardNe]

theorem fixedMarginRowPairOrderedDistinctColumnSwapOperator_apply_sub
    [Nonempty (OrderedDistinctPair Col)]
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row)
    (f g : FixedMarginState M → Rat) :
    fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p (f - g) =
      fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p f -
        fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p g := by
  funext X
  unfold fixedMarginRowPairOrderedDistinctColumnSwapOperator averageOperator
    fixedMarginOrderedDistinctRectangleStepOperator
  calc
    (∑ i : OrderedDistinctPair Col,
        (fun c f X =>
          f ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState
            (p, c) X)) i (f - g) X) /
        (Fintype.card (OrderedDistinctPair Col) : Rat) =
        (∑ i : OrderedDistinctPair Col,
          ((fun c f X =>
            f ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState
              (p, c) X)) i f X -
            (fun c f X =>
              f ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState
                (p, c) X)) i g X)) /
          (Fintype.card (OrderedDistinctPair Col) : Rat) := by
      apply congrArg (fun z => z / (Fintype.card (OrderedDistinctPair Col) : Rat))
      apply Finset.sum_congr rfl
      intro i _
      rfl
    _ =
        (∑ i : OrderedDistinctPair Col,
          (fun c f X =>
            f ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState
              (p, c) X)) i f X) /
          (Fintype.card (OrderedDistinctPair Col) : Rat) -
        (∑ i : OrderedDistinctPair Col,
          (fun c f X =>
            f ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState
              (p, c) X)) i g X) /
          (Fintype.card (OrderedDistinctPair Col) : Rat) := by
      rw [Finset.sum_sub_distrib]
      ring

theorem fixedMarginRowPairOrderedDistinctColumnSwapOperator_apply_centered
    [Nonempty (OrderedDistinctPair Col)]
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p
        (f - fixedMarginRowPairHeatBathOperator (M := M) p f) =
      fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p f -
        fixedMarginRowPairHeatBathOperator (M := M) p f := by
  rw [fixedMarginRowPairOrderedDistinctColumnSwapOperator_apply_sub]
  rw [fixedMarginRowPairOrderedDistinctColumnSwapOperator_fixes_rowPairHeatBath]

theorem fixedMarginRowPairOrderedDistinctColumnSwapOperator_selfAdjoint
    [Nonempty (OrderedDistinctPair Col)]
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row)
    (f g : FixedMarginState M → Rat) :
    finiteInner f
        (fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p g) =
      finiteInner
        (fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p f) g := by
  let D := FixedMarginSwapProposalData.allOrderedDistinctRectangles M
  let step : OrderedDistinctPair Col → FixedMarginState M → FixedMarginState M :=
    fun c X => D.stepOnState (p, c) X
  have hInv : ∀ c : OrderedDistinctPair Col, ∀ X : FixedMarginState M,
      step c (step c X) = X := by
    intro c X
    exact FixedMarginSwapProposalData.stepOnState_involutive D (p, c) X
  have hSelf :=
    deterministicProposalKernel_apply_selfAdjoint_of_involutive
      (Ω := FixedMarginState M) step hInv f g
  have hApply :
      (deterministicProposalKernel step).apply =
        fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p := by
    funext h X
    rw [deterministicProposalKernel_apply_eq_averageOperator
      (Ω := FixedMarginState M) step h]
    unfold fixedMarginRowPairOrderedDistinctColumnSwapOperator averageOperator
      fixedMarginOrderedDistinctRectangleStepOperator step D
    rfl
  simpa [hApply] using hSelf

theorem fixedMarginOrderedRectangleSwapOperator_eq_average_stepOperator
    [Nonempty Row] [Nonempty Col] (M : FixedMarginModel Row Col) :
    fixedMarginOrderedRectangleSwapOperator M =
      averageOperator
        (fun i : OrderedRectangleIndex Row Col =>
          fixedMarginOrderedRectangleStepOperator (M := M) i) := by
  funext f
  exact fixedMarginOrderedRectangleSwapKernel_apply_eq_averageOperator M f

theorem fixedMarginOrderedDistinctRectangleSwapOperator_eq_average_stepOperator
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    fixedMarginOrderedDistinctRectangleSwapOperator M =
      averageOperator
        (fun i : OrderedDistinctRectangleIndex Row Col =>
          fixedMarginOrderedDistinctRectangleStepOperator (M := M) i) := by
  funext f
  exact fixedMarginOrderedDistinctRectangleSwapKernel_apply_eq_averageOperator M f

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedRectangleLocal
    [Nonempty Row] [Nonempty Col]
    (M : FixedMarginModel Row Col)
    (TH : OrderedRectangleIndex Row Col →
      (FixedMarginState M → Rat) → (FixedMarginState M → Rat))
    {THglob : (FixedMarginState M → Rat) → (FixedMarginState M → Rat)}
    {colPairCount : Rat}
    (hTHglob : THglob = averageOperator TH)
    (hCol : 0 < colPairCount)
    (hLocal :
      ∀ i : OrderedRectangleIndex Row Col,
        ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
          ((1 : Rat) / colPairCount) * finiteOperatorDirichlet (TH i) f ≤
            finiteOperatorDirichlet
              (fixedMarginOrderedRectangleStepOperator (M := M) i) f) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M) THglob (fixedMarginOrderedRectangleSwapOperator M) := by
  let C :=
    FiniteSwapDirichletComparisonOnMeanZeroData.ofAverageLocal
      (Ω := FixedMarginState M)
      TH
      (fun i : OrderedRectangleIndex Row Col =>
        fixedMarginOrderedRectangleStepOperator (M := M) i)
      hCol hLocal
  exact C.congr hTHglob.symm
    (fixedMarginOrderedRectangleSwapOperator_eq_average_stepOperator M).symm

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedRectangleLocalJohnson
    [Nonempty Row] [Nonempty Col]
    (M : FixedMarginModel Row Col)
    (TH : OrderedRectangleIndex Row Col →
      (FixedMarginState M → Rat) → (FixedMarginState M → Rat))
    {THglob : (FixedMarginState M → Rat) → (FixedMarginState M → Rat)}
    {colPairCount : Rat}
    (hTHglob : THglob = averageOperator TH)
    (hCol : 0 < colPairCount)
    (D : ∀ i : OrderedRectangleIndex Row Col,
      LocalJohnsonHeatBathSwapData
        (Ω := FixedMarginState M)
        (TH i)
        (fixedMarginOrderedRectangleStepOperator (M := M) i))
    (hColEq : ∀ i : OrderedRectangleIndex Row Col,
      (D i).colPairCount = colPairCount) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M) THglob (fixedMarginOrderedRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedRectangleLocal
    M TH hTHglob hCol
    (by
      intro i f hf0
      have hLocal :=
        (D i).toMeanZeroComparison.dirichlet_comparison f hf0
      change
        ((1 : Rat) / (D i).colPairCount) *
            finiteOperatorDirichlet (TH i) f ≤
          finiteOperatorDirichlet
            (fixedMarginOrderedRectangleStepOperator (M := M) i) f at hLocal
      simpa [hColEq i] using hLocal)

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedDistinctRectangleLocal
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    (TH : OrderedDistinctRectangleIndex Row Col →
      (FixedMarginState M → Rat) → (FixedMarginState M → Rat))
    {THglob : (FixedMarginState M → Rat) → (FixedMarginState M → Rat)}
    {colPairCount : Rat}
    (hTHglob : THglob = averageOperator TH)
    (hCol : 0 < colPairCount)
    (hLocal :
      ∀ i : OrderedDistinctRectangleIndex Row Col,
        ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
          ((1 : Rat) / colPairCount) * finiteOperatorDirichlet (TH i) f ≤
            finiteOperatorDirichlet
              (fixedMarginOrderedDistinctRectangleStepOperator (M := M) i) f) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M) THglob
      (fixedMarginOrderedDistinctRectangleSwapOperator M) := by
  let C :=
    FiniteSwapDirichletComparisonOnMeanZeroData.ofAverageLocal
      (Ω := FixedMarginState M)
      TH
      (fun i : OrderedDistinctRectangleIndex Row Col =>
        fixedMarginOrderedDistinctRectangleStepOperator (M := M) i)
      hCol hLocal
  exact C.congr hTHglob.symm
    (fixedMarginOrderedDistinctRectangleSwapOperator_eq_average_stepOperator M).symm

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedDistinctRectangleLocalJohnson
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    (TH : OrderedDistinctRectangleIndex Row Col →
      (FixedMarginState M → Rat) → (FixedMarginState M → Rat))
    {THglob : (FixedMarginState M → Rat) → (FixedMarginState M → Rat)}
    {colPairCount : Rat}
    (hTHglob : THglob = averageOperator TH)
    (hCol : 0 < colPairCount)
    (D : ∀ i : OrderedDistinctRectangleIndex Row Col,
      LocalJohnsonHeatBathSwapData
        (Ω := FixedMarginState M)
        (TH i)
        (fixedMarginOrderedDistinctRectangleStepOperator (M := M) i))
    (hColEq : ∀ i : OrderedDistinctRectangleIndex Row Col,
      (D i).colPairCount = colPairCount) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M) THglob
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedDistinctRectangleLocal
    M TH hTHglob hCol
    (by
      intro i f hf0
      have hLocal :=
        (D i).toMeanZeroComparison.dirichlet_comparison f hf0
      change
        ((1 : Rat) / (D i).colPairCount) *
            finiteOperatorDirichlet (TH i) f ≤
          finiteOperatorDirichlet
            (fixedMarginOrderedDistinctRectangleStepOperator (M := M) i) f at hLocal
      simpa [hColEq i] using hLocal)

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedDistinctRectangleRowPairHeatBathLocal
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hLocal :
      ∀ i : OrderedDistinctRectangleIndex Row Col,
        ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
          ((1 : Rat) / colPairCount) *
              finiteOperatorDirichlet
                (fixedMarginDistinctRectangleRowPairHeatBathOperator (M := M) i) f ≤
            finiteOperatorDirichlet
              (fixedMarginOrderedDistinctRectangleStepOperator (M := M) i) f) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedDistinctRectangleLocal
    M
    (fun i : OrderedDistinctRectangleIndex Row Col =>
      fixedMarginDistinctRectangleRowPairHeatBathOperator (M := M) i)
    (fixedMarginDistinctRectangleRowPairHeatBathAverage_eq_rowPairHeatBath M).symm
    hCol hLocal

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedLocal
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hLocal :
      ∀ p : OrderedDistinctPair Row,
        ∀ f : FixedMarginState M → Rat, finiteMeanZero f →
          ((1 : Rat) / colPairCount) *
              finiteOperatorDirichlet
                (fixedMarginRowPairHeatBathOperator (M := M) p) f ≤
            finiteOperatorDirichlet
              (fixedMarginRowPairOrderedDistinctColumnSwapOperator
                (M := M) p) f) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofAverageLocal
    (Ω := FixedMarginState M)
    (fun p : OrderedDistinctPair Row =>
      fixedMarginRowPairHeatBathOperator (M := M) p)
    (fun p : OrderedDistinctPair Row =>
      fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p)
    hCol hLocal
  |>.congr
    (by rfl)
    (fixedMarginOrderedDistinctRectangleSwapOperator_eq_average_rowPairColumnSwap M).symm

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedComparisonData
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (D : ∀ p : OrderedDistinctPair Row,
      FiniteSwapDirichletComparisonOnMeanZeroData
        (Ω := FixedMarginState M)
        (fixedMarginRowPairHeatBathOperator (M := M) p)
        (fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p))
    (hColEq : ∀ p : OrderedDistinctPair Row,
      (D p).colPairCount = colPairCount) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedLocal
    (M := M) hCol
    (by
      intro p f hf0
      have hLocal := (D p).dirichlet_comparison f hf0
      change
        ((1 : Rat) / (D p).colPairCount) *
            finiteOperatorDirichlet
              (fixedMarginRowPairHeatBathOperator (M := M) p) f ≤
          finiteOperatorDirichlet
            (fixedMarginRowPairOrderedDistinctColumnSwapOperator
              (M := M) p) f at hLocal
      simpa [hColEq p] using hLocal)

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedCenteredLocal
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hCentered :
      ∀ p : OrderedDistinctPair Row,
        ∀ f : FixedMarginState M → Rat,
          ((1 : Rat) / colPairCount) *
              finiteInner
                (fun X => f X -
                  fixedMarginRowPairHeatBathOperator (M := M) p f X)
                (fun X => f X -
                  fixedMarginRowPairHeatBathOperator (M := M) p f X) ≤
            finiteOperatorDirichlet
              (fixedMarginRowPairOrderedDistinctColumnSwapOperator
                (M := M) p) f) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedLocal
    (M := M) hCol
    (by
      intro p f _hf0
      have h := hCentered p f
      unfold fixedMarginRowPairHeatBathOperator at h ⊢
      rw [finiteOperatorDirichlet_finiteCondExp_eq_centered_norm]
      exact h)

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedCenteredGap
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDirCentered :
      ∀ p : OrderedDistinctPair Row,
        ∀ f : FixedMarginState M → Rat,
          finiteOperatorDirichlet
              (fixedMarginRowPairOrderedDistinctColumnSwapOperator
                (M := M) p) f =
            finiteOperatorDirichlet
              (fixedMarginRowPairOrderedDistinctColumnSwapOperator
                (M := M) p)
              (f - fixedMarginRowPairHeatBathOperator (M := M) p f))
    (hGap :
      ∀ p : OrderedDistinctPair Row,
        ∀ g : FixedMarginState M → Rat,
          fixedMarginRowPairHeatBathOperator (M := M) p g = 0 →
            ((1 : Rat) / colPairCount) * finiteInner g g ≤
              finiteOperatorDirichlet
                (fixedMarginRowPairOrderedDistinctColumnSwapOperator
                  (M := M) p) g) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedComparisonData
    (M := M) hCol
    (fun p =>
      FiniteSwapDirichletComparisonOnMeanZeroData.ofCenteredGap
        (Ω := FixedMarginState M)
        (key := fixedMarginRowPairOutsideKey (M := M) p)
        (Tsw := fixedMarginRowPairOrderedDistinctColumnSwapOperator
          (M := M) p)
        hCol
        (by
          intro f
          have h := hDirCentered p f
          unfold fixedMarginRowPairHeatBathOperator at h
          exact h)
        (by
          intro g hg
          exact hGap p g (by
            unfold fixedMarginRowPairHeatBathOperator
            exact hg)))
    (by
      intro p
      rfl)

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedSelfAdjointCenteredGap
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hSelfAdj :
      ∀ p : OrderedDistinctPair Row,
        ∀ f g : FixedMarginState M → Rat,
          finiteInner f
              (fixedMarginRowPairOrderedDistinctColumnSwapOperator
                (M := M) p g) =
            finiteInner
              (fixedMarginRowPairOrderedDistinctColumnSwapOperator
                (M := M) p f) g)
    (hGap :
      ∀ p : OrderedDistinctPair Row,
        ∀ g : FixedMarginState M → Rat,
          fixedMarginRowPairHeatBathOperator (M := M) p g = 0 →
            ((1 : Rat) / colPairCount) * finiteInner g g ≤
              finiteOperatorDirichlet
                (fixedMarginRowPairOrderedDistinctColumnSwapOperator
                  (M := M) p) g) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedComparisonData
    (M := M) hCol
    (fun p =>
      FiniteSwapDirichletComparisonOnMeanZeroData.ofCenteredSelfAdjointGap
        (Ω := FixedMarginState M)
        (key := fixedMarginRowPairOutsideKey (M := M) p)
        (Tsw := fixedMarginRowPairOrderedDistinctColumnSwapOperator
          (M := M) p)
        hCol
        (hSelfAdj p)
        (by
          intro f
          exact
            fixedMarginRowPairOrderedDistinctColumnSwapOperator_fixes_rowPairHeatBath
              (M := M) p f)
        (by
          intro f
          exact
            fixedMarginRowPairOrderedDistinctColumnSwapOperator_apply_centered
              (M := M) p f)
        (by
          intro g hg
          exact hGap p g (by
            unfold fixedMarginRowPairHeatBathOperator
            exact hg)))
    (by
      intro p
      rfl)

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedConcreteCenteredGap
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hGap :
      ∀ p : OrderedDistinctPair Row,
        ∀ g : FixedMarginState M → Rat,
          fixedMarginRowPairHeatBathOperator (M := M) p g = 0 →
            ((1 : Rat) / colPairCount) * finiteInner g g ≤
              finiteOperatorDirichlet
                (fixedMarginRowPairOrderedDistinctColumnSwapOperator
                  (M := M) p) g) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedSelfAdjointCenteredGap
    (M := M) hCol
    (fun p f g =>
      fixedMarginRowPairOrderedDistinctColumnSwapOperator_selfAdjoint
        (M := M) p f g)
    hGap

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedConcreteFiberwiseCenteredGap
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hFiber :
      ∀ p : OrderedDistinctPair Row,
        ∀ g : FixedMarginState M → Rat,
          fixedMarginRowPairHeatBathOperator (M := M) p g = 0 →
            ∀ b : Row → Col → Option Bool,
              ((1 : Rat) / colPairCount) *
                  (∑ X ∈
                    fiberFinset (fixedMarginRowPairOutsideKey (M := M) p) b,
                    g X * g X) ≤
                ∑ X ∈
                  fiberFinset (fixedMarginRowPairOutsideKey (M := M) p) b,
                  (g X * g X -
                    g X *
                      fixedMarginRowPairOrderedDistinctColumnSwapOperator
                        (M := M) p g X)) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedConcreteCenteredGap
    (M := M) hCol
    (by
      intro p g hg
      exact
        finiteOperatorDirichlet_centered_gap_of_fiberwise
          (Ω := FixedMarginState M)
          (key := fixedMarginRowPairOutsideKey (M := M) p)
          (T := fixedMarginRowPairOrderedDistinctColumnSwapOperator (M := M) p)
          (gamma := (1 : Rat) / colPairCount)
          (hFiber p) g hg)

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedDistinctRectangleRowPairHeatBathLocalJohnson
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (D : ∀ i : OrderedDistinctRectangleIndex Row Col,
      LocalJohnsonHeatBathSwapData
        (Ω := FixedMarginState M)
        (fixedMarginDistinctRectangleRowPairHeatBathOperator (M := M) i)
        (fixedMarginOrderedDistinctRectangleStepOperator (M := M) i))
    (hColEq : ∀ i : OrderedDistinctRectangleIndex Row Col,
      (D i).colPairCount = colPairCount) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginOrderedDistinctRectangleLocalJohnson
    M
    (fun i : OrderedDistinctRectangleIndex Row Col =>
      fixedMarginDistinctRectangleRowPairHeatBathOperator (M := M) i)
    (fixedMarginDistinctRectangleRowPairHeatBathAverage_eq_rowPairHeatBath M).symm
    hCol D hColEq

theorem fixedMarginOrderedRectangleSwapOperator_eq_kernel_apply
    [Nonempty Row] [Nonempty Col] (M : FixedMarginModel Row Col) :
    fixedMarginOrderedRectangleSwapOperator M =
      (fixedMarginOrderedRectangleSwapKernel M).apply := rfl

theorem fixedMarginOrderedDistinctRectangleSwapOperator_eq_kernel_apply
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    fixedMarginOrderedDistinctRectangleSwapOperator M =
      (fixedMarginOrderedDistinctRectangleSwapKernel M).apply := rfl

noncomputable def fixedMarginOrderedRectangleLazySwapKernel
    [Nonempty Row] [Nonempty Col] (M : FixedMarginModel Row Col)
    (scale : Rat) (hScaleNonneg : 0 ≤ scale) (hScaleLeOne : scale ≤ 1) :
    FiniteMarkovKernel (FixedMarginState M) :=
  (fixedMarginOrderedRectangleSwapKernel M).lazyFromActive
    scale hScaleNonneg hScaleLeOne

noncomputable def fixedMarginOrderedDistinctRectangleLazySwapKernel
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    (scale : Rat) (hScaleNonneg : 0 ≤ scale) (hScaleLeOne : scale ≤ 1) :
    FiniteMarkovKernel (FixedMarginState M) :=
  (fixedMarginOrderedDistinctRectangleSwapKernel M).lazyFromActive
    scale hScaleNonneg hScaleLeOne

noncomputable def fixedMarginOrderedDistinctRectangleLazySwapOperator
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  (fixedMarginOrderedDistinctRectangleLazySwapKernel M ((1 : Rat) / 2)
    (by norm_num) (by norm_num)).apply

theorem fixedMarginOrderedRectangleLazySwapKernel_apply_eq_operatorConvexCombination
    [Nonempty Row] [Nonempty Col] (M : FixedMarginModel Row Col)
    (scale : Rat) (hScaleNonneg : 0 ≤ scale) (hScaleLeOne : scale ≤ 1)
    (f : FixedMarginState M → Rat) :
    (fixedMarginOrderedRectangleLazySwapKernel M scale hScaleNonneg hScaleLeOne).apply f =
      operatorConvexCombination
        (Ω := FixedMarginState M) scale
        (fixedMarginOrderedRectangleSwapKernel M).apply f := by
  unfold fixedMarginOrderedRectangleLazySwapKernel
  exact
    FiniteMarkovKernel.apply_lazyFromActive_eq_operatorConvexCombination
      (Ω := FixedMarginState M) scale hScaleNonneg hScaleLeOne
      (fixedMarginOrderedRectangleSwapKernel M) f

theorem fixedMarginOrderedDistinctRectangleLazySwapKernel_apply_eq_operatorConvexCombination
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    (scale : Rat) (hScaleNonneg : 0 ≤ scale) (hScaleLeOne : scale ≤ 1)
    (f : FixedMarginState M → Rat) :
    (fixedMarginOrderedDistinctRectangleLazySwapKernel M
        scale hScaleNonneg hScaleLeOne).apply f =
      operatorConvexCombination
        (Ω := FixedMarginState M) scale
        (fixedMarginOrderedDistinctRectangleSwapKernel M).apply f := by
  unfold fixedMarginOrderedDistinctRectangleLazySwapKernel
  exact
    FiniteMarkovKernel.apply_lazyFromActive_eq_operatorConvexCombination
      (Ω := FixedMarginState M) scale hScaleNonneg hScaleLeOne
      (fixedMarginOrderedDistinctRectangleSwapKernel M) f

theorem fixedMarginOrderedDistinctRectangleLazySwapOperator_apply_eq_operatorConvexCombination
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    (f : FixedMarginState M → Rat) :
    fixedMarginOrderedDistinctRectangleLazySwapOperator M f =
      operatorConvexCombination
        (Ω := FixedMarginState M) ((1 : Rat) / 2)
        (fixedMarginOrderedDistinctRectangleSwapOperator M) f := by
  unfold fixedMarginOrderedDistinctRectangleLazySwapOperator
  rw [fixedMarginOrderedDistinctRectangleLazySwapKernel_apply_eq_operatorConvexCombination]
  rfl

end BinaryMatrixModel

end KTV.Johnson
