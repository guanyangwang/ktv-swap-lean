import KTV.Johnson.SignedAllocation.JohnsonSlice

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- The remaining Section 5.3/5.4 harmonic-sector Rayleigh input after the constant-sector part of
projection-resolution has killed scalar mean-zero components.  This is intentionally a
Rayleigh statement rather than an eigenvalue statement, so the final operator
gap does not depend on a global spectral-decomposition certificate. -/
structure NonScalarHarmonicRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) where
  rayleigh_upper :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexNonScalar idx →
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f →
            f ∈ compatibleHarmonicPairSectorOfIndex
              (linearThreeRowParams p q d next) idx →
              finiteInner f
                  (compatibleSignedThreeProjectionAverageLinear
                    (linearThreeRowParams p q d next) f) ≤
                ((2 : Rat) / 3) * finiteInner f f

noncomputable def compatibleSignedThreeProjectionGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) :
    (CompatibleSignedAllocationState P Q θ → Rat) →
      (CompatibleSignedAllocationState P Q θ → Rat) :=
  operatorDifferenceGenerator
    (fun f => compatibleSignedThreeProjectionAverageLinear
      (P := P) (Q := Q) θ f)

theorem compatibleSignedThreeProjectionGenerator_relation
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) :
    OperatorGeneratorRelation
      (fun f => compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) θ f)
      (compatibleSignedThreeProjectionGenerator (P := P) (Q := Q) θ) :=
  operatorDifferenceGenerator_relation
    (fun f => compatibleSignedThreeProjectionAverageLinear
      (P := P) (Q := Q) θ f)

theorem fixedMarginDistinctRowPairHeatBathOperator_eq_transport_compatibleSignedThreeProjectionAverageLinear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p) :
    fixedMarginDistinctRowPairHeatBathOperator
        (signedFixedMarginModel P Q p d) =
      transportOperator
        (compatibleSignedAllocationFixedMarginEquiv
          (P := P) (Q := Q) p q d next hCardP hCardQ hD)
        (fun f => compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f) := by
  let θ := linearThreeRowParams p q d next
  let M := signedFixedMarginModel P Q p d
  let e :=
    compatibleSignedAllocationFixedMarginEquiv
      (P := P) (Q := Q) p q d next hCardP hCardQ hD
  calc
    fixedMarginDistinctRowPairHeatBathOperator M =
        averageOperator (Ω := FixedMarginState M)
          (fun pair : OrderedDistinctPair (Fin 3) =>
            fixedMarginRowPairHeatBathOperator (M := M) pair) := by
          rfl
    _ =
        averageOperator (Ω := FixedMarginState M)
          (fun pair : OrderedDistinctPair (Fin 3) =>
            transportOperator e
              (finiteCondExp
                (compatibleRowSigmaKey
                  (P := P) (Q := Q) θ
                  (orderedDistinctPairFin3Complement pair)))) := by
          funext f X
          unfold averageOperator
          apply congrArg (fun z => z / (Fintype.card (OrderedDistinctPair (Fin 3)) : Rat))
          apply Finset.sum_congr rfl
          intro pair _
          exact congrFun
            (congrFun
              (fixedMarginRowPairHeatBathOperator_eq_transport_compatibleRowSigmaKey
                (P := P) (Q := Q) p q d next hCardP hCardQ hD
                pair (orderedDistinctPairFin3Complement pair)
                (orderedDistinctPairFin3Complement_ne_left pair)
                (orderedDistinctPairFin3Complement_ne_right pair))
              f) X
    _ =
        averageOperator (Ω := FixedMarginState M)
          (fun i : Fin 3 =>
            transportOperator e
              (finiteCondExp
                (compatibleRowSigmaKey (P := P) (Q := Q) θ i))) := by
          exact averageOperator_orderedDistinctPairFin3Complement
            (Ω := FixedMarginState M)
            (fun i : Fin 3 =>
              transportOperator e
                (finiteCondExp
                  (compatibleRowSigmaKey (P := P) (Q := Q) θ i)))
    _ =
        transportOperator e
          (averageOperator
            (fun i : Fin 3 =>
              finiteCondExp
                (compatibleRowSigmaKey (P := P) (Q := Q) θ i))) := by
          exact (transportOperator_averageOperator
            (Ω := CompatibleSignedAllocationState P Q θ)
            (Ω' := FixedMarginState M)
            e
            (fun i : Fin 3 =>
              finiteCondExp
                (compatibleRowSigmaKey (P := P) (Q := Q) θ i))).symm
    _ =
        transportOperator e
          (fun f => compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) θ f) := by
          funext f X
          unfold transportOperator pushFunction pullFunction
            compatibleSignedThreeProjectionAverageLinear
            threeProjectionAverageLinear threeProjectionAverage averageOperator
          norm_num [Fintype.card_fin]

/-- Transport a proved three-projection `1/3` Poincare gap to the concrete
three-row fixed-margin row-pair heat-bath operator.  This is the local
heat-bath form needed by the all-row three-row reduction. -/
theorem linearThreeRowParams_signedFixedMarginDistinctRowPairHeatBathOperator_gap_from_threeProjectionGap
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hThreeOperator :
      OperatorSpectralGapAtLeast
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (fun f =>
          compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
        ((1 : Rat) / 3)) :
    OperatorSpectralGapAtLeast
      (Ω := FixedMarginState (signedFixedMarginModel P Q p d))
      (fixedMarginDistinctRowPairHeatBathOperator
        (signedFixedMarginModel P Q p d))
      ((1 : Rat) / 3) := by
  let θ := linearThreeRowParams p q d next
  let M := signedFixedMarginModel P Q p d
  let e :=
    compatibleSignedAllocationFixedMarginEquiv
      (P := P) (Q := Q) p q d next hCardP hCardQ
      (fin3_d_le_of_eq_q_add_fin3Total hp)
  have hThreeOperatorθ :
      OperatorSpectralGapAtLeast
        (Ω := CompatibleSignedAllocationState P Q θ)
        (fun f =>
          compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) θ f)
        ((1 : Rat) / 3) := by
    dsimp [θ]
    exact hThreeOperator
  have hTransport :
      OperatorSpectralGapAtLeast
        (Ω := FixedMarginState M)
        (transportOperator e
          (fun f =>
            compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) θ f))
        ((1 : Rat) / 3) :=
    operatorSpectralGapAtLeast_transport
      (Ω := CompatibleSignedAllocationState P Q θ)
      (Ω' := FixedMarginState M)
      e hThreeOperatorθ
  have hEq :
      fixedMarginDistinctRowPairHeatBathOperator M =
        transportOperator e
          (fun f =>
            compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) θ f) := by
    dsimp [M, e, θ]
    exact
      fixedMarginDistinctRowPairHeatBathOperator_eq_transport_compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) p q d next hCardP hCardQ
        (fin3_d_le_of_eq_q_add_fin3Total hp)
  change
    OperatorSpectralGapAtLeast
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      ((1 : Rat) / 3)
  rw [hEq]
  exact hTransport

theorem fixedMarginDistinctRowPairHeatBathGenerator_eq_transport_compatibleSignedThreeProjectionGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p) :
    fixedMarginDistinctRowPairHeatBathGenerator
        (signedFixedMarginModel P Q p d) =
      transportOperator
        (compatibleSignedAllocationFixedMarginEquiv
          (P := P) (Q := Q) p q d next hCardP hCardQ hD)
        (compatibleSignedThreeProjectionGenerator
          (P := P) (Q := Q) (linearThreeRowParams p q d next)) := by
  let θ := linearThreeRowParams p q d next
  let M := signedFixedMarginModel P Q p d
  let e :=
    compatibleSignedAllocationFixedMarginEquiv
      (P := P) (Q := Q) p q d next hCardP hCardQ hD
  calc
    fixedMarginDistinctRowPairHeatBathGenerator M =
        operatorDifferenceGenerator
          (fixedMarginDistinctRowPairHeatBathOperator M) := by
          unfold fixedMarginDistinctRowPairHeatBathGenerator
            fixedMarginDistinctRowPairHeatBathOperator
          exact averageProjectionGenerator_eq_operatorDifferenceGenerator
            (Ω := FixedMarginState M)
            (fun p : OrderedDistinctPair (Fin 3) =>
              fixedMarginRowPairOutsideKey (M := M) p)
    _ =
        operatorDifferenceGenerator
          (transportOperator e
            (fun f => compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) θ f)) := by
          rw [fixedMarginDistinctRowPairHeatBathOperator_eq_transport_compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) p q d next hCardP hCardQ hD]
    _ =
        transportOperator e
          (operatorDifferenceGenerator
            (fun f => compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) θ f)) := by
          exact (transportOperator_operatorDifferenceGenerator
            (Ω := CompatibleSignedAllocationState P Q θ)
            (Ω' := FixedMarginState M)
            e
            (fun f => compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) θ f)).symm
    _ =
        transportOperator e
          (compatibleSignedThreeProjectionGenerator
            (P := P) (Q := Q) θ) := by
          rfl

noncomputable def compatibleThreeProjectionSectorOperator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat) :
    CompatibleSignedAllocationState P Q θ → Rat :=
  fun x => threeProjectionSectorOperator θ h g coeff x.1

noncomputable def compatibleRowProjectionBlockModel
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (i j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m) :
    CompatibleSignedAllocationState P Q θ → Rat :=
  if i = j then
    compatibleBlockGenerator θ h g j t
  else
    compatibleConditionalBlockProjection θ i j t h g

theorem compatibleSectorCombination_eq_sum_smul_blockGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat) :
    compatibleSectorCombination θ h g coeff =
      ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
        coeff i s • compatibleBlockGenerator θ h g i s := by
  funext x
  simp [compatibleSectorCombination, compatibleBlockGenerator, sectorCombination]

theorem compatible_finiteCondExp_rowSigmaKey_blockGenerator_self
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (j : Fin 3) (t : Nat) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ j)
        (compatibleBlockGenerator θ h g j t) =
      compatibleBlockGenerator θ h g j t := by
  apply finiteCondExp_eq_of_factors
    (F := fun row : Finset P × Finset Q =>
      if row.2.card = t then h.lift row.1 * g.lift row.2 else 0)
  intro x
  simp [compatibleRowSigmaKey, compatibleBlockGenerator, rowSigmaKey,
    blockGenerator]

theorem compatibleBlockGenerator_mem_compatibleRowRangeSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (j : Fin 3) (t : Nat) :
    compatibleBlockGenerator θ h g j t ∈
      compatibleRowRangeSubmodule (P := P) (Q := Q) θ j := by
  rw [← compatible_finiteCondExp_rowSigmaKey_blockGenerator_self
    (P := P) (Q := Q) θ h g j t]
  exact finiteCondExp_mem_range
    (Ω := CompatibleSignedAllocationState P Q θ)
    (compatibleRowSigmaKey (P := P) (Q := Q) θ j)
    (compatibleBlockGenerator θ h g j t)

theorem compatibleBlockGenerator_mem_compatibleRowSpaceSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (j : Fin 3) (t : Nat) :
    compatibleBlockGenerator θ h g j t ∈
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ := by
  exact
    Submodule.mem_iSup_of_mem j
      (compatibleBlockGenerator_mem_compatibleRowRangeSubmodule
        (P := P) (Q := Q) θ h g j t)

theorem compatibleActiveSectorCombinationLinear_mem_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : ActiveSectorIndex θ ell m → Rat) :
    compatibleActiveSectorCombinationLinear θ h g coeff ∈
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ := by
  classical
  exact
    linearMap_mem_submodule_of_piSingle
      (α := ActiveSectorIndex θ ell m)
      (β := CompatibleSignedAllocationState P Q θ)
      (compatibleActiveSectorCombinationLinear θ h g)
      (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
      (by
        intro row
        rw [
          compatibleActiveSectorCombinationLinear_piSingle_eq_compatibleBlockGenerator
            (P := P) (Q := Q) θ h g row]
        exact
          compatibleBlockGenerator_mem_compatibleRowSpaceSubmodule
            (P := P) (Q := Q) θ h g row.1.1 row.1.2)
      coeff

theorem compatibleHarmonicPairSectorOfIndex_le_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q) :
    compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx ≤
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ := by
  intro f hf
  rcases compatibleHarmonicPairSectorOfIndex_mem_active
      (P := P) (Q := Q) θ idx hf with ⟨coeff, rfl⟩
  exact
    compatibleActiveSectorCombinationLinear_mem_rowSpace
      (P := P) (Q := Q) θ idx.2.2.1 idx.2.2.2 coeff

/-- Row-space coarsening bridge with the already-proved fact that every
harmonic-pair sector lies in the compatible row space.  The remaining input is
only directness of the chosen sector family. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toRowSpaceProjectionResolutionByCoarseningDirect_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hDirect :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ⊓
            (⨆ idx' :
              {idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport} //
                idx' ≠ idx},
              compatibleHarmonicPairSectorOfIndex θ idx'.1.1) =
          ⊥) :
    RowSpaceChosenSectorProjectionResolutionCore (P := P) (Q := Q) θ :=
  D.toRowSpaceProjectionResolutionByCoarseningDirect
    (fun idx => compatibleHarmonicPairSectorOfIndex_le_rowSpace
      (P := P) (Q := Q) θ idx.1)
    hDirect

/-- Full projection-resolution coarsening bridge with row-space containment supplied by the
proved sector-in-row-space lemma.  The remaining full-core inputs are directness
for chosen sectors, directness against absent sectors, and fine-block
orthogonality. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCoreByCoarseningDirect_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hDirect :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ⊓
            (⨆ idx' :
              {idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport} //
                idx' ≠ idx},
              compatibleHarmonicPairSectorOfIndex θ idx'.1.1) =
          ⊥)
    (hAbsentDirect :
      ∀ idx : HarmonicPairSectorIndex P Q,
        idx ∉ D.labelSupport →
          compatibleHarmonicPairSectorOfIndex θ idx ⊓
              (⨆ idx' :
                {idx' : HarmonicPairSectorIndex P Q // idx' ∈ D.labelSupport},
                compatibleHarmonicPairSectorOfIndex θ idx'.1) =
            ⊥) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ :=
  D.toChosenSectorFullProjectionCoreByCoarseningDirect hProjectOrthogonal
    (fun idx => compatibleHarmonicPairSectorOfIndex_le_rowSpace
      (P := P) (Q := Q) θ idx.1)
    hDirect hAbsentDirect

/-- Row-space coarsening bridge where the only sector-geometry input is
pairwise orthogonality of the compatible harmonic-pair sectors.  The directness
condition is derived from finite-inner positivity. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toRowSpaceProjectionResolutionByCoarseningOrthogonal_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hOrth : compatibleHarmonicPairSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ) :
    RowSpaceChosenSectorProjectionResolutionCore (P := P) (Q := Q) θ :=
  D.toRowSpaceProjectionResolutionByCoarseningDirect_rowSpace
    (compatibleHarmonicPairSector_direct_of_pairwiseOrthogonal
      (P := P) (Q := Q) (θ := θ) hOrth D.labelSupport)

/-- Full coarsening bridge where chosen-sector directness and absent-sector
directness are both derived from pairwise orthogonality of compatible
harmonic-pair sectors.  The remaining input is orthogonality of the fine
projectors used before coarsening. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCoreByCoarseningOrthogonal_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hOrth : compatibleHarmonicPairSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ :=
  D.toChosenSectorFullProjectionCoreByCoarseningDirect_rowSpace hProjectOrthogonal
    (compatibleHarmonicPairSector_direct_of_pairwiseOrthogonal
      (P := P) (Q := Q) (θ := θ) hOrth D.labelSupport)
    (compatibleHarmonicPairSector_absentDirect_of_pairwiseOrthogonal
      (P := P) (Q := Q) (θ := θ) hOrth D.labelSupport)

/-- Row-space coarsening bridge with sector orthogonality checked only on
active block generators. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toRowSpaceProjectionResolutionByCoarseningActiveBlockOrthogonal_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q, idx ≠ idx' →
        ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
        ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
          finiteInner
            (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
              row.1.1 row.1.2)
            (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
              row'.1.1 row'.1.2) = 0) :
    RowSpaceChosenSectorProjectionResolutionCore (P := P) (Q := Q) θ :=
  D.toRowSpaceProjectionResolutionByCoarseningOrthogonal_rowSpace
    (compatibleHarmonicPairSectorsPairwiseOrthogonal_of_activeBlockGenerator_orthogonal
      (P := P) (Q := Q) θ hBlock)

/-- Row-space coarsening bridge with active block generator orthogonality checked
only for labels in the finite label support of `D`. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toRowSpaceProjectionResolutionByCoarseningSupportActiveBlockOrthogonal_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈ D.labelSupport → idx' ∈ D.labelSupport → idx ≠ idx' →
          ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
                row.1.1 row.1.2)
              (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
                row'.1.1 row'.1.2) = 0) :
    RowSpaceChosenSectorProjectionResolutionCore (P := P) (Q := Q) θ :=
  D.toRowSpaceProjectionResolutionByCoarseningDirect_rowSpace
    (compatibleHarmonicPairSector_direct_of_activeBlockGenerator_orthogonal_on_support
      (P := P) (Q := Q) (θ := θ) D.labelSupport hBlock)

/-- Full coarsening bridge with sector directness derived from active block
generator orthogonality.  Fine projector orthogonality is still a separate
input because it concerns the concrete projectors before coarsening. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCoreByCoarseningActiveBlockOrthogonal_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q, idx ≠ idx' →
        ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
        ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
          finiteInner
            (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
              row.1.1 row.1.2)
            (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
              row'.1.1 row'.1.2) = 0) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ :=
  D.toChosenSectorFullProjectionCoreByCoarseningOrthogonal_rowSpace
    hProjectOrthogonal
    (compatibleHarmonicPairSectorsPairwiseOrthogonal_of_activeBlockGenerator_orthogonal
      (P := P) (Q := Q) θ hBlock)

/-- Full coarsening bridge whose chosen-sector coverage is derived from
support-local active block generator orthogonality.  The absent-label
zero condition is kept explicit because it is a separate mathematical
assertion from support-local directness. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCoreByCoarseningSupportActiveBlockOrthogonal_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈ D.labelSupport → idx' ∈ D.labelSupport → idx ≠ idx' →
          ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
                row.1.1 row.1.2)
              (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
                row'.1.1 row'.1.2) = 0)
    (hSectorZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        idx ∉ D.labelSupport →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            f ∈ compatibleHarmonicPairSectorOfIndex θ idx → f = 0) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ :=
  D.toChosenSectorFullProjectionCoreByCoarsening hProjectOrthogonal
    (D.sector_le_coarse_of_direct
      (fun idx => compatibleHarmonicPairSectorOfIndex_le_rowSpace
        (P := P) (Q := Q) θ idx.1)
      (compatibleHarmonicPairSector_direct_of_activeBlockGenerator_orthogonal_on_support
        (P := P) (Q := Q) (θ := θ) D.labelSupport hBlock))
    hSectorZero

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_rowSpace
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx ∈
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ := by
  classical
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_compatibleBlockGenerator
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s)
      (idx := idx)]
  exact
    compatibleBlockGenerator_mem_compatibleRowSpaceSubmodule
      (P := P) (Q := Q) θ
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
        G P Q (θ.aSize row s) s idx).2.2.1
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
        G P Q (θ.aSize row s) s idx).2.2.2
      row s

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_rowRange
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx ∈
      compatibleRowRangeSubmodule (P := P) (Q := Q) θ row := by
  classical
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_compatibleBlockGenerator
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s)
      (idx := idx)]
  exact
    compatibleBlockGenerator_mem_compatibleRowRangeSubmodule
      (P := P) (Q := Q) θ
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
        G P Q (θ.aSize row s) s idx).2.2.1
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
        G P Q (θ.aSize row s) s idx).2.2.2
      row s

/-- Pull back an arbitrary function of one compatible row key. -/
noncomputable def compatibleRowKeyLift
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (H : Finset P × Finset Q → Rat) :
    CompatibleSignedAllocationState P Q θ → Rat :=
  fun x => H (compatibleRowSigmaKey (P := P) (Q := Q) θ row x)

theorem finiteCondExp_compatibleRowSigmaKey_eq_rowKeyLift
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (f : CompatibleSignedAllocationState P Q θ → Rat) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ row) f =
      compatibleRowKeyLift P Q θ row
        (fun key =>
          finsetAverage
            (fiberFinset
              (compatibleRowSigmaKey (P := P) (Q := Q) θ row) key) f) := by
  rfl

theorem compatibleRowKeyLift_eq_sum_sliceLift
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (H : Finset P × Finset Q → Rat) :
    compatibleRowKeyLift P Q θ row H =
      ∑ s : Fin (Fintype.card Q + 1),
        compatibleRowSliceLift P Q θ row s.1
          (fun z : Slice P (θ.aSize row s.1) × Slice Q s.1 =>
            H (z.1.1, z.2.1)) := by
  classical
  funext x
  simp only [Finset.sum_apply]
  let actual : Fin (Fintype.card Q + 1) :=
    ⟨x.1.rowBCount row,
      Nat.lt_succ_of_le (rowBCount_le_card (P := P) (Q := Q) x.1 row)⟩
  symm
  calc
    (∑ s : Fin (Fintype.card Q + 1),
        compatibleRowSliceLift P Q θ row s.1
          (fun z : Slice P (θ.aSize row s.1) × Slice Q s.1 =>
            H (z.1.1, z.2.1)) x)
        =
      compatibleRowSliceLift P Q θ row actual.1
        (fun z : Slice P (θ.aSize row actual.1) × Slice Q actual.1 =>
          H (z.1.1, z.2.1)) x := by
        apply Finset.sum_eq_single actual
        · intro s _ hs
          have hne : x.1.rowBCount row ≠ s.1 := by
            intro hEq
            apply hs
            apply Fin.ext
            simpa [actual] using hEq.symm
          simp [compatibleRowSliceLift, hne]
        · intro hnot
          exact (hnot (Finset.mem_univ actual)).elim
    _ = compatibleRowKeyLift P Q θ row H x := by
        simp [compatibleRowSliceLift, compatibleRowKeyLift,
          compatibleRowSigmaKey, rowSigmaKey, actual]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowKeyLift_productExpansion
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (H : Finset P × Finset Q → Rat) :
    compatibleRowKeyLift P Q θ row H =
      ∑ s : Fin (Fintype.card Q + 1),
        letI : Fintype (G.Index P (θ.aSize row s.1)) :=
          G.index_fintype P (θ.aSize row s.1)
        letI : Fintype (G.Index Q s.1) := G.index_fintype Q s.1
        ∑ idx : G.Index P (θ.aSize row s.1) × G.Index Q s.1,
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
              G P Q (θ.aSize row s.1) s.1).coeff
            (fun z : Slice P (θ.aSize row s.1) × Slice Q s.1 =>
              H (z.1.1, z.2.1)) idx •
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
              G P Q θ row s.1 idx := by
  classical
  rw [compatibleRowKeyLift_eq_sum_sliceLift]
  apply Finset.sum_congr rfl
  intro s _
  letI : Fintype (G.Index P (θ.aSize row s.1)) :=
    G.index_fintype P (θ.aSize row s.1)
  letI : Fintype (G.Index Q s.1) := G.index_fintype Q s.1
  let F : Slice P (θ.aSize row s.1) × Slice Q s.1 → Rat :=
    fun z => H (z.1.1, z.2.1)
  simpa [F] using
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSliceLift_productExpansion
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s.1)
      (F := F))

/-- For a fixed row and fixed minus-count `s`, the span of all product Johnson
fine vectors pulled back from that row-count slice. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductCountFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  Submodule.span Rat
    {v |
      ∃ idx : G.Index P (θ.aSize row s) × G.Index Q s,
        v =
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q θ row s idx}

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_countFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductCountFineSpan
        G P Q θ row s := by
  exact Submodule.subset_span ⟨idx, rfl⟩

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductCountFineSpan_orthogonal_of_count_ne
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) {s t : Nat} (hst : s ≠ t)
    {f g : CompatibleSignedAllocationState P Q θ → Rat}
    (hf :
      f ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductCountFineSpan
          G P Q θ row s)
    (hg :
      g ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductCountFineSpan
          G P Q θ row t) :
    finiteInner f g = 0 := by
  classical
  exact
    finiteInner_span_span_eq_zero
      (Ω := CompatibleSignedAllocationState P Q θ)
      (S :=
        {v |
          ∃ idx : G.Index P (θ.aSize row s) × G.Index Q s,
            v =
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
                G P Q θ row s idx})
      (T :=
        {v |
          ∃ idx : G.Index P (θ.aSize row t) × G.Index Q t,
            v =
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
                G P Q θ row t idx})
      (by
        intro v hv w hw
        rcases hv with ⟨idx, rfl⟩
        rcases hw with ⟨idx', rfl⟩
        exact
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_count_ne
            (G := G) (P := P) (Q := Q) (θ := θ) (row := row) hst
            idx idx')
      f hf g hg

/-- The span of all product Johnson fine vectors pulled back from single-row
slice products. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  Submodule.span Rat
    {v |
      ∃ row : Fin 3, ∃ s : Nat,
        ∃ idx : G.Index P (θ.aSize row s) × G.Index Q s,
          v =
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
              G P Q θ row s idx}

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_fineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ := by
  exact Submodule.subset_span ⟨row, s, idx, rfl⟩

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductCountFineSpan_le_fineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductCountFineSpan
        G P Q θ row s ≤
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ := by
  refine Submodule.span_le.mpr ?_
  intro v hv
  rcases hv with ⟨idx, rfl⟩
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_fineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s)
      (idx := idx)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan_eq_iSup_countFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ =
      ⨆ row : Fin 3, ⨆ s : Nat,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductCountFineSpan
          G P Q θ row s := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro v hv
    rcases hv with ⟨row, s, idx, rfl⟩
    exact
      Submodule.mem_iSup_of_mem row
        (Submodule.mem_iSup_of_mem s
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_countFineSpan
            (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s)
            (idx := idx)))
  · exact
      iSup_le
        (fun row =>
          iSup_le
            (fun s =>
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductCountFineSpan_le_fineSpan
                (G := G) (P := P) (Q := Q) (θ := θ) row s))

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowKeyLift_mem_productFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (H : Finset P × Finset Q → Rat) :
    compatibleRowKeyLift P Q θ row H ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ := by
  classical
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowKeyLift_productExpansion
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (H := H)]
  apply Submodule.sum_mem
  intro s _
  letI : Fintype (G.Index P (θ.aSize row s.1)) :=
    G.index_fintype P (θ.aSize row s.1)
  letI : Fintype (G.Index Q s.1) := G.index_fintype Q s.1
  apply Submodule.sum_mem
  intro idx _
  exact
    Submodule.smul_mem
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ)
      _
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_fineSpan
        (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s.1)
        (idx := idx))

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.finiteCondExp_compatibleRowSigmaKey_mem_productFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (f : CompatibleSignedAllocationState P Q θ → Rat) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ row) f ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ := by
  rw [finiteCondExp_compatibleRowSigmaKey_eq_rowKeyLift]
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowKeyLift_mem_productFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row)
      (H := fun key =>
        finsetAverage
          (fiberFinset
            (compatibleRowSigmaKey (P := P) (Q := Q) θ row) key) f)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowRangeSubmodule_le_productFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) :
    compatibleRowRangeSubmodule (P := P) (Q := Q) θ row ≤
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ := by
  intro f hf
  rcases hf with ⟨g, rfl⟩
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.finiteCondExp_compatibleRowSigmaKey_mem_productFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (f := g)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_le_productFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    compatibleRowSpaceSubmodule (P := P) (Q := Q) θ ≤
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ := by
  change
    (⨆ row : Fin 3,
        compatibleRowRangeSubmodule (P := P) (Q := Q) θ row) ≤
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ
  exact
    iSup_le
      (fun row =>
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowRangeSubmodule_le_productFineSpan
          (G := G) (P := P) (Q := Q) (θ := θ) row)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan_le_rowSpace
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ ≤
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ := by
  refine Submodule.span_le.mpr ?_
  intro v hv
  rcases hv with ⟨row, s, idx, rfl⟩
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_rowSpace
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s)
      (idx := idx)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_productFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    compatibleRowSpaceSubmodule (P := P) (Q := Q) θ =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan
        G P Q θ := by
  exact le_antisymm
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_le_productFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ))
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineSpan_le_rowSpace
      (G := G) (P := P) (Q := Q) (θ := θ))

end SignedAllocationState

end KTV.Johnson
