import KTV.Johnson.SignedAllocation.ScalarCountSector

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- Real version of projection-resolution's projection package.  The maps are the realified
sector projections, with finite-support decomposition, mean-zero preservation,
sector membership, and commutation with the realified three-projection operator.
-/
structure ProjectionResolutionCompatibleRealProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  project :
    HarmonicPairSectorIndex P Q →
      (CompatibleSignedAllocationState P Q θ → ℝ) →ₗ[ℝ]
        (CompatibleSignedAllocationState P Q θ → ℝ)
  finiteSupport :
    (CompatibleSignedAllocationState P Q θ → ℝ) →
      Finset (HarmonicPairSectorIndex P Q)
  decomposes :
    ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
      (∑ idx ∈ finiteSupport F, project idx F) = F
  project_mean_zero :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
        finiteMeanZeroReal F → finiteMeanZeroReal (project idx F)
  project_mem :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
        compatibleHarmonicPairRealSectorOfIndex θ idx (project idx F)
  project_commutes :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
        project idx
            (ratLinearMapRealExtension
              (compatibleSignedThreeProjectionAverageLinear θ) F) =
          ratLinearMapRealExtension
            (compatibleSignedThreeProjectionAverageLinear θ) (project idx F)

noncomputable def compatibleProjectionDecompositionRealSupport
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (D : CompatibleHarmonicPairSectorProjectionDecomposition
      (P := P) (Q := Q) θ) :
    Finset (HarmonicPairSectorIndex P Q) := by
  classical
  exact
    Finset.univ.biUnion fun x : CompatibleSignedAllocationState P Q θ =>
      D.finiteSupport
        (piSingleRat (Ω := CompatibleSignedAllocationState P Q θ) x)

noncomputable def projectionResolutionCompatibleRealProjectionData_of_rational
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (D : CompatibleHarmonicPairSectorProjectionDecomposition
      (P := P) (Q := Q) θ)
    (hProjectMeanZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (D.project idx f))
    (hComm :
      ∀ idx : HarmonicPairSectorIndex P Q,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          D.project idx (compatibleSignedThreeProjectionAverageLinear θ f) =
            compatibleSignedThreeProjectionAverageLinear θ (D.project idx f)) :
    ProjectionResolutionCompatibleRealProjectionData (P := P) (Q := Q) θ where
  project idx := ratLinearMapRealExtension (D.project idx)
  finiteSupport _F := compatibleProjectionDecompositionRealSupport θ D
  decomposes := by
    intro F
    classical
    let Ωθ := CompatibleSignedAllocationState P Q θ
    let support := compatibleProjectionDecompositionRealSupport θ D
    have hsumBasis :
        ∀ x : Ωθ,
          (∑ idx ∈ support,
              D.project idx (piSingleRat (Ω := Ωθ) x)) =
            piSingleRat (Ω := Ωθ) x := by
      intro x
      have hsubset :
          D.finiteSupport (piSingleRat (Ω := Ωθ) x) ⊆ support := by
        intro idx hidx
        dsimp [support, compatibleProjectionDecompositionRealSupport]
        rw [Finset.mem_biUnion]
        exact ⟨x, by simp, hidx⟩
      calc
        (∑ idx ∈ support,
            D.project idx (piSingleRat (Ω := Ωθ) x))
            =
          ∑ idx ∈ D.finiteSupport (piSingleRat (Ω := Ωθ) x),
            D.project idx (piSingleRat (Ω := Ωθ) x) := by
            symm
            exact Finset.sum_subset hsubset
              (by
                intro idx _hidxSupport hidxNot
                exact D.support_project_zero idx
                  (piSingleRat (Ω := Ωθ) x) hidxNot)
        _ = piSingleRat (Ω := Ωθ) x := D.decomposes _
    change
      (∑ idx ∈ support, ratLinearMapRealExtension (D.project idx) F) = F
    funext y
    rw [Finset.sum_apply]
    calc
      (∑ idx ∈ support,
        (ratLinearMapRealExtension (D.project idx) F) y)
          =
        ∑ idx ∈ support,
          ∑ x : Ωθ, (D.project idx (piSingleRat (Ω := Ωθ) x) y : ℝ) * F x := by
            apply Finset.sum_congr rfl
            intro idx _
            rfl
      _ =
        ∑ x : Ωθ,
          ∑ idx ∈ support,
            (D.project idx (piSingleRat (Ω := Ωθ) x) y : ℝ) * F x := by
            rw [Finset.sum_comm]
      _ =
        ∑ x : Ωθ,
          (∑ idx ∈ support,
            (D.project idx (piSingleRat (Ω := Ωθ) x) y : ℝ)) * F x := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_mul]
      _ =
        ∑ x : Ωθ, (piSingleRat (Ω := Ωθ) x y : ℝ) * F x := by
            apply Finset.sum_congr rfl
            intro x _
            have hx := congrFun (hsumBasis x) y
            rw [Finset.sum_apply] at hx
            have hxReal :
                (∑ idx ∈ support,
                  (D.project idx (piSingleRat (Ω := Ωθ) x) y : ℝ)) =
                (piSingleRat (Ω := Ωθ) x y : ℝ) := by
              exact_mod_cast hx
            rw [hxReal]
      _ = F y := by
            calc
              (∑ x : Ωθ, (piSingleRat (Ω := Ωθ) x y : ℝ) * F x)
                  =
                (piSingleRat (Ω := Ωθ) y y : ℝ) * F y := by
                  apply Finset.sum_eq_single y
                  · intro x _ hxy
                    have hyx : y ≠ x := fun h => hxy h.symm
                    simp [piSingleRat, hyx]
                  · intro hnot
                    exact (hnot (Finset.mem_univ y)).elim
              _ = F y := by simp [piSingleRat]
  project_mean_zero := by
    intro idx F hF
    exact
      ratLinearMapRealExtension_preserves_finiteMeanZeroReal_of_preserves_finiteMeanZero
        (Ω := CompatibleSignedAllocationState P Q θ)
        (D.project idx) (hProjectMeanZero idx) F hF
  project_mem := by
    intro idx F
    classical
    let Ωθ := CompatibleSignedAllocationState P Q θ
    let L :=
      compatibleActiveSectorCombinationLinear
        (P := P) (Q := Q) θ idx.2.2.1 idx.2.2.2
    let witness :
        (x : Ωθ) →
          ∃ coeff : ActiveSectorIndex θ idx.1 idx.2.1 → Rat,
            D.project idx (piSingleRat (Ω := Ωθ) x) =
              L coeff :=
      fun x =>
        compatibleHarmonicPairSectorOfIndex_mem_active
          (P := P) (Q := Q) θ idx
          (D.project_mem idx (piSingleRat (Ω := Ωθ) x))
    let basisCoeff :
        Ωθ → ActiveSectorIndex θ idx.1 idx.2.1 → Rat :=
      fun x => Classical.choose (witness x)
    have hbasis :
        ∀ x : Ωθ,
          D.project idx (piSingleRat (Ω := Ωθ) x) = L (basisCoeff x) := by
      intro x
      exact Classical.choose_spec (witness x)
    refine
      ⟨∑ x : Ωθ,
          F x •
            ratFunctionToReal
              (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x),
        ?_⟩
    change
      ratLinearMapRealExtension (D.project idx) F =
        ratLinearMapRealExtension L
          (∑ x : Ωθ,
            F x •
              ratFunctionToReal
                (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x))
    calc
      ratLinearMapRealExtension (D.project idx) F =
          ∑ x : Ωθ,
            F x •
              ratFunctionToReal
                (Ω := Ωθ) (D.project idx (piSingleRat (Ω := Ωθ) x)) := by
            exact ratLinearMapRealExtension_eq_sum_basis
              (D.project idx) F
      _ =
          ∑ x : Ωθ,
            F x • ratFunctionToReal (Ω := Ωθ) (L (basisCoeff x)) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hbasis x]
      _ =
          ∑ x : Ωθ,
            F x •
              ratLinearMapRealExtension L
                (ratFunctionToReal
                  (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x)) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [← ratLinearMapRealExtension_cast L (basisCoeff x)]
      _ =
          ratLinearMapRealExtension L
            (∑ x : Ωθ,
              F x •
                ratFunctionToReal
                  (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x)) := by
            symm
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [map_smul]
  project_commutes := by
    intro idx F
    let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
    let Pidx := D.project idx
    have hMap : Pidx.comp T = T.comp Pidx := by
      apply LinearMap.ext
      intro f
      exact hComm idx f
    calc
      ratLinearMapRealExtension Pidx (ratLinearMapRealExtension T F)
          =
        ratLinearMapRealExtension (Pidx.comp T) F := by
          exact
            (congrArg (fun A => A F)
              (ratLinearMapRealExtension_comp Pidx T)).symm
      _ = ratLinearMapRealExtension (T.comp Pidx) F := by
          rw [hMap]
      _ =
        ratLinearMapRealExtension T (ratLinearMapRealExtension Pidx F) := by
          exact
            congrArg (fun A => A F)
              (ratLinearMapRealExtension_comp T Pidx)

/-- A finite-block version of the projection-resolution compatible projection package.
The index type is the actual finite list of orthogonal fine blocks supplied by a
chosen Johnson decomposition.  Each fine block is only labelled by the
harmonic-pair sector that contains it; we do not require all harmonic functions
themselves to be disjoint sector labels. -/
structure ProjectionResolutionCompatibleFineProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  Index : Type*
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  project :
    Index →
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat)
  decomposes :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      (∑ a : Index, project a f) = f
  project_mean_zero :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        finiteMeanZero f → finiteMeanZero (project a f)
  project_mem :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        project a f ∈ compatibleHarmonicPairSectorOfIndex θ (label a)
  project_commutes :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        project a (compatibleSignedThreeProjectionAverageLinear θ f) =
          compatibleSignedThreeProjectionAverageLinear θ (project a f)

/-- A more primitive finite-block package.  It does not assume commutation of
the projections with the three-projection operator.  Instead it records the
usual direct-sum projection laws and the structural fact that the operator
preserves each fine block; commutation is then proved from these facts. -/
structure ProjectionResolutionCompatibleFineInvariantProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  Index : Type*
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  fineSector :
    Index → Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat)
  project :
    Index →
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat)
  decomposes :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      (∑ a : Index, project a f) = f
  project_mem_fine :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        project a f ∈ fineSector a
  project_id_on_fine :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ fineSector a → project a f = f
  project_zero_on_other :
    ∀ a b : Index, a ≠ b →
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ fineSector b → project a f = 0
  fineSector_le_label :
    ∀ a : Index,
      fineSector a ≤ compatibleHarmonicPairSectorOfIndex θ (label a)
  project_mean_zero :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        finiteMeanZero f → finiteMeanZero (project a f)
  operator_preserves_fine :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ fineSector a →
          compatibleSignedThreeProjectionAverageLinear θ f ∈ fineSector a

/-- projection-resolution after choosing a finite, non-duplicated list of harmonic-pair
sectors.  Compared with `ProjectionResolutionCompatibleFineInvariantProjectionData`, this
does not mention operator invariance: in the linear three-row model, invariance
of each chosen harmonic-pair sector is proved from the concrete representation
calculation. -/
structure ProjectionResolutionCompatibleChosenSectorProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  Index : Type*
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  label_injective : Function.Injective label
  project :
    Index →
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat)
  decomposes :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      (∑ a : Index, project a f) = f
  project_mem :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        project a f ∈ compatibleHarmonicPairSectorOfIndex θ (label a)
  project_id_on_sector :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ (label a) → project a f = f
  project_zero_on_other :
    ∀ a b : Index, a ≠ b →
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ (label b) → project a f = 0
  project_mean_zero :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        finiteMeanZero f → finiteMeanZero (project a f)

/-- The projection-only core of the chosen-sector projection-resolution package.
This separates the direct-sum projection data from the mean-zero facts needed
by the final spectral reduction.  The latter should be proved from the
orthogonality-to-constants part of row-space projection-resolution, not hidden in the projection
package. -/
structure ProjectionResolutionCompatibleChosenSectorProjectionCore
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  Index : Type*
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  label_injective : Function.Injective label
  project :
    Index →
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat)
  decomposes :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      (∑ a : Index, project a f) = f
  project_mem :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        project a f ∈ compatibleHarmonicPairSectorOfIndex θ (label a)
  project_id_on_sector :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ (label a) → project a f = f
  project_zero_on_other :
    ∀ a b : Index, a ≠ b →
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ (label b) → project a f = 0

/-- Chosen-sector direct-sum data strong enough to reconstruct the original
projection-resolution package indexed by all harmonic-pair sectors.  Compared with
`ProjectionResolutionCompatibleChosenSectorProjectionCore`, it adds exactly the two facts
lost when passing from all sector labels to a finite chosen support: projections
onto distinct chosen sectors are orthogonal, and every unchosen sector is zero. -/
structure ProjectionResolutionCompatibleChosenSectorFullProjectionCore
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  Index : Type*
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  label_injective : Function.Injective label
  project :
    Index →
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat)
  decomposes :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      (∑ a : Index, project a f) = f
  project_mem :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        project a f ∈ compatibleHarmonicPairSectorOfIndex θ (label a)
  project_id_on_sector :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ (label a) → project a f = f
  project_zero_on_other :
    ∀ a b : Index, a ≠ b →
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ (label b) → project a f = 0
  project_orthogonal :
    ∀ a b : Index, a ≠ b →
      ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
        finiteInner (project a f) (project b g) = 0
  sector_zero_of_not_label :
    ∀ idx : HarmonicPairSectorIndex P Q,
      (∀ a : Index, label a ≠ idx) →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ compatibleHarmonicPairSectorOfIndex θ idx → f = 0

noncomputable def ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toCore
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ) :
    ProjectionResolutionCompatibleChosenSectorProjectionCore (P := P) (Q := Q) θ where
  Index := D.Index
  index_fintype := D.index_fintype
  label := D.label
  label_injective := D.label_injective
  project := D.project
  decomposes := by
    intro f
    letI : Fintype D.Index := D.index_fintype
    exact D.decomposes f
  project_mem := D.project_mem
  project_id_on_sector := D.project_id_on_sector
  project_zero_on_other := D.project_zero_on_other

/-- A scalar chosen sector is compatible with constants if either the constant
one function lies in that sector, or the sector is zero.  This is the exact
extra fact needed to derive scalar mean-zero preservation from the orthogonal
projection core. -/
def ProjectionResolutionCompatibleChosenSectorFullProjectionCore.scalarConstantOrZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ) :
    Prop :=
  ∀ a : D.Index,
    harmonicPairSectorIndexScalar (P := P) (Q := Q) (D.label a) →
      ((fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) ∈
          compatibleHarmonicPairSectorOfIndex θ (D.label a)) ∨
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ compatibleHarmonicPairSectorOfIndex θ (D.label a) → f = 0

theorem ProjectionResolutionCompatibleChosenSectorFullProjectionCore.scalarConstantOrZero_of_linearThreeRowParams
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    D.scalarConstantOrZero := by
  intro a hScalar
  exact
    linearThreeRowParams_compatibleHarmonicPairSectorOfIndex_scalar_constantOrZero
      (P := P) (Q := Q) p q d next hCardP hCardQ (D.label a) hScalar

theorem ProjectionResolutionCompatibleChosenSectorFullProjectionCore.scalar_project_mean_zero_of_constantOrZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ)
    (hConst : D.scalarConstantOrZero) :
    ∀ a : D.Index,
      harmonicPairSectorIndexScalar (P := P) (Q := Q) (D.label a) →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (D.project a f) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  intro a hScalar f hf0
  let one : CompatibleSignedAllocationState P Q θ → Rat := fun _ => 1
  rcases hConst a hScalar with hOneMem | hSectorZero
  · have hOneProj : D.project a one = one :=
      D.project_id_on_sector a one hOneMem
    have hfInner : finiteInner f one = 0 := by
      simpa [finiteMeanZero, finiteInner, one] using hf0
    have hDecompInner :
        finiteInner f one =
          ∑ b : D.Index, finiteInner (D.project b f) one := by
      calc
        finiteInner f one =
            finiteInner (∑ b : D.Index, D.project b f) one := by
              rw [D.decomposes f]
        _ = ∑ b : D.Index, finiteInner (D.project b f) one := by
              exact finiteInner_sum_left
                (Ω := CompatibleSignedAllocationState P Q θ)
                (ι := D.Index) (fun b => D.project b f) one
    have hOnlyScalar :
        (∑ b : D.Index, finiteInner (D.project b f) one) =
          finiteInner (D.project a f) one := by
      apply Finset.sum_eq_single a
      · intro b _ hb
        have hba : b ≠ a := hb
        have hOrth := D.project_orthogonal b a hba f one
        simpa [hOneProj] using hOrth
      · intro hnot
        exact (hnot (Finset.mem_univ a)).elim
    have hTargetInner : finiteInner (D.project a f) one = 0 := by
      calc
        finiteInner (D.project a f) one =
            ∑ b : D.Index, finiteInner (D.project b f) one := hOnlyScalar.symm
        _ = finiteInner f one := hDecompInner.symm
        _ = 0 := hfInner
    simpa [finiteMeanZero, finiteInner, one] using hTargetInner
  · have hProjZero : D.project a f = 0 :=
      hSectorZero (D.project a f) (D.project_mem a f)
    rw [hProjZero]
    simp [finiteMeanZero]

noncomputable def ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ) :
    CompatibleHarmonicPairSectorProjectionDecomposition (P := P) (Q := Q) θ := by
  classical
  letI : Fintype D.Index := D.index_fintype
  let support : Finset (HarmonicPairSectorIndex P Q) :=
    (Finset.univ : Finset D.Index).image D.label
  let proj :
      HarmonicPairSectorIndex P Q →
        (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
          (CompatibleSignedAllocationState P Q θ → Rat) :=
    fun idx =>
      if h : ∃ a : D.Index, D.label a = idx then
        D.project (Classical.choose h)
      else
        0
  have hProj_label :
      ∀ a : D.Index, proj (D.label a) = D.project a := by
    intro a
    dsimp [proj]
    split
    · rename_i h
      have hchoose : D.label (Classical.choose h) = D.label a :=
        Classical.choose_spec h
      have hidx : Classical.choose h = a := D.label_injective hchoose
      simp [hidx]
    · rename_i h
      exact (h ⟨a, rfl⟩).elim
  have hProj_not_label :
      ∀ idx : HarmonicPairSectorIndex P Q,
        (∀ a : D.Index, D.label a ≠ idx) → proj idx = 0 := by
    intro idx hnot
    dsimp [proj]
    split
    · rename_i h
      rcases h with ⟨a, ha⟩
      exact (hnot a ha).elim
    · rfl
  refine
    { project := proj
      finiteSupport := fun _ => support
      decomposes := ?_
      support_project_zero := ?_
      project_mem := ?_
      project_id_on_sector := ?_
      project_zero_on_other := ?_
      project_orthogonal := ?_ }
  · intro f
    calc
      (∑ idx ∈ support, proj idx f)
          =
        ∑ a : D.Index, proj (D.label a) f := by
          dsimp [support]
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact D.label_injective hab
      _ = ∑ a : D.Index, D.project a f := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hProj_label a]
      _ = f := D.decomposes f
  · intro idx f hidx
    have hnot : ∀ a : D.Index, D.label a ≠ idx := by
      intro a ha
      apply hidx
      dsimp [support]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
    rw [hProj_not_label idx hnot]
    rfl
  · intro idx f
    by_cases h : ∃ a : D.Index, D.label a = idx
    · rcases h with ⟨a, ha⟩
      have hproj : proj idx = D.project a := by
        rw [← ha]
        exact hProj_label a
      rw [hproj]
      simpa [ha] using D.project_mem a f
    · have hnot : ∀ a : D.Index, D.label a ≠ idx := by
        intro a ha
        exact h ⟨a, ha⟩
      rw [hProj_not_label idx hnot]
      exact Submodule.zero_mem _
  · intro idx f hf
    by_cases h : ∃ a : D.Index, D.label a = idx
    · rcases h with ⟨a, ha⟩
      have hproj : proj idx = D.project a := by
        rw [← ha]
        exact hProj_label a
      rw [hproj]
      exact D.project_id_on_sector a f (by simpa [ha] using hf)
    · have hnot : ∀ a : D.Index, D.label a ≠ idx := by
        intro a ha
        exact h ⟨a, ha⟩
      rw [hProj_not_label idx hnot]
      exact (D.sector_zero_of_not_label idx hnot f hf).symm
  · intro idx idx' hne f hf
    by_cases hidx : ∃ a : D.Index, D.label a = idx
    · rcases hidx with ⟨a, ha⟩
      have hproj : proj idx = D.project a := by
        rw [← ha]
        exact hProj_label a
      rw [hproj]
      by_cases hidx' : ∃ b : D.Index, D.label b = idx'
      · rcases hidx' with ⟨b, hb⟩
        have hab : a ≠ b := by
          intro habEq
          apply hne
          rw [← ha, ← hb, habEq]
        exact D.project_zero_on_other a b hab f (by simpa [hb] using hf)
      · have hnot' : ∀ b : D.Index, D.label b ≠ idx' := by
          intro b hb
          exact hidx' ⟨b, hb⟩
        rw [D.sector_zero_of_not_label idx' hnot' f hf]
        simp
    · have hnot : ∀ a : D.Index, D.label a ≠ idx := by
        intro a ha
        exact hidx ⟨a, ha⟩
      rw [hProj_not_label idx hnot]
      rfl
  · intro idx idx' hne f g
    by_cases hidx : ∃ a : D.Index, D.label a = idx
    · rcases hidx with ⟨a, ha⟩
      have hproj : proj idx = D.project a := by
        rw [← ha]
        exact hProj_label a
      rw [hproj]
      by_cases hidx' : ∃ b : D.Index, D.label b = idx'
      · rcases hidx' with ⟨b, hb⟩
        have hproj' : proj idx' = D.project b := by
          rw [← hb]
          exact hProj_label b
        rw [hproj']
        have hab : a ≠ b := by
          intro habEq
          apply hne
          rw [← ha, ← hb, habEq]
        exact D.project_orthogonal a b hab f g
      · have hnot' : ∀ b : D.Index, D.label b ≠ idx' := by
          intro b hb
          exact hidx' ⟨b, hb⟩
        rw [hProj_not_label idx' hnot']
        simp [finiteInner]
    · have hnot : ∀ a : D.Index, D.label a ≠ idx := by
        intro a ha
        exact hidx ⟨a, ha⟩
      rw [hProj_not_label idx hnot]
      simp [finiteInner]

theorem ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition_project_label
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ)
    (a : D.Index) :
    (ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition
      (P := P) (Q := Q) D).project (D.label a) = D.project a := by
  classical
  letI : Fintype D.Index := D.index_fintype
  dsimp [ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition]
  by_cases h : ∃ b : D.Index, D.label b = D.label a
  · have hchoose : D.label (Classical.choose h) = D.label a :=
      Classical.choose_spec h
    have hidx : Classical.choose h = a := D.label_injective hchoose
    simp [h, hidx]
  · exact (h ⟨a, rfl⟩).elim

theorem ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition_project_not_label
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q)
    (hnot : ∀ a : D.Index, D.label a ≠ idx) :
    (ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition
      (P := P) (Q := Q) D).project idx = 0 := by
  classical
  letI : Fintype D.Index := D.index_fintype
  dsimp [ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition]
  have hnone : ¬ ∃ a : D.Index, D.label a = idx := by
    intro h
    rcases h with ⟨a, ha⟩
    exact hnot a ha
  simp [hnone]

noncomputable def ProjectionResolutionCompatibleProjectionData.toChosenSectorProjectionCore
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (PR : ProjectionResolutionCompatibleProjectionData (P := P) (Q := Q) θ) :
    ProjectionResolutionCompatibleChosenSectorProjectionCore (P := P) (Q := Q) θ := by
  classical
  let D := PR.decomposition
  let Ωθ := CompatibleSignedAllocationState P Q θ
  let support := compatibleProjectionDecompositionRealSupport θ D
  refine
    { Index := {idx // idx ∈ support}
      index_fintype := inferInstance
      label := fun a => a.1
      label_injective := ?_
      project := fun a => D.project a.1
      decomposes := ?_
      project_mem := ?_
      project_id_on_sector := ?_
      project_zero_on_other := ?_ }
  · intro a b hab
    exact Subtype.ext hab
  · intro f
    have hsumBasis :
        ∀ x : Ωθ,
          (∑ idx ∈ support,
              D.project idx (piSingleRat (Ω := Ωθ) x)) =
            piSingleRat (Ω := Ωθ) x := by
      intro x
      have hsubset :
          D.finiteSupport (piSingleRat (Ω := Ωθ) x) ⊆ support := by
        intro idx hidx
        dsimp [support, compatibleProjectionDecompositionRealSupport]
        rw [Finset.mem_biUnion]
        exact ⟨x, by simp, hidx⟩
      calc
        (∑ idx ∈ support,
            D.project idx (piSingleRat (Ω := Ωθ) x))
            =
          ∑ idx ∈ D.finiteSupport (piSingleRat (Ω := Ωθ) x),
            D.project idx (piSingleRat (Ω := Ωθ) x) := by
            symm
            exact Finset.sum_subset hsubset
              (by
                intro idx _hidxSupport hidxNot
                exact D.support_project_zero idx
                  (piSingleRat (Ω := Ωθ) x) hidxNot)
        _ = piSingleRat (Ω := Ωθ) x := D.decomposes _
    change
      (∑ a : {idx // idx ∈ support}, D.project a.1 f) = f
    rw [Finset.univ_eq_attach support]
    change
      (∑ a ∈ support.attach, D.project a.1 f) = f
    calc
      (∑ a ∈ support.attach, D.project a.1 f)
          =
        ∑ idx ∈ support, D.project idx f := by
          exact Finset.sum_attach support (fun idx => D.project idx f)
      _ =
        ∑ idx ∈ support,
          D.project idx (∑ x : Ωθ, f x • piSingleRat (Ω := Ωθ) x) := by
          rw [ratFunction_expand_piSingle (Ω := Ωθ) f]
      _ =
        ∑ idx ∈ support,
          ∑ x : Ωθ, f x • D.project idx (piSingleRat (Ω := Ωθ) x) := by
          apply Finset.sum_congr rfl
          intro idx _
          simp [map_sum, map_smul]
      _ =
        ∑ x : Ωθ,
          f x • (∑ idx ∈ support,
            D.project idx (piSingleRat (Ω := Ωθ) x)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.smul_sum]
      _ =
        ∑ x : Ωθ, f x • piSingleRat (Ω := Ωθ) x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hsumBasis x]
      _ = f := ratFunction_expand_piSingle (Ω := Ωθ) f
  · intro a f
    exact D.project_mem a.1 f
  · intro a f hf
    exact D.project_id_on_sector a.1 f hf
  · intro a b hab f hf
    exact D.project_zero_on_other a.1 b.1 (fun h => hab (Subtype.ext h)) f hf

/-- The same finite-support compression as
`ProjectionResolutionCompatibleProjectionData.toChosenSectorProjectionCore`, retaining the
extra facts needed by the full chosen-sector interface.  In particular, any
harmonic-pair sector not hit by the chosen finite support is proved to be the
zero sector by expanding arbitrary functions in the point-mass basis. -/
noncomputable def ProjectionResolutionCompatibleProjectionData.toChosenSectorFullProjectionCore
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (PR : ProjectionResolutionCompatibleProjectionData (P := P) (Q := Q) θ) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ := by
  classical
  let D := PR.decomposition
  let Ωθ := CompatibleSignedAllocationState P Q θ
  let support := compatibleProjectionDecompositionRealSupport θ D
  have hProject_not_support :
      ∀ idx : HarmonicPairSectorIndex P Q,
        idx ∉ support →
          ∀ f : Ωθ → Rat, D.project idx f = 0 := by
    intro idx hidx f
    calc
      D.project idx f =
          D.project idx (∑ x : Ωθ,
            f x • piSingleRat (Ω := Ωθ) x) := by
            rw [ratFunction_expand_piSingle (Ω := Ωθ) f]
      _ =
          ∑ x : Ωθ,
            f x • D.project idx (piSingleRat (Ω := Ωθ) x) := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [map_smul]
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro x _
            have hnotBasis :
                idx ∉ D.finiteSupport (piSingleRat (Ω := Ωθ) x) := by
              intro hmem
              apply hidx
              dsimp [support, compatibleProjectionDecompositionRealSupport]
              rw [Finset.mem_biUnion]
              exact ⟨x, Finset.mem_univ x, hmem⟩
            rw [D.support_project_zero idx
              (piSingleRat (Ω := Ωθ) x) hnotBasis]
            simp
  refine
    { Index := {idx // idx ∈ support}
      index_fintype := inferInstance
      label := fun a => a.1
      label_injective := ?_
      project := fun a => D.project a.1
      decomposes := ?_
      project_mem := ?_
      project_id_on_sector := ?_
      project_zero_on_other := ?_
      project_orthogonal := ?_
      sector_zero_of_not_label := ?_ }
  · intro a b hab
    exact Subtype.ext hab
  · intro f
    exact
      (ProjectionResolutionCompatibleProjectionData.toChosenSectorProjectionCore
        (P := P) (Q := Q) PR).decomposes f
  · intro a f
    exact D.project_mem a.1 f
  · intro a f hf
    exact D.project_id_on_sector a.1 f hf
  · intro a b hab f hf
    exact D.project_zero_on_other a.1 b.1 (fun h => hab (Subtype.ext h)) f hf
  · intro a b hab f g
    exact D.project_orthogonal a.1 b.1 (fun h => hab (Subtype.ext h)) f g
  · intro idx hnot f hf
    have hidx : idx ∉ support := by
      intro hmem
      exact hnot ⟨idx, hmem⟩ rfl
    exact (D.project_id_on_sector idx f hf).symm.trans
      (hProject_not_support idx hidx f)


end SignedAllocationState

end KTV.Johnson
