import KTV.Johnson.SignedAllocation.RowSpaceJohnson

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

theorem linearThreeRowParams_compatibleProjectionDecomposition_project_commutes
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : CompatibleHarmonicPairSectorProjectionDecomposition
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (idx : HarmonicPairSectorIndex P Q)
    (f : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) → Rat) :
    D.project idx
        (compatibleSignedThreeProjectionAverageLinear
          (linearThreeRowParams p q d next) f) =
      compatibleSignedThreeProjectionAverageLinear
        (linearThreeRowParams p q d next) (D.project idx f) := by
  classical
  let θ := linearThreeRowParams p q d next
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  have hPreserve :
      ∀ idx' : HarmonicPairSectorIndex P Q,
        ∀ f' : CompatibleSignedAllocationState P Q θ → Rat,
          f' ∈ compatibleHarmonicPairSectorOfIndex θ idx' →
            T f' ∈ compatibleHarmonicPairSectorOfIndex θ idx' := by
    intro idx' f' hf'
    exact linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
      (P := P) (Q := Q) p q d next idx'.2.2.1 idx'.2.2.2
      hp hCardP hCardQ hnext f' hf'
  change D.project idx (T f) = T (D.project idx f)
  calc
    D.project idx (T f)
        = D.project idx
            (T (∑ idx' ∈ D.finiteSupport f, D.project idx' f)) := by
          rw [D.decomposes f]
    _ = D.project idx
            (∑ idx' ∈ D.finiteSupport f, T (D.project idx' f)) := by
          have hTsum :
              T (∑ idx' ∈ D.finiteSupport f, D.project idx' f) =
                ∑ idx' ∈ D.finiteSupport f, T (D.project idx' f) := by
            rw [map_sum]
          rw [hTsum]
    _ = ∑ idx' ∈ D.finiteSupport f,
            D.project idx (T (D.project idx' f)) := by
          rw [map_sum]
    _ = T (D.project idx f) := by
          by_cases hidx : idx ∈ D.finiteSupport f
          · have hSingle :
                (∑ idx' ∈ D.finiteSupport f,
                  D.project idx (T (D.project idx' f))) =
                    D.project idx (T (D.project idx f)) := by
              apply Finset.sum_eq_single idx
              · intro idx' hidx' hne
                exact D.project_zero_on_other idx idx' (fun hEq => hne hEq.symm)
                  (T (D.project idx' f))
                  (hPreserve idx' (D.project idx' f) (D.project_mem idx' f))
              · intro hnot
                exact (hnot hidx).elim
            rw [hSingle]
            exact D.project_id_on_sector idx (T (D.project idx f))
              (hPreserve idx (D.project idx f) (D.project_mem idx f))
          · have hZero :
                (∑ idx' ∈ D.finiteSupport f,
                  D.project idx (T (D.project idx' f))) = 0 := by
              apply Finset.sum_eq_zero
              intro idx' hidx'
              have hne : idx ≠ idx' := by
                intro hEq
                have : idx ∈ D.finiteSupport f := by
                  simpa [hEq] using hidx'
                exact hidx this
              exact D.project_zero_on_other idx idx' hne
                (T (D.project idx' f))
                (hPreserve idx' (D.project idx' f) (D.project_mem idx' f))
            have hProjZero : D.project idx f = 0 :=
              D.support_project_zero idx f hidx
            rw [hZero, hProjZero]
            simp [T]

noncomputable def linearThreeRowParams_compatibleProjectionResolution_of_decomposition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : CompatibleHarmonicPairSectorProjectionDecomposition
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    CompatibleHarmonicPairSectorProjectionResolution
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) where
  decomposition := D
  project_commutes :=
    linearThreeRowParams_compatibleProjectionDecomposition_project_commutes
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D

theorem linearThreeRowParams_chosenSectorProjectionCore_project_commutes
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (a : D.Index)
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    D.project a
        (compatibleSignedThreeProjectionAverageLinear
          (linearThreeRowParams p q d next) f) =
      compatibleSignedThreeProjectionAverageLinear
        (linearThreeRowParams p q d next) (D.project a f) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  let θ := linearThreeRowParams p q d next
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  have hPreserve :
      ∀ b : D.Index,
        ∀ f' : CompatibleSignedAllocationState P Q θ → Rat,
          f' ∈ compatibleHarmonicPairSectorOfIndex θ (D.label b) →
            T f' ∈ compatibleHarmonicPairSectorOfIndex θ (D.label b) := by
    intro b f' hf'
    exact
      linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
        (P := P) (Q := Q) p q d next
        (D.label b).2.2.1 (D.label b).2.2.2
        hp hCardP hCardQ hnext f' hf'
  change D.project a (T f) = T (D.project a f)
  calc
    D.project a (T f)
        = D.project a (T (∑ b : D.Index, D.project b f)) := by
          rw [D.decomposes f]
    _ = D.project a (∑ b : D.Index, T (D.project b f)) := by
          rw [map_sum]
    _ = ∑ b : D.Index, D.project a (T (D.project b f)) := by
          rw [map_sum]
    _ = D.project a (T (D.project a f)) := by
          apply Finset.sum_eq_single a
          · intro b _ hba
            exact D.project_zero_on_other a b (fun hab => hba hab.symm)
              (T (D.project b f))
              (hPreserve b (D.project b f) (D.project_mem b f))
          · intro hnot
            exact (hnot (Finset.mem_univ a)).elim
    _ = T (D.project a f) := by
          exact D.project_id_on_sector a (T (D.project a f))
            (hPreserve a (D.project a f) (D.project_mem a f))

theorem linearThreeRowParams_chosenSectorFullProjectionCore_project_commutes
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (a : D.Index)
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    D.project a
        (compatibleSignedThreeProjectionAverageLinear
          (linearThreeRowParams p q d next) f) =
      compatibleSignedThreeProjectionAverageLinear
        (linearThreeRowParams p q d next) (D.project a f) := by
  simpa [ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toCore] using
    linearThreeRowParams_chosenSectorProjectionCore_project_commutes
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
      (ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toCore
        (P := P) (Q := Q) D)
      a f

noncomputable def linearThreeRowParams_fineInvariantProjectionData_of_chosenSectorCore
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (M : ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples
      (P := P) (Q := Q) D) :
    ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) where
  Index := D.Index
  index_fintype := D.index_fintype
  label := D.label
  fineSector := fun a =>
    compatibleHarmonicPairSectorOfIndex
      (P := P) (Q := Q) (linearThreeRowParams p q d next) (D.label a)
  project := D.project
  decomposes := by
    intro f
    letI : Fintype D.Index := D.index_fintype
    exact D.decomposes f
  project_mem_fine := by
    intro a f
    exact D.project_mem a f
  project_id_on_fine := by
    intro a f hf
    exact D.project_id_on_sector a f hf
  project_zero_on_other := by
    intro a b hab f hf
    exact D.project_zero_on_other a b hab f hf
  fineSector_le_label := by
    intro a
    exact le_rfl
  project_mean_zero := by
    intro a f hf0
    rcases harmonicPairSectorIndex_scalar_or_nonScalar
        (P := P) (Q := Q) (D.label a) with hScalar | hNonScalar
    · exact M.scalar_project_mean_zero a hScalar f hf0
    · exact
        M.nonScalar_sector_mean_zero a hNonScalar
          (D.project a f) (D.project_mem a f)
  operator_preserves_fine := by
    intro a f hf
    exact
      linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
        (P := P) (Q := Q) p q d next
        (D.label a).2.2.1 (D.label a).2.2.2
        hp hCardP hCardQ hnext f hf

noncomputable def linearThreeRowParams_fineInvariantProjectionData_of_chosenSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) where
  Index := D.Index
  index_fintype := D.index_fintype
  label := D.label
  fineSector := fun a =>
    compatibleHarmonicPairSectorOfIndex
      (P := P) (Q := Q) (linearThreeRowParams p q d next) (D.label a)
  project := D.project
  decomposes := by
    intro f
    letI : Fintype D.Index := D.index_fintype
    exact D.decomposes f
  project_mem_fine := by
    intro a f
    exact D.project_mem a f
  project_id_on_fine := by
    intro a f hf
    exact D.project_id_on_sector a f hf
  project_zero_on_other := by
    intro a b hab f hf
    exact D.project_zero_on_other a b hab f hf
  fineSector_le_label := by
    intro a
    exact le_rfl
  project_mean_zero := by
    intro a f hf
    exact D.project_mean_zero a f hf
  operator_preserves_fine := by
    intro a f hf
    exact
      linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
        (P := P) (Q := Q) p q d next
        (D.label a).2.2.1 (D.label a).2.2.2
        hp hCardP hCardQ hnext f hf

noncomputable def linearThreeRowParams_projectionResolutionCompatibleRealProjectionData_of_projectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ProjectionResolutionCompatibleRealProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  projectionResolutionCompatibleRealProjectionData_of_rational
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
    PR.decomposition
    PR.project_mean_zero
    (linearThreeRowParams_compatibleProjectionDecomposition_project_commutes
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
      PR.decomposition)

noncomputable def linearThreeRowParams_projectionResolutionCompatibleProjectionData_of_chosenSectorFullProjectionCore_constantOrZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hConst : D.scalarConstantOrZero) :
    ProjectionResolutionCompatibleProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toProjectionData
    (P := P) (Q := Q) D
    (linearThreeRowParams_chosenSectorMeanZeroPrinciples_of_scalarProject
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
      (ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toCore
        (P := P) (Q := Q) D)
      (D.scalar_project_mean_zero_of_constantOrZero hConst))

noncomputable def linearThreeRowParams_projectionResolutionCompatibleRealProjectionData_of_chosenSectorFullProjectionCore_constantOrZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hConst : D.scalarConstantOrZero) :
    ProjectionResolutionCompatibleRealProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  linearThreeRowParams_projectionResolutionCompatibleRealProjectionData_of_projectionResolution
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    (linearThreeRowParams_projectionResolutionCompatibleProjectionData_of_chosenSectorFullProjectionCore_constantOrZero
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D hConst)

noncomputable def linearThreeRowParams_projectionResolutionCompatibleProjectionData_of_chosenSectorFullProjectionCore_autoScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ProjectionResolutionCompatibleProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  linearThreeRowParams_projectionResolutionCompatibleProjectionData_of_chosenSectorFullProjectionCore_constantOrZero
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D
    (D.scalarConstantOrZero_of_linearThreeRowParams
      (P := P) (Q := Q) p q d next hCardP hCardQ)

noncomputable def linearThreeRowParams_projectionResolutionCompatibleRealProjectionData_of_chosenSectorFullProjectionCore_autoScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ProjectionResolutionCompatibleRealProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  linearThreeRowParams_projectionResolutionCompatibleRealProjectionData_of_projectionResolution
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    (linearThreeRowParams_projectionResolutionCompatibleProjectionData_of_chosenSectorFullProjectionCore_autoScalar
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D)

def compatibleHarmonicPairSectorEigenUpper
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat))
    (bound : Rat) : Prop :=
  ∀ idx : HarmonicPairSectorIndex P Q, ∀ μ : Rat,
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
        f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound

/-- Degree-bucket eigenvalue upper bound on mean-zero vectors.  This is the
coarser paper-facing analogue of `compatibleHarmonicPairSectorEigenUpper`:
the sector is indexed by the Johnson degree pair `(ell,m)`, not by a concrete
choice of harmonic basis vectors. -/
def compatibleHarmonicPairDegreeSectorEigenUpperOnMeanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat))
    (bound : Rat) : Prop :=
  ∀ deg : HarmonicPairDegreeIndex, ∀ μ : Rat,
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      finiteMeanZero f →
        f ∈ compatibleHarmonicPairDegreeSector θ deg →
          f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound

def compatibleHarmonicPairSectorRayleighUpperOnMeanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat))
    (bound : Rat) : Prop :=
  ∀ idx : HarmonicPairSectorIndex P Q,
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      finiteMeanZero f →
        f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
          finiteInner f (T f) ≤ bound * finiteInner f f

theorem compatibleHarmonicPairSectorRayleighUpperOnMeanZero_of_scalar_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat))
    {bound : Rat}
    (hScalar :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexScalar idx →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f →
              f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
                finiteInner f (T f) ≤ bound * finiteInner f f)
    (hNonScalar :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexNonScalar idx →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f →
              f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
                finiteInner f (T f) ≤ bound * finiteInner f f) :
    compatibleHarmonicPairSectorRayleighUpperOnMeanZero
      (P := P) (Q := Q) θ T bound := by
  intro idx f hf0 hf
  rcases harmonicPairSectorIndex_scalar_or_nonScalar (P := P) (Q := Q) idx with
    hidxScalar | hidxNonScalar
  · exact hScalar idx hidxScalar f hf0 hf
  · exact hNonScalar idx hidxNonScalar f hf0 hf

/-- Mean-zero spectral data internal to one compatible fine harmonic sector.
This is the local Parseval bridge needed to turn the already-proved
coefficient-matrix eigenvalue bound into a Rayleigh bound on that sector. -/
structure CompatibleHarmonicPairSectorMeanZeroSpectralDecomposition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →
      (CompatibleSignedAllocationState P Q θ → Rat))
    (idx : HarmonicPairSectorIndex P Q)
    (ι : Type*) [Fintype ι] where
  vec : ι → CompatibleSignedAllocationState P Q θ → Rat
  eigenvalue : ι → Rat
  coeff : (CompatibleSignedAllocationState P Q θ → Rat) → ι → Rat
  vec_mean_zero : ∀ a : ι, finiteMeanZero (vec a)
  vec_mem :
    ∀ a : ι, vec a ∈ compatibleHarmonicPairSectorOfIndex θ idx
  vec_ne_zero : ∀ a : ι, vec a ≠ 0
  eigen :
    ∀ a : ι, T (vec a) = fun x => eigenvalue a * vec a x
  norm_decomposition :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      finiteMeanZero f →
        f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
          finiteInner f f =
            ∑ a : ι, (coeff f a) ^ 2 * finiteInner (vec a) (vec a)
  operator_inner_decomposition :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      finiteMeanZero f →
        f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
          finiteInner f (T f) =
            ∑ a : ι,
              eigenvalue a * ((coeff f a) ^ 2 * finiteInner (vec a) (vec a))

/-- A coefficient-space version of the preceding sector Parseval data.  The
vectors are coefficient vectors for the finite active count matrix; the actual
function-space eigenvectors are obtained by the sector-combination map.  This
is the sharper Section 5.3/5.4 harmonic-sector input left after the coefficient-matrix calculation:
the eigenfunction equation for the three-projection operator is derived below
from the proved intertwining identity. -/
structure CompatibleHarmonicPairSectorCoefficientSpectralDecomposition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (idx : HarmonicPairSectorIndex P Q)
    (ι : Type*) [Fintype ι] where
  coeffVec :
    ι → ActiveSectorIndex θ idx.1 idx.2.1 → Rat
  eigenvalue : ι → Rat
  coeff : (CompatibleSignedAllocationState P Q θ → Rat) → ι → Rat
  vec_mean_zero :
    ∀ a : ι,
      finiteMeanZero
        (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
          (coeffVec a))
  vec_ne_zero :
    ∀ a : ι,
      compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
        (coeffVec a) ≠ 0
  coeff_eigen :
    ∀ a : ι,
      activeSectorCoeffActionLinear θ idx.1 idx.2.1 (coeffVec a) =
        (3 * eigenvalue a) • coeffVec a
  norm_decomposition :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      finiteMeanZero f →
        f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
          finiteInner f f =
            ∑ a : ι,
              (coeff f a) ^ 2 *
                finiteInner
                  (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
                    (coeffVec a))
                  (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
                    (coeffVec a))
  operator_inner_decomposition :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      finiteMeanZero f →
        f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
          finiteInner f (compatibleSignedThreeProjectionAverageLinear θ f) =
            ∑ a : ι,
              eigenvalue a *
                ((coeff f a) ^ 2 *
                  finiteInner
                    (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
                    (coeffVec a))
                    (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
                      (coeffVec a)))

/-- A more primitive coefficient-space input: an orthogonal eigen-expansion in
the active-count coefficient model.  The Parseval norm identity and the
operator-inner identity required downstream are proved from these fields. -/
structure CompatibleHarmonicPairSectorCoefficientOrthogonalSpectralDecomposition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (idx : HarmonicPairSectorIndex P Q)
    (ι : Type*) [Fintype ι] where
  coeffVec :
    ι → ActiveSectorIndex θ idx.1 idx.2.1 → Rat
  eigenvalue : ι → Rat
  coeff : (CompatibleSignedAllocationState P Q θ → Rat) → ι → Rat
  vec_mean_zero :
    ∀ a : ι,
      finiteMeanZero
        (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
          (coeffVec a))
  vec_ne_zero :
    ∀ a : ι,
      compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
        (coeffVec a) ≠ 0
  coeff_eigen :
    ∀ a : ι,
      activeSectorCoeffActionLinear θ idx.1 idx.2.1 (coeffVec a) =
        (3 * eigenvalue a) • coeffVec a
  expansion :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      finiteMeanZero f →
        f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
          (∑ a : ι,
            coeff f a •
              compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
                (coeffVec a)) = f
  vec_orthogonal :
    ∀ a b : ι, a ≠ b →
      finiteInner
        (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
          (coeffVec a))
        (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
          (coeffVec b)) = 0

noncomputable def CompatibleHarmonicPairSectorCoefficientOrthogonalSpectralDecomposition.toCoefficientSpectralDecomposition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    {idx : HarmonicPairSectorIndex P Q} {ι : Type*} [Fintype ι]
    (E : CompatibleHarmonicPairSectorCoefficientOrthogonalSpectralDecomposition
      (P := P) (Q := Q) θ idx ι)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ idx.2.2.1 idx.2.2.2)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard) :
    CompatibleHarmonicPairSectorCoefficientSpectralDecomposition
      (P := P) (Q := Q) θ idx ι where
  coeffVec := E.coeffVec
  eigenvalue := E.eigenvalue
  coeff := E.coeff
  vec_mean_zero := E.vec_mean_zero
  vec_ne_zero := E.vec_ne_zero
  coeff_eigen := E.coeff_eigen
  norm_decomposition := by
    intro f hf0 hfmem
    classical
    let L :=
      compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
    let V : ι → CompatibleSignedAllocationState P Q θ → Rat :=
      fun a => L (E.coeffVec a)
    let C : ι → Rat := fun a => E.coeff f a
    have hExpand : (∑ a : ι, C a • V a) = f := by
      simpa [C, V, L] using E.expansion f hf0 hfmem
    calc
      finiteInner f f =
          finiteInner (∑ a : ι, C a • V a) (∑ a : ι, C a • V a) := by
            rw [hExpand]
      _ = ∑ a : ι, ∑ b : ι,
            finiteInner (C a • V a) (C b • V b) := by
            rw [finiteInner_sum_left]
            apply Finset.sum_congr rfl
            intro a _
            rw [finiteInner_sum_right]
      _ = ∑ a : ι, C a ^ 2 * finiteInner (V a) (V a) := by
            apply Finset.sum_congr rfl
            intro a _
            have hDiag :
                (∑ b : ι, finiteInner (C a • V a) (C b • V b)) =
                  finiteInner (C a • V a) (C a • V a) := by
              apply Finset.sum_eq_single a
              · intro b _ hba
                have hab : a ≠ b := fun hEq => hba hEq.symm
                rw [finiteInner_smul_smul, E.vec_orthogonal a b hab]
                ring
              · intro hnot
                exact (hnot (Finset.mem_univ a)).elim
            calc
              (∑ b : ι, finiteInner (C a • V a) (C b • V b)) =
                  finiteInner (C a • V a) (C a • V a) := hDiag
              _ = C a ^ 2 * finiteInner (V a) (V a) := by
                  rw [finiteInner_smul_smul]
                  ring
      _ =
          ∑ a : ι,
            (E.coeff f a) ^ 2 *
              finiteInner
                (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
                  (E.coeffVec a))
                (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
                  (E.coeffVec a)) := by
            simp [C, V, L]
  operator_inner_decomposition := by
    intro f hf0 hfmem
    classical
    let T :=
      compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
    let L :=
      compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
    let V : ι → CompatibleSignedAllocationState P Q θ → Rat :=
      fun a => L (E.coeffVec a)
    let C : ι → Rat := fun a => E.coeff f a
    have hExpand : (∑ a : ι, C a • V a) = f := by
      simpa [C, V, L] using E.expansion f hf0 hfmem
    have hEigen : ∀ a : ι, T (V a) = E.eigenvalue a • V a := by
      intro a
      have hIntertwine :=
        compatibleSignedThreeProjectionAverageLinear_activeSectorCombination_intertwines_all
          (P := P) (Q := Q) θ idx.2.2.1 idx.2.2.2
          hOff hCardP hCardQ (E.coeffVec a)
      have hMap :
          L ((3 * E.eigenvalue a) • E.coeffVec a) =
            (3 * E.eigenvalue a) • L (E.coeffVec a) :=
        (L.map_smul (3 * E.eigenvalue a) (E.coeffVec a))
      calc
        T (V a) =
          ((1 : Rat) / 3) • L
            (activeSectorCoeffActionLinear θ idx.1 idx.2.1 (E.coeffVec a)) := by
            simpa [T, V, L] using hIntertwine
        _ =
          ((1 : Rat) / 3) • L ((3 * E.eigenvalue a) • E.coeffVec a) := by
            rw [E.coeff_eigen a]
        _ =
          ((1 : Rat) / 3) • ((3 * E.eigenvalue a) • L (E.coeffVec a)) := by
            rw [hMap]
        _ = E.eigenvalue a • V a := by
            funext x
            change ((1 : Rat) / 3) *
                ((3 * E.eigenvalue a) * L (E.coeffVec a) x) =
              E.eigenvalue a * V a x
            simp [V]
            ring
    have hTsum : T f = ∑ a : ι, C a • T (V a) := by
      calc
        T f = T (∑ a : ι, C a • V a) := by rw [hExpand]
        _ = ∑ a : ι, T (C a • V a) := by rw [map_sum]
        _ = ∑ a : ι, C a • T (V a) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [map_smul]
    calc
      finiteInner f (compatibleSignedThreeProjectionAverageLinear θ f) =
          finiteInner f (T f) := rfl
      _ = finiteInner f (∑ a : ι, C a • T (V a)) := by
            rw [hTsum]
      _ =
          finiteInner (∑ a : ι, C a • V a)
            (∑ a : ι, C a • T (V a)) := by
            rw [hExpand]
      _ = ∑ a : ι, ∑ b : ι,
            finiteInner (C a • V a) (C b • T (V b)) := by
            rw [finiteInner_sum_left]
            apply Finset.sum_congr rfl
            intro a _
            rw [finiteInner_sum_right]
      _ = ∑ a : ι,
            E.eigenvalue a * (C a ^ 2 * finiteInner (V a) (V a)) := by
            apply Finset.sum_congr rfl
            intro a _
            have hDiag :
                (∑ b : ι, finiteInner (C a • V a) (C b • T (V b))) =
                  finiteInner (C a • V a) (C a • T (V a)) := by
              apply Finset.sum_eq_single a
              · intro b _ hba
                have hab : a ≠ b := fun hEq => hba hEq.symm
                rw [hEigen b, smul_smul, finiteInner_smul_smul,
                  E.vec_orthogonal a b hab]
                ring
              · intro hnot
                exact (hnot (Finset.mem_univ a)).elim
            calc
              (∑ b : ι, finiteInner (C a • V a) (C b • T (V b))) =
                  finiteInner (C a • V a) (C a • T (V a)) := hDiag
              _ = E.eigenvalue a * (C a ^ 2 * finiteInner (V a) (V a)) := by
                  rw [hEigen a, smul_smul, finiteInner_smul_smul]
                  ring
      _ =
          ∑ a : ι,
            E.eigenvalue a *
              ((E.coeff f a) ^ 2 *
                finiteInner
                  (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
                    (E.coeffVec a))
                  (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
                    (E.coeffVec a))) := by
            simp [C, V, L]

noncomputable def CompatibleHarmonicPairSectorCoefficientSpectralDecomposition.toMeanZeroSpectralDecomposition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    {idx : HarmonicPairSectorIndex P Q} {ι : Type*} [Fintype ι]
    (E : CompatibleHarmonicPairSectorCoefficientSpectralDecomposition
      (P := P) (Q := Q) θ idx ι)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ idx.2.2.1 idx.2.2.2)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard) :
    CompatibleHarmonicPairSectorMeanZeroSpectralDecomposition
      (P := P) (Q := Q) θ
      (fun f => compatibleSignedThreeProjectionAverageLinear θ f)
      idx ι where
  vec := fun a =>
    compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
      (E.coeffVec a)
  eigenvalue := E.eigenvalue
  coeff := E.coeff
  vec_mean_zero := E.vec_mean_zero
  vec_mem := by
    intro a
    change compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
        (E.coeffVec a) ∈
      compatibleHarmonicPairSectorSubmodule θ idx.2.2.1 idx.2.2.2
    exact ⟨activeCoeffToFull θ idx.1 idx.2.1 (E.coeffVec a), rfl⟩
  vec_ne_zero := E.vec_ne_zero
  eigen := by
    intro a
    let L :=
      compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
    have hIntertwine :=
      compatibleSignedThreeProjectionAverageLinear_activeSectorCombination_intertwines_all
        (P := P) (Q := Q) θ idx.2.2.1 idx.2.2.2
        hOff hCardP hCardQ (E.coeffVec a)
    have hMap :
        L ((3 * E.eigenvalue a) • E.coeffVec a) =
          (3 * E.eigenvalue a) • L (E.coeffVec a) :=
      (L.map_smul (3 * E.eigenvalue a) (E.coeffVec a))
    calc
      compatibleSignedThreeProjectionAverageLinear θ (L (E.coeffVec a))
          =
        ((1 : Rat) / 3) • L (activeSectorCoeffActionLinear θ idx.1 idx.2.1
          (E.coeffVec a)) := hIntertwine
      _ =
        ((1 : Rat) / 3) • L ((3 * E.eigenvalue a) • E.coeffVec a) := by
          rw [E.coeff_eigen a]
      _ =
        ((1 : Rat) / 3) • ((3 * E.eigenvalue a) • L (E.coeffVec a)) := by
          rw [hMap]
      _ = (fun x => E.eigenvalue a * L (E.coeffVec a) x) := by
          funext x
          change ((1 : Rat) / 3) *
              ((3 * E.eigenvalue a) * L (E.coeffVec a) x) =
            E.eigenvalue a * L (E.coeffVec a) x
          ring
  norm_decomposition := E.norm_decomposition
  operator_inner_decomposition := E.operator_inner_decomposition

/-- Expose the coefficient-to-function eigenvector bridge without packaging the
whole sector Parseval decomposition.  This is the direct statement needed when
a fine projection-resolution basis vector has already been identified with one of the
active coefficient eigenvectors. -/
theorem CompatibleHarmonicPairSectorCoefficientSpectralDecomposition.function_eigen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    {idx : HarmonicPairSectorIndex P Q} {ι : Type*} [Fintype ι]
    (E : CompatibleHarmonicPairSectorCoefficientSpectralDecomposition
      (P := P) (Q := Q) θ idx ι)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ idx.2.2.1 idx.2.2.2)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (a : ι) :
    compatibleSignedThreeProjectionAverageLinear θ
        (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
          (E.coeffVec a)) =
      fun x =>
        E.eigenvalue a *
          compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
            (E.coeffVec a) x := by
  classical
  let D :=
    CompatibleHarmonicPairSectorCoefficientSpectralDecomposition.toMeanZeroSpectralDecomposition
      (P := P) (Q := Q) θ E hOff hCardP hCardQ
  exact D.eigen a

theorem compatibleHarmonicPairSectorRayleighUpper_of_meanZeroSpectralDecomposition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →
      (CompatibleSignedAllocationState P Q θ → Rat))
    {idx : HarmonicPairSectorIndex P Q} {bound : Rat}
    {ι : Type*} [Fintype ι]
    (E : CompatibleHarmonicPairSectorMeanZeroSpectralDecomposition
      (P := P) (Q := Q) θ T idx ι)
    (hEigUpper :
      ∀ μ : Rat,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f →
            f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
              f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound) :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      finiteMeanZero f →
        f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
          finiteInner f (T f) ≤ bound * finiteInner f f := by
  intro f hf0 hfmem
  let w : ι → Rat :=
    fun a => (E.coeff f a) ^ 2 * finiteInner (E.vec a) (E.vec a)
  have hw_nonneg : ∀ a : ι, 0 ≤ w a := by
    intro a
    exact mul_nonneg (sq_nonneg (E.coeff f a))
      (finiteInner_self_nonneg
        (Ω := CompatibleSignedAllocationState P Q θ) (E.vec a))
  have hEigLe : ∀ a : ι, E.eigenvalue a ≤ bound := by
    intro a
    exact hEigUpper (E.eigenvalue a) (E.vec a)
      (E.vec_mean_zero a) (E.vec_mem a) (E.vec_ne_zero a) (E.eigen a)
  have hTerm :
      ∀ a : ι, E.eigenvalue a * w a ≤ bound * w a := by
    intro a
    exact mul_le_mul_of_nonneg_right (hEigLe a) (hw_nonneg a)
  have hSum :
      (∑ a : ι, E.eigenvalue a * w a) ≤
        ∑ a : ι, bound * w a :=
    Finset.sum_le_sum fun a _ => hTerm a
  calc
    finiteInner f (T f) =
        ∑ a : ι, E.eigenvalue a * w a := by
          simpa [w] using E.operator_inner_decomposition f hf0 hfmem
    _ ≤ ∑ a : ι, bound * w a := hSum
    _ = bound * (∑ a : ι, w a) := by
        rw [Finset.mul_sum]
    _ = bound * finiteInner f f := by
        rw [← E.norm_decomposition f hf0 hfmem]

theorem rayleighUpperOnMeanZero_of_compatibleHarmonicPairSectorProjectionResolution_sectorMeanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat))
    {bound : Rat}
    (R : CompatibleHarmonicPairSectorProjectionResolution (P := P) (Q := Q) θ T)
    (hProjectMeanZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (R.decomposition.project idx f))
    (hSector :
      compatibleHarmonicPairSectorRayleighUpperOnMeanZero
        (P := P) (Q := Q) θ T bound) :
    RayleighUpperOnMeanZero
      (Ω := CompatibleSignedAllocationState P Q θ) (fun f => T f) bound := by
  intro f hf0
  classical
  let D := R.decomposition
  let S := D.finiteSupport f
  let F : HarmonicPairSectorIndex P Q →
      CompatibleSignedAllocationState P Q θ → Rat :=
    fun idx => D.project idx f
  have hTsum :
      T f = ∑ idx ∈ S, T (F idx) := by
    calc
      T f = T (∑ idx ∈ S, F idx) := by
        rw [D.decomposes f]
      _ = ∑ idx ∈ S, T (F idx) := by
        rw [map_sum]
  have hNorm :
      finiteInner f f = ∑ idx ∈ S, finiteInner (F idx) (F idx) := by
    calc
      finiteInner f f =
          finiteInner (∑ idx ∈ S, F idx) (∑ idx ∈ S, F idx) := by
            rw [D.decomposes f]
      _ = ∑ idx ∈ S,
            finiteInner (F idx) (∑ idx' ∈ S, F idx') := by
            rw [finiteInner_finset_sum_left]
      _ = ∑ idx ∈ S, ∑ idx' ∈ S,
            finiteInner (F idx) (F idx') := by
            apply Finset.sum_congr rfl
            intro idx _
            rw [finiteInner_finset_sum_right]
      _ = ∑ idx ∈ S, finiteInner (F idx) (F idx) := by
            apply Finset.sum_congr rfl
            intro idx hidx
            apply Finset.sum_eq_single idx
            · intro idx' _ hne
              simpa [F] using
                D.project_orthogonal idx idx'
                  (fun hEq => hne hEq.symm) f f
            · intro hnot
              exact (hnot hidx).elim
  have hOp :
      finiteInner f (T f) =
        ∑ idx ∈ S, finiteInner (F idx) (T (F idx)) := by
    calc
      finiteInner f (T f) =
          finiteInner (∑ idx ∈ S, F idx) (∑ idx ∈ S, T (F idx)) := by
            rw [D.decomposes f, hTsum]
      _ = ∑ idx ∈ S,
            finiteInner (F idx) (∑ idx' ∈ S, T (F idx')) := by
            rw [finiteInner_finset_sum_left]
      _ = ∑ idx ∈ S, ∑ idx' ∈ S,
            finiteInner (F idx) (T (F idx')) := by
            apply Finset.sum_congr rfl
            intro idx _
            rw [finiteInner_finset_sum_right]
      _ = ∑ idx ∈ S, finiteInner (F idx) (T (F idx)) := by
            apply Finset.sum_congr rfl
            intro idx hidx
            apply Finset.sum_eq_single idx
            · intro idx' _ hne
              have hId :
                  D.project idx' (F idx') = F idx' :=
                D.project_id_on_sector idx' (F idx') (D.project_mem idx' f)
              have hProjT :
                  D.project idx' (T (F idx')) = T (F idx') := by
                have hComm := R.project_commutes idx' (F idx')
                change D.project idx' (T (F idx')) =
                  T (D.project idx' (F idx')) at hComm
                rw [hId] at hComm
                exact hComm
              calc
                finiteInner (F idx) (T (F idx')) =
                    finiteInner (F idx)
                      (D.project idx' (T (F idx'))) := by
                      rw [hProjT]
                _ = 0 := by
                    simpa [F] using
                      D.project_orthogonal idx idx'
                        (fun hEq => hne hEq.symm) f (T (F idx'))
            · intro hnot
              exact (hnot hidx).elim
  have hTerm :
      ∀ idx ∈ S,
        finiteInner (F idx) (T (F idx)) ≤
          bound * finiteInner (F idx) (F idx) := by
    intro idx _hidx
    exact hSector idx (F idx) (hProjectMeanZero idx f hf0)
      (D.project_mem idx f)
  have hSum :
      (∑ idx ∈ S, finiteInner (F idx) (T (F idx))) ≤
        ∑ idx ∈ S, bound * finiteInner (F idx) (F idx) :=
    Finset.sum_le_sum fun idx hidx => hTerm idx hidx
  calc
    finiteInner f (T f) =
        ∑ idx ∈ S, finiteInner (F idx) (T (F idx)) := hOp
    _ ≤ ∑ idx ∈ S, bound * finiteInner (F idx) (F idx) := hSum
    _ = bound * (∑ idx ∈ S, finiteInner (F idx) (F idx)) := by
        rw [Finset.mul_sum]
    _ = bound * finiteInner f f := by rw [hNorm]

/-- The quotient/intertwining extraction needed in Lemma 5.9 for one concrete
harmonic pair.  It does not assume an eigenvalue bound: it only says that a
nonzero sector eigenfunction can be represented by a coefficient eigenvector
for the off-diagonal coefficient matrix, with the correct affine eigenvalue
relation for `K_3`. -/
def CompatibleSectorCoefficientEigenExtraction
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat)) : Prop :=
  ∀ lambdaK : Rat,
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      f ∈ compatibleHarmonicPairSectorSubmodule θ h g →
        f ≠ 0 →
          T f = (fun x => lambdaK * f x) →
            ∃ coeff : Fin 3 → Nat → Rat,
            ∃ mu M lambdaS : Rat,
            ∃ row0 : Fin 3 × Nat,
              row0 ∈ θ.activeIndexFinset ell m ∧
              (∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
                (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
                  θ.offDiagonalCoeff ell m i s j t * coeff j t) =
                    mu * coeff i s) ∧
              (∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
                |coeff j t| ≤ M) ∧
              |coeff row0.1 row0.2| = M ∧
              0 < M ∧
              lambdaS = 1 + ((-1 : Rat) ^ (ell + m)) * mu ∧
              lambdaK = lambdaS / 3

theorem CompatibleSectorCoefficientEigenExtraction_of_offDiagonalBlockProjectionAgreement
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard) :
    CompatibleSectorCoefficientEigenExtraction
      (P := P) (Q := Q) θ h g
      (compatibleSignedThreeProjectionAverageLinear θ) := by
  classical
  intro lambdaK f hf hfnz hEig
  let L := compatibleActiveSectorCombinationLinear (P := P) (Q := Q) θ h g
  let Mlin := activeSectorCoeffActionLinear θ ell m
  rcases hf with ⟨coeff0, hcoeff0⟩
  let u := activeCoeffRestrictLinear θ ell m coeff0
  have hLu : L u = f := by
    calc
      L u =
        compatibleSectorCombination θ h g (activeCoeffToFull θ ell m u) := rfl
      _ = compatibleSectorCombination θ h g coeff0 := by
          exact compatibleSectorCombination_congr_active
            (P := P) (Q := Q) θ (ell := ell) (m := m) h g
            (by
              intro i s hs
              rw [activeCoeffToFull_apply_active
                (θ := θ) (coeff := u) hs]
              rfl)
      _ = f := hcoeff0
  have hLu_ne : L u ≠ 0 := by
    rw [hLu]
    exact hfnz
  have hIntertwines :
      ∀ coeff : ActiveSectorIndex θ ell m → Rat,
        compatibleSignedThreeProjectionAverageLinear θ (L coeff) =
          ((1 : Rat) / 3) • L (Mlin coeff) := by
    intro coeff
    exact compatibleSignedThreeProjectionAverageLinear_activeSectorCombination_intertwines_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g
      hOff hCardP hCardQ coeff
  have hKerInv : ∀ v : ActiveSectorIndex θ ell m → Rat,
      L v = 0 → L (Mlin v) = 0 := by
    intro v hv
    have hInt := hIntertwines v
    rw [hv] at hInt
    have hSmul : ((1 : Rat) / 3) • L (Mlin v) = 0 := by
      simpa using hInt.symm
    funext x
    have hx := congrFun hSmul x
    change ((1 : Rat) / 3) * L (Mlin v) x = 0 at hx
    have hne : ((1 : Rat) / 3) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp hx with hzero | hval
    · exact (hne hzero).elim
    · exact hval
  let lambdaS : Rat := 3 * lambdaK
  have hmod : L (Mlin u - lambdaS • u) = 0 := by
    have hInt := hIntertwines u
    have hEigLu :
        compatibleSignedThreeProjectionAverageLinear θ (L u) =
          fun x => lambdaK * L u x := by
      rw [hLu]
      exact hEig
    rw [hEigLu] at hInt
    have hScaled : ((1 : Rat) / 3) • L (Mlin u) =
        fun x => lambdaK * L u x := hInt.symm
    funext x
    have hx := congrFun hScaled x
    change ((1 : Rat) / 3) * L (Mlin u) x = lambdaK * L u x at hx
    calc
      L (Mlin u - lambdaS • u) x =
          L (Mlin u) x - lambdaS * L u x := by simp
      _ = 0 := by
          dsimp [lambdaS]
          nlinarith
  rcases exists_eigenvector_of_mod_kernel L Mlin lambdaS hKerInv u hLu_ne hmod with
    ⟨v, hv_ne, hvEig⟩
  have hv_exists : ∃ row : ActiveSectorIndex θ ell m, v row ≠ 0 := by
    by_contra hnone
    apply hv_ne
    funext row
    by_contra hrow
    exact hnone ⟨row, hrow⟩
  rcases hv_exists with ⟨rowNonzero, hrowNonzero⟩
  have hUnivNonempty :
      (Finset.univ : Finset (ActiveSectorIndex θ ell m)).Nonempty :=
    ⟨rowNonzero, by simp⟩
  rcases Finset.exists_max_image
      (s := (Finset.univ : Finset (ActiveSectorIndex θ ell m)))
      (f := fun row => |v row|) hUnivNonempty with
    ⟨rowMax, _hrowMaxMem, hMaxRow⟩
  let coeff := activeCoeffToFull θ ell m v
  let Mabs : Rat := |v rowMax|
  let epsilon : Rat := (-1 : Rat) ^ (ell + m)
  let mu : Rat := epsilon * (lambdaS - 1)
  have hEpsilon : epsilon = 1 ∨ epsilon = -1 := by
    simpa [epsilon] using neg_one_pow_eq_one_or_neg_one (ell + m)
  have hSectorEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        sectorCoeffAction θ ell m coeff i s = lambdaS * coeff i s := by
    intro i s hs
    have hrow : (i, s) ∈ θ.activeIndexFinset ell m :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mpr hs
    have h := congrFun hvEig ⟨(i, s), hrow⟩
    simpa [Mlin, coeff, activeCoeffToFull_apply_active
      (θ := θ) (coeff := v) hs] using h
  have hOffEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          θ.offDiagonalCoeff ell m i s j t * coeff j t) =
            mu * coeff i s := by
    have hBase :=
      offDiagonal_eigen_of_sectorCoeffAction_eigen_on_active
        (θ := θ) (ell := ell) (m := m)
        (epsilon := epsilon) (lambdaS := lambdaS)
        (coeff := coeff) hEpsilon (by rfl) hSectorEig
    intro i s hs
    simpa [mu] using hBase i s hs
  have hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        |coeff j t| ≤ Mabs := by
    intro j t ht
    have hrow : (j, t) ∈ θ.activeIndexFinset ell m :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := ell) (m := m) (i := j) (s := t)).mpr ht
    have h := hMaxRow ⟨(j, t), hrow⟩ (by simp)
    simpa [coeff, Mabs, activeCoeffToFull_apply_active
      (θ := θ) (coeff := v) ht] using h
  have hAt : |coeff rowMax.1.1 rowMax.1.2| = Mabs := by
    have hs : rowMax.1.2 ∈ θ.activeCounts ell m rowMax.1.1 :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := ell) (m := m)
        (i := rowMax.1.1) (s := rowMax.1.2)).mp rowMax.2
    change |activeCoeffToFull θ ell m v rowMax.1.1 rowMax.1.2| = Mabs
    rw [activeCoeffToFull_apply_active (θ := θ) (coeff := v) hs]
  have hMpos : 0 < Mabs := by
    have hNonzeroPos : 0 < |v rowNonzero| := abs_pos.mpr hrowNonzero
    have hLe := hMaxRow rowNonzero (by simp)
    exact lt_of_lt_of_le hNonzeroPos hLe
  have hEpsSq : epsilon * epsilon = 1 := by
    rcases hEpsilon with hEps | hEps
    · rw [hEps]
      ring
    · rw [hEps]
      ring
  have hLambdaS : lambdaS = 1 + ((-1 : Rat) ^ (ell + m)) * mu := by
    change lambdaS = 1 + epsilon * (epsilon * (lambdaS - 1))
    calc
      lambdaS = 1 + (lambdaS - 1) := by ring
      _ = 1 + (epsilon * epsilon) * (lambdaS - 1) := by
          rw [hEpsSq]
          ring
      _ = 1 + epsilon * (epsilon * (lambdaS - 1)) := by ring
  have hLambdaK : lambdaK = lambdaS / 3 := by
    dsimp [lambdaS]
    ring
  exact ⟨coeff, mu, Mabs, lambdaS, rowMax.1, rowMax.2,
    hOffEig, hMax, hAt, hMpos, hLambdaS, hLambdaK⟩

theorem compatibleRealActiveSectorCoefficientEigenExtraction_of_offDiagonalBlockProjectionAgreement
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    {lambdaK : ℝ} {u : ActiveSectorIndex θ ell m → ℝ}
    (hu_ne :
      ratLinearMapRealExtension
        (compatibleActiveSectorCombinationLinear θ h g) u ≠ 0)
    (hEig :
      ratLinearMapRealExtension
          (compatibleSignedThreeProjectionAverageLinear θ)
          (ratLinearMapRealExtension
            (compatibleActiveSectorCombinationLinear θ h g) u) =
        fun x =>
          lambdaK *
            ratLinearMapRealExtension
              (compatibleActiveSectorCombinationLinear θ h g) u x) :
    ∃ coeff : Fin 3 → Nat → ℝ,
    ∃ mu M lambdaS : ℝ,
    ∃ row0 : Fin 3 × Nat,
      row0 ∈ θ.activeIndexFinset ell m ∧
      (∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          (θ.offDiagonalCoeff ell m i s j t : ℝ) * coeff j t) =
            mu * coeff i s) ∧
      (∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        |coeff j t| ≤ M) ∧
      |coeff row0.1 row0.2| = M ∧
      0 < M ∧
      lambdaS = 1 + ((-1 : ℝ) ^ (ell + m)) * mu ∧
      lambdaK = lambdaS / 3 := by
  classical
  let L := ratLinearMapRealExtension
    (compatibleActiveSectorCombinationLinear (P := P) (Q := Q) θ h g)
  let Mlin := ratLinearMapRealExtension
    (activeSectorCoeffActionLinear θ ell m)
  have hIntertwines :
      ∀ coeff : ActiveSectorIndex θ ell m → ℝ,
        ratLinearMapRealExtension
            (compatibleSignedThreeProjectionAverageLinear θ)
            (L coeff) =
          ((1 : ℝ) / 3) • L (Mlin coeff) := by
    intro coeff
    exact compatibleSignedThreeProjectionAverageReal_activeSectorCombination_intertwines_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g
      hOff hCardP hCardQ coeff
  have hKerInv : ∀ v : ActiveSectorIndex θ ell m → ℝ,
      L v = 0 → L (Mlin v) = 0 := by
    intro v hv
    have hInt := hIntertwines v
    rw [hv] at hInt
    have hSmul : ((1 : ℝ) / 3) • L (Mlin v) = 0 := by
      simpa using hInt.symm
    funext x
    have hx := congrFun hSmul x
    change ((1 : ℝ) / 3) * L (Mlin v) x = 0 at hx
    have hne : ((1 : ℝ) / 3) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp hx with hzero | hval
    · exact (hne hzero).elim
    · exact hval
  let lambdaS : ℝ := 3 * lambdaK
  have hmod : L (Mlin u - lambdaS • u) = 0 := by
    have hInt := hIntertwines u
    have hScaled : ((1 : ℝ) / 3) • L (Mlin u) =
        fun x => lambdaK * L u x := by
      rw [← hInt]
      exact hEig
    funext x
    have hx := congrFun hScaled x
    change ((1 : ℝ) / 3) * L (Mlin u) x = lambdaK * L u x at hx
    calc
      L (Mlin u - lambdaS • u) x =
          L (Mlin u) x - lambdaS * L u x := by simp
      _ = 0 := by
          dsimp [lambdaS]
          nlinarith
  rcases exists_real_eigenvector_of_mod_kernel L Mlin lambdaS hKerInv u hu_ne hmod with
    ⟨v, hv_ne, hvEig⟩
  have hv_exists : ∃ row : ActiveSectorIndex θ ell m, v row ≠ 0 := by
    by_contra hnone
    apply hv_ne
    funext row
    by_contra hrow
    exact hnone ⟨row, hrow⟩
  rcases hv_exists with ⟨rowNonzero, hrowNonzero⟩
  have hUnivNonempty :
      (Finset.univ : Finset (ActiveSectorIndex θ ell m)).Nonempty :=
    ⟨rowNonzero, by simp⟩
  rcases Finset.exists_max_image
      (s := (Finset.univ : Finset (ActiveSectorIndex θ ell m)))
      (f := fun row => |v row|) hUnivNonempty with
    ⟨rowMax, _hrowMaxMem, hMaxRow⟩
  let coeff := activeCoeffToFullReal θ ell m v
  let Mabs : ℝ := |v rowMax|
  let epsilon : ℝ := (-1 : ℝ) ^ (ell + m)
  let mu : ℝ := epsilon * (lambdaS - 1)
  have hEpsilon : epsilon = 1 ∨ epsilon = -1 := by
    simpa [epsilon] using neg_one_pow_real_eq_one_or_neg_one (ell + m)
  have hSectorEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        sectorCoeffActionReal θ ell m coeff i s = lambdaS * coeff i s := by
    intro i s hs
    have hrow : (i, s) ∈ θ.activeIndexFinset ell m :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mpr hs
    let row : ActiveSectorIndex θ ell m := ⟨(i, s), hrow⟩
    have h := congrFun hvEig row
    calc
      sectorCoeffActionReal θ ell m coeff i s =
          Mlin v row := by
          simpa [Mlin, coeff, row] using
            sectorCoeffActionReal_activeCoeffToFullReal_apply
              (θ := θ) (ell := ell) (m := m) v row
      _ = lambdaS * v row := by
          simpa [row] using h
      _ = lambdaS * coeff i s := by
          simp [coeff, row, activeCoeffToFullReal_apply_active
            (θ := θ) (coeff := v) hs]
  have hOffEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          (θ.offDiagonalCoeff ell m i s j t : ℝ) * coeff j t) =
            mu * coeff i s := by
    have hBase :=
      offDiagonal_eigen_of_sectorCoeffActionReal_eigen_on_active
        (θ := θ) (ell := ell) (m := m)
        (epsilon := epsilon) (lambdaS := lambdaS)
        (coeff := coeff) hEpsilon (by rfl) hSectorEig
    intro i s hs
    simpa [mu] using hBase i s hs
  have hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        |coeff j t| ≤ Mabs := by
    intro j t ht
    have hrow : (j, t) ∈ θ.activeIndexFinset ell m :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := ell) (m := m) (i := j) (s := t)).mpr ht
    have h := hMaxRow ⟨(j, t), hrow⟩ (by simp)
    simpa [coeff, Mabs, activeCoeffToFullReal_apply_active
      (θ := θ) (coeff := v) ht] using h
  have hAt : |coeff rowMax.1.1 rowMax.1.2| = Mabs := by
    have hs : rowMax.1.2 ∈ θ.activeCounts ell m rowMax.1.1 :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := ell) (m := m)
        (i := rowMax.1.1) (s := rowMax.1.2)).mp rowMax.2
    change |activeCoeffToFullReal θ ell m v rowMax.1.1 rowMax.1.2| = Mabs
    rw [activeCoeffToFullReal_apply_active (θ := θ) (coeff := v) hs]
  have hMpos : 0 < Mabs := by
    have hNonzeroPos : 0 < |v rowNonzero| := abs_pos.mpr hrowNonzero
    have hLe := hMaxRow rowNonzero (by simp)
    exact lt_of_lt_of_le hNonzeroPos hLe
  have hEpsSq : epsilon * epsilon = 1 := by
    rcases hEpsilon with hEps | hEps
    · rw [hEps]
      ring
    · rw [hEps]
      ring
  have hLambdaS : lambdaS = 1 + ((-1 : ℝ) ^ (ell + m)) * mu := by
    change lambdaS = 1 + epsilon * (epsilon * (lambdaS - 1))
    calc
      lambdaS = 1 + (lambdaS - 1) := by ring
      _ = 1 + (epsilon * epsilon) * (lambdaS - 1) := by
          rw [hEpsSq]
          ring
      _ = 1 + epsilon * (epsilon * (lambdaS - 1)) := by ring
  have hLambdaK : lambdaK = lambdaS / 3 := by
    dsimp [lambdaS]
    ring
  exact ⟨coeff, mu, Mabs, lambdaS, rowMax.1, rowMax.2,
    hOffEig, hMax, hAt, hMpos, hLambdaS, hLambdaK⟩

theorem linearThreeRowParams_compatibleSectorCoefficientEigenExtraction
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    CompatibleSectorCoefficientEigenExtraction
      (P := P) (Q := Q) (linearThreeRowParams p q d next) h g
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :=
  CompatibleSectorCoefficientEigenExtraction_of_offDiagonalBlockProjectionAgreement
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
    (ell := ell) (m := m) h g
    (linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) p q d next h g hp hCardP hCardQ hnext)
    (by simpa [linearThreeRowParams] using hCardP)
    (by simpa [linearThreeRowParams] using hCardQ)

theorem linearThreeRowParams_compatibleRealActiveSectorEigenUpper_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {lambdaK : ℝ}
    {u : ActiveSectorIndex (linearThreeRowParams p q d next) ell m → ℝ}
    (hu_ne :
      ratLinearMapRealExtension
        (compatibleActiveSectorCombinationLinear
          (linearThreeRowParams p q d next) h g) u ≠ 0)
    (hEig :
      ratLinearMapRealExtension
          (compatibleSignedThreeProjectionAverageLinear
            (linearThreeRowParams p q d next))
          (ratLinearMapRealExtension
            (compatibleActiveSectorCombinationLinear
              (linearThreeRowParams p q d next) h g) u) =
        fun x =>
          lambdaK *
            ratLinearMapRealExtension
              (compatibleActiveSectorCombinationLinear
                (linearThreeRowParams p q d next) h g) u x) :
    lambdaK ≤ (2 : ℝ) / 3 := by
  rcases
    compatibleRealActiveSectorCoefficientEigenExtraction_of_offDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      (ell := ell) (m := m) h g
      (linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
        (P := P) (Q := Q) p q d next h g hp hCardP hCardQ hnext)
      (by simpa [linearThreeRowParams] using hCardP)
      (by simpa [linearThreeRowParams] using hCardQ)
      (lambdaK := lambdaK) (u := u) hu_ne hEig with
    ⟨coeff, mu, M, lambdaS, row0, hrow0, hOffEig, hMax, hAt, hMpos,
      hLambdaS, hLambdaK⟩
  exact
    linearThreeRowParams_compatibleRealCoefficientEigenvalue_le_two_thirds
      p q d next hNonScalar hp hnext
      (coeff := coeff) (mu := mu) (M := M)
      (epsilon := (-1 : ℝ) ^ (ell + m))
      (lambdaS := lambdaS) (lambdaK := lambdaK) (row0 := row0)
      (neg_one_pow_real_eq_one_or_neg_one (ell + m))
      hrow0 hOffEig hMax hAt hMpos hLambdaS hLambdaK

/-- Real eigenvalue reduction through the projection-resolution real projection package.
Scalar/count sectors are handled by the real Section 5.2 scalar-count input; non-scalar
sectors are handled internally by the real Section 5.3/5.4 harmonic-sector coefficient-matrix bound.
-/
theorem linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_projectionResolutionReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleRealProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ∀ lambdaK : ℝ,
      ∀ F : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → ℝ,
        finiteMeanZeroReal F →
          F ≠ 0 →
            ratLinearMapRealExtension
                (compatibleSignedThreeProjectionAverageLinear
                  (P := P) (Q := Q) (linearThreeRowParams p q d next)) F =
              (fun x => lambdaK * F x) →
              lambdaK ≤ (2 : ℝ) / 3 := by
  intro lambdaK F hF0 hFne hEig
  classical
  let θ := linearThreeRowParams p q d next
  let TReal :=
    ratLinearMapRealExtension
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
  have hExists :
      ∃ idx ∈ PR.finiteSupport F, PR.project idx F ≠ 0 := by
    by_contra hnone
    have hAll :
        ∀ idx ∈ PR.finiteSupport F, PR.project idx F = 0 := by
      intro idx hidx
      by_contra hne
      exact hnone ⟨idx, hidx, hne⟩
    have hSumZero :
        (∑ idx ∈ PR.finiteSupport F, PR.project idx F) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      exact hAll idx hidx
    have hFzero : F = 0 := by
      rw [← PR.decomposes F, hSumZero]
    exact hFne hFzero
  rcases hExists with ⟨idx, _hidx, hproj_ne⟩
  have hProjEig :
      TReal (PR.project idx F) =
        (fun x => lambdaK * PR.project idx F x) := by
    calc
      TReal (PR.project idx F) =
          PR.project idx (TReal F) := by
            exact (PR.project_commutes idx F).symm
      _ = PR.project idx (fun x => lambdaK * F x) := by
            simpa [TReal] using congrArg (PR.project idx) hEig
      _ = lambdaK • PR.project idx F := by
            change PR.project idx (lambdaK • F) =
              lambdaK • PR.project idx F
            rw [map_smul]
      _ = (fun x => lambdaK * PR.project idx F x) := rfl
  rcases harmonicPairSectorIndex_scalar_or_nonScalar (P := P) (Q := Q) idx with
    hidxScalar | hidxNonScalar
  · exact
      SC.scalar_real_eigen_upper idx hidxScalar lambdaK
        (PR.project idx F)
        (PR.project_mean_zero idx F hF0)
        (PR.project_mem idx F)
        hproj_ne
        (by simpa [θ, TReal] using hProjEig)
  · rcases PR.project_mem idx F with ⟨u, hu⟩
    have hu_ne :
        ratLinearMapRealExtension
          (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2) u ≠ 0 := by
      rw [← hu]
      exact hproj_ne
    have huEig :
        ratLinearMapRealExtension
            (compatibleSignedThreeProjectionAverageLinear θ)
            (ratLinearMapRealExtension
              (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2) u) =
          fun x =>
            lambdaK *
              ratLinearMapRealExtension
                (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2) u x := by
      rw [← hu]
      simpa [θ, TReal] using hProjEig
    exact
      linearThreeRowParams_compatibleRealActiveSectorEigenUpper_nonScalar
        (P := P) (Q := Q) p q d next
        idx.2.2.1 idx.2.2.2 hidxNonScalar
        hp hCardP hCardQ hnext
        (lambdaK := lambdaK) (u := u) hu_ne huEig

/-- Canonical-real spectral endpoint for the compatible three-projection
operator.  This is the real-eigenvalue form needed by the finite-dimensional
self-adjoint spectral theorem, so it avoids the rational-certificate gap. -/
theorem linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_projectionResolutionReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleRealProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ∀ μ : ℝ,
      Module.End.HasEigenvalue
        (finiteMeanZeroEuclideanRestriction
          (Ω := CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next))
          (ratLinearMapEuclideanExtension
            (Ω := CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next))
            (compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) (linearThreeRowParams p q d next)))
          (compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
            (P := P) (Q := Q) (linearThreeRowParams p q d next))) μ →
          μ ≤ (((2 : Rat) / 3 : Rat) : ℝ) := by
  intro μ hμ
  classical
  let θ := linearThreeRowParams p q d next
  let Ωθ := CompatibleSignedAllocationState P Q θ
  let T :=
    compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  let TE :=
    ratLinearMapEuclideanExtension (Ω := Ωθ) T
  let hPres :=
    compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
      (P := P) (Q := Q) θ
  let A :=
    finiteMeanZeroEuclideanRestriction (Ω := Ωθ) TE hPres
  rcases hμ.exists_hasUnifEigenvector with ⟨v, hv⟩
  have hvEig : A v = μ • v := hv.apply_eq_smul
  let F : Ωθ → ℝ := euclideanToFunction v.1
  have hF0 : finiteMeanZeroReal F :=
    finiteMeanZeroReal_euclideanToFunction (Ω := Ωθ) v.2
  have hFne : F ≠ 0 := by
    intro hFzero
    exact hv.2 (by
      apply Subtype.ext
      ext x
      have hx := congrFun hFzero x
      simpa [F, euclideanToFunction] using hx)
  have hEigF :
      ratLinearMapRealExtension T F = fun x => μ * F x := by
    have hvEigVal : (A v).1 = (μ • v).1 := congrArg Subtype.val hvEig
    have hFun := congrArg euclideanToFunction hvEigVal
    change euclideanToFunction (TE v.1) =
      euclideanToFunction (μ • v.1) at hFun
    calc
      ratLinearMapRealExtension T F =
          euclideanToFunction (TE v.1) := by
            exact (euclideanToFunction_ratLinearMapEuclideanExtension
              (Ω := Ωθ) T v.1).symm
      _ = euclideanToFunction (μ • v.1) := hFun
      _ = (fun x => μ * F x) := by
            funext x
            simp [F, euclideanToFunction]
  have hBound :=
    linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_projectionResolutionReal
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext PR SC
      μ F hF0 hFne hEigF
  norm_num at hBound ⊢
  exact hBound

/-- Three-projection operator gap from the real Section 5.2 scalar-count and real projection-resolution
interfaces.  The finite-dimensional spectral theorem is now applied to real
eigenvalues, rather than to the rational certificate. -/
theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_projectionResolutionReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleRealProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
    compatibleSignedThreeProjectionAverageLinear_operatorGap_ge_one_third_of_canonicalRealEigenUpper
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      (linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_projectionResolutionReal
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext PR SC)

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_chosenSectorFullProjectionCore_constantOrZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hConst : D.scalarConstantOrZero)
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_projectionResolutionReal
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    (linearThreeRowParams_projectionResolutionCompatibleRealProjectionData_of_chosenSectorFullProjectionCore_constantOrZero
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D hConst)
    SC

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorRealRayleigh_chosenSectorFullProjectionCore_constantOrZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hConst : D.scalarConstantOrZero)
    (SC : ScalarCountSectorRealRayleighData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_chosenSectorFullProjectionCore_constantOrZero
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D hConst
    (ScalarCountSectorRealRayleighData.toRealEigenData
      (P := P) (Q := Q) SC)

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_chosenSectorFullProjectionCore_autoScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_projectionResolutionReal
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    (linearThreeRowParams_projectionResolutionCompatibleRealProjectionData_of_chosenSectorFullProjectionCore_autoScalar
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D)
    SC

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorRealRayleigh_chosenSectorFullProjectionCore_autoScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealRayleighData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_chosenSectorFullProjectionCore_autoScalar
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D
    (ScalarCountSectorRealRayleighData.toRealEigenData
      (P := P) (Q := Q) SC)

/-- Real eigenvalue reduction through the finite fine-block projection-resolution package.
This avoids treating every harmonic vector as a mutually exclusive sector label:
the finite blocks are the actual orthogonal summands, and each block carries a
label identifying the harmonic-pair sector that contains it. -/
theorem linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_fineProjectionResolutionReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleFineRealProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ∀ lambdaK : ℝ,
      ∀ F : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → ℝ,
        finiteMeanZeroReal F →
          F ≠ 0 →
            ratLinearMapRealExtension
                (compatibleSignedThreeProjectionAverageLinear
                  (P := P) (Q := Q) (linearThreeRowParams p q d next)) F =
              (fun x => lambdaK * F x) →
              lambdaK ≤ (2 : ℝ) / 3 := by
  intro lambdaK F hF0 hFne hEig
  classical
  letI : Fintype PR.Index := PR.index_fintype
  let θ := linearThreeRowParams p q d next
  let TReal :=
    ratLinearMapRealExtension
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
  have hExists : ∃ a : PR.Index, PR.project a F ≠ 0 := by
    by_contra hnone
    have hAll : ∀ a : PR.Index, PR.project a F = 0 := by
      intro a
      by_contra ha
      exact hnone ⟨a, ha⟩
    have hSumZero : (∑ a : PR.Index, PR.project a F) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hAll a
    have hFzero : F = 0 := by
      rw [← PR.decomposes F, hSumZero]
    exact hFne hFzero
  rcases hExists with ⟨a, hproj_ne⟩
  let idx := PR.label a
  have hProjEig :
      TReal (PR.project a F) =
        (fun x => lambdaK * PR.project a F x) := by
    calc
      TReal (PR.project a F) =
          PR.project a (TReal F) := by
            exact (PR.project_commutes a F).symm
      _ = PR.project a (fun x => lambdaK * F x) := by
            simpa [TReal] using congrArg (PR.project a) hEig
      _ = lambdaK • PR.project a F := by
            change PR.project a (lambdaK • F) =
              lambdaK • PR.project a F
            rw [map_smul]
      _ = (fun x => lambdaK * PR.project a F x) := rfl
  rcases harmonicPairSectorIndex_scalar_or_nonScalar (P := P) (Q := Q) idx with
    hidxScalar | hidxNonScalar
  · exact
      SC.scalar_real_eigen_upper idx hidxScalar lambdaK
        (PR.project a F)
        (PR.project_mean_zero a F hF0)
        (PR.project_mem a F)
        hproj_ne
        (by simpa [θ, TReal, idx] using hProjEig)
  · rcases PR.project_mem a F with ⟨u, hu⟩
    have hu_ne :
        ratLinearMapRealExtension
          (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2) u ≠ 0 := by
      rw [← hu]
      exact hproj_ne
    have huEig :
        ratLinearMapRealExtension
            (compatibleSignedThreeProjectionAverageLinear θ)
            (ratLinearMapRealExtension
              (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2) u) =
          fun x =>
            lambdaK *
              ratLinearMapRealExtension
                (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2) u x := by
      rw [← hu]
      simpa [θ, TReal, idx] using hProjEig
    exact
      linearThreeRowParams_compatibleRealActiveSectorEigenUpper_nonScalar
        (P := P) (Q := Q) p q d next
        idx.2.2.1 idx.2.2.2 hidxNonScalar
        hp hCardP hCardQ hnext
        (lambdaK := lambdaK) (u := u) hu_ne huEig

theorem linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_fineProjectionResolutionReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleFineRealProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ∀ μ : ℝ,
      Module.End.HasEigenvalue
        (finiteMeanZeroEuclideanRestriction
          (Ω := CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next))
          (ratLinearMapEuclideanExtension
            (Ω := CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next))
            (compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) (linearThreeRowParams p q d next)))
          (compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
            (P := P) (Q := Q) (linearThreeRowParams p q d next))) μ →
          μ ≤ (((2 : Rat) / 3 : Rat) : ℝ) := by
  intro μ hμ
  classical
  let θ := linearThreeRowParams p q d next
  let Ωθ := CompatibleSignedAllocationState P Q θ
  let T :=
    compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  let TE :=
    ratLinearMapEuclideanExtension (Ω := Ωθ) T
  let hPres :=
    compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
      (P := P) (Q := Q) θ
  let A :=
    finiteMeanZeroEuclideanRestriction (Ω := Ωθ) TE hPres
  rcases hμ.exists_hasUnifEigenvector with ⟨v, hv⟩
  have hvEig : A v = μ • v := hv.apply_eq_smul
  let F : Ωθ → ℝ := euclideanToFunction v.1
  have hF0 : finiteMeanZeroReal F :=
    finiteMeanZeroReal_euclideanToFunction (Ω := Ωθ) v.2
  have hFne : F ≠ 0 := by
    intro hFzero
    exact hv.2 (by
      apply Subtype.ext
      ext x
      have hx := congrFun hFzero x
      simpa [F, euclideanToFunction] using hx)
  have hEigF :
      ratLinearMapRealExtension T F = fun x => μ * F x := by
    have hvEigVal : (A v).1 = (μ • v).1 := congrArg Subtype.val hvEig
    have hFun := congrArg euclideanToFunction hvEigVal
    change euclideanToFunction (TE v.1) =
      euclideanToFunction (μ • v.1) at hFun
    calc
      ratLinearMapRealExtension T F =
          euclideanToFunction (TE v.1) := by
            exact (euclideanToFunction_ratLinearMapEuclideanExtension
              (Ω := Ωθ) T v.1).symm
      _ = euclideanToFunction (μ • v.1) := hFun
      _ = (fun x => μ * F x) := by
            funext x
            simp [F, euclideanToFunction]
  have hBound :=
    linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_fineProjectionResolutionReal
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext PR SC
      μ F hF0 hFne hEigF
  norm_num at hBound ⊢
  exact hBound

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_fineProjectionResolutionReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleFineRealProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  compatibleSignedThreeProjectionAverageLinear_operatorGap_ge_one_third_of_canonicalRealEigenUpper
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
    (linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_fineProjectionResolutionReal
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext PR SC)

theorem linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_fineProjectionResolution_data
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleFineProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ∀ μ : ℝ,
      Module.End.HasEigenvalue
        (finiteMeanZeroEuclideanRestriction
          (Ω := CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next))
          (ratLinearMapEuclideanExtension
            (Ω := CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next))
            (compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) (linearThreeRowParams p q d next)))
          (compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
            (P := P) (Q := Q) (linearThreeRowParams p q d next))) μ →
          μ ≤ (((2 : Rat) / 3 : Rat) : ℝ) :=
  linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_fineProjectionResolutionReal
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    (projectionResolutionCompatibleFineRealProjectionData_of_rational
      (P := P) (Q := Q) (linearThreeRowParams p q d next) PR)
    SC

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_fineProjectionResolution_data
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleFineProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  compatibleSignedThreeProjectionAverageLinear_operatorGap_ge_one_third_of_canonicalRealEigenUpper
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
    (linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_fineProjectionResolution_data
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext PR SC)

theorem linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_projectionResolution_data
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ∀ μ : ℝ,
      Module.End.HasEigenvalue
        (finiteMeanZeroEuclideanRestriction
          (Ω := CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next))
          (ratLinearMapEuclideanExtension
            (Ω := CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next))
            (compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) (linearThreeRowParams p q d next)))
          (compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
            (P := P) (Q := Q) (linearThreeRowParams p q d next))) μ →
          μ ≤ (((2 : Rat) / 3 : Rat) : ℝ) :=
  linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_projectionResolutionReal
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    (linearThreeRowParams_projectionResolutionCompatibleRealProjectionData_of_projectionResolution
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext PR)
    SC

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_projectionResolution_data
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  compatibleSignedThreeProjectionAverageLinear_operatorGap_ge_one_third_of_canonicalRealEigenUpper
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
    (linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_projectionResolution_data
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext PR SC)

theorem linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_of_coefficientExtraction
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hExtract :
      CompatibleSectorCoefficientEigenExtraction
        (P := P) (Q := Q) (linearThreeRowParams p q d next) h g
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))) :
    ∀ lambdaK : Rat,
      ∀ f : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) → Rat,
        f ∈ compatibleHarmonicPairSectorSubmodule
          (linearThreeRowParams p q d next) h g →
          f ≠ 0 →
            compatibleSignedThreeProjectionAverageLinear
                (linearThreeRowParams p q d next) f =
              (fun x => lambdaK * f x) →
              lambdaK ≤ (2 : Rat) / 3 := by
  intro lambdaK f hf hfnz hEig
  rcases hExtract lambdaK f hf hfnz hEig with
    ⟨coeff, mu, M, lambdaS, row0, hrow0, hOffEig, hMax, hAt, hMpos,
      hLambdaS, hLambdaK⟩
  exact linearThreeRowParams_compatibleCoefficientEigenvalue_le_two_thirds
    p q d next hNonScalar hp hnext
    (coeff := coeff) (mu := mu) (M := M)
    (epsilon := (-1 : Rat) ^ (ell + m))
    (lambdaS := lambdaS) (lambdaK := lambdaK) (row0 := row0)
    (neg_one_pow_eq_one_or_neg_one (ell + m))
    hrow0 hOffEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_of_scalar_and_extraction
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hScalar :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexScalar idx →
          ∀ lambdaK : Rat,
            ∀ f : CompatibleSignedAllocationState P Q
                (linearThreeRowParams p q d next) → Rat,
              f ∈ compatibleHarmonicPairSectorOfIndex
                (linearThreeRowParams p q d next) idx →
                f ≠ 0 →
                  compatibleSignedThreeProjectionAverageLinear
                      (linearThreeRowParams p q d next) f =
                    (fun x => lambdaK * f x) →
                    lambdaK ≤ (2 : Rat) / 3)
    (hExtract :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexNonScalar idx →
          CompatibleSectorCoefficientEigenExtraction
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            idx.2.2.1 idx.2.2.2
            (compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) (linearThreeRowParams p q d next))) :
    compatibleHarmonicPairSectorEigenUpper
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      ((2 : Rat) / 3) := by
  intro idx lambdaK f hf hfnz hEig
  rcases harmonicPairSectorIndex_scalar_or_nonScalar (P := P) (Q := Q) idx with
    hidxScalar | hidxNonScalar
  · exact hScalar idx hidxScalar lambdaK f hf hfnz hEig
  · exact
      linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_of_coefficientExtraction
        (P := P) (Q := Q) p q d next idx.2.2.1 idx.2.2.2
        hidxNonScalar hp hnext (hExtract idx hidxNonScalar)
        lambdaK f hf hfnz hEig

theorem linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_of_scalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hScalar :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexScalar idx →
          ∀ lambdaK : Rat,
            ∀ f : CompatibleSignedAllocationState P Q
                (linearThreeRowParams p q d next) → Rat,
              f ∈ compatibleHarmonicPairSectorOfIndex
                (linearThreeRowParams p q d next) idx →
                f ≠ 0 →
                  compatibleSignedThreeProjectionAverageLinear
                      (linearThreeRowParams p q d next) f =
                    (fun x => lambdaK * f x) →
                    lambdaK ≤ (2 : Rat) / 3) :
    compatibleHarmonicPairSectorEigenUpper
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      ((2 : Rat) / 3) :=
  linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_of_scalar_and_extraction
    (P := P) (Q := Q) p q d next hp hnext hScalar
    (fun idx _hidxNonScalar =>
      linearThreeRowParams_compatibleSectorCoefficientEigenExtraction
        (P := P) (Q := Q) p q d next idx.2.2.1 idx.2.2.2
        hp hCardP hCardQ hnext)

theorem linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexNonScalar idx →
        ∀ lambdaK : Rat,
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            f ∈ compatibleHarmonicPairSectorOfIndex
              (linearThreeRowParams p q d next) idx →
              f ≠ 0 →
                compatibleSignedThreeProjectionAverageLinear
                    (linearThreeRowParams p q d next) f =
                  (fun x => lambdaK * f x) →
                  lambdaK ≤ (2 : Rat) / 3 := by
  intro idx hidxNonScalar lambdaK f hf hfnz hEig
  exact
    linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_of_coefficientExtraction
      (P := P) (Q := Q) p q d next idx.2.2.1 idx.2.2.2
      hidxNonScalar hp hnext
      (linearThreeRowParams_compatibleSectorCoefficientEigenExtraction
        (P := P) (Q := Q) p q d next idx.2.2.1 idx.2.2.2
        hp hCardP hCardQ hnext)
      lambdaK f hf hfnz hEig


end SignedAllocationState

end KTV.Johnson
