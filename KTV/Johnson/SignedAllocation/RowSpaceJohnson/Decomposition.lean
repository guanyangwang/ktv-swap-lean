import KTV.Johnson.SignedAllocation.RowSpaceJohnson.FineBlocks

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- Primitive projection data for the Johnson fine-block decomposition on one
fixed row.  This is the local, fully proved part of the projection-resolution bridge:
the row-range is decomposed into orthogonal product harmonic fine blocks, each
fine block is labelled by its ambient harmonic-pair sector, and non-scalar
fine-block projections are mean-zero. -/
structure CompatibleFixedRowProductFinePrimitiveProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (row : Fin 3) where
  Index : Type*
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  fineSector :
    Index →
      Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat)
  project :
    Index →
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat)
  decomposes_on_rowRange :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      f ∈ compatibleRowRangeSubmodule (P := P) (Q := Q) θ row →
        (∑ a : Index, project a f) = f
  project_mem_fine :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        project a f ∈ fineSector a
  fineSector_le_rowRange :
    ∀ a : Index,
      fineSector a ≤ compatibleRowRangeSubmodule (P := P) (Q := Q) θ row
  fineSector_le_label :
    ∀ a : Index,
      fineSector a ≤ compatibleHarmonicPairSectorOfIndex θ (label a)
  project_id_on_fine :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ fineSector a → project a f = f
  project_zero_on_other :
    ∀ a b : Index, a ≠ b →
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ fineSector b → project a f = 0
  project_orthogonal :
    ∀ a b : Index, a ≠ b →
      ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
        finiteInner (project a f) (project b g) = 0
  project_meanZero_of_nonScalar :
    ∀ a : Index,
      harmonicPairSectorIndexNonScalar (P := P) (Q := Q) (label a) →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero (project a f)

/-- The fixed-row primitive projection package is constructed directly from the
full Johnson lifted-harmonic orthogonal decomposition. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFinePrimitiveProjectionData_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    CompatibleFixedRowProductFinePrimitiveProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) row where
  Index :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
      G P Q (linearThreeRowParams p q d next) row
  index_fintype := by
    infer_instance
  label := fun a =>
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q
      ((linearThreeRowParams p q d next).aSize row a.1.1)
      a.1.1 a.2
  fineSector := fun a =>
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
      G P Q (linearThreeRowParams p q d next) row a
  project := fun a =>
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
      G P Q (linearThreeRowParams p q d next) row a
  decomposes_on_rowRange := by
    intro f hf
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_decomposes_on_rowRange_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ (hnext row) hf
  project_mem_fine := by
    intro a f
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_blockSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) (row := row) (a := a) f
  fineSector_le_rowRange := by
    intro a f hf
    have hfSpan :
        f ∈
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
            G P Q (linearThreeRowParams p q d next) row :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan_le_fixedRowFiniteFineSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) (row := row) a hf
    simpa [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowRangeSubmodule_eq_fixedRowFiniteFineSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) row] using hfSpan
  fineSector_le_label := by
    intro a
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan_le_harmonicPairSectorOfIndex_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ a
  project_id_on_fine := by
    intro a f hf
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_id_on_blockSpan_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ (hnext row) a hf
  project_zero_on_other := by
    intro a b hab f hf
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_zero_on_other_blockSpan_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ (hnext row) a b hab hf
  project_orthogonal := by
    intro a b hab f g
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_orthogonal_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ (hnext row) a b hab f g
  project_meanZero_of_nonScalar := by
    intro a hNonScalar f
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_finiteMeanZero_of_nonScalar_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ hnext a hNonScalar f

/-- The same fixed-row Johnson fine-block decomposition, packaged in the
generic row-space projection-resolution interface for the corresponding row
conditional expectation. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineRowCondExpResolution_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnextRow : next row ∈ remainingRows row) :
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
          G P Q (linearThreeRowParams p q d next) row)
      (finiteCondExpLinear
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) row))
      (compatibleRowRangeSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next) row) where
  sector := fun a =>
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
      G P Q (linearThreeRowParams p q d next) row a
  project := fun a =>
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
      G P Q (linearThreeRowParams p q d next) row a
  decomposes_on := by
    intro f hf
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_decomposes_on_rowRange_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ hnextRow hf
  project_mem := by
    intro a f
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_blockSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) (row := row) (a := a) f
  project_commutes_on := by
    intro a f _hf
    change
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q (linearThreeRowParams p q d next) row a
          (finiteCondExp
            (compatibleRowSigmaKey
              (P := P) (Q := Q) (linearThreeRowParams p q d next) row) f) =
        finiteCondExp
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) row)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
            G P Q (linearThreeRowParams p q d next) row a f)
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_commutes_finiteCondExp
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) (row := row) (a := a) f

/-- The finite version of `compatibleRowProductFineSpan`: the row count is
indexed by `Fin (|Q|+1)` rather than by all natural numbers. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  Submodule.span Rat
    {v |
      ∃ row : Fin 3, ∃ s : Fin (Fintype.card Q + 1),
        ∃ idx : G.Index P (θ.aSize row s.1) × G.Index Q s.1,
          v =
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
              G P Q θ row s.1 idx}

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_finiteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Fin (Fintype.card Q + 1))
    (idx : G.Index P (θ.aSize row s.1) × G.Index Q s.1) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s.1 idx ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
        G P Q θ := by
  exact Submodule.subset_span ⟨row, s, idx, rfl⟩

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowKeyLift_mem_finiteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (H : Finset P × Finset Q → Rat) :
    compatibleRowKeyLift P Q θ row H ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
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
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
        G P Q θ)
      _
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_finiteFineSpan
        (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s)
        (idx := idx))

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.finiteCondExp_compatibleRowSigmaKey_mem_finiteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (f : CompatibleSignedAllocationState P Q θ → Rat) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ row) f ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
        G P Q θ := by
  rw [finiteCondExp_compatibleRowSigmaKey_eq_rowKeyLift]
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowKeyLift_mem_finiteFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row)
      (H := fun key =>
        finsetAverage
          (fiberFinset
            (compatibleRowSigmaKey (P := P) (Q := Q) θ row) key) f)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowRangeSubmodule_le_finiteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) :
    compatibleRowRangeSubmodule (P := P) (Q := Q) θ row ≤
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
        G P Q θ := by
  intro f hf
  rcases hf with ⟨g, rfl⟩
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.finiteCondExp_compatibleRowSigmaKey_mem_finiteFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (f := g)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_le_finiteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    compatibleRowSpaceSubmodule (P := P) (Q := Q) θ ≤
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
        G P Q θ := by
  change
    (⨆ row : Fin 3,
        compatibleRowRangeSubmodule (P := P) (Q := Q) θ row) ≤
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
        G P Q θ
  exact
    iSup_le
      (fun row =>
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowRangeSubmodule_le_finiteFineSpan
          (G := G) (P := P) (Q := Q) (θ := θ) row)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan_le_rowSpace
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
        G P Q θ ≤
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ := by
  refine Submodule.span_le.mpr ?_
  intro v hv
  rcases hv with ⟨row, s, idx, rfl⟩
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_rowSpace
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s.1)
      (idx := idx)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_finiteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    compatibleRowSpaceSubmodule (P := P) (Q := Q) θ =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan
        G P Q θ := by
  exact le_antisymm
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_le_finiteFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ))
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFiniteFineSpan_le_rowSpace
      (G := G) (P := P) (Q := Q) (θ := θ))

/-- For the concrete three-row parameters, the row space is exactly the span of
all harmonic-pair sectors.  The nontrivial inclusion expands row-space through
the Johnson product fine vectors supplied by projection-resolution and assigns each fine
vector to its `(ell,m,h,g)` bucket. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_harmonicPairSectorOfIndex_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    compatibleRowSpaceSubmodule (P := P) (Q := Q)
        (linearThreeRowParams p q d next) =
      ⨆ idx : HarmonicPairSectorIndex P Q,
        compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (linearThreeRowParams p q d next) idx := by
  classical
  apply le_antisymm
  · rw [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_finiteFineSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next)]
    refine Submodule.span_le.mpr ?_
    intro v hv
    rcases hv with ⟨row, s, idx, rfl⟩
    exact
      Submodule.mem_iSup_of_mem
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q ((linearThreeRowParams p q d next).aSize row s.1) s.1 idx)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams_fin
          (G := G) (P := P) (Q := Q)
          p q d next hp hCardP hCardQ row s idx)
  · exact
      iSup_le
        (fun idx =>
          compatibleHarmonicPairSectorOfIndex_le_rowSpace
            (P := P) (Q := Q) (linearThreeRowParams p q d next) idx)

/-- Sharpened support form of the preceding row-space identity: the row space is
already the span of the finitely many harmonic-pair sectors that occur as
labels of raw all-row Johnson product fine blocks. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_allRowProductFineLabelSupport_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    compatibleRowSpaceSubmodule (P := P) (Q := Q)
        (linearThreeRowParams p q d next) =
      ⨆ idx :
          {idx : HarmonicPairSectorIndex P Q //
            idx ∈
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
                G P Q (linearThreeRowParams p q d next)},
        compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (linearThreeRowParams p q d next) idx.1 := by
  classical
  apply le_antisymm
  · rw [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_finiteFineSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next)]
    refine Submodule.span_le.mpr ?_
    intro v hv
    rcases hv with ⟨row, s, idx, rfl⟩
    let a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
          G P Q (linearThreeRowParams p q d next) := ⟨row, ⟨s, idx⟩⟩
    have hmem :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) a ∈
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
            G P Q (linearThreeRowParams p q d next) :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel_mem_support
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) a
    have hvSector :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q (linearThreeRowParams p q d next) row s.1 idx ∈
          compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q (linearThreeRowParams p q d next) a) := by
      simpa [
        a,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel]
        using
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams_fin
            (G := G) (P := P) (Q := Q)
            p q d next hp hCardP hCardQ row s idx
    exact
      Submodule.mem_iSup_of_mem
        (⟨
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) a,
          hmem⟩)
        hvSector
  · refine iSup_le ?_
    intro idx
    exact
      compatibleHarmonicPairSectorOfIndex_le_rowSpace
        (P := P) (Q := Q) (linearThreeRowParams p q d next) idx.1

/-- Internal direct-sum form of the preceding support identity.  Pairwise
orthogonality of the compatible harmonic-pair sectors makes the finitely
supported Johnson sector family an internal direct sum inside the concrete
three-row row space. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_isInternal_allRowProductFineLabelSupport_pairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    DirectSum.IsInternal
      (fun idx :
          {idx : HarmonicPairSectorIndex P Q //
            idx ∈
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
                G P Q (linearThreeRowParams p q d next)} =>
        (compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next) idx.1).comap
          (compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (linearThreeRowParams p q d next)).subtype) := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q θ
  have hRowEqSub :
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ =
        ⨆ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
          compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1 := by
    simpa [θ, support] using
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_allRowProductFineLabelSupport_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ
  have hRowEq :
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ =
        ⨆ idx : HarmonicPairSectorIndex P Q,
          ⨆ _ : idx ∈ (support : Set (HarmonicPairSectorIndex P Q)),
            compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx := by
    simpa [iSup_subtype'] using hRowEqSub
  have hInternal :
      DirectSum.IsInternal
        (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
          (compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1).comap
            (⨆ idx : HarmonicPairSectorIndex P Q,
              ⨆ _ : idx ∈ (support : Set (HarmonicPairSectorIndex P Q)),
                compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx).subtype) :=
    compatibleHarmonicPairSector_support_isInternalSubmodule_of_pairwiseOrthogonal
      (P := P) (Q := Q) (θ := θ) hOrth support
  rw [hRowEq]
  simpa [θ, support] using hInternal

/-- Support-local block-generator orthogonality gives the same row-space
internal direct-sum statement, without requiring global pairwise orthogonality
outside the Johnson product support. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_isInternal_allRowProductFineLabelSupport_activeBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    DirectSum.IsInternal
      (fun idx :
          {idx : HarmonicPairSectorIndex P Q //
            idx ∈
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
                G P Q (linearThreeRowParams p q d next)} =>
        (compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next) idx.1).comap
          (compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (linearThreeRowParams p q d next)).subtype) := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q θ
  have hRowEqSub :
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ =
        ⨆ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
          compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1 := by
    simpa [θ, support] using
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_allRowProductFineLabelSupport_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ
  have hRowEq :
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ =
        ⨆ idx : HarmonicPairSectorIndex P Q,
          ⨆ _ : idx ∈ (support : Set (HarmonicPairSectorIndex P Q)),
            compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx := by
    simpa [iSup_subtype'] using hRowEqSub
  have hInternal :
      DirectSum.IsInternal
        (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
          (compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1).comap
            (⨆ idx : HarmonicPairSectorIndex P Q,
              ⨆ _ : idx ∈ (support : Set (HarmonicPairSectorIndex P Q)),
                compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx).subtype) :=
    compatibleHarmonicPairSector_support_isInternalSubmodule_of_activeBlockGenerator_orthogonal_on_support
      (P := P) (Q := Q) (θ := θ) support
      (by
        intro idx idx' hidx hidx' hne row row'
        exact
          hBlock idx idx'
            (by simpa [θ, support] using hidx)
            (by simpa [θ, support] using hidx')
            hne row row')
  rw [hRowEq]
  simpa [θ, support] using hInternal

set_option linter.unusedVariables false in
/-- Concrete Johnson-support row-space invariant resolution generated from the
full lifted-harmonic data and pairwise orthogonality of harmonic-pair sectors.
The ambient projectors are the linear extensions of the internal row-space
direct-sum projectors. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_of_preserves_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hPreserve :
      compatibleRowSpaceSupportSectorPreserves
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))) :
    FineSectorRowSpaceInvariantProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι :=
        {idx : HarmonicPairSectorIndex P Q //
          idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next)})
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q θ
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  refine
    compatibleRowSpaceSupportSectorInvariantResolution
      (P := P) (Q := Q) θ T support
      ?hInternal ?hSector_le_rowSpace ?hPreserve
  · change
      DirectSum.IsInternal
        (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
          (compatibleHarmonicPairSectorOfIndex
              (P := P) (Q := Q) θ idx.1).comap
            (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ).subtype)
    simpa [θ, support] using
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_isInternal_allRowProductFineLabelSupport_pairwiseOrthogonal_linearThreeRowParams
        (G := G) (P := P) (Q := Q)
        p q d next hp hCardP hCardQ hOrth
  · intro idx
    exact
      compatibleHarmonicPairSectorOfIndex_le_rowSpace
        (P := P) (Q := Q) θ idx.1
  · intro idx f hf
    exact hPreserve idx f hf

/-- Projection-resolution form of the pairwise-orthogonal Johnson-support
row-space construction. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceProjectionResolution_pairwiseOrthogonal_of_preserves_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hPreserve :
      compatibleRowSpaceSupportSectorPreserves
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))) :
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι :=
        {idx : HarmonicPairSectorIndex P Q //
          idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next)})
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :=
  FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution
    (Ω := CompatibleSignedAllocationState P Q
      (linearThreeRowParams p q d next))
    (ι :=
      {idx : HarmonicPairSectorIndex P Q //
        idx ∈
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
            G P Q (linearThreeRowParams p q d next)})
    (T := compatibleSignedThreeProjectionAverageLinear
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (rowSpace := compatibleRowSpaceSubmodule
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_of_preserves_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hOrth hPreserve)

set_option linter.unusedVariables false in
/-- Concrete Johnson-support row-space invariant resolution generated from the
support-local active-block orthogonality hypothesis.  This is the local version
of the pairwise-orthogonal wrapper: only labels in the raw all-row Johnson
support have to be separated. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_of_preserves_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0)
    (hPreserve :
      compatibleRowSpaceSupportSectorPreserves
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))) :
    FineSectorRowSpaceInvariantProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι :=
        {idx : HarmonicPairSectorIndex P Q //
          idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next)})
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q θ
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  refine
    compatibleRowSpaceSupportSectorInvariantResolution
      (P := P) (Q := Q) θ T support
      ?hInternal ?hSector_le_rowSpace ?hPreserve
  · change
      DirectSum.IsInternal
        (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
          (compatibleHarmonicPairSectorOfIndex
              (P := P) (Q := Q) θ idx.1).comap
            (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ).subtype)
    simpa [θ, support] using
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_isInternal_allRowProductFineLabelSupport_activeBlockOrthogonal_linearThreeRowParams
        (G := G) (P := P) (Q := Q)
        p q d next hp hCardP hCardQ hBlock
  · intro idx
    exact
      compatibleHarmonicPairSectorOfIndex_le_rowSpace
        (P := P) (Q := Q) θ idx.1
  · intro idx f hf
    exact hPreserve idx f hf

/-- Projection-resolution form of the support-local active-block Johnson
row-space construction. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceProjectionResolution_activeBlockOrthogonal_of_preserves_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0)
    (hPreserve :
      compatibleRowSpaceSupportSectorPreserves
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))) :
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι :=
        {idx : HarmonicPairSectorIndex P Q //
          idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next)})
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :=
  FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution
    (Ω := CompatibleSignedAllocationState P Q
      (linearThreeRowParams p q d next))
    (ι :=
      {idx : HarmonicPairSectorIndex P Q //
        idx ∈
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
            G P Q (linearThreeRowParams p q d next)})
    (T := compatibleSignedThreeProjectionAverageLinear
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (rowSpace := compatibleRowSpaceSubmodule
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_of_preserves_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hBlock hPreserve)

/-- If the Johnson product fine labels span the row space, then any
harmonic-pair sector that is direct from that finite label support is zero.
This is the row-space version of the absent-sector step needed when coarsening
fine Johnson blocks to the `(ell,m)` sectors. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleHarmonicPairSectorOfIndex_eq_bot_of_absentDirect_allRowProductFineLabelSupport_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (idx : HarmonicPairSectorIndex P Q)
    (hAbsentDirect :
      compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next) idx ⊓
          (⨆ idx' :
            {idx' : HarmonicPairSectorIndex P Q //
              idx' ∈
                SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
                  G P Q (linearThreeRowParams p q d next)},
            compatibleHarmonicPairSectorOfIndex
              (P := P) (Q := Q) (linearThreeRowParams p q d next) idx'.1) =
        ⊥) :
    compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) (linearThreeRowParams p q d next) idx =
      ⊥ := by
  classical
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q (linearThreeRowParams p q d next)
  have hRowEq :
      compatibleRowSpaceSubmodule (P := P) (Q := Q)
          (linearThreeRowParams p q d next) =
        ⨆ idx' : {idx' : HarmonicPairSectorIndex P Q // idx' ∈ support},
          compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next) idx'.1 := by
    simpa [support]
      using
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_allRowProductFineLabelSupport_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ
  have hAbsentDirect' :
      compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next) idx ⊓
          (⨆ idx' : {idx' : HarmonicPairSectorIndex P Q // idx' ∈ support},
            compatibleHarmonicPairSectorOfIndex
              (P := P) (Q := Q) (linearThreeRowParams p q d next) idx'.1) =
        ⊥ := by
    simpa [support] using hAbsentDirect
  apply le_antisymm
  · intro f hf
    have hfRow :
        f ∈ compatibleRowSpaceSubmodule (P := P) (Q := Q)
            (linearThreeRowParams p q d next) :=
      compatibleHarmonicPairSectorOfIndex_le_rowSpace
        (P := P) (Q := Q) (linearThreeRowParams p q d next) idx hf
    have hfSupport :
        f ∈
          (⨆ idx' : {idx' : HarmonicPairSectorIndex P Q // idx' ∈ support},
            compatibleHarmonicPairSectorOfIndex
              (P := P) (Q := Q) (linearThreeRowParams p q d next) idx'.1) := by
      simpa [hRowEq] using hfRow
    have hfBot :
        f ∈ (⊥ : Submodule Rat
          (CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) → Rat)) := by
      rw [← hAbsentDirect']
      exact ⟨hf, hfSupport⟩
    simpa using hfBot
  · exact bot_le

/-- Pairwise orthogonality of harmonic-pair sectors turns the preceding
absent-sector directness condition into a concrete zero-sector statement for
labels not hit by the Johnson product fine support. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleHarmonicPairSectorOfIndex_eq_bot_of_not_allRowProductFineLabelSupport_pairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (idx : HarmonicPairSectorIndex P Q)
    (hnot :
      idx ∉
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next)) :
    compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) (linearThreeRowParams p q d next) idx =
      ⊥ := by
  classical
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q (linearThreeRowParams p q d next)
  refine
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleHarmonicPairSectorOfIndex_eq_bot_of_absentDirect_allRowProductFineLabelSupport_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ idx ?_
  have hDirect :=
    compatibleHarmonicPairSector_absentDirect_of_pairwiseOrthogonal
      (P := P) (Q := Q) (θ := linearThreeRowParams p q d next)
      hOrth support idx (by simpa [support] using hnot)
  simpa [support] using hDirect

/-- Support-local active block orthogonality against the Johnson raw product
support is enough to prove that every harmonic-pair sector with a label outside
that support is zero.  This is the form needed when the chosen fine Johnson
blocks are known to hit exactly the raw all-row product labels, without asking
for global pairwise orthogonality of all harmonic sectors. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleHarmonicPairSectorOfIndex_eq_bot_of_not_allRowProductFineLabelSupport_activeBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∉
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0)
    (idx : HarmonicPairSectorIndex P Q)
    (hnot :
      idx ∉
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next)) :
    compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) (linearThreeRowParams p q d next) idx =
      ⊥ := by
  classical
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q (linearThreeRowParams p q d next)
  refine
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleHarmonicPairSectorOfIndex_eq_bot_of_absentDirect_allRowProductFineLabelSupport_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ idx ?_
  have hAbsent :=
    compatibleHarmonicPairSector_absentDirect_of_activeBlockGenerator_orthogonal_against_support
      (P := P) (Q := Q) (θ := linearThreeRowParams p q d next)
      support
      (by
        intro idx0 idx1 hidx0 hidx1 hne row row'
        exact
          hBlock idx0 idx1
            (by simpa [support] using hidx0)
            (by simpa [support] using hidx1)
            hne row row')
      idx (by simpa [support] using hnot)
  simpa [support] using hAbsent

/-- Full projection-resolution coarsening when the fine labels are exactly the labels hit
by the raw all-row Johnson product blocks.  Directness inside the support is
checked by support-local block-generator orthogonality; the absent-label
zero condition is generated from the Johnson row-space support
identity and block-generator orthogonality of absent labels against the
support. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportActiveBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hSupport :
      D.labelSupport =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hBlockSupport :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈ D.labelSupport → idx' ∈ D.labelSupport → idx ≠ idx' →
          ∀ row : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0)
    (hBlockAbsent :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∉ D.labelSupport → idx' ∈ D.labelSupport → idx ≠ idx' →
          ∀ row : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next) := by
  classical
  refine
    D.toChosenSectorFullProjectionCoreByCoarseningSupportActiveBlockOrthogonal_rowSpace
      hProjectOrthogonal hBlockSupport ?_
  intro idx hnot f hf
  have hbot :
      compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (linearThreeRowParams p q d next) idx =
        ⊥ :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleHarmonicPairSectorOfIndex_eq_bot_of_not_allRowProductFineLabelSupport_activeBlockOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ
      (by
        intro idx0 idx1 hidx0 hidx1 hne row row'
        exact
          hBlockAbsent idx0 idx1
            (by simpa [hSupport] using hidx0)
            (by simpa [hSupport] using hidx1)
            hne row row')
      idx
      (by simpa [hSupport] using hnot)
  have hfBot :
      f ∈ (⊥ : Submodule Rat
        (CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat)) := by
    simpa [hbot] using hf
  simpa using hfBot

/-- Same Johnson-support coarsening bridge as the previous theorem, but with a
single support-facing block-orthogonality hypothesis.  It says that any
harmonic-pair label different from a label in the Johnson support is orthogonal
to that support label on active block generators.  This one condition supplies
both the support-local directness and the absent-sector zero condition. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hSupport :
      D.labelSupport =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hBlockAgainstSupport :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx' ∈ D.labelSupport → idx ≠ idx' →
          ∀ row : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  D.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportActiveBlockOrthogonal_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hSupport hProjectOrthogonal
    (by
      intro idx idx' _hidx hidx' hne row row'
      exact hBlockAgainstSupport idx idx' hidx' hne row row')
    (by
      intro idx idx' _hnot hidx' hne row row'
      exact hBlockAgainstSupport idx idx' hidx' hne row row')

/-- Pairwise orthogonality form of the Johnson-support coarsening bridge.  This
is the standard representation-theoretic shape: once different harmonic-pair
sectors are known to be orthogonal, the support-facing block-generator
orthogonality used by the coarsening proof is generated internally. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportPairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hSupport :
      D.labelSupport =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  D.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportBlockOrthogonal_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hSupport hProjectOrthogonal
    (by
      intro idx idx' _hidx' hne row row'
      exact
        compatibleHarmonicPairSectorsPairwiseOrthogonal.blockGenerator_orthogonal
          (P := P) (Q := Q)
          (θ := linearThreeRowParams p q d next)
          hOrth idx idx' hne row row')

/-- Orthogonal-basis version of the Johnson-support coarsening bridge.  The
fine projectors are built from the orthogonal expansion, so their mutual
orthogonality is derived internally; the remaining geometric inputs are the
Johnson support identity and support-facing active-block orthogonality. -/
noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hProjectMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f →
            finiteMeanZero (B.decomposition.project a f))
    (hPreserve :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          f ∈ B.decomposition.vectorSubmodule a →
            compatibleSignedThreeProjectionAverageLinear
                (P := P) (Q := Q) (linearThreeRowParams p q d next) f ∈
              B.decomposition.vectorSubmodule a)
    (hSupport :
      (B.toFineInvariantProjectionData hProjectMeanZero hPreserve).labelSupport =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))
    (hBlockAgainstSupport :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx' ∈ (B.toFineInvariantProjectionData hProjectMeanZero hPreserve).labelSupport →
          idx ≠ idx' →
          ∀ row : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  let D := B.toFineInvariantProjectionData hProjectMeanZero hPreserve
  exact
    D.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportBlockOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hSupport
      (B.toFineInvariantProjectionData_project_orthogonal
        hProjectMeanZero hPreserve)
      hBlockAgainstSupport

/-- Orthogonal-basis Johnson-support coarsening with pairwise orthogonality of
the harmonic-pair sectors as the geometric input. -/
noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportPairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hProjectMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f →
            finiteMeanZero (B.decomposition.project a f))
    (hPreserve :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          f ∈ B.decomposition.vectorSubmodule a →
            compatibleSignedThreeProjectionAverageLinear
                (P := P) (Q := Q) (linearThreeRowParams p q d next) f ∈
              B.decomposition.vectorSubmodule a)
    (hSupport :
      (B.toFineInvariantProjectionData hProjectMeanZero hPreserve).labelSupport =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  let D := B.toFineInvariantProjectionData hProjectMeanZero hPreserve
  exact
    D.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportPairwiseOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hSupport
      (B.toFineInvariantProjectionData_project_orthogonal
        hProjectMeanZero hPreserve)
      hOrth

/-- Projector orthogonality for the orthogonal-eigenbasis fine-invariant
package.  This records explicitly that the generated fine projector package
does not need a separate orthogonality certificate: it is inherited from the
orthogonal basis. -/
theorem
    ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen_project_orthogonal
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProject :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f →
              finiteMeanZero (B.decomposition.project a f))
    (eigenvalue :
      letI : Fintype B.Index := B.index_fintype
      B.Index → Rat)
    (hEigen :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            (B.decomposition.vec a) =
          fun x => eigenvalue a * B.decomposition.vec a x) :
    let D :=
      B.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext hScalarProject eigenvalue hEigen
    ∀ a b : D.Index, a ≠ b →
      ∀ f g : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        finiteInner (D.project a f) (D.project b g) = 0 := by
  classical
  letI : Fintype B.Index := B.index_fintype
  let hProjectMeanZero :=
    ProjectionResolutionCompatibleOrthogonalBasisData.project_mean_zero_of_linearThreeRow_scalarProject
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
      B hScalarProject
  let hPreserve :=
    B.decomposition.operator_preserves_vectorSubmodule_of_eigen
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      eigenvalue hEigen
  simpa [
      ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen,
      ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_eigen,
      hProjectMeanZero, hPreserve] using
    (ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_project_orthogonal
      (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next)
      B hProjectMeanZero hPreserve)

/-- Johnson-support coarsening for an orthogonal eigenbasis.  The only remaining
PR inputs are the scalar-sector mean-zero classification, the eigenvector
formula, the Johnson raw-support identity, and support-facing block
orthogonality. -/
noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportBlockOrthogonal_of_linearThreeRow_scalarProject_eigen
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProject :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f →
              finiteMeanZero (B.decomposition.project a f))
    (eigenvalue :
      letI : Fintype B.Index := B.index_fintype
      B.Index → Rat)
    (hEigen :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            (B.decomposition.vec a) =
          fun x => eigenvalue a * B.decomposition.vec a x)
    (hSupport :
      (B.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext hScalarProject eigenvalue hEigen).labelSupport =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))
    (hBlockAgainstSupport :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx' ∈
          (B.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen
            (P := P) (Q := Q) p q d next
            hp hCardP hCardQ hnext hScalarProject eigenvalue hEigen).labelSupport →
          idx ≠ idx' →
          ∀ row : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  let D :=
    B.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hScalarProject eigenvalue hEigen
  exact
    D.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportBlockOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ
      (by simpa [D] using hSupport)
      (by
        simpa [D] using
          (ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen_project_orthogonal
            (P := P) (Q := Q) p q d next
            hp hCardP hCardQ hnext B hScalarProject eigenvalue hEigen))
      (by
        intro idx idx' hidx' hne row row'
        exact hBlockAgainstSupport idx idx' (by simpa [D] using hidx') hne row row')

/-- Pairwise-orthogonal sector version of the preceding orthogonal-eigenbasis
Johnson-support coarsening bridge. -/
noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportPairwiseOrthogonal_of_linearThreeRow_scalarProject_eigen
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProject :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f →
              finiteMeanZero (B.decomposition.project a f))
    (eigenvalue :
      letI : Fintype B.Index := B.index_fintype
      B.Index → Rat)
    (hEigen :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            (B.decomposition.vec a) =
          fun x => eigenvalue a * B.decomposition.vec a x)
    (hSupport :
      (B.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext hScalarProject eigenvalue hEigen).labelSupport =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next))
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  let D :=
    B.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hScalarProject eigenvalue hEigen
  exact
    D.toChosenSectorFullProjectionCoreByCoarseningJohnsonSupportPairwiseOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ
      (by simpa [D] using hSupport)
      (by
        simpa [D] using
          (ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen_project_orthogonal
            (P := P) (Q := Q) p q d next
            hp hCardP hCardQ hnext B hScalarProject eigenvalue hEigen))
      hOrth

/-- Degree-bucket support form of the row-space identity.  After forgetting the
particular harmonic basis vector labels and retaining only the degree pair
`(ell,m)`, the row space is still exactly the span of the finitely many
degree-bucket sectors hit by the raw all-row Johnson fine blocks. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_allRowProductFineDegreeSupport_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    compatibleRowSpaceSubmodule (P := P) (Q := Q)
        (linearThreeRowParams p q d next) =
      ⨆ deg :
          {deg : HarmonicPairDegreeIndex //
            deg ∈
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
                G P Q (linearThreeRowParams p q d next)},
        compatibleHarmonicPairDegreeSector
          (P := P) (Q := Q) (linearThreeRowParams p q d next) deg.1 := by
  classical
  apply le_antisymm
  · rw [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_finiteFineSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next)]
    refine Submodule.span_le.mpr ?_
    intro v hv
    rcases hv with ⟨row, s, idx, rfl⟩
    let a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
          G P Q (linearThreeRowParams p q d next) := ⟨row, ⟨s, idx⟩⟩
    have hmem :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
            G P Q (linearThreeRowParams p q d next) a ∈
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
            G P Q (linearThreeRowParams p q d next) :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel_mem_support
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) a
    have hvSector :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q (linearThreeRowParams p q d next) row s.1 idx ∈
          compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q (linearThreeRowParams p q d next) a) := by
      simpa [
        a,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel]
        using
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams_fin
            (G := G) (P := P) (Q := Q)
            p q d next hp hCardP hCardQ row s idx
    have hvDegree :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q (linearThreeRowParams p q d next) row s.1 idx ∈
          compatibleHarmonicPairDegreeSector
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
              G P Q (linearThreeRowParams p q d next) a) := by
      let label :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) a
      have hle :=
        compatibleHarmonicPairSectorOfIndex_le_degreeSector
          (P := P) (Q := Q) (linearThreeRowParams p q d next) label
      have hdeg :
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
              G P Q (linearThreeRowParams p q d next) a =
            (label.1, label.2.1) := by
        rfl
      rw [hdeg]
      exact hle hvSector
    exact
      Submodule.mem_iSup_of_mem
        (⟨
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
            G P Q (linearThreeRowParams p q d next) a,
          hmem⟩)
        hvDegree
  · refine iSup_le ?_
    intro deg
    change
      compatibleHarmonicPairDegreeSector
          (P := P) (Q := Q) (linearThreeRowParams p q d next) deg.1 ≤
        compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
    dsimp [compatibleHarmonicPairDegreeSector]
    refine iSup_le ?_
    intro idx
    exact
      compatibleHarmonicPairSectorOfIndex_le_rowSpace
        (P := P) (Q := Q) (linearThreeRowParams p q d next) idx.1

/-- Internal direct-sum form of the degree-bucket row-space identity.  Assuming
pairwise orthogonality of the coarser `(ell,m)` buckets, the row space splits
as the supported sum of exactly the degree buckets hit by the all-row Johnson
fine blocks. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_isInternal_allRowProductFineDegreeSupport_pairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hOrth :
      compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    DirectSum.IsInternal
      (fun deg :
          {deg : HarmonicPairDegreeIndex //
            deg ∈
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
                G P Q (linearThreeRowParams p q d next)} =>
        (compatibleHarmonicPairDegreeSector
            (P := P) (Q := Q) (linearThreeRowParams p q d next) deg.1).comap
          (compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (linearThreeRowParams p q d next)).subtype) := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
      G P Q θ
  have hRowEqSub :
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ =
        ⨆ deg : {deg : HarmonicPairDegreeIndex // deg ∈ support},
          compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg.1 := by
    simpa [θ, support] using
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_allRowProductFineDegreeSupport_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ
  have hRowEq :
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ =
        ⨆ deg : HarmonicPairDegreeIndex,
          ⨆ _ : deg ∈ (support : Set HarmonicPairDegreeIndex),
            compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg := by
    simpa [iSup_subtype'] using hRowEqSub
  have hInternal :
      DirectSum.IsInternal
        (fun deg : {deg : HarmonicPairDegreeIndex // deg ∈ support} =>
          (compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg.1).comap
            (⨆ deg : HarmonicPairDegreeIndex,
              ⨆ _ : deg ∈ (support : Set HarmonicPairDegreeIndex),
                compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg).subtype) :=
    compatibleHarmonicPairDegreeSector_support_isInternalSubmodule_of_pairwiseOrthogonal
      (P := P) (Q := Q) (θ := θ) hOrth support
  rw [hRowEq]
  simpa [θ, support] using hInternal


end SignedAllocationState

end KTV.Johnson
