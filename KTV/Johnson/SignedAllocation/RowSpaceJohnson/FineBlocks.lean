import KTV.Johnson.SignedAllocation.RowSpaceJohnson.FineBlocks.ProductSpan

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- Fixed-row finite version of the product Johnson fine span.  This is the
exact span of one row range `L²(F_i)` in the harmonic-sector row-space decomposition. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  Submodule.span Rat
    {v |
      ∃ s : Fin (Fintype.card Q + 1),
        ∃ idx : G.Index P (θ.aSize row s.1) × G.Index Q s.1,
          v =
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
              G P Q θ row s.1 idx}

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_fixedRowFiniteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Fin (Fintype.card Q + 1))
    (idx : G.Index P (θ.aSize row s.1) × G.Index Q s.1) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s.1 idx ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
        G P Q θ row := by
  exact Submodule.subset_span ⟨s, idx, rfl⟩

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowKeyLift_mem_fixedRowFiniteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (H : Finset P × Finset Q → Rat) :
    compatibleRowKeyLift P Q θ row H ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
        G P Q θ row := by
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
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
        G P Q θ row)
      _
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_fixedRowFiniteFineSpan
        (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s)
        (idx := idx))

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.finiteCondExp_compatibleRowSigmaKey_mem_fixedRowFiniteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (f : CompatibleSignedAllocationState P Q θ → Rat) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ row) f ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
        G P Q θ row := by
  rw [finiteCondExp_compatibleRowSigmaKey_eq_rowKeyLift]
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowKeyLift_mem_fixedRowFiniteFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row)
      (H := fun key =>
        finsetAverage
          (fiberFinset
            (compatibleRowSigmaKey (P := P) (Q := Q) θ row) key) f)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowRangeSubmodule_le_fixedRowFiniteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) :
    compatibleRowRangeSubmodule (P := P) (Q := Q) θ row ≤
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
        G P Q θ row := by
  intro f hf
  rcases hf with ⟨g, rfl⟩
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.finiteCondExp_compatibleRowSigmaKey_mem_fixedRowFiniteFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (f := g)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan_le_rowRange
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
        G P Q θ row ≤
      compatibleRowRangeSubmodule (P := P) (Q := Q) θ row := by
  refine Submodule.span_le.mpr ?_
  intro v hv
  rcases hv with ⟨s, idx, rfl⟩
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_rowRange
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s.1)
      (idx := idx)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowRangeSubmodule_eq_fixedRowFiniteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) :
    compatibleRowRangeSubmodule (P := P) (Q := Q) θ row =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
        G P Q θ row := by
  exact le_antisymm
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowRangeSubmodule_le_fixedRowFiniteFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) row)
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan_le_rowRange
      (G := G) (P := P) (Q := Q) (θ := θ) row)

abbrev SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) : Type uSlice :=
  Sigma fun s : Fin (Fintype.card Q + 1) =>
    G.Index P (θ.aSize row s.1) × G.Index Q s.1

noncomputable instance
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex_fintype
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) :
    Fintype
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q θ row) := by
  classical
  unfold SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
  letI :
      (s : Fin (Fintype.card Q + 1)) →
        Fintype (G.Index P (θ.aSize row s.1)) :=
    fun s => G.index_fintype P (θ.aSize row s.1)
  letI :
      (s : Fin (Fintype.card Q + 1)) →
        Fintype (G.Index Q s.1) :=
    fun s => G.index_fintype Q s.1
  infer_instance

/-- The one-dimensional fine block generated by a fixed-row product Johnson
vector. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (θ.aSize row s.1) × G.Index Q s.1) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  Submodule.span Rat
    ({SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row a.1.1 a.2} :
      Set (CompatibleSignedAllocationState P Q θ → Rat))

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan_le_fixedRowFiniteFineSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (θ.aSize row s.1) × G.Index Q s.1) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
        G P Q θ row a ≤
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
        G P Q θ row := by
  refine Submodule.span_le.mpr ?_
  intro v hv
  have hv' :
      v =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q θ row a.1.1 a.2 := by
    simpa using hv
  rw [hv']
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_fixedRowFiniteFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := a.1)
      (idx := a.2)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan_eq_iSup_fineBlockSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
        G P Q θ row =
      ⨆ a : Sigma fun s : Fin (Fintype.card Q + 1) =>
          G.Index P (θ.aSize row s.1) × G.Index Q s.1,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
          G P Q θ row a := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro v hv
    rcases hv with ⟨s, idx, rfl⟩
    exact
      Submodule.mem_iSup_of_mem (Sigma.mk s idx)
        (Submodule.subset_span
          (by
            simp))
  · exact
      iSup_le
        (fun a =>
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan_le_fixedRowFiniteFineSpan
            (G := G) (P := P) (Q := Q) (θ := θ) (row := row) a)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan_orthogonal_of_sigma_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (a b : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P ((linearThreeRowParams p q d next).aSize row s.1) ×
        G.Index Q s.1)
    (hab : a ≠ b)
    {f g : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat}
    (hf :
      f ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
          G P Q (linearThreeRowParams p q d next) row a)
    (hg :
      g ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
          G P Q (linearThreeRowParams p q d next) row b) :
    finiteInner f g = 0 := by
  classical
  exact
    finiteInner_span_span_eq_zero
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (S :=
        ({SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q (linearThreeRowParams p q d next) row a.1.1 a.2} :
          Set (CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat)))
      (T :=
        ({SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q (linearThreeRowParams p q d next) row b.1.1 b.2} :
          Set (CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat)))
      (by
        intro v hv w hw
        have hv' :
            v =
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
                G P Q (linearThreeRowParams p q d next) row a.1.1 a.2 := by
          simpa using hv
        have hw' :
            w =
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
                G P Q (linearThreeRowParams p q d next) row b.1.1 b.2 := by
          simpa using hw
        subst v
        subst w
        simpa [linearThreeRowParams] using
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_sigma_ne_linearThreeRowParams
            (G := G) (P := P) (Q := Q)
            p q d next row hp hCardP hCardQ hnext a b hab)
      f hf g hg

/-- The fixed-row fine-block projector obtained by averaging to one row key,
projecting in the product-slice Johnson decomposition, and lifting back to the
compatible state space. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (θ.aSize row s.1) × G.Index Q s.1) :
    (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat) := by
  classical
  letI : Fintype (G.Index P (θ.aSize row a.1.1)) :=
    G.index_fintype P (θ.aSize row a.1.1)
  letI : Fintype (G.Index Q a.1.1) := G.index_fintype Q a.1.1
  let D :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
      G P Q (θ.aSize row a.1.1) a.1.1
  exact
    (compatibleRowSliceLiftLinear P Q θ row a.1.1).comp
      ((D.project a.2).comp
        (compatibleRowSliceAverageLinear P Q θ row a.1.1))

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_blockSpan
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (θ.aSize row s.1) × G.Index Q s.1)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q θ row a f ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
        G P Q θ row a := by
  classical
  letI : Fintype (G.Index P (θ.aSize row a.1.1)) :=
    G.index_fintype P (θ.aSize row a.1.1)
  letI : Fintype (G.Index Q a.1.1) := G.index_fintype Q a.1.1
  let D :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
      G P Q (θ.aSize row a.1.1) a.1.1
  let F :=
    compatibleRowSliceAverageLinear P Q θ row a.1.1 f
  change
    compatibleRowSliceLift P Q θ row a.1.1 (D.project a.2 F) ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
        G P Q θ row a
  change
    compatibleRowSliceLift P Q θ row a.1.1
        (D.coeff F a.2 • D.vec a.2) ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
        G P Q θ row a
  have hLift :
      compatibleRowSliceLift P Q θ row a.1.1
          (D.coeff F a.2 • D.vec a.2) =
        D.coeff F a.2 •
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q θ row a.1.1 a.2 := by
    funext x
    by_cases hB : x.1.rowBCount row = a.1.1
    · simp [
        D,
        compatibleRowSliceLift,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
        hB, smul_eq_mul]
    · simp [
        D,
        compatibleRowSliceLift,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
        hB, smul_eq_mul]
  rw [hLift]
  exact
    Submodule.smul_mem
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
        G P Q θ row a)
      (D.coeff F a.2)
      (Submodule.subset_span
        (by
          simp))

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_finiteCondExp_eq
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (θ.aSize row s.1) × G.Index Q s.1)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q θ row a
        (finiteCondExp
          (compatibleRowSigmaKey (P := P) (Q := Q) θ row) f) =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q θ row a f := by
  classical
  letI : Fintype (G.Index P (θ.aSize row a.1.1)) :=
    G.index_fintype P (θ.aSize row a.1.1)
  letI : Fintype (G.Index Q a.1.1) := G.index_fintype Q a.1.1
  simp [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject,
    compatibleRowSliceAverageLinear_finiteCondExp_eq
      (P := P) (Q := Q) θ row a.1.1 f]

/-- A fixed-row product fine-block projection lands in the range of the same
row conditional expectation, so applying that conditional expectation again
does not change it. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.finiteCondExp_compatibleFixedRowProductFineBlockProject_eq
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (θ.aSize row s.1) × G.Index Q s.1)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ row)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q θ row a f) =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q θ row a f := by
  classical
  let key := compatibleRowSigmaKey (P := P) (Q := Q) θ row
  let Pf :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
      G P Q θ row a f
  have hBlock :
      Pf ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
          G P Q θ row a :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_blockSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (a := a) f
  have hFixed :
      Pf ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
          G P Q θ row :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan_le_fixedRowFiniteFineSpan
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) a hBlock
  have hRange :
      Pf ∈ compatibleRowRangeSubmodule (P := P) (Q := Q) θ row :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan_le_rowRange
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) hFixed
  rcases hRange with ⟨g, hg⟩
  change finiteCondExp key Pf = Pf
  rw [← hg]
  change finiteCondExp key (finiteCondExp key g) = finiteCondExp key g
  exact finiteCondExp_idempotent key g

/-- The fixed-row product fine-block projectors commute with the corresponding
row conditional expectation.  This is the local projection-operator bridge
used in the row-space projection-resolution construction. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_commutes_finiteCondExp
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (θ.aSize row s.1) × G.Index Q s.1)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q θ row a
        (finiteCondExp
          (compatibleRowSigmaKey (P := P) (Q := Q) θ row) f) =
      finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ row)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q θ row a f) := by
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_finiteCondExp_eq
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (a := a) f,
    SliceJohnsonFullLiftedHarmonicOrthogonalData.finiteCondExp_compatibleFixedRowProductFineBlockProject_eq
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (a := a) f]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_apply_self_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P ((linearThreeRowParams p q d next).aSize row s.1) ×
        G.Index Q s.1) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row a.1.1 a.2) =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q (linearThreeRowParams p q d next) row a.1.1 a.2 := by
  classical
  let θ := linearThreeRowParams p q d next
  letI : Fintype (G.Index P (θ.aSize row a.1.1)) :=
    G.index_fintype P (θ.aSize row a.1.1)
  letI : Fintype (G.Index Q a.1.1) := G.index_fintype Q a.1.1
  let D :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
      G P Q (θ.aSize row a.1.1) a.1.1
  have hAvg :
      compatibleRowSliceAverageLinear P Q θ row a.1.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q θ row a.1.1 a.2) =
        D.vec a.2 := by
    rw [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_sliceLift
        (G := G) (P := P) (Q := Q) (θ := θ) (row := row)
        (s := a.1.1) (idx := a.2)]
    simpa [θ, D] using
      linearThreeRowParams_compatibleRowSliceAverageLinear_lift_eq_self
        (P := P) (Q := Q) p q d next row a.1.1
        hp hCardP hCardQ hnext
        (F := D.vec a.2)
  have hProj :
      D.project a.2 (D.vec a.2) = D.vec a.2 := by
    exact
      D.project_id_on_vectorSubmodule a.2
        (Submodule.subset_span
          (by simp))
  change
    compatibleRowSliceLift P Q θ row a.1.1
        (D.project a.2
          (compatibleRowSliceAverageLinear P Q θ row a.1.1
            (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
              G P Q θ row a.1.1 a.2))) =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row a.1.1 a.2
  rw [hAvg, hProj]
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_sliceLift
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row)
      (s := a.1.1) (idx := a.2)]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_apply_generator_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (a b : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P ((linearThreeRowParams p q d next).aSize row s.1) ×
        G.Index Q s.1)
    (hab : a ≠ b) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row b.1.1 b.2) =
      0 := by
  classical
  let θ := linearThreeRowParams p q d next
  cases a with
  | mk sa ia =>
    cases b with
    | mk sb ib =>
      by_cases hs : sa = sb
      · subst sb
        have hib : ia ≠ ib := by
          intro h
          apply hab
          subst ib
          rfl
        letI : Fintype (G.Index P (θ.aSize row sa.1)) :=
          G.index_fintype P (θ.aSize row sa.1)
        letI : Fintype (G.Index Q sa.1) := G.index_fintype Q sa.1
        let D :=
          SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
            G P Q (θ.aSize row sa.1) sa.1
        have hAvg :
            compatibleRowSliceAverageLinear P Q θ row sa.1
                (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
                  G P Q θ row sa.1 ib) =
              D.vec ib := by
          rw [
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_sliceLift
              (G := G) (P := P) (Q := Q) (θ := θ) (row := row)
              (s := sa.1) (idx := ib)]
          simpa [θ, D] using
            linearThreeRowParams_compatibleRowSliceAverageLinear_lift_eq_self
              (P := P) (Q := Q) p q d next row sa.1
              hp hCardP hCardQ hnext
              (F := D.vec ib)
        have hProj :
            D.project ia (D.vec ib) = 0 := by
          exact
            D.project_zero_on_other_vectorSubmodule hib
              (Submodule.subset_span
                (by simp))
        change
          compatibleRowSliceLift P Q θ row sa.1
              (D.project ia
                (compatibleRowSliceAverageLinear P Q θ row sa.1
                  (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
                    G P Q θ row sa.1 ib))) =
            0
        rw [hAvg, hProj]
        funext x
        by_cases hB : x.1.rowBCount row = sa.1
        · simp [compatibleRowSliceLift, hB]
        · simp [compatibleRowSliceLift, hB]
      · have hst : sa.1 ≠ sb.1 := by
          intro hval
          exact hs (Fin.ext hval)
        letI : Fintype (G.Index P (θ.aSize row sa.1)) :=
          G.index_fintype P (θ.aSize row sa.1)
        letI : Fintype (G.Index Q sa.1) := G.index_fintype Q sa.1
        letI : Fintype (G.Index P (θ.aSize row sb.1)) :=
          G.index_fintype P (θ.aSize row sb.1)
        letI : Fintype (G.Index Q sb.1) := G.index_fintype Q sb.1
        let D :=
          SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
            G P Q (θ.aSize row sa.1) sa.1
        let Db :=
          SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
            G P Q (θ.aSize row sb.1) sb.1
        have hAvgZero :
            compatibleRowSliceAverageLinear P Q θ row sa.1
                (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
                  G P Q θ row sb.1 ib) =
              0 := by
          rw [
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_sliceLift
              (G := G) (P := P) (Q := Q) (θ := θ) (row := row)
              (s := sb.1) (idx := ib)]
          simpa [Db] using
            compatibleRowSliceAverageLinear_lift_count_ne_eq_zero
              (P := P) (Q := Q) θ row hst (F := Db.vec ib)
        change
          compatibleRowSliceLift P Q θ row sa.1
              (D.project ia
                (compatibleRowSliceAverageLinear P Q θ row sa.1
                  (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
                    G P Q θ row sb.1 ib))) =
            0
        rw [hAvgZero, map_zero]
        funext x
        by_cases hB : x.1.rowBCount row = sa.1
        · simp [compatibleRowSliceLift, hB]
        · simp [compatibleRowSliceLift, hB]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_id_on_blockSpan_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P ((linearThreeRowParams p q d next).aSize row s.1) ×
        G.Index Q s.1)
    {f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat}
    (hf :
      f ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
          G P Q (linearThreeRowParams p q d next) row a) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a f = f := by
  classical
  refine Submodule.span_induction ?base ?zero ?add ?smul hf
  · intro v hv
    have hv' :
        v =
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q (linearThreeRowParams p q d next) row a.1.1 a.2 := by
      simpa [
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan]
        using hv
    subst v
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_apply_self_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ hnext a
  · rw [map_zero]
  · intro y z _hy _hz hy hz
    rw [map_add, hy, hz]
  · intro c y _hy hy
    rw [map_smul, hy]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_zero_on_other_blockSpan_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (a b : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P ((linearThreeRowParams p q d next).aSize row s.1) ×
        G.Index Q s.1)
    (hab : a ≠ b)
    {f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat}
    (hf :
      f ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
          G P Q (linearThreeRowParams p q d next) row b) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a f = 0 := by
  classical
  refine Submodule.span_induction ?base ?zero ?add ?smul hf
  · intro v hv
    have hv' :
        v =
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q (linearThreeRowParams p q d next) row b.1.1 b.2 := by
      simpa [
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan]
        using hv
    subst v
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_apply_generator_ne_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ hnext a b hab
  · rw [map_zero]
  · intro y z _hy _hz hy hz
    rw [map_add, hy, hz]
    simp
  · intro c y _hy hy
    rw [map_smul, hy]
    simp

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_sum_apply_generator_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row) :
    (∑ a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row b.1.1 b.2)) =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q (linearThreeRowParams p q d next) row b.1.1 b.2 := by
  classical
  calc
    (∑ a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row b.1.1 b.2))
        =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row b
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row b.1.1 b.2) := by
        apply Finset.sum_eq_single b
        · intro a _ha hab
          exact
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_apply_generator_ne_linearThreeRowParams
              (G := G) (P := P) (Q := Q) p q d next row
              hp hCardP hCardQ hnext a b (fun h => hab h)
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ b))
    _ =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q (linearThreeRowParams p q d next) row b.1.1 b.2 := by
        exact
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_apply_self_linearThreeRowParams
            (G := G) (P := P) (Q := Q) p q d next row
            hp hCardP hCardQ hnext b

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_decomposes_on_fixedRowFiniteFineSpan_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    {f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat}
    (hf :
      f ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
          G P Q (linearThreeRowParams p q d next) row) :
    (∑ a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a f) = f := by
  classical
  refine Submodule.span_induction ?base ?zero ?add ?smul hf
  · intro v hv
    rcases hv with ⟨s, idx, rfl⟩
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_sum_apply_generator_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next row
        hp hCardP hCardQ hnext
        (b := Sigma.mk s idx)
  · simp
  · intro y z _hy _hz hy hz
    simp [map_add, Finset.sum_add_distrib, hy, hz]
  · intro c y _hy hy
    ext x
    have hpoint := congr_fun hy x
    simp only [Finset.sum_apply] at hpoint ⊢
    calc
      (∑ a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
          G P Q (linearThreeRowParams p q d next) row,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q (linearThreeRowParams p q d next) row a (c • y) x)
          = ∑ a :
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
                G P Q (linearThreeRowParams p q d next) row,
              c *
                SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
                  G P Q (linearThreeRowParams p q d next) row a y x := by
              simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      _ = c *
            ∑ a :
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
                G P Q (linearThreeRowParams p q d next) row,
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
                G P Q (linearThreeRowParams p q d next) row a y x := by
              rw [Finset.mul_sum]
      _ = c * y x := by rw [hpoint]
      _ = (c • y) x := by rfl

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_decomposes_on_rowRange_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    {f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat}
    (hf :
      f ∈ compatibleRowRangeSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next) row) :
    (∑ a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a f) = f := by
  classical
  have hf' :
      f ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFiniteFineSpan
          G P Q (linearThreeRowParams p q d next) row := by
    simpa [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowRangeSubmodule_eq_fixedRowFiniteFineSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) row] using hf
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_decomposes_on_fixedRowFiniteFineSpan_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next row
      hp hCardP hCardQ hnext hf'

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_sum_eq_finiteCondExp_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    (∑ a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a f) =
      finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) row) f := by
  classical
  let θ := linearThreeRowParams p q d next
  let key := compatibleRowSigmaKey (P := P) (Q := Q) θ row
  have hCE_mem :
      finiteCondExp key f ∈ compatibleRowRangeSubmodule
        (P := P) (Q := Q) θ row := by
    exact ⟨f, rfl⟩
  have hDec :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_decomposes_on_rowRange_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next row
      hp hCardP hCardQ hnext hCE_mem
  calc
    (∑ a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q θ row,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q θ row a f)
        =
      ∑ a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
          G P Q θ row,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q θ row a (finiteCondExp key f) := by
        apply Finset.sum_congr rfl
        intro a _
        exact
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_finiteCondExp_eq
            (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (a := a) f).symm
    _ = finiteCondExp key f := hDec

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_threeRow_average_apply_eq_compatibleSignedThreeProjectionAverageLinear
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ row : Fin 3, next row ∈ remainingRows row)
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat)
    (x : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next)) :
    ((∑ row : Fin 3,
      ∑ a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
          G P Q (linearThreeRowParams p q d next) row,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q (linearThreeRowParams p q d next) row a f x) / 3) =
      compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next) f x := by
  classical
  let θ := linearThreeRowParams p q d next
  have hsum :
      (∑ row : Fin 3,
        ∑ a :
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
            G P Q θ row,
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
            G P Q θ row a f x) =
        ∑ row : Fin 3,
          finiteCondExp
            (compatibleRowSigmaKey (P := P) (Q := Q) θ row) f x := by
    apply Finset.sum_congr rfl
    intro row _
    have hrow :=
      congrFun
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_sum_eq_finiteCondExp_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next row
          hp hCardP hCardQ (hnext row) f) x
    simpa [θ, Finset.sum_apply] using hrow
  calc
    ((∑ row : Fin 3,
      ∑ a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
          G P Q θ row,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q θ row a f x) / 3) =
        ((∑ row : Fin 3,
          finiteCondExp
            (compatibleRowSigmaKey (P := P) (Q := Q) θ row) f x) / 3) := by
      rw [hsum]
    _ = compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) θ f x := by
      simp [compatibleSignedThreeProjectionAverageLinear,
        threeProjectionAverageLinear, threeProjectionAverage]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_threeRow_average_eq_compatibleSignedThreeProjectionAverageLinear
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ row : Fin 3, next row ∈ remainingRows row)
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    (fun x : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) =>
      ((∑ row : Fin 3,
        ∑ a :
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
            G P Q (linearThreeRowParams p q d next) row,
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
            G P Q (linearThreeRowParams p q d next) row a f x) / 3)) =
      compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next) f := by
  classical
  funext x
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_threeRow_average_apply_eq_compatibleSignedThreeProjectionAverageLinear
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext f x

/-- Unaveraged form of the preceding row-fine decomposition identity: summing
all fixed-row product fine-block projectors over the three rows gives exactly
three times the three-projection operator. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_threeRow_sum_eq_three_smul_compatibleSignedThreeProjectionAverageLinear
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ row : Fin 3, next row ∈ remainingRows row)
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    (∑ row : Fin 3,
      ∑ a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
          G P Q (linearThreeRowParams p q d next) row,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q (linearThreeRowParams p q d next) row a f) =
      (3 : Rat) •
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f := by
  classical
  funext x
  have hAvg :=
    congrFun
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_threeRow_average_eq_compatibleSignedThreeProjectionAverageLinear
        (G := G) (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext f) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hAvg ⊢
  let s : Rat :=
    ∑ row : Fin 3,
      ∑ a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
          G P Q (linearThreeRowParams p q d next) row,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q (linearThreeRowParams p q d next) row a f x
  have hs :
      s / 3 =
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f x := by
    simpa [s] using hAvg
  calc
    (∑ row : Fin 3,
      ∑ a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
          G P Q (linearThreeRowParams p q d next) row,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q (linearThreeRowParams p q d next) row a f x)
        = s := rfl
    _ = 3 * (s / 3) := by ring
    _ =
        3 *
          compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) (linearThreeRowParams p q d next) f x := by
        rw [hs]

/-- The raw all-row fine index: a row together with one of the fixed-row
Johnson product fine blocks on that row.  This is the exact finite index set
obtained before quotienting/combining equal harmonic-pair sector labels. -/
abbrev SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) : Type uSlice :=
  Sigma fun row : Fin 3 =>
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
      G P Q θ row

/-- The harmonic-pair sector label carried by a raw all-row fine block. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ) :
    HarmonicPairSectorIndex P Q :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
    G P Q (θ.aSize a.1 a.2.1.1) a.2.1.1 a.2.2

@[simp]
theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineLabel_harmonic_left
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
        P Q θ) :
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
      (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
      P Q θ a).2.2.1 =
      C.harmonic P a.2.2.1.1.1 a.2.2.1.2.1 := by
  classical
  simpa [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel,
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex,
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData,
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toDegreeBlockBasisData,
    SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toFullData,
    SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toBasisData,
    SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.toFullData]
    using
      (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.harmonicWitness_toFullData_eq
        (C := C) (F := P) (k := θ.aSize a.1 a.2.1.1)
        (ell := a.2.2.1.1) (a := a.2.2.1.2))

@[simp]
theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineLabel_harmonic_right
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
        P Q θ) :
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
      (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
      P Q θ a).2.2.2 =
      C.harmonic Q a.2.2.2.1.1 a.2.2.2.2.1 := by
  classical
  simpa [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel,
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex,
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData,
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toDegreeBlockBasisData,
    SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toFullData,
    SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toBasisData,
    SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.toFullData]
    using
      (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.harmonicWitness_toFullData_eq
        (C := C) (F := Q) (k := a.2.1.1)
        (ell := a.2.2.2.1) (a := a.2.2.2.2))

theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineLabel_eq
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
        P Q θ) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
      (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
      P Q θ a =
      ⟨a.2.2.1.1.1, a.2.2.2.1.1,
        (C.harmonic P a.2.2.1.1.1 a.2.2.1.2.1,
          C.harmonic Q a.2.2.2.1.1 a.2.2.2.2.1)⟩ := by
  classical
  ext
  · simp [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicWitness,
      SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData,
      SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toDegreeBlockBasisData,
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toFullData,
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toBasisData,
      SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.toFullData]
  · simp [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicWitness,
      SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData,
      SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toDegreeBlockBasisData,
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toFullData,
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.toBasisData,
      SliceJohnsonFullLiftedHarmonicOrthogonalBasisData.toFullData]
    constructor
    · exact
        SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.harmonicWitness_toFullData_eq
          (C := C) (F := P) (k := θ.aSize a.1 a.2.1.1)
          (ell := a.2.2.1.1) (a := a.2.2.1.2)
    · exact
        SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.harmonicWitness_toFullData_eq
          (C := C) (F := Q) (k := a.2.1.1)
          (ell := a.2.2.2.1) (a := a.2.2.2.2)

/-- The finite set of harmonic-pair sector labels that actually occur among the
raw all-row Johnson product fine blocks. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    Finset (HarmonicPairSectorIndex P Q) := by
  classical
  exact
    (Finset.univ :
      Finset
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
          G P Q θ)).image
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
        G P Q θ)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel_mem_support
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
        G P Q θ a ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
        G P Q θ := by
  classical
  dsimp [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport]
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.mem_compatibleAllRowProductFineLabelSupport_iff_exists_raw
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (idx : HarmonicPairSectorIndex P Q) :
    idx ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ ↔
      ∃ a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
          G P Q θ,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ a = idx := by
  classical
  constructor
  · intro hidx
    dsimp [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport]
      at hidx
    rcases Finset.mem_image.mp hidx with ⟨a, _ha, ha⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel_mem_support
        (G := G) (P := P) (Q := Q) (θ := θ) a

/-- In the coherent degree-block package, a harmonic-pair label that appears in
the all-row support can be realized on any row/count where its degree pair is
active.  This is the support-transport fact behind the vanishing of the
same-row residual witness guard. -/
theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.exists_compatibleAllRowProductFineIndex_at_active_of_mem_support_linearThreeRowParams
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (idx : HarmonicPairSectorIndex P Q)
    (hidx :
      idx ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
          P Q (linearThreeRowParams p q d next))
    (row : Fin 3) {s : Nat}
    (hs :
      s ∈ (linearThreeRowParams p q d next).activeCounts idx.1 idx.2.1 row) :
    ∃ a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
        P Q (linearThreeRowParams p q d next),
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
          P Q (linearThreeRowParams p q d next) a = idx ∧
        a.1 = row ∧ a.2.1.1 = s := by
  classical
  let θ := linearThreeRowParams p q d next
  let G := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C
  rcases
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.mem_compatibleAllRowProductFineLabelSupport_iff_exists_raw
      (G := G) (P := P) (Q := Q) (θ := θ) idx).mp
      (by simpa [G, θ] using hidx) with
    ⟨a0, hlabel0⟩
  let pOld := a0.2.2.1
  let qOld := a0.2.2.2
  have hIdxLeft : idx.1 = pOld.1.1 := by
    calc
      idx.1 =
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q θ a0).1 := (congrArg Sigma.fst hlabel0).symm
      _ = pOld.1.1 := by
        rfl
  have hIdxRight : idx.2.1 = qOld.1.1 := by
    calc
      idx.2.1 =
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q θ a0).2.1 := (congrArg (fun z => z.2.1) hlabel0).symm
      _ = qOld.1.1 := by
        rfl
  have hsFeasible :
      (linearThreeRowParams p q d next).feasible row s :=
    SectorParams.active_feasible_of_mem_activeCounts (θ := θ) hs
  have hsQCard : s ≤ Fintype.card Q := by
    have hsQ : s ≤ θ.qCard := hsFeasible.2
    simpa [θ, linearThreeRowParams, hCardQ] using hsQ
  let sFin : Fin (Fintype.card Q + 1) := ⟨s, Nat.lt_succ_of_le hsQCard⟩
  have hKCardP : θ.aSize row s ≤ C.card P := by
    have hK : θ.aSize row s ≤ Fintype.card P := by
      have := hsFeasible.1
      simpa [θ, linearThreeRowParams, hCardP] using this
    simpa [C.card_eq P] using hK
  have hEllPLevel : pOld.1.1 ≤ θ.aSize row s := by
    have h := SectorParams.active_ell_le_aSize_of_mem_activeCounts
      (θ := θ) (ell := idx.1) (m := idx.2.1) (i := row) (s := s) hs
    simpa [hIdxLeft] using h
  have hEllPComp : pOld.1.1 ≤ C.card P - θ.aSize row s := by
    have h := SectorParams.active_ell_le_compl_aSize_of_mem_activeCounts
      (θ := θ) (ell := idx.1) (m := idx.2.1) (i := row) (s := s) hs
    have hCard : θ.pCard = C.card P := by
      simp [θ, linearThreeRowParams, C.card_eq P, hCardP]
    simpa [hIdxLeft, hCard] using h
  have hKCardQ : sFin.1 ≤ C.card Q := by
    simpa [sFin, C.card_eq Q] using hsQCard
  have hEllQLevel : qOld.1.1 ≤ sFin.1 := by
    have h := SectorParams.active_m_le_count_of_mem_activeCounts
      (θ := θ) (ell := idx.1) (m := idx.2.1) (i := row) (s := s) hs
    simpa [sFin, hIdxRight] using h
  have hEllQComp : qOld.1.1 ≤ C.card Q - sFin.1 := by
    have h := SectorParams.active_m_le_compl_count_of_mem_activeCounts
      (θ := θ) (ell := idx.1) (m := idx.2.1) (i := row) (s := s) hs
    have hCard : θ.qCard = C.card Q := by
      simp [θ, linearThreeRowParams, C.card_eq Q, hCardQ]
    simpa [sFin, hIdxRight, hCard] using h
  let pEll : Fin (θ.aSize row s + 1) :=
    ⟨pOld.1.1, Nat.lt_succ_of_le hEllPLevel⟩
  let qEll : Fin (sFin.1 + 1) :=
    ⟨qOld.1.1, Nat.lt_succ_of_le hEllQLevel⟩
  let pIdx : G.Index P (θ.aSize row s) :=
    ⟨pEll, ⟨pOld.2.1, ⟨hKCardP, hEllPComp⟩⟩⟩
  let qIdx : G.Index Q sFin.1 :=
    ⟨qEll, ⟨qOld.2.1, ⟨hKCardQ, hEllQComp⟩⟩⟩
  let a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ :=
    ⟨row, ⟨sFin, (pIdx, qIdx)⟩⟩
  refine ⟨a, ?_, ?_, ?_⟩
  · calc
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ a =
          (⟨pOld.1.1, qOld.1.1,
            (C.harmonic P pOld.1.1 pOld.2.1,
              C.harmonic Q qOld.1.1 qOld.2.1)⟩ :
            HarmonicPairSectorIndex P Q) := by
          simpa [G, a, pIdx, qIdx, pEll, qEll, sFin, pOld, qOld]
            using
              (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineLabel_eq
                (C := C) (P := P) (Q := Q) (θ := θ) a)
      _ =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ a0 := by
          symm
          simpa [G, pOld, qOld]
            using
              (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineLabel_eq
                (C := C) (P := P) (Q := Q) (θ := θ) a0)
      _ = idx := hlabel0
  · rfl
  · rfl

/-- A practical support-equality criterion for the Johnson coarsening bridge.
It reduces the support identity needed by the final projection-resolution wrappers to the
two concrete coverage statements one proves when matching a chosen fine
decomposition with the raw all-row Johnson product fine blocks. -/
theorem ProjectionResolutionCompatibleFineInvariantProjectionData.labelSupport_eq_compatibleAllRowProductFineLabelSupport_of_label_coverage
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hForward :
      ∀ a : D.Index,
        ∃ b :
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
            G P Q θ,
          D.label a =
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q θ b)
    (hBackward :
      ∀ b :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
          G P Q θ,
        ∃ a : D.Index,
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q θ b =
            D.label a) :
    D.labelSupport =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
        G P Q θ := by
  classical
  letI : Fintype D.Index := D.index_fintype
  ext idx
  constructor
  · intro hidx
    dsimp [ProjectionResolutionCompatibleFineInvariantProjectionData.labelSupport] at hidx
    rcases Finset.mem_image.mp hidx with ⟨a, _haMem, ha⟩
    rcases hForward a with ⟨b, hb⟩
    dsimp [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport]
    refine Finset.mem_image.mpr ⟨b, Finset.mem_univ b, ?_⟩
    calc
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ b = D.label a := hb.symm
      _ = idx := ha
  · intro hidx
    dsimp [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport]
      at hidx
    rcases Finset.mem_image.mp hidx with ⟨b, _hbMem, hb⟩
    rcases hBackward b with ⟨a, ha⟩
    dsimp [ProjectionResolutionCompatibleFineInvariantProjectionData.labelSupport]
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
    calc
      D.label a =
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q θ b := ha.symm
      _ = idx := hb

/-- Converse to the coverage criterion: a support equality gives exactly the
two label-coverage maps between a chosen fine decomposition and the raw all-row
Johnson product fine blocks. -/
theorem ProjectionResolutionCompatibleFineInvariantProjectionData.label_coverage_of_labelSupport_eq_compatibleAllRowProductFineLabelSupport
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hSupport :
      D.labelSupport =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ) :
    (∀ a : D.Index,
        ∃ b :
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
            G P Q θ,
          D.label a =
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q θ b) ∧
      (∀ b :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
          G P Q θ,
        ∃ a : D.Index,
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q θ b =
            D.label a) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  constructor
  · intro a
    have hmemD : D.label a ∈ D.labelSupport := by
      dsimp [ProjectionResolutionCompatibleFineInvariantProjectionData.labelSupport]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hmemG :
        D.label a ∈
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
            G P Q θ := by
      simpa [hSupport] using hmemD
    dsimp [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport]
      at hmemG
    rcases Finset.mem_image.mp hmemG with ⟨b, _hbMem, hb⟩
    exact ⟨b, hb.symm⟩
  · intro b
    have hmemG :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q θ b ∈
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
            G P Q θ :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel_mem_support
        (G := G) (P := P) (Q := Q) (θ := θ) b
    have hmemD :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q θ b ∈ D.labelSupport := by
      simpa [hSupport] using hmemG
    dsimp [ProjectionResolutionCompatibleFineInvariantProjectionData.labelSupport] at hmemD
    rcases Finset.mem_image.mp hmemD with ⟨a, _haMem, ha⟩
    exact ⟨a, ha.symm⟩

/-- The support identity required by the Johnson coarsening bridge is
equivalent to the two concrete label-coverage maps. -/
theorem ProjectionResolutionCompatibleFineInvariantProjectionData.labelSupport_eq_compatibleAllRowProductFineLabelSupport_iff_label_coverage
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ) :
    D.labelSupport =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ ↔
      (∀ a : D.Index,
          ∃ b :
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
              G P Q θ,
            D.label a =
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                G P Q θ b) ∧
        (∀ b :
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
            G P Q θ,
          ∃ a : D.Index,
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                G P Q θ b =
              D.label a) := by
  constructor
  · intro hSupport
    exact
      ProjectionResolutionCompatibleFineInvariantProjectionData.label_coverage_of_labelSupport_eq_compatibleAllRowProductFineLabelSupport
        (G := G) (P := P) (Q := Q) (θ := θ) D hSupport
  · intro hCoverage
    exact
      ProjectionResolutionCompatibleFineInvariantProjectionData.labelSupport_eq_compatibleAllRowProductFineLabelSupport_of_label_coverage
        (G := G) (P := P) (Q := Q) (θ := θ) D hCoverage.1 hCoverage.2

/-- The raw all-row fine vector underlying a raw all-row fine block. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ) :
    CompatibleSignedAllocationState P Q θ → Rat :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
    G P Q θ a.1 a.2.1.1 a.2.2

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_eq_compatibleBlockGenerator
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
        G P Q θ a =
      compatibleBlockGenerator θ
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ a).2.2.1
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ a).2.2.2
        a.1 a.2.1.1 := by
  classical
  simpa [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector,
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel] using
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_compatibleBlockGenerator
      (G := G) (P := P) (Q := Q) (θ := θ)
      (row := a.1) (s := a.2.1.1) (idx := a.2.2)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_inner_eq_zero_of_same_row_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hrow : a.1 = b.1)
    (hab : a ≠ b) :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
          G P Q (linearThreeRowParams p q d next) a)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
          G P Q (linearThreeRowParams p q d next) b) = 0 := by
  classical
  cases a with
  | mk row sigma =>
    cases b with
    | mk row' sigma' =>
      dsimp at hrow
      subst row'
      have hsigma : sigma ≠ sigma' := by
        intro hsigma
        apply hab
        cases hsigma
        rfl
      simpa [
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector,
        linearThreeRowParams] using
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_sigma_ne_linearThreeRowParams
          (G := G) (P := P) (Q := Q)
          p q d next row hp hCardP hCardQ (hnext row)
          sigma sigma' hsigma

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hrow : a.1 = b.1)
    (hab : a ≠ b) :
    finiteInner
        (compatibleBlockGenerator
          (linearThreeRowParams p q d next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) a).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) a).2.2.2
          a.1 a.2.1.1)
        (compatibleBlockGenerator
          (linearThreeRowParams p q d next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) b).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) b).2.2.2
          b.1 b.2.1.1) = 0 := by
  classical
  rw [
    ← SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_eq_compatibleBlockGenerator
      (G := G) (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next) (a := a),
    ← SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_eq_compatibleBlockGenerator
      (G := G) (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next) (a := b)]
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_inner_eq_zero_of_same_row_ne_linearThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q d next hp hCardP hCardQ hnext a b hrow hab

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_label_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hrow : a.1 = b.1)
    (hlabel :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) a ≠
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) b) :
    finiteInner
        (compatibleBlockGenerator
          (linearThreeRowParams p q d next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) a).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) a).2.2.2
          a.1 a.2.1.1)
        (compatibleBlockGenerator
          (linearThreeRowParams p q d next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) b).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) b).2.2.2
          b.1 b.2.1.1) = 0 := by
  classical
  have hab : a ≠ b := by
    intro h
    exact hlabel (by rw [h])
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_ne_linearThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q d next hp hCardP hCardQ hnext a b hrow hab

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_raw_row_witness_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (idx idx' : HarmonicPairSectorIndex P Q)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hlabel :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) a = idx)
    (hlabel' :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) b = idx')
    (hne : idx ≠ idx')
    (hrow : a.1 = b.1)
    (row : ActiveSectorIndex
        (linearThreeRowParams p q d next) idx.1 idx.2.1)
    (row' : ActiveSectorIndex
        (linearThreeRowParams p q d next) idx'.1 idx'.2.1)
    (hrowLeft : row.1.1 = a.1)
    (hcountLeft : row.1.2 = a.2.1.1)
    (hrowRight : row'.1.1 = b.1)
    (hcountRight : row'.1.2 = b.2.1.1) :
    finiteInner
      (compatibleBlockGenerator
        (linearThreeRowParams p q d next)
        idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
      (compatibleBlockGenerator
        (linearThreeRowParams p q d next)
        idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0 := by
  classical
  have hlabelNe :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) a ≠
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) b := by
    intro h
    exact hne
      (by
        calc
          idx =
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                G P Q (linearThreeRowParams p q d next) a := hlabel.symm
          _ =
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                G P Q (linearThreeRowParams p q d next) b := h
          _ = idx' := hlabel')
  have hraw :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_label_ne_linearThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q d next hp hCardP hCardQ hnext
      a b hrow hlabelNe
  rw [hlabel, hlabel'] at hraw
  simpa [hrowLeft, hcountLeft, hrowRight, hcountRight] using hraw

/-- The residual same-degree active-block orthogonality left after extracting
the cases already forced by the raw all-row Johnson fine decomposition.  The
negated witness says that the two active generators are not both represented
by distinct raw fine blocks on the same row with matching row/count data; those
witness cases are proved by
`compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_raw_row_witness_linearThreeRowParams`. -/
def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams) : Prop :=
  ∀ idx idx' : HarmonicPairSectorIndex P Q,
    idx ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ →
      idx' ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ →
      idx ≠ idx' →
      (idx.1, idx.2.1) = (idx'.1, idx'.2.1) →
        ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
        ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
          (¬ ∃ a b :
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
              G P Q θ,
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                  G P Q θ a = idx ∧
                SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                  G P Q θ b = idx' ∧
                a.1 = b.1 ∧
                row.1.1 = a.1 ∧
                row.1.2 = a.2.1.1 ∧
                row'.1.1 = b.1 ∧
                row'.1.2 = b.2.1.1) →
            finiteInner
              (compatibleBlockGenerator θ
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator θ
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0

/-- Same-degree residual orthogonality restricted to one source row.  This is
the genuinely local input left after the raw same-row Johnson fine-block witness
cases have been removed.  In the linear three-row model, Section 5.3.2 transports
this same-row residual condition to arbitrary target rows. -/
def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeSameRowResidualActiveBlockOrthogonal
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams) : Prop :=
  ∀ idx idx' : HarmonicPairSectorIndex P Q,
    idx ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ →
      idx' ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ →
      idx ≠ idx' →
      (idx.1, idx.2.1) = (idx'.1, idx'.2.1) →
        ∀ row : Fin 3,
        ∀ s : Nat,
          s ∈ θ.activeCounts idx.1 idx.2.1 row →
        ∀ u : Nat,
          u ∈ θ.activeCounts idx'.1 idx'.2.1 row →
          (¬ ∃ a b :
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
              G P Q θ,
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                  G P Q θ a = idx ∧
                SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                  G P Q θ b = idx' ∧
                a.1 = b.1 ∧
                row = a.1 ∧
                s = a.2.1.1 ∧
                row = b.1 ∧
                u = b.2.1.1) →
            finiteInner
              (compatibleBlockGenerator θ
                idx.2.2.1 idx.2.2.2 row s)
              (compatibleBlockGenerator θ
                idx'.2.2.1 idx'.2.2.2 row u) = 0

/-- For a coherent Johnson degree-block package, the same-row residual guard is
vacuous in the linear three-row model: every supported label can be realized on
every active count of the requested row, so the negated raw-witness premise is
impossible. -/
theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineSameDegreeSameRowResidualActiveBlockOrthogonal_linearThreeRowParams
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeSameRowResidualActiveBlockOrthogonal
      (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
      P Q (linearThreeRowParams p q d next) := by
  classical
  intro idx idx' hidx hidx' _hne _hdeg row s hs u hu hNoWitness
  rcases
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.exists_compatibleAllRowProductFineIndex_at_active_of_mem_support_linearThreeRowParams
      (C := C) (P := P) (Q := Q)
      p q d next hCardP hCardQ idx hidx row hs with
    ⟨a, haLabel, haRow, haCount⟩
  rcases
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.exists_compatibleAllRowProductFineIndex_at_active_of_mem_support_linearThreeRowParams
      (C := C) (P := P) (Q := Q)
      p q d next hCardP hCardQ idx' hidx' row hu with
    ⟨b, hbLabel, hbRow, hbCount⟩
  exfalso
  exact
    hNoWitness
      ⟨a, b, haLabel, hbLabel,
        by
          calc
            a.1 = row := haRow
            _ = b.1 := hbRow.symm,
        haRow.symm, haCount.symm, hbRow.symm, hbCount.symm⟩

/-- A full support-local active-block orthogonality statement immediately
implies the same-degree residual version.  This is the narrow bridge used when
the `(ell,m)` degree split has already discharged the unequal-degree cases. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal_of_activeBlockOrthogonal
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q θ →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q θ →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator θ
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator θ
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal
      G P Q θ := by
  intro idx idx' hidx hidx' hne _hdeg row row' _hNoWitness
  exact hBlock idx idx' hidx hidx' hne row row'

/-- Same-degree block orthogonality, without the residual witness guard, implies
the same-degree residual active-block condition. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal_of_sameDegreeBlockOrthogonal
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (hSameDegreeBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q θ →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q θ →
          idx ≠ idx' →
          (idx.1, idx.2.1) = (idx'.1, idx'.2.1) →
            ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator θ
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator θ
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal
      G P Q θ := by
  intro idx idx' hidx hidx' hne hdeg row row' _hNoWitness
  exact hSameDegreeBlock idx idx' hidx hidx' hne hdeg row row'

/-- Global harmonic-pair sector orthogonality implies the same-degree residual
active-block condition used by the degree-split Section 5.3/5.4 harmonic-sector endpoint. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal_of_pairwiseOrthogonal
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) θ) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal
      G P Q θ := by
  intro idx idx' _hidx _hidx' hne _hdeg row row' _hNoWitness
  exact
    compatibleHarmonicPairSectorsPairwiseOrthogonal.blockGenerator_orthogonal
      (P := P) (Q := Q) (θ := θ) hOrth idx idx' hne row row'

/-- Support-local residual active-block orthogonality after removing every case
already forced by raw all-row Johnson fine blocks on the same row.  This is the
smallest block-orthogonality input used by the final support-local endpoint:
it makes no global claim about harmonic-pair sectors outside the Johnson
support. -/
def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams) : Prop :=
  ∀ idx idx' : HarmonicPairSectorIndex P Q,
    idx ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ →
      idx' ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ →
      idx ≠ idx' →
        ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
        ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
          (¬ ∃ a b :
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
              G P Q θ,
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                  G P Q θ a = idx ∧
                SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                  G P Q θ b = idx' ∧
                a.1 = b.1 ∧
                row.1.1 = a.1 ∧
                row.1.2 = a.2.1.1 ∧
                row'.1.1 = b.1 ∧
                row'.1.2 = b.2.1.1) →
            finiteInner
              (compatibleBlockGenerator θ
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator θ
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0

/-- A full support-local active-block orthogonality statement immediately
implies the residual version.  This bridge lets the final endpoint accept the
minimal residual input while still being reachable from older, stronger
projection-resolution packages. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_of_activeBlockOrthogonal
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q θ →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q θ →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator θ
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator θ
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal
      G P Q θ := by
  intro idx idx' hidx hidx' hne row row' _hNoWitness
  exact hBlock idx idx' hidx hidx' hne row row'

/-- Global harmonic-pair sector orthogonality is stronger than the residual
support-local block condition used by the weakest Section 5.3/5.4 harmonic-sector endpoint. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_of_pairwiseOrthogonal
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) θ) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal
      G P Q θ := by
  intro idx idx' _hidx _hidx' hne row row' _hNoWitness
  exact
    compatibleHarmonicPairSectorsPairwiseOrthogonal.blockGenerator_orthogonal
      (P := P) (Q := Q) (θ := θ) hOrth idx idx' hne row row'

/-- The previous split boundary, consisting of degree-bucket orthogonality plus
the same-degree residual, is exactly strong enough to imply the single residual
condition now used by the final support-local endpoint. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_of_degreeOrthogonal_sameDegreeResidual
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (hDegree :
      compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
        (P := P) (Q := Q) θ)
    (hSame :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal
        G P Q θ) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal
      G P Q θ := by
  intro idx idx' hidx hidx' hne row row' hNoWitness
  by_cases hdeg : (idx.1, idx.2.1) = (idx'.1, idx'.2.1)
  · exact hSame idx idx' hidx hidx' hne hdeg row row' hNoWitness
  · exact
      compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal.blockGenerator_orthogonal_of_degree_ne
        (P := P) (Q := Q) (θ := θ) hDegree idx idx' hdeg row row'

/-- Different-degree active-block orthogonality, checked directly on block
generators, plus the same-degree residual condition implies the single
support-local residual active-block condition used by the final Section 5.3/5.4 harmonic-sector
endpoint. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_of_degreeBlockOrthogonal_sameDegreeResidual
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (hDegreeBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        (idx.1, idx.2.1) ≠ (idx'.1, idx'.2.1) →
          ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator θ
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator θ
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0)
    (hSame :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal
        G P Q θ) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal
      G P Q θ :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_of_degreeOrthogonal_sameDegreeResidual
    (G := G) (P := P) (Q := Q) (θ := θ)
    (compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal_of_activeBlockGenerator_degree_orthogonal
      (P := P) (Q := Q) θ hDegreeBlock)
    hSame

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next)) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
        G P Q (linearThreeRowParams p q d next) a ∈
      compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) a) := by
  classical
  simpa [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector,
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel] using
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams_fin
      (G := G) (P := P) (Q := Q)
      p q d next hp hCardP hCardQ a.1 a.2.1 a.2.2

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_countDependent_of_scalar
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ)
    (hScalar :
      harmonicPairSectorIndexScalar
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ a)) :
    compatibleCountDependent (P := P) (Q := Q) θ
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
        G P Q θ a) := by
  classical
  refine compatibleCountDependent_of_eq_on_signedCountVector ?_
  intro x y hxy
  have hrow : x.1.rowBCount a.1 = y.1.rowBCount a.1 := by
    simpa [signedCountVector] using congrFun hxy a.1
  have hScalar' :
      harmonicPairSectorIndexScalar
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q (θ.aSize a.1 a.2.1.1) a.2.1.1 a.2.2) := by
    simpa [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel] using
      hScalar
  by_cases hx : x.1.rowBCount a.1 = a.2.1.1
  · have hy : y.1.rowBCount a.1 = a.2.1.1 := by
      simpa [← hrow] using hx
    simpa [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector] using
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_of_same_count_of_scalar_label
        (G := G) (P := P) (Q := Q) (θ := θ)
        (row := a.1) (s := a.2.1.1) (idx := a.2.2)
        hScalar' x y hx hy
  · have hy : y.1.rowBCount a.1 ≠ a.2.1.1 := by
      intro hy
      exact hx (by simpa [hrow] using hy)
    rw [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_zero_of_count_ne
        (G := G) (P := P) (Q := Q) (θ := θ)
        (row := a.1) (s := a.2.1.1) (idx := a.2.2) (x := x) hx,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_zero_of_count_ne
        (G := G) (P := P) (Q := Q) (θ := θ)
        (row := a.1) (s := a.2.1.1) (idx := a.2.2) (x := y) hy]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_finiteMeanZero_of_nonScalar_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hNonScalar :
      harmonicPairSectorIndexNonScalar (P := P) (Q := Q)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) a)) :
    finiteMeanZero
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
        G P Q (linearThreeRowParams p q d next) a) :=
  linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
    (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
      G P Q (linearThreeRowParams p q d next) a)
    hNonScalar
    (f :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
        G P Q (linearThreeRowParams p q d next) a)
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ a)

/-- The `(ell,m)` degree bucket carried by a raw all-row product fine block. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ) :
    HarmonicPairDegreeIndex :=
  let idx :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
      G P Q θ a
  (idx.1, idx.2.1)

/-- Finite support of degree buckets generated by the raw all-row Johnson fine
blocks. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams) :
    Finset HarmonicPairDegreeIndex := by
  classical
  exact
    (Finset.univ :
      Finset
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
          G P Q θ)).image
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
        G P Q θ)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel_mem_support
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
        G P Q θ a ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
        G P Q θ := by
  classical
  dsimp [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport]
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport_degree_mem_support
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (idx : HarmonicPairSectorIndex P Q)
    (hidx :
      idx ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ) :
    (idx.1, idx.2.1) ∈
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
        G P Q θ := by
  classical
  rcases
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.mem_compatibleAllRowProductFineLabelSupport_iff_exists_raw
      (G := G) (P := P) (Q := Q) (θ := θ) idx).mp hidx with
    ⟨a, ha⟩
  have hdeg :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
          G P Q θ a = (idx.1, idx.2.1) := by
    dsimp [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel]
    rw [ha]
  rw [← hdeg]
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel_mem_support
      (G := G) (P := P) (Q := Q) (θ := θ) a

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_degree_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hrow : a.1 = b.1)
    (hdegree :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
          G P Q (linearThreeRowParams p q d next) a ≠
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
          G P Q (linearThreeRowParams p q d next) b) :
    finiteInner
        (compatibleBlockGenerator
          (linearThreeRowParams p q d next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) a).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) a).2.2.2
          a.1 a.2.1.1)
        (compatibleBlockGenerator
          (linearThreeRowParams p q d next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) b).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (linearThreeRowParams p q d next) b).2.2.2
          b.1 b.2.1.1) = 0 := by
  classical
  have hab : a ≠ b := by
    intro h
    exact hdegree (by rw [h])
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_ne_linearThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q d next hp hCardP hCardQ hnext a b hrow hab

/-- The raw all-row fine projector: apply the fixed-row fine-block projector
on the row selected by the index. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ) :
    (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat) :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
    G P Q θ a.1 a.2

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_eq_smul_vector
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3)
    (a : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (θ.aSize row s.1) × G.Index Q s.1)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    ∃ c : Rat,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q θ row a f =
        c •
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q θ row a.1.1 a.2 := by
  classical
  letI : Fintype (G.Index P (θ.aSize row a.1.1)) :=
    G.index_fintype P (θ.aSize row a.1.1)
  letI : Fintype (G.Index Q a.1.1) := G.index_fintype Q a.1.1
  let D :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
      G P Q (θ.aSize row a.1.1) a.1.1
  let F :=
    compatibleRowSliceAverageLinear P Q θ row a.1.1 f
  refine ⟨D.coeff F a.2, ?_⟩
  change
    compatibleRowSliceLift P Q θ row a.1.1 (D.project a.2 F) =
      D.coeff F a.2 •
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q θ row a.1.1 a.2
  change
    compatibleRowSliceLift P Q θ row a.1.1 (D.coeff F a.2 • D.vec a.2) =
      D.coeff F a.2 •
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q θ row a.1.1 a.2
  funext x
  by_cases hB : x.1.rowBCount row = a.1.1
  · simp [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
      compatibleRowSliceLift, D, F, hB, smul_eq_mul]
  · simp [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
      compatibleRowSliceLift, D, F, hB, smul_eq_mul]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_eq_smul_vector
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    ∃ c : Rat,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
          G P Q θ a f =
        c •
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
            G P Q θ a := by
  classical
  simpa [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject,
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector] using
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_eq_smul_vector
      (G := G) (P := P) (Q := Q) (θ := θ)
      (row := a.1) (a := a.2) (f := f)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_countDependent_of_scalar
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ)
    (hScalar :
      harmonicPairSectorIndexScalar
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ a))
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    compatibleCountDependent (P := P) (Q := Q) θ
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
        G P Q θ a f) := by
  classical
  rcases
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_eq_smul_vector
      (G := G) (P := P) (Q := Q) (θ := θ) (a := a) (f := f) with
    ⟨c, hc⟩
  rw [hc]
  exact
    compatibleCountDependent_smul (P := P) (Q := Q) (θ := θ) c
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_countDependent_of_scalar
        (G := G) (P := P) (Q := Q) (θ := θ) (a := a) hScalar)

/-- Raw all-row form of the three-projection expansion.  It is deliberately
not a direct-sum decomposition of row space: the raw row blocks sum to
`3 * T`, where `T` is the three-projection average.  The remaining projection-resolution
work is precisely the global harmonic-pair sector regrouping/projection step
that turns this raw expansion into chosen sector projections on row space. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_sum_eq_three_smul_compatibleSignedThreeProjectionAverageLinear
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ row : Fin 3, next row ∈ remainingRows row)
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    (∑ a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next),
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
        G P Q (linearThreeRowParams p q d next) a f) =
      (3 : Rat) •
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f := by
  classical
  change
    (∑ a : Sigma fun row : Fin 3 =>
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
        G P Q (linearThreeRowParams p q d next) a f) =
      (3 : Rat) •
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f
  rw [Fintype.sum_sigma]
  simpa [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject] using
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_threeRow_sum_eq_three_smul_compatibleSignedThreeProjectionAverageLinear
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext f

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan_le_harmonicPairSectorOfIndex_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan
        G P Q (linearThreeRowParams p q d next) row a ≤
      compatibleHarmonicPairSectorOfIndex (linearThreeRowParams p q d next)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q
          ((linearThreeRowParams p q d next).aSize row a.1.1)
          a.1.1 a.2) := by
  classical
  refine Submodule.span_le.mpr ?_
  intro v hv
  have hv' :
      v =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row a.1.1 a.2 := by
    simpa [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan]
      using hv
  rw [hv']
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams_fin
      (G := G) (P := P) (Q := Q)
      p q d next hp hCardP hCardQ row a.1 a.2

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_harmonicPairSectorOfIndex_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row)
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a f ∈
      compatibleHarmonicPairSectorOfIndex (linearThreeRowParams p q d next)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q
          ((linearThreeRowParams p q d next).aSize row a.1.1)
          a.1.1 a.2) :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan_le_harmonicPairSectorOfIndex_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next row
    hp hCardP hCardQ a
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_blockSpan
      (G := G) (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next) (row := row) (a := a) f)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_finiteMeanZero_of_nonScalar_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row)
    (hNonScalar :
      harmonicPairSectorIndexNonScalar (P := P) (Q := Q)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q
          ((linearThreeRowParams p q d next).aSize row a.1.1)
          a.1.1 a.2))
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    finiteMeanZero
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
        G P Q (linearThreeRowParams p q d next) row a f) :=
  linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
    (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q
      ((linearThreeRowParams p q d next).aSize row a.1.1)
      a.1.1 a.2)
    hNonScalar
    (f :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
      G P Q (linearThreeRowParams p q d next) row a f)
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_harmonicPairSectorOfIndex_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next row
      hp hCardP hCardQ a f)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_mem_harmonicPairSectorOfIndex_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
        G P Q (linearThreeRowParams p q d next) a f ∈
      compatibleHarmonicPairSectorOfIndex (linearThreeRowParams p q d next)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) a) := by
  classical
  simpa [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject,
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel] using
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_harmonicPairSectorOfIndex_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next a.1
      hp hCardP hCardQ a.2 f

/-- Degree-bucket version of the raw all-row fine-projector membership.  This
is the formal "fine block belongs to its `(ell,m)` bucket" statement. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_mem_degreeSector_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
        G P Q (linearThreeRowParams p q d next) a f ∈
      compatibleHarmonicPairDegreeSector
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
          G P Q (linearThreeRowParams p q d next) a) := by
  classical
  let θ := linearThreeRowParams p q d next
  let label :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
      G P Q θ a
  have hmem :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
          G P Q θ a f ∈
        compatibleHarmonicPairSectorOfIndex θ label := by
    simpa [θ, label] using
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_mem_harmonicPairSectorOfIndex_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next
        hp hCardP hCardQ a f
  have hdeg :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
          G P Q θ a = (label.1, label.2.1) := by
    rfl
  rw [hdeg]
  exact
    compatibleHarmonicPairSectorOfIndex_le_degreeSector
      (P := P) (Q := Q) θ label hmem

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_finiteMeanZero_of_nonScalar_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hNonScalar :
      harmonicPairSectorIndexNonScalar (P := P) (Q := Q)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) a))
    (f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    finiteMeanZero
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
        G P Q (linearThreeRowParams p q d next) a f) := by
  classical
  simpa [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject,
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel] using
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_finiteMeanZero_of_nonScalar_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next a.1
      hp hCardP hCardQ hnext a.2 hNonScalar f

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_orthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineIndex
        G P Q (linearThreeRowParams p q d next) row)
    (hab : a ≠ b)
    (f g : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q (linearThreeRowParams p q d next) row a f)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject
          G P Q (linearThreeRowParams p q d next) row b g) = 0 := by
  classical
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockSpan_orthogonal_of_sigma_ne_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next row
      hp hCardP hCardQ hnext a b hab
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_blockSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) (row := row) (a := a) f)
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_mem_blockSpan
        (G := G) (P := P) (Q := Q)
        (θ := linearThreeRowParams p q d next) (row := row) (a := b) g)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_orthogonal_of_same_row_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hrow : a.1 = b.1)
    (hab : a ≠ b)
    (f g : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
          G P Q (linearThreeRowParams p q d next) a f)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
          G P Q (linearThreeRowParams p q d next) b g) = 0 := by
  classical
  cases a with
  | mk row sigma =>
    cases b with
    | mk row' sigma' =>
      dsimp at hrow
      subst row'
      have hsigma : sigma ≠ sigma' := by
        intro hsigma
        apply hab
        cases hsigma
        rfl
      simpa [
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject,
        linearThreeRowParams] using
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleFixedRowProductFineBlockProject_orthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q)
          p q d next row hp hCardP hCardQ (hnext row)
          sigma sigma' hsigma f g

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_orthogonal_of_same_row_label_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hrow : a.1 = b.1)
    (hlabel :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) a ≠
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (linearThreeRowParams p q d next) b)
    (f g : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
          G P Q (linearThreeRowParams p q d next) a f)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
          G P Q (linearThreeRowParams p q d next) b g) = 0 := by
  classical
  have hab : a ≠ b := by
    intro h
    exact hlabel (by rw [h])
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_orthogonal_of_same_row_ne_linearThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q d next hp hCardP hCardQ hnext a b hrow hab f g

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_orthogonal_of_same_row_degree_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (linearThreeRowParams p q d next))
    (hrow : a.1 = b.1)
    (hdegree :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
          G P Q (linearThreeRowParams p q d next) a ≠
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeLabel
          G P Q (linearThreeRowParams p q d next) b)
    (f g : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
          G P Q (linearThreeRowParams p q d next) a f)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject
          G P Q (linearThreeRowParams p q d next) b g) = 0 := by
  classical
  have hab : a ≠ b := by
    intro h
    exact hdegree (by rw [h])
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineProject_orthogonal_of_same_row_ne_linearThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q d next hp hCardP hCardQ hnext a b hrow hab f g


end SignedAllocationState

end KTV.Johnson
