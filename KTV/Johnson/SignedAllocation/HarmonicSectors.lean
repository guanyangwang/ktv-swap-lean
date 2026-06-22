import KTV.Johnson.SignedAllocation.HarmonicSectors.Spectral

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- Section 5.3/5.4 harmonic-sector non-scalar spectral input in a sharper form than a Rayleigh
certificate: for each non-scalar fine sector it supplies only the mean-zero
sector Parseval decomposition.  The eigenvalue bound is then the coefficient
matrix theorem already proved in Section 5.3/5.4 harmonic-sector. -/
structure NonScalarHarmonicSpectralData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) where
  Index : HarmonicPairSectorIndex P Q → Type*
  index_fintype : ∀ idx : HarmonicPairSectorIndex P Q, Fintype (Index idx)
  decomposition :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexNonScalar idx →
        CompatibleHarmonicPairSectorMeanZeroSpectralDecomposition
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
          (fun f =>
            compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
          idx (Index idx)

/-- Section 5.3/5.4 harmonic-sector non-scalar input reduced to coefficient-space Parseval data.  For
each non-scalar fine harmonic pair, the supplied spectral vectors live in the
finite active-count coefficient space; the function-space eigenvectors are
constructed by the sector-combination map and the already proved intertwining
identity. -/
structure NonScalarHarmonicCoefficientSpectralData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) where
  Index : HarmonicPairSectorIndex P Q → Type*
  index_fintype : ∀ idx : HarmonicPairSectorIndex P Q, Fintype (Index idx)
  decomposition :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexNonScalar idx →
        CompatibleHarmonicPairSectorCoefficientSpectralDecomposition
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
          idx (Index idx)

/-- Section 5.3/5.4 harmonic-sector non-scalar input in the most primitive coefficient-space form used
here: orthogonal expansions by active-count coefficient eigenvectors.  The
Parseval identities needed downstream are derived from this data. -/
structure NonScalarHarmonicCoefficientOrthogonalSpectralData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) where
  Index : HarmonicPairSectorIndex P Q → Type*
  index_fintype : ∀ idx : HarmonicPairSectorIndex P Q, Fintype (Index idx)
  decomposition :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexNonScalar idx →
        CompatibleHarmonicPairSectorCoefficientOrthogonalSpectralDecomposition
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
          idx (Index idx)

noncomputable def NonScalarHarmonicCoefficientOrthogonalSpectralData.toCoefficientSpectralData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (S : NonScalarHarmonicCoefficientOrthogonalSpectralData
      (P := P) (Q := Q) p q d next) :
    NonScalarHarmonicCoefficientSpectralData (P := P) (Q := Q) p q d next where
  Index := S.Index
  index_fintype := S.index_fintype
  decomposition := by
    intro idx hidx
    letI : Fintype (S.Index idx) := S.index_fintype idx
    exact
      CompatibleHarmonicPairSectorCoefficientOrthogonalSpectralDecomposition.toCoefficientSpectralDecomposition
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (S.decomposition idx hidx)
        (linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
          (P := P) (Q := Q) p q d next idx.2.2.1 idx.2.2.2
          hp hCardP hCardQ hnext)
        (by simpa [linearThreeRowParams] using hCardP)
        (by simpa [linearThreeRowParams] using hCardQ)

noncomputable def NonScalarHarmonicCoefficientSpectralData.toSpectralData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (S : NonScalarHarmonicCoefficientSpectralData
      (P := P) (Q := Q) p q d next) :
    NonScalarHarmonicSpectralData (P := P) (Q := Q) p q d next where
  Index := S.Index
  index_fintype := S.index_fintype
  decomposition := by
    intro idx hidx
    letI : Fintype (S.Index idx) := S.index_fintype idx
    exact
      CompatibleHarmonicPairSectorCoefficientSpectralDecomposition.toMeanZeroSpectralDecomposition
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (S.decomposition idx hidx)
        (linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
          (P := P) (Q := Q) p q d next idx.2.2.1 idx.2.2.2
          hp hCardP hCardQ hnext)
        (by simpa [linearThreeRowParams] using hCardP)
        (by simpa [linearThreeRowParams] using hCardQ)

noncomputable def NonScalarHarmonicSpectralData.toRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (S : NonScalarHarmonicSpectralData
      (P := P) (Q := Q) p q d next) :
    NonScalarHarmonicRayleighData (P := P) (Q := Q) p q d next where
  rayleigh_upper := by
    intro idx hidx f hf0 hfmem
    letI : Fintype (S.Index idx) := S.index_fintype idx
    exact
      compatibleHarmonicPairSectorRayleighUpper_of_meanZeroSpectralDecomposition
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (fun f =>
          compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
        (idx := idx)
        (bound := (2 : Rat) / 3)
        (S.decomposition idx hidx)
        (by
          intro μ g hg0 hgmem hgne hEig
          exact
            linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_nonScalar
              (P := P) (Q := Q) p q d next
              hp hCardP hCardQ hnext
              idx hidx μ g hgmem hgne hEig)
        f hf0 hfmem

noncomputable def NonScalarHarmonicCoefficientOrthogonalSpectralData.toSpectralData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (S : NonScalarHarmonicCoefficientOrthogonalSpectralData
      (P := P) (Q := Q) p q d next) :
    NonScalarHarmonicSpectralData (P := P) (Q := Q) p q d next :=
  NonScalarHarmonicCoefficientSpectralData.toSpectralData
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    (NonScalarHarmonicCoefficientOrthogonalSpectralData.toCoefficientSpectralData
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext S)

theorem eigenvalueUpperOnMeanZero_of_compatibleHarmonicPairSectorProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat))
    {bound : Rat}
    (R : CompatibleHarmonicPairSectorProjectionResolution (P := P) (Q := Q) θ T)
    (hSector : compatibleHarmonicPairSectorEigenUpper
      (P := P) (Q := Q) θ T bound) :
    EigenvalueUpperOnMeanZero
      (Ω := CompatibleSignedAllocationState P Q θ) (fun f => T f) bound := by
  intro μ f _hf0 hfnz hEig
  classical
  let D := R.decomposition
  have hExists :
      ∃ idx ∈ D.finiteSupport f, D.project idx f ≠ 0 := by
    by_contra hnone
    have hAll :
        ∀ idx ∈ D.finiteSupport f, D.project idx f = 0 := by
      intro idx hidx
      by_contra hne
      exact hnone ⟨idx, hidx, hne⟩
    have hSumZero :
        (∑ idx ∈ D.finiteSupport f, D.project idx f) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      exact hAll idx hidx
    have hfzero : f = 0 := by
      rw [← D.decomposes f, hSumZero]
    exact hfnz hfzero
  rcases hExists with ⟨idx, hidx, hproj_ne⟩
  have hProjEig :
      T (D.project idx f) = (fun x => μ * D.project idx f x) := by
    change T f = (fun x => μ * f x) at hEig
    calc
      T (D.project idx f) = D.project idx (T f) := by
        rw [← R.project_commutes idx f]
      _ = D.project idx (fun x => μ * f x) := by
        rw [hEig]
      _ = μ • D.project idx f := by
        change D.project idx (μ • f) = μ • D.project idx f
        exact (D.project idx).map_smul μ f
      _ = (fun x => μ * D.project idx f x) := rfl
  exact hSector idx μ (D.project idx f) (D.project_mem idx f) hproj_ne hProjEig

/-- Mean-zero spectral reduction with the scalar/constant sector removed.
This is the Section 5.3/5.4 harmonic-sector endpoint needed when the `(0,0)` harmonic sector is
known to be exactly the constant direction: every mean-zero function has zero
projection onto scalar sectors, so the eigenvalue bound is only needed on
non-scalar sectors. -/
theorem eigenvalueUpperOnMeanZero_of_compatibleHarmonicPairSectorProjectionResolution_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat))
    {bound : Rat}
    (R : CompatibleHarmonicPairSectorProjectionResolution (P := P) (Q := Q) θ T)
    (hScalarMeanZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexScalar idx →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → R.decomposition.project idx f = 0)
    (hNonScalar :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexNonScalar idx →
          ∀ μ : Rat,
            ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
              f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
                f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound) :
    EigenvalueUpperOnMeanZero
      (Ω := CompatibleSignedAllocationState P Q θ) (fun f => T f) bound := by
  intro μ f hf0 hfnz hEig
  classical
  let D := R.decomposition
  have hExists :
      ∃ idx : HarmonicPairSectorIndex P Q,
        idx ∈ D.finiteSupport f ∧
          D.project idx f ≠ 0 ∧ harmonicPairSectorIndexNonScalar idx := by
    by_contra hnone
    have hAll :
        ∀ idx ∈ D.finiteSupport f, D.project idx f = 0 := by
      intro idx hidx
      rcases harmonicPairSectorIndex_scalar_or_nonScalar
          (P := P) (Q := Q) idx with hidxScalar | hidxNonScalar
      · exact hScalarMeanZero idx hidxScalar f hf0
      · by_contra hproj_ne
        exact hnone ⟨idx, hidx, hproj_ne, hidxNonScalar⟩
    have hSumZero :
        (∑ idx ∈ D.finiteSupport f, D.project idx f) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      exact hAll idx hidx
    have hfzero : f = 0 := by
      rw [← D.decomposes f, hSumZero]
    exact hfnz hfzero
  rcases hExists with ⟨idx, hidx, hproj_ne, hidxNonScalar⟩
  have hProjEig :
      T (D.project idx f) = (fun x => μ * D.project idx f x) := by
    change T f = (fun x => μ * f x) at hEig
    calc
      T (D.project idx f) = D.project idx (T f) := by
        rw [← R.project_commutes idx f]
      _ = D.project idx (fun x => μ * f x) := by
        rw [hEig]
      _ = μ • D.project idx f := by
        change D.project idx (μ • f) = μ • D.project idx f
        exact (D.project idx).map_smul μ f
      _ = (fun x => μ * D.project idx f x) := rfl
  exact hNonScalar idx hidxNonScalar μ (D.project idx f)
    (D.project_mem idx f) hproj_ne hProjEig

/-- Mean-zero spectral reduction through a sector projection resolution.  This
is the version matching Section 8 of the manuscript: the scalar/count sector is
allowed to contain constants, but the projected component of a mean-zero
eigenfunction is again mean-zero, so the Section 5.2 scalar-count mean-zero scalar-sector
bound applies there. -/
theorem eigenvalueUpperOnMeanZero_of_compatibleHarmonicPairSectorProjectionResolution_sectorMeanZero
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
      ∀ idx : HarmonicPairSectorIndex P Q,
        ∀ μ : Rat,
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f →
              f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
                f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound) :
    EigenvalueUpperOnMeanZero
      (Ω := CompatibleSignedAllocationState P Q θ) (fun f => T f) bound := by
  intro μ f hf0 hfnz hEig
  classical
  let D := R.decomposition
  have hExists :
      ∃ idx ∈ D.finiteSupport f, D.project idx f ≠ 0 := by
    by_contra hnone
    have hAll :
        ∀ idx ∈ D.finiteSupport f, D.project idx f = 0 := by
      intro idx hidx
      by_contra hne
      exact hnone ⟨idx, hidx, hne⟩
    have hSumZero :
        (∑ idx ∈ D.finiteSupport f, D.project idx f) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      exact hAll idx hidx
    have hfzero : f = 0 := by
      rw [← D.decomposes f, hSumZero]
    exact hfnz hfzero
  rcases hExists with ⟨idx, _hidx, hproj_ne⟩
  have hProjEig :
      T (D.project idx f) = (fun x => μ * D.project idx f x) := by
    change T f = (fun x => μ * f x) at hEig
    calc
      T (D.project idx f) = D.project idx (T f) := by
        rw [← R.project_commutes idx f]
      _ = D.project idx (fun x => μ * f x) := by
        rw [hEig]
      _ = μ • D.project idx f := by
        change D.project idx (μ • f) = μ • D.project idx f
        exact (D.project idx).map_smul μ f
      _ = (fun x => μ * D.project idx f x) := rfl
  exact hSector idx μ (D.project idx f)
    (hProjectMeanZero idx f hf0)
    (D.project_mem idx f) hproj_ne hProjEig

theorem compatibleSignedThreeProjection_gap_ge_one_third_of_harmonicPairSectorResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (R : CompatibleHarmonicPairSectorProjectionResolution (P := P) (Q := Q) θ
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ))
    (hSector :
      compatibleHarmonicPairSectorEigenUpper (P := P) (Q := Q) θ
        (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
        ((2 : Rat) / 3)) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q θ)
      (fun f => compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ f)
      ((1 : Rat) / 3) :=
  spectralGapCertificate_of_eigenvalueUpper
    (Ω := CompatibleSignedAllocationState P Q θ)
    (T := fun f => compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ f)
    (bound := (2 : Rat) / 3)
    (gap := (1 : Rat) / 3)
    (by norm_num)
    (eigenvalueUpperOnMeanZero_of_compatibleHarmonicPairSectorProjectionResolution
      (P := P) (Q := Q) θ
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
      R hSector)

theorem compatibleSignedThreeProjection_gap_ge_one_third_of_harmonicPairSectorResolution_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (R : CompatibleHarmonicPairSectorProjectionResolution (P := P) (Q := Q) θ
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ))
    (hScalarMeanZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexScalar idx →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → R.decomposition.project idx f = 0)
    (hNonScalar :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexNonScalar idx →
          ∀ lambdaK : Rat,
            ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
              f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
                f ≠ 0 →
                  compatibleSignedThreeProjectionAverageLinear θ f =
                    (fun x => lambdaK * f x) →
                    lambdaK ≤ (2 : Rat) / 3) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q θ)
      (fun f => compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ f)
      ((1 : Rat) / 3) :=
  spectralGapCertificate_of_eigenvalueUpper
    (Ω := CompatibleSignedAllocationState P Q θ)
    (T := fun f => compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ f)
    (bound := (2 : Rat) / 3)
    (gap := (1 : Rat) / 3)
    (by norm_num)
    (eigenvalueUpperOnMeanZero_of_compatibleHarmonicPairSectorProjectionResolution_nonScalar
      (P := P) (Q := Q) θ
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
      R hScalarMeanZero hNonScalar)

theorem compatibleSignedThreeProjection_gap_ge_one_third_of_harmonicPairSectorResolution_sectorMeanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (R : CompatibleHarmonicPairSectorProjectionResolution (P := P) (Q := Q) θ
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ))
    (hProjectMeanZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (R.decomposition.project idx f))
    (hSector :
      ∀ idx : HarmonicPairSectorIndex P Q,
        ∀ lambdaK : Rat,
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f →
              f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
                f ≠ 0 →
                  compatibleSignedThreeProjectionAverageLinear θ f =
                    (fun x => lambdaK * f x) →
                    lambdaK ≤ (2 : Rat) / 3) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q θ)
      (fun f => compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ f)
      ((1 : Rat) / 3) :=
  spectralGapCertificate_of_eigenvalueUpper
    (Ω := CompatibleSignedAllocationState P Q θ)
    (T := fun f => compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ f)
    (bound := (2 : Rat) / 3)
    (gap := (1 : Rat) / 3)
    (by norm_num)
    (eigenvalueUpperOnMeanZero_of_compatibleHarmonicPairSectorProjectionResolution_sectorMeanZero
      (P := P) (Q := Q) θ
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
      R hProjectMeanZero hSector)

theorem linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_scalarMeanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : CompatibleHarmonicPairSectorProjectionDecomposition
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarMeanZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexScalar idx →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f → D.project idx f = 0) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) := by
  let R :=
    linearThreeRowParams_compatibleProjectionResolution_of_decomposition
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D
  exact
    compatibleSignedThreeProjection_gap_ge_one_third_of_harmonicPairSectorResolution_nonScalar
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      R
      (by
        intro idx hidxScalar f hf0
        change D.project idx f = 0
        exact hScalarMeanZero idx hidxScalar f hf0)
      (linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_nonScalar
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext)

/-- Final three-row theorem with the manuscript's scalar-sector interface.
projection-resolution supplies the compatible sector projection decomposition and the fact
that its sector projections preserve mean-zero.  Section 5.2 scalar-count supplies the
mean-zero eigenvalue bound on scalar/count sectors.  Non-scalar sectors are
controlled by the Section 5.3/5.4 harmonic-sector coefficient-matrix argument. -/
theorem linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_scalarSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : CompatibleHarmonicPairSectorProjectionDecomposition
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hProjectMeanZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f → finiteMeanZero (D.project idx f))
    (hScalar :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexScalar idx →
          ∀ lambdaK : Rat,
            ∀ f : CompatibleSignedAllocationState P Q
                (linearThreeRowParams p q d next) → Rat,
              finiteMeanZero f →
                f ∈ compatibleHarmonicPairSectorOfIndex
                  (linearThreeRowParams p q d next) idx →
                  f ≠ 0 →
                    compatibleSignedThreeProjectionAverageLinear
                        (linearThreeRowParams p q d next) f =
                      (fun x => lambdaK * f x) →
                      lambdaK ≤ (2 : Rat) / 3) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) := by
  let R :=
    linearThreeRowParams_compatibleProjectionResolution_of_decomposition
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D
  refine
    compatibleSignedThreeProjection_gap_ge_one_third_of_harmonicPairSectorResolution_sectorMeanZero
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      R ?_ ?_
  · intro idx f hf0
    change finiteMeanZero (D.project idx f)
    exact hProjectMeanZero idx f hf0
  · intro idx lambdaK f hf0 hf hfnz hEig
    rcases harmonicPairSectorIndex_scalar_or_nonScalar (P := P) (Q := Q) idx with
      hidxScalar | hidxNonScalar
    · exact hScalar idx hidxScalar lambdaK f hf0 hf hfnz hEig
    · exact
        linearThreeRowParams_compatibleHarmonicPairSectorEigenUpper_nonScalar
          (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
          idx hidxNonScalar lambdaK f hf hfnz hEig

/-- Packaged three-projection gap theorem: after projection-resolution supplies the
projection data and Section 5.2 scalar-count supplies the scalar/count-sector mean-zero
eigenvalue bound, the non-scalar coefficient-matrix argument closes Section 5.3/5.4 harmonic-sector.
-/
theorem linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_scalarCountSector_projectionResolution_data
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_scalarSector
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    PR.decomposition PR.project_mean_zero SC.scalar_eigen_upper

/-- Three-projection gap theorem with Section 5.2 scalar-count closed by the proved
shifted-hypergeometric CDF inequalities.  The remaining input is only the
projection-resolution compatible projection package. -/
theorem linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_shiftedHypergeomCdfInequalities_projectionResolution_data
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_scalarCountSector_projectionResolution_data
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext PR
    (ScalarCountSectorEigenData.of_shiftedHypergeomCdfInequalities_all
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext)

theorem linearThreeRowParams_rowSpaceProjectionResolution_project_commutes_on_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (RPR : RowSpaceChosenSectorProjectionResolutionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ∀ a : RPR.Index,
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        f ∈ compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          RPR.project a
              (compatibleSignedThreeProjectionAverageLinear
                (P := P) (Q := Q) (linearThreeRowParams p q d next) f) =
            compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) (linearThreeRowParams p q d next)
              (RPR.project a f) := by
  classical
  letI : Fintype RPR.Index := RPR.index_fintype
  let θ := linearThreeRowParams p q d next
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  intro a f hfRow
  have hPreserve :
      ∀ b : RPR.Index,
        ∀ f' : CompatibleSignedAllocationState P Q θ → Rat,
          f' ∈ compatibleHarmonicPairSectorOfIndex θ (RPR.label b) →
            T f' ∈ compatibleHarmonicPairSectorOfIndex θ (RPR.label b) := by
    intro b f' hf'
    exact
      linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
        (P := P) (Q := Q) p q d next
        (RPR.label b).2.2.1 (RPR.label b).2.2.2
        hp hCardP hCardQ hnext f' hf'
  change RPR.project a (T f) = T (RPR.project a f)
  calc
    RPR.project a (T f)
        = RPR.project a (T (∑ b : RPR.Index, RPR.project b f)) := by
          rw [RPR.decomposes_on_rowSpace f hfRow]
    _ = RPR.project a (∑ b : RPR.Index, T (RPR.project b f)) := by
          rw [map_sum]
    _ = ∑ b : RPR.Index, RPR.project a (T (RPR.project b f)) := by
          rw [map_sum]
    _ = RPR.project a (T (RPR.project a f)) := by
          apply Finset.sum_eq_single a
          · intro b _ hba
            exact RPR.project_zero_on_other a b (fun hab => hba hab.symm)
              (T (RPR.project b f))
              (hPreserve b (RPR.project b f) (RPR.project_mem b f))
          · intro hnot
            exact (hnot (Finset.mem_univ a)).elim
    _ = T (RPR.project a f) := by
          exact RPR.project_id_on_sector a (T (RPR.project a f))
            (hPreserve a (RPR.project a f) (RPR.project_mem a f))

/-- The row-space projection-resolution package, viewed as the lower-level
fine-resolution interface.  The sector labels are unchanged; this bridge only
forgets the chosen-sector injectivity/zero-on-other data after using it to prove
commutation on the compatible row space. -/
noncomputable def linearThreeRowParams_rowSpaceFineResolution_of_rowSpaceProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (RPR : RowSpaceChosenSectorProjectionResolutionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    letI : Fintype RPR.Index := RPR.index_fintype
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι := RPR.Index)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) := by
  classical
  letI : Fintype RPR.Index := RPR.index_fintype
  let θ := linearThreeRowParams p q d next
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  refine
    { sector := fun a => compatibleHarmonicPairSectorOfIndex θ (RPR.label a)
      project := RPR.project
      decomposes_on := ?_
      project_mem := ?_
      project_commutes_on := ?_ }
  · intro f hf
    exact RPR.decomposes_on_rowSpace f hf
  · intro a f
    exact RPR.project_mem a f
  · intro a f hf
    exact
      linearThreeRowParams_rowSpaceProjectionResolution_project_commutes_on_rowSpace
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext RPR a f hf

noncomputable def ProjectionResolutionLinearThreeRowRowSpaceFineResolutionData.ofRowSpaceProjectionResolution
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (RPR : RowSpaceChosenSectorProjectionResolutionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (J71 : SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowRowSpaceFineResolutionData
      (P := P) (Q := Q) p q d next where
  Index := RPR.Index
  index_fintype := RPR.index_fintype
  label := RPR.label
  rowResolution :=
    linearThreeRowParams_rowSpaceFineResolution_of_rowSpaceProjectionResolution
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext RPR
  sector_le := by
    intro a
    exact le_rfl
  project_mean_zero := by
    intro a f hf0
    exact RPR.project_mean_zero a f hf0
  johnson := J71

noncomputable def
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofCompatibleFineInvariant
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (PR : ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (J71 : SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next where
  Index := PR.Index
  index_fintype := PR.index_fintype
  label := PR.label
  invariantResolution :=
    ProjectionResolutionCompatibleFineInvariantProjectionData.toRowSpaceFineInvariantResolution
      (P := P) (Q := Q) PR
  sector_le := by
    intro a
    exact PR.fineSector_le_label a
  project_mean_zero := by
    intro a f hf0
    exact PR.project_mean_zero a f hf0
  johnson := J71

/-- Orthogonal-basis form of the row-space fine-invariant projection-resolution package.
The generic orthogonal projection construction supplies the fine sectors and
projector laws; the only extra inputs are mean-zero preservation of the
projectors and invariance of each one-dimensional fine block under the
three-projection operator. -/
noncomputable def
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofOrthogonalBasis
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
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
    (J71 : SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next :=
  ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofCompatibleFineInvariant
    (P := P) (Q := Q) p q d next
    (ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData
      (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next)
      B hProjectMeanZero hPreserve)
    J71

/-- Orthogonal-eigenbasis form of the row-space fine-invariant projection-resolution
package.  Invariance of each fine block is derived from the eigenvector
formula for the three-projection operator; non-scalar projector mean-zero is
proved from sector membership, leaving only the scalar projector mean-zero
classification as input. -/
noncomputable def
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofOrthogonalEigenbasisScalarProject
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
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
    (J71 : SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next :=
  ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofCompatibleFineInvariant
    (P := P) (Q := Q) p q d next
    (ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext
      B hScalarProject eigenvalue hEigen)
    J71

/-- Orthogonal-eigenbasis package where the scalar mean-zero input is reduced
to the usual scalar-block classification: each scalar fine block either
contains the constant vector or has mean-zero basis vector. -/
noncomputable def
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofOrthogonalEigenbasisScalarOneOrVecMeanZero
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarOneOrMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          ((fun _ : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) => (1 : Rat)) ∈
              B.decomposition.vectorSubmodule a) ∨
            finiteMeanZero (B.decomposition.vec a))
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
    (J71 : SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next :=
  ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofCompatibleFineInvariant
    (P := P) (Q := Q) p q d next
    (ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarOneOrVecMeanZero_eigen
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext
      B hScalarOneOrMeanZero eigenvalue hEigen)
    J71

/-- Orthogonal-eigenbasis package where the scalar blocks are classified by
the basis vector itself: each scalar fine vector is either constant, hence
spans the constant direction, or has zero finite mean. -/
noncomputable def
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofOrthogonalEigenbasisScalarConstantOrMeanZero
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarConstantOrMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          (∀ x y : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next),
              B.decomposition.vec a x = B.decomposition.vec a y) ∨
            finiteMeanZero (B.decomposition.vec a))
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
    (J71 : SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next :=
  ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofCompatibleFineInvariant
    (P := P) (Q := Q) p q d next
    (ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarConstantOrMeanZero_eigen
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext
      B hScalarConstantOrMeanZero eigenvalue hEigen)
    J71

/-- Orthogonal-eigenbasis package where the scalar-block classification is
expressed by the orthogonal projector on the constant vector: each scalar block
projects the constant vector either to itself or to zero. -/
noncomputable def
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofOrthogonalEigenbasisProjectOneIdOrZero
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hProjectOne :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          B.decomposition.project a
              (fun _ : CompatibleSignedAllocationState P Q
                (linearThreeRowParams p q d next) => (1 : Rat)) =
            (fun _ : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) => (1 : Rat)) ∨
          B.decomposition.project a
              (fun _ : CompatibleSignedAllocationState P Q
                (linearThreeRowParams p q d next) => (1 : Rat)) =
            0)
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
    (J71 : SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next :=
  ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.ofCompatibleFineInvariant
    (P := P) (Q := Q) p q d next
    (ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_projectOneIdOrZero_eigen
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext
      B hProjectOne eigenvalue hEigen)
    J71

theorem linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_degreeRowSpaceFineResolution_data_onRowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (label : ι → HarmonicPairDegreeIndex)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairDegreeSector
            (P := P) (Q := Q) (linearThreeRowParams p q d next) (label a))
    (hProjectMeanZeroOnRow :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          finiteMeanZero f → finiteMeanZero (R.project a f))
    (hDegreeUpper :
      compatibleHarmonicPairDegreeSectorEigenUpperOnMeanZero
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        ((2 : Rat) / 3)) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) := by
  classical
  let θ := linearThreeRowParams p q d next
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  have hEig :
      EigenvalueUpperOnMeanZero
        (Ω := CompatibleSignedAllocationState P Q θ)
        (fun f => T f) ((2 : Rat) / 3) :=
    eigenvalueUpperOnMeanZero_of_rowSpaceFineSectorBounds_sectorMeanZeroOnRowSpace
      (Ω := CompatibleSignedAllocationState P Q θ)
      (ι := ι)
      (T := T)
      (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
      R
      (compatibleSignedThreeProjectionAverageLinear_mem_rowSpace
        (P := P) (Q := Q) θ)
      (by norm_num)
      (by
        intro a f hfRow hf0
        exact hProjectMeanZeroOnRow a f hfRow hf0)
      (by
        intro a lambdaK f hf0 hf hfnz hEigBlock
        exact
          hDegreeUpper (label a) lambdaK f hf0
            (hSector_le a hf) hfnz hEigBlock)
  exact
    spectralGapCertificate_of_eigenvalueUpper
      (Ω := CompatibleSignedAllocationState P Q θ)
      (T := fun f => T f)
      (bound := (2 : Rat) / 3)
      (gap := (1 : Rat) / 3)
      (by norm_num)
      hEig

theorem linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_fullJohnson_degreeRowSpaceFineResolution_autoScalar_onRowSpace
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice, uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hDegreeUpper :
      compatibleHarmonicPairDegreeSectorEigenUpperOnMeanZero
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        ((2 : Rat) / 3)) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) := by
  classical
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
      G P Q (linearThreeRowParams p q d next)
  let Rinv :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hOrth
  let R :=
    FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (ι := {deg : HarmonicPairDegreeIndex // deg ∈ support})
      (T := compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (rowSpace := compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      Rinv
  have hSector_le :
      ∀ a : {deg : HarmonicPairDegreeIndex // deg ∈ support},
        R.sector a ≤
          compatibleHarmonicPairDegreeSector
            (P := P) (Q := Q) (linearThreeRowParams p q d next) a.1 := by
    intro a f hf
    simpa [
      R,
      Rinv,
      FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams,
      rowSpaceInternalInvariantResolution] using hf
  have hProjectMeanZeroOnRow :
      ∀ a : {deg : HarmonicPairDegreeIndex // deg ∈ support},
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          finiteMeanZero f → finiteMeanZero (R.project a f) := by
    have hInv :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_project_mean_zero_on_rowSpace_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext hOrth
    intro a f hfRow hf0
    change finiteMeanZero (Rinv.project a f)
    exact hInv a f hfRow hf0
  exact
    linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_degreeRowSpaceFineResolution_data_onRowSpace
      (P := P) (Q := Q) p q d next
      (fun a : {deg : HarmonicPairDegreeIndex // deg ∈ support} => a.1)
      R hSector_le hProjectMeanZeroOnRow
      hDegreeUpper

theorem fineSectorRowSpace_decomposes_real
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (R : FineSectorRowSpaceProjectionResolution (Ω := Ω) (ι := ι) T rowSpace) :
    ∀ F : Ω → ℝ,
      F ∈ ratSubmoduleRealSpan (Ω := Ω) rowSpace →
        (∑ a : ι, ratLinearMapRealExtension (R.project a) F) = F := by
  classical
  intro F hF
  refine Submodule.span_induction ?base ?zero ?add ?smul hF
  · rintro _ ⟨f, rfl⟩
    have hDec := R.decomposes_on f.1 f.2
    calc
      (∑ a : ι,
          ratLinearMapRealExtension (R.project a)
            (ratFunctionToReal (Ω := Ω) f.1))
          =
        ∑ a : ι, ratFunctionToReal (Ω := Ω) (R.project a f.1) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [ratLinearMapRealExtension_cast]
      _ =
        ratFunctionToReal (Ω := Ω)
          (∑ a : ι, R.project a f.1) := by
            funext x
            simp [ratFunctionToReal]
      _ = ratFunctionToReal (Ω := Ω) f.1 := by
            rw [hDec]
  · simp
  · intro F G _ _ hF hG
    calc
      (∑ a : ι, ratLinearMapRealExtension (R.project a) (F + G))
          =
        ∑ a : ι,
          (ratLinearMapRealExtension (R.project a) F +
            ratLinearMapRealExtension (R.project a) G) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [map_add]
      _ =
        (∑ a : ι, ratLinearMapRealExtension (R.project a) F) +
          ∑ a : ι, ratLinearMapRealExtension (R.project a) G := by
            rw [Finset.sum_add_distrib]
      _ = F + G := by
            rw [hF, hG]
  · intro c F _ hF
    calc
      (∑ a : ι, ratLinearMapRealExtension (R.project a) (c • F))
          =
        ∑ a : ι, c • ratLinearMapRealExtension (R.project a) F := by
            apply Finset.sum_congr rfl
            intro a _
            rw [map_smul]
      _ = c • (∑ a : ι, ratLinearMapRealExtension (R.project a) F) := by
            rw [Finset.smul_sum]
      _ = c • F := by
            rw [hF]

/-- Realification of row-space fine-block commutation. -/
theorem fineSectorRowSpace_project_commutes_real
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (R : FineSectorRowSpaceProjectionResolution (Ω := Ω) (ι := ι) T rowSpace) :
    ∀ a : ι, ∀ F : Ω → ℝ,
      F ∈ ratSubmoduleRealSpan (Ω := Ω) rowSpace →
        ratLinearMapRealExtension (R.project a)
            (ratLinearMapRealExtension T F) =
          ratLinearMapRealExtension T
            (ratLinearMapRealExtension (R.project a) F) := by
  classical
  intro a F hF
  let S := (R.project a).comp T
  let U := T.comp (R.project a)
  have hEq : ∀ f : Ω → Rat, f ∈ rowSpace → S f = U f := by
    intro f hf
    exact R.project_commutes_on a f hf
  have hReal :
      ratLinearMapRealExtension S F = ratLinearMapRealExtension U F :=
    ratLinearMapRealExtension_eq_on_ratSubmoduleRealSpan
      (α := Ω) (β := Ω) S U hEq hF
  calc
    ratLinearMapRealExtension (R.project a) (ratLinearMapRealExtension T F)
        =
      ratLinearMapRealExtension S F := by
        exact
          (congrArg (fun A => A F)
            (ratLinearMapRealExtension_comp (R.project a) T)).symm
    _ = ratLinearMapRealExtension U F := hReal
    _ =
      ratLinearMapRealExtension T (ratLinearMapRealExtension (R.project a) F) := by
        exact
          congrArg (fun A => A F)
            (ratLinearMapRealExtension_comp T (R.project a))

/-- Real sector membership for a fine row-space block whose rational range lies
inside a labelled harmonic-pair sector. -/
theorem fineSectorRowSpace_project_mem_real
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams} {ι : Type*} [Fintype ι]
    {T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat)}
    {rowSpace : Submodule Rat
      (CompatibleSignedAllocationState P Q θ → Rat)}
    (R : FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q θ) (ι := ι) T rowSpace)
    (label : ι → HarmonicPairSectorIndex P Q)
    (hSector_le :
      ∀ a : ι, R.sector a ≤ compatibleHarmonicPairSectorOfIndex θ (label a))
    (a : ι) (F : CompatibleSignedAllocationState P Q θ → ℝ) :
    compatibleHarmonicPairRealSectorOfIndex θ (label a)
      (ratLinearMapRealExtension (R.project a) F) := by
  classical
  let Ωθ := CompatibleSignedAllocationState P Q θ
  let idx := label a
  let L :=
    compatibleActiveSectorCombinationLinear
      (P := P) (Q := Q) θ idx.2.2.1 idx.2.2.2
  let witness :
      (x : Ωθ) →
        ∃ coeff : ActiveSectorIndex θ idx.1 idx.2.1 → Rat,
          R.project a (piSingleRat (Ω := Ωθ) x) = L coeff :=
    fun x =>
      compatibleHarmonicPairSectorOfIndex_mem_active
        (P := P) (Q := Q) θ idx
        (hSector_le a (R.project_mem a (piSingleRat (Ω := Ωθ) x)))
  let basisCoeff :
      Ωθ → ActiveSectorIndex θ idx.1 idx.2.1 → Rat :=
    fun x => Classical.choose (witness x)
  have hbasis :
      ∀ x : Ωθ,
        R.project a (piSingleRat (Ω := Ωθ) x) = L (basisCoeff x) := by
    intro x
    exact Classical.choose_spec (witness x)
  refine
    ⟨∑ x : Ωθ,
        F x •
          ratFunctionToReal
            (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x),
      ?_⟩
  change
    ratLinearMapRealExtension (R.project a) F =
      ratLinearMapRealExtension L
        (∑ x : Ωθ,
          F x •
            ratFunctionToReal
              (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x))
  calc
    ratLinearMapRealExtension (R.project a) F =
        ∑ x : Ωθ,
          F x •
            ratFunctionToReal
              (Ω := Ωθ) (R.project a (piSingleRat (Ω := Ωθ) x)) := by
          exact ratLinearMapRealExtension_eq_sum_basis
            (R.project a) F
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

theorem fineSectorRowSpace_project_mean_zero_real
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (R : FineSectorRowSpaceProjectionResolution (Ω := Ω) (ι := ι) T rowSpace)
    (hProjectMeanZero :
      ∀ a : ι, ∀ f : Ω → Rat,
        finiteMeanZero f → finiteMeanZero (R.project a f))
    (a : ι) (F : Ω → ℝ) (hF : finiteMeanZeroReal F) :
    finiteMeanZeroReal (ratLinearMapRealExtension (R.project a) F) :=
  ratLinearMapRealExtension_preserves_finiteMeanZeroReal_of_preserves_finiteMeanZero
    (Ω := Ω) (R.project a) (hProjectMeanZero a) F hF

theorem fineSectorRowSpace_project_mean_zero_real_onRowSpace
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (R : FineSectorRowSpaceProjectionResolution (Ω := Ω) (ι := ι) T rowSpace)
    (hProjectMeanZeroOnRow :
      ∀ a : ι, ∀ f : Ω → Rat,
        f ∈ rowSpace → finiteMeanZero f → finiteMeanZero (R.project a f))
    (a : ι) (F : Ω → ℝ)
    (hFrow : F ∈ ratSubmoduleRealSpan (Ω := Ω) rowSpace)
    (hF : finiteMeanZeroReal F) :
    finiteMeanZeroReal (ratLinearMapRealExtension (R.project a) F) :=
  ratLinearMapRealExtension_preserves_finiteMeanZeroReal_on_ratSubmoduleRealSpan
    (Ω := Ω) (U := rowSpace) (R.project a)
    (hProjectMeanZeroOnRow a) F hFrow hF

theorem linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_rowSpaceFineResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (linearThreeRowParams p q d next) (label a))
    (hProjectMeanZero :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f → finiteMeanZero (R.project a f))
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
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  let TReal := ratLinearMapRealExtension T
  by_cases hlambda : lambdaK = 0
  · rw [hlambda]
    norm_num
  have hFRow :
      F ∈ compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ := by
    have hTFRow :
        TReal F ∈ compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ := by
      exact compatibleSignedThreeProjectionAverageLinear_real_mem_rowSpace
        (P := P) (Q := Q) θ F
    have hFEq : F = lambdaK⁻¹ • TReal F := by
      funext x
      change F x = lambdaK⁻¹ * TReal F x
      rw [hEig]
      field_simp [hlambda]
    rw [hFEq]
    exact (compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ).smul_mem
      lambdaK⁻¹ hTFRow
  have hDec :
      (∑ a : ι, ratLinearMapRealExtension (R.project a) F) = F := by
    simpa [θ, T] using
      fineSectorRowSpace_decomposes_real
        (Ω := CompatibleSignedAllocationState P Q θ)
        (ι := ι) (T := T)
        (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
        R F hFRow
  have hExists :
      ∃ a : ι, ratLinearMapRealExtension (R.project a) F ≠ 0 := by
    by_contra hnone
    have hAll :
        ∀ a : ι, ratLinearMapRealExtension (R.project a) F = 0 := by
      intro a
      by_contra ha
      exact hnone ⟨a, ha⟩
    have hSumZero :
        (∑ a : ι, ratLinearMapRealExtension (R.project a) F) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hAll a
    have hFzero : F = 0 := by
      rw [← hDec, hSumZero]
    exact hFne hFzero
  rcases hExists with ⟨a, hproj_ne⟩
  have hProjEig :
      TReal (ratLinearMapRealExtension (R.project a) F) =
        (fun x => lambdaK * ratLinearMapRealExtension (R.project a) F x) := by
    calc
      TReal (ratLinearMapRealExtension (R.project a) F) =
          ratLinearMapRealExtension (R.project a) (TReal F) := by
            exact
              (fineSectorRowSpace_project_commutes_real
                (Ω := CompatibleSignedAllocationState P Q θ)
                (ι := ι) (T := T)
                (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
                R a F hFRow).symm
      _ = ratLinearMapRealExtension (R.project a)
            (fun x => lambdaK * F x) := by
            rw [hEig]
      _ = lambdaK • ratLinearMapRealExtension (R.project a) F := by
            change ratLinearMapRealExtension (R.project a) (lambdaK • F) =
              lambdaK • ratLinearMapRealExtension (R.project a) F
            rw [map_smul]
      _ = (fun x => lambdaK *
            ratLinearMapRealExtension (R.project a) F x) := rfl
  rcases harmonicPairSectorIndex_scalar_or_nonScalar
      (P := P) (Q := Q) (label a) with hScalar | hNonScalar
  · exact
      SC.scalar_real_eigen_upper (label a) hScalar lambdaK
        (ratLinearMapRealExtension (R.project a) F)
        (fineSectorRowSpace_project_mean_zero_real
          (Ω := CompatibleSignedAllocationState P Q θ)
          (ι := ι) (T := T)
          (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
          R hProjectMeanZero a F hF0)
        (fineSectorRowSpace_project_mem_real
          (P := P) (Q := Q) (θ := θ) (ι := ι)
          (T := T)
          (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
          R label hSector_le a F)
        hproj_ne
        (by simpa [θ, T, TReal] using hProjEig)
  · rcases
      fineSectorRowSpace_project_mem_real
        (P := P) (Q := Q) (θ := θ) (ι := ι)
        (T := T)
        (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
        R label hSector_le a F with
      ⟨u, hu⟩
    have hu_ne :
        ratLinearMapRealExtension
          (compatibleActiveSectorCombinationLinear
            θ (label a).2.2.1 (label a).2.2.2) u ≠ 0 := by
      rw [← hu]
      exact hproj_ne
    have huEig :
        ratLinearMapRealExtension
            (compatibleSignedThreeProjectionAverageLinear θ)
            (ratLinearMapRealExtension
              (compatibleActiveSectorCombinationLinear
                θ (label a).2.2.1 (label a).2.2.2) u) =
          fun x =>
            lambdaK *
              ratLinearMapRealExtension
                (compatibleActiveSectorCombinationLinear
                  θ (label a).2.2.1 (label a).2.2.2) u x := by
      rw [← hu]
      simpa [θ, T, TReal] using hProjEig
    exact
      linearThreeRowParams_compatibleRealActiveSectorEigenUpper_nonScalar
        (P := P) (Q := Q) p q d next
        (label a).2.2.1 (label a).2.2.2 hNonScalar
        hp hCardP hCardQ hnext
        (lambdaK := lambdaK) (u := u) hu_ne huEig

theorem linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (linearThreeRowParams p q d next) (label a))
    (hProjectMeanZeroOnRow :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          finiteMeanZero f → finiteMeanZero (R.project a f))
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
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  let TReal := ratLinearMapRealExtension T
  by_cases hlambda : lambdaK = 0
  · rw [hlambda]
    norm_num
  have hFRow :
      F ∈ compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ := by
    have hTFRow :
        TReal F ∈ compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ := by
      exact compatibleSignedThreeProjectionAverageLinear_real_mem_rowSpace
        (P := P) (Q := Q) θ F
    have hFEq : F = lambdaK⁻¹ • TReal F := by
      funext x
      change F x = lambdaK⁻¹ * TReal F x
      rw [hEig]
      field_simp [hlambda]
    rw [hFEq]
    exact (compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ).smul_mem
      lambdaK⁻¹ hTFRow
  have hDec :
      (∑ a : ι, ratLinearMapRealExtension (R.project a) F) = F := by
    simpa [θ, T] using
      fineSectorRowSpace_decomposes_real
        (Ω := CompatibleSignedAllocationState P Q θ)
        (ι := ι) (T := T)
        (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
        R F hFRow
  have hExists :
      ∃ a : ι, ratLinearMapRealExtension (R.project a) F ≠ 0 := by
    by_contra hnone
    have hAll :
        ∀ a : ι, ratLinearMapRealExtension (R.project a) F = 0 := by
      intro a
      by_contra ha
      exact hnone ⟨a, ha⟩
    have hSumZero :
        (∑ a : ι, ratLinearMapRealExtension (R.project a) F) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hAll a
    have hFzero : F = 0 := by
      rw [← hDec, hSumZero]
    exact hFne hFzero
  rcases hExists with ⟨a, hproj_ne⟩
  have hProjEig :
      TReal (ratLinearMapRealExtension (R.project a) F) =
        (fun x => lambdaK * ratLinearMapRealExtension (R.project a) F x) := by
    calc
      TReal (ratLinearMapRealExtension (R.project a) F) =
          ratLinearMapRealExtension (R.project a) (TReal F) := by
            exact
              (fineSectorRowSpace_project_commutes_real
                (Ω := CompatibleSignedAllocationState P Q θ)
                (ι := ι) (T := T)
                (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
                R a F hFRow).symm
      _ = ratLinearMapRealExtension (R.project a)
            (fun x => lambdaK * F x) := by
            rw [hEig]
      _ = lambdaK • ratLinearMapRealExtension (R.project a) F := by
            change ratLinearMapRealExtension (R.project a) (lambdaK • F) =
              lambdaK • ratLinearMapRealExtension (R.project a) F
            rw [map_smul]
      _ = (fun x => lambdaK *
            ratLinearMapRealExtension (R.project a) F x) := rfl
  rcases harmonicPairSectorIndex_scalar_or_nonScalar
      (P := P) (Q := Q) (label a) with hScalar | hNonScalar
  · exact
      SC.scalar_real_eigen_upper (label a) hScalar lambdaK
        (ratLinearMapRealExtension (R.project a) F)
        (fineSectorRowSpace_project_mean_zero_real_onRowSpace
          (Ω := CompatibleSignedAllocationState P Q θ)
          (ι := ι) (T := T)
          (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
          R hProjectMeanZeroOnRow a F hFRow hF0)
        (fineSectorRowSpace_project_mem_real
          (P := P) (Q := Q) (θ := θ) (ι := ι)
          (T := T)
          (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
          R label hSector_le a F)
        hproj_ne
        (by simpa [θ, T, TReal] using hProjEig)
  · rcases
      fineSectorRowSpace_project_mem_real
        (P := P) (Q := Q) (θ := θ) (ι := ι)
        (T := T)
        (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
        R label hSector_le a F with
      ⟨u, hu⟩
    have hu_ne :
        ratLinearMapRealExtension
          (compatibleActiveSectorCombinationLinear
            θ (label a).2.2.1 (label a).2.2.2) u ≠ 0 := by
      rw [← hu]
      exact hproj_ne
    have huEig :
        ratLinearMapRealExtension
            (compatibleSignedThreeProjectionAverageLinear θ)
            (ratLinearMapRealExtension
              (compatibleActiveSectorCombinationLinear
                θ (label a).2.2.1 (label a).2.2.2) u) =
          fun x =>
            lambdaK *
              ratLinearMapRealExtension
                (compatibleActiveSectorCombinationLinear
                  θ (label a).2.2.1 (label a).2.2.2) u x := by
      rw [← hu]
      simpa [θ, T, TReal] using hProjEig
    exact
      linearThreeRowParams_compatibleRealActiveSectorEigenUpper_nonScalar
        (P := P) (Q := Q) p q d next
        (label a).2.2.1 (label a).2.2.2 hNonScalar
        hp hCardP hCardQ hnext
        (lambdaK := lambdaK) (u := u) hu_ne huEig

theorem linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_rowSpaceFineResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (linearThreeRowParams p q d next) (label a))
    (hProjectMeanZero :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f → finiteMeanZero (R.project a f))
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
    linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_rowSpaceFineResolution
      (P := P) (Q := Q) (ι := ι)
      p q d next hp hCardP hCardQ hnext
      label R hSector_le hProjectMeanZero SC
      μ F hF0 hFne hEigF
  norm_num at hBound ⊢
  exact hBound

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_rowSpaceFineResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (linearThreeRowParams p q d next) (label a))
    (hProjectMeanZero :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f → finiteMeanZero (R.project a f))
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
    (linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_rowSpaceFineResolution
      (P := P) (Q := Q) (ι := ι)
      p q d next hp hCardP hCardQ hnext
      label R hSector_le hProjectMeanZero SC)

/-- Three-row fixed-margin row-pair heat-bath gap from the row-space
fine-resolution Section 5.3/5.4 harmonic-sector package and the Section 5.2 scalar-sector real
eigenvalue data.  This is the local hypothesis shape used by the all-row
three-row reduction. -/
theorem linearThreeRowParams_signedFixedMarginDistinctRowPairHeatBathOperator_gap_from_scalarCountSectorReal_rowSpaceFineResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (linearThreeRowParams p q d next) (label a))
    (hProjectMeanZero :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f → finiteMeanZero (R.project a f))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := FixedMarginState (signedFixedMarginModel P Q p d))
      (fixedMarginDistinctRowPairHeatBathOperator
        (signedFixedMarginModel P Q p d))
      ((1 : Rat) / 3) :=
  linearThreeRowParams_signedFixedMarginDistinctRowPairHeatBathOperator_gap_from_threeProjectionGap
    (P := P) (Q := Q) p q d next hp hCardP hCardQ
    (linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_rowSpaceFineResolution
      (P := P) (Q := Q) (ι := ι)
      p q d next hp hCardP hCardQ hnext
      label R hSector_le hProjectMeanZero SC)

theorem linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (linearThreeRowParams p q d next) (label a))
    (hProjectMeanZeroOnRow :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          finiteMeanZero f → finiteMeanZero (R.project a f))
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
    linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
      (P := P) (Q := Q) (ι := ι)
      p q d next hp hCardP hCardQ hnext
      label R hSector_le hProjectMeanZeroOnRow SC
      μ F hF0 hFne hEigF
  norm_num at hBound ⊢
  exact hBound

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (linearThreeRowParams p q d next) (label a))
    (hProjectMeanZeroOnRow :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          finiteMeanZero f → finiteMeanZero (R.project a f))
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
    (linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
      (P := P) (Q := Q) (ι := ι)
      p q d next hp hCardP hCardQ hnext
      label R hSector_le hProjectMeanZeroOnRow SC)

/-- Three-row fixed-margin row-pair heat-bath gap from the weaker row-space
fine-resolution interface where projector mean-zero preservation is required
only on the compatible row space. -/
theorem linearThreeRowParams_signedFixedMarginDistinctRowPairHeatBathOperator_gap_from_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (linearThreeRowParams p q d next) (label a))
    (hProjectMeanZeroOnRow :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          finiteMeanZero f → finiteMeanZero (R.project a f))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    OperatorSpectralGapAtLeast
      (Ω := FixedMarginState (signedFixedMarginModel P Q p d))
      (fixedMarginDistinctRowPairHeatBathOperator
        (signedFixedMarginModel P Q p d))
      ((1 : Rat) / 3) :=
  linearThreeRowParams_signedFixedMarginDistinctRowPairHeatBathOperator_gap_from_threeProjectionGap
    (P := P) (Q := Q) p q d next hp hCardP hCardQ
    (linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
      (P := P) (Q := Q) (ι := ι)
      p q d next hp hCardP hCardQ hnext
      label R hSector_le hProjectMeanZeroOnRow SC)

theorem rowSpaceProjectionResolution_decomposes_real
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (RPR : RowSpaceChosenSectorProjectionResolutionCore
      (P := P) (Q := Q) θ) :
  ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
    F ∈ compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ →
        (letI : Fintype RPR.Index := RPR.index_fintype
         ∑ a : RPR.Index, ratLinearMapRealExtension (RPR.project a) F) = F := by
  classical
  letI : Fintype RPR.Index := RPR.index_fintype
  let Ωθ := CompatibleSignedAllocationState P Q θ
  intro F hF
  change F ∈ ratSubmoduleRealSpan
    (Ω := Ωθ) (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) at hF
  refine Submodule.span_induction ?base ?zero ?add ?smul hF
  · rintro _ ⟨f, rfl⟩
    have hDec := RPR.decomposes_on_rowSpace f.1 f.2
    calc
      (∑ a : RPR.Index,
          ratLinearMapRealExtension (RPR.project a)
            (ratFunctionToReal (Ω := Ωθ) f.1))
          =
        ∑ a : RPR.Index,
          ratFunctionToReal (Ω := Ωθ) (RPR.project a f.1) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [ratLinearMapRealExtension_cast]
      _ =
        ratFunctionToReal (Ω := Ωθ)
          (∑ a : RPR.Index, RPR.project a f.1) := by
            funext x
            simp [ratFunctionToReal]
      _ = ratFunctionToReal (Ω := Ωθ) f.1 := by
            rw [hDec]
  · simp
  · intro F G _ _ hF hG
    calc
      (∑ a : RPR.Index,
          ratLinearMapRealExtension (RPR.project a) (F + G))
          =
        ∑ a : RPR.Index,
          (ratLinearMapRealExtension (RPR.project a) F +
            ratLinearMapRealExtension (RPR.project a) G) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [map_add]
      _ =
        (∑ a : RPR.Index, ratLinearMapRealExtension (RPR.project a) F) +
          ∑ a : RPR.Index, ratLinearMapRealExtension (RPR.project a) G := by
            rw [Finset.sum_add_distrib]
      _ = F + G := by
            rw [hF, hG]
  · intro c F _ hF
    calc
      (∑ a : RPR.Index,
          ratLinearMapRealExtension (RPR.project a) (c • F))
          =
        ∑ a : RPR.Index,
          c • ratLinearMapRealExtension (RPR.project a) F := by
            apply Finset.sum_congr rfl
            intro a _
            rw [map_smul]
      _ = c • (∑ a : RPR.Index,
          ratLinearMapRealExtension (RPR.project a) F) := by
            rw [Finset.smul_sum]
      _ = c • F := by
            rw [hF]

theorem rowSpaceProjectionResolution_project_commutes_real
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (RPR : RowSpaceChosenSectorProjectionResolutionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ∀ a : RPR.Index,
      ∀ F : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → ℝ,
        F ∈ compatibleRowSpaceRealSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          ratLinearMapRealExtension (RPR.project a)
              (ratLinearMapRealExtension
                (compatibleSignedThreeProjectionAverageLinear
                  (P := P) (Q := Q) (linearThreeRowParams p q d next)) F) =
            ratLinearMapRealExtension
              (compatibleSignedThreeProjectionAverageLinear
                (P := P) (Q := Q) (linearThreeRowParams p q d next))
              (ratLinearMapRealExtension (RPR.project a) F) := by
  classical
  letI : Fintype RPR.Index := RPR.index_fintype
  let θ := linearThreeRowParams p q d next
  let Ωθ := CompatibleSignedAllocationState P Q θ
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  intro a F hF
  change F ∈ ratSubmoduleRealSpan
    (Ω := Ωθ) (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) at hF
  refine Submodule.span_induction ?base ?zero ?add ?smul hF
  · rintro _ ⟨f, rfl⟩
    have hComm :=
      linearThreeRowParams_rowSpaceProjectionResolution_project_commutes_on_rowSpace
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
        RPR a f.1 f.2
    calc
      ratLinearMapRealExtension (RPR.project a)
          (ratLinearMapRealExtension T
            (ratFunctionToReal (Ω := Ωθ) f.1))
          =
        ratLinearMapRealExtension (RPR.project a)
          (ratFunctionToReal (Ω := Ωθ) (T f.1)) := by
            rw [ratLinearMapRealExtension_cast]
      _ =
        ratFunctionToReal (Ω := Ωθ) (RPR.project a (T f.1)) := by
            rw [ratLinearMapRealExtension_cast]
      _ =
        ratFunctionToReal (Ω := Ωθ) (T (RPR.project a f.1)) := by
            rw [hComm]
      _ =
        ratLinearMapRealExtension T
          (ratFunctionToReal (Ω := Ωθ) (RPR.project a f.1)) := by
            rw [ratLinearMapRealExtension_cast]
      _ =
        ratLinearMapRealExtension T
          (ratLinearMapRealExtension (RPR.project a)
            (ratFunctionToReal (Ω := Ωθ) f.1)) := by
            exact congrArg (ratLinearMapRealExtension T)
              (ratLinearMapRealExtension_cast (RPR.project a) f.1).symm
  · simp
  · intro F G _ _ hF hG
    rw [map_add, map_add, map_add, map_add, hF, hG]
  · intro c F _ hF
    rw [map_smul, map_smul, map_smul, map_smul, hF]

theorem rowSpaceProjectionResolution_project_mem_real
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (RPR : RowSpaceChosenSectorProjectionResolutionCore
      (P := P) (Q := Q) θ)
    (a : RPR.Index)
    (F : CompatibleSignedAllocationState P Q θ → ℝ) :
    compatibleHarmonicPairRealSectorOfIndex θ (RPR.label a)
      (ratLinearMapRealExtension (RPR.project a) F) := by
  classical
  let Ωθ := CompatibleSignedAllocationState P Q θ
  let idx := RPR.label a
  let L :=
    compatibleActiveSectorCombinationLinear
      (P := P) (Q := Q) θ idx.2.2.1 idx.2.2.2
  let witness :
      (x : Ωθ) →
        ∃ coeff : ActiveSectorIndex θ idx.1 idx.2.1 → Rat,
          RPR.project a (piSingleRat (Ω := Ωθ) x) =
            L coeff :=
    fun x =>
      compatibleHarmonicPairSectorOfIndex_mem_active
        (P := P) (Q := Q) θ idx
        (RPR.project_mem a (piSingleRat (Ω := Ωθ) x))
  let basisCoeff :
      Ωθ → ActiveSectorIndex θ idx.1 idx.2.1 → Rat :=
    fun x => Classical.choose (witness x)
  have hbasis :
      ∀ x : Ωθ,
        RPR.project a (piSingleRat (Ω := Ωθ) x) = L (basisCoeff x) := by
    intro x
    exact Classical.choose_spec (witness x)
  refine
    ⟨∑ x : Ωθ,
        F x •
          ratFunctionToReal
            (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x),
      ?_⟩
  change
    ratLinearMapRealExtension (RPR.project a) F =
      ratLinearMapRealExtension L
        (∑ x : Ωθ,
          F x •
            ratFunctionToReal
              (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x))
  calc
    ratLinearMapRealExtension (RPR.project a) F =
        ∑ x : Ωθ,
          F x •
            ratFunctionToReal
              (Ω := Ωθ) (RPR.project a (piSingleRat (Ω := Ωθ) x)) := by
          exact ratLinearMapRealExtension_eq_sum_basis
            (RPR.project a) F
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

theorem rowSpaceProjectionResolution_project_mean_zero_real
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (RPR : RowSpaceChosenSectorProjectionResolutionCore
      (P := P) (Q := Q) θ)
    (a : RPR.Index)
    (F : CompatibleSignedAllocationState P Q θ → ℝ)
    (hF : finiteMeanZeroReal F) :
    finiteMeanZeroReal (ratLinearMapRealExtension (RPR.project a) F) :=
  ratLinearMapRealExtension_preserves_finiteMeanZeroReal_of_preserves_finiteMeanZero
    (Ω := CompatibleSignedAllocationState P Q θ)
    (RPR.project a) (RPR.project_mean_zero a) F hF

theorem linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_rowSpaceProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (RPR : RowSpaceChosenSectorProjectionResolutionCore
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
  letI : Fintype RPR.Index := RPR.index_fintype
  let θ := linearThreeRowParams p q d next
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  let TReal := ratLinearMapRealExtension T
  by_cases hlambda : lambdaK = 0
  · rw [hlambda]
    norm_num
  have hFRow :
      F ∈ compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ := by
    have hTFRow :
        TReal F ∈ compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ := by
      exact compatibleSignedThreeProjectionAverageLinear_real_mem_rowSpace
        (P := P) (Q := Q) θ F
    have hFEq : F = lambdaK⁻¹ • TReal F := by
      funext x
      change F x = lambdaK⁻¹ * TReal F x
      rw [hEig]
      field_simp [hlambda]
    rw [hFEq]
    exact (compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ).smul_mem
      lambdaK⁻¹ hTFRow
  have hDec :
      (∑ a : RPR.Index, ratLinearMapRealExtension (RPR.project a) F) = F := by
    simpa using
      rowSpaceProjectionResolution_decomposes_real
        (P := P) (Q := Q) RPR F hFRow
  have hExists :
      ∃ a : RPR.Index, ratLinearMapRealExtension (RPR.project a) F ≠ 0 := by
    by_contra hnone
    have hAll :
        ∀ a : RPR.Index, ratLinearMapRealExtension (RPR.project a) F = 0 := by
      intro a
      by_contra ha
      exact hnone ⟨a, ha⟩
    have hSumZero :
        (∑ a : RPR.Index, ratLinearMapRealExtension (RPR.project a) F) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hAll a
    have hFzero : F = 0 := by
      rw [← hDec, hSumZero]
    exact hFne hFzero
  rcases hExists with ⟨a, hproj_ne⟩
  have hProjEig :
      TReal (ratLinearMapRealExtension (RPR.project a) F) =
        (fun x => lambdaK * ratLinearMapRealExtension (RPR.project a) F x) := by
    calc
      TReal (ratLinearMapRealExtension (RPR.project a) F) =
          ratLinearMapRealExtension (RPR.project a) (TReal F) := by
            exact
              (rowSpaceProjectionResolution_project_commutes_real
                (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
                RPR a F hFRow).symm
      _ = ratLinearMapRealExtension (RPR.project a)
            (fun x => lambdaK * F x) := by
            rw [hEig]
      _ = lambdaK • ratLinearMapRealExtension (RPR.project a) F := by
            change ratLinearMapRealExtension (RPR.project a) (lambdaK • F) =
              lambdaK • ratLinearMapRealExtension (RPR.project a) F
            rw [map_smul]
      _ = (fun x => lambdaK *
            ratLinearMapRealExtension (RPR.project a) F x) := rfl
  rcases harmonicPairSectorIndex_scalar_or_nonScalar
      (P := P) (Q := Q) (RPR.label a) with hScalar | hNonScalar
  · exact
      SC.scalar_real_eigen_upper (RPR.label a) hScalar lambdaK
        (ratLinearMapRealExtension (RPR.project a) F)
        (rowSpaceProjectionResolution_project_mean_zero_real
          (P := P) (Q := Q) RPR a F hF0)
        (rowSpaceProjectionResolution_project_mem_real
          (P := P) (Q := Q) RPR a F)
        hproj_ne
        (by simpa [θ, T, TReal] using hProjEig)
  · rcases
      rowSpaceProjectionResolution_project_mem_real
        (P := P) (Q := Q) RPR a F with
      ⟨u, hu⟩
    have hu_ne :
        ratLinearMapRealExtension
          (compatibleActiveSectorCombinationLinear
            θ (RPR.label a).2.2.1 (RPR.label a).2.2.2) u ≠ 0 := by
      rw [← hu]
      exact hproj_ne
    have huEig :
        ratLinearMapRealExtension
            (compatibleSignedThreeProjectionAverageLinear θ)
            (ratLinearMapRealExtension
              (compatibleActiveSectorCombinationLinear
                θ (RPR.label a).2.2.1 (RPR.label a).2.2.2) u) =
          fun x =>
            lambdaK *
              ratLinearMapRealExtension
                (compatibleActiveSectorCombinationLinear
                  θ (RPR.label a).2.2.1 (RPR.label a).2.2.2) u x := by
      rw [← hu]
      simpa [θ, T, TReal] using hProjEig
    exact
      linearThreeRowParams_compatibleRealActiveSectorEigenUpper_nonScalar
        (P := P) (Q := Q) p q d next
        (RPR.label a).2.2.1 (RPR.label a).2.2.2 hNonScalar
        hp hCardP hCardQ hnext
        (lambdaK := lambdaK) (u := u) hu_ne huEig

theorem linearThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_rowSpaceProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (RPR : RowSpaceChosenSectorProjectionResolutionCore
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
    linearThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_rowSpaceProjectionResolution
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext RPR SC
      μ F hF0 hFne hEigF
  norm_num at hBound ⊢
  exact hBound

theorem linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_constantSector_projectionResolution_data
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionConstantSectorProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    SpectralGapCertificate
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  linearThreeRowParams_compatibleSignedThreeProjection_gap_ge_one_third_of_scalarMeanZero
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    PR.decomposition PR.scalar_mean_zero

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_sectorRayleigh
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : CompatibleHarmonicPairSectorProjectionDecomposition
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hProjectMeanZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f → finiteMeanZero (D.project idx f))
    (hSectorRayleigh :
      compatibleHarmonicPairSectorRayleighUpperOnMeanZero
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        ((2 : Rat) / 3)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) := by
  let R :=
    linearThreeRowParams_compatibleProjectionResolution_of_decomposition
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext D
  have hRayleigh :
      RayleighUpperOnMeanZero
        (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
        (fun f =>
          compatibleSignedThreeProjectionAverageLinear
            (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
        ((2 : Rat) / 3) :=
    rayleighUpperOnMeanZero_of_compatibleHarmonicPairSectorProjectionResolution_sectorMeanZero
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      R
      (by
        intro idx f hf0
        change finiteMeanZero (D.project idx f)
        exact hProjectMeanZero idx f hf0)
      hSectorRayleigh
  exact
    operatorSpectralGapAtLeast_of_rayleighUpperOnMeanZero
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (T := fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      (bound := (2 : Rat) / 3)
      (gap := (1 : Rat) / 3)
      (by norm_num) hRayleigh

/-- Three-row operator Poincare gap with scalar and non-scalar sector Rayleigh
bounds supplied separately. -/
theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalar_nonScalar_rayleigh
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : CompatibleHarmonicPairSectorProjectionDecomposition
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hProjectMeanZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f → finiteMeanZero (D.project idx f))
    (hScalarRayleigh :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexScalar idx →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f →
              f ∈ compatibleHarmonicPairSectorOfIndex
                (linearThreeRowParams p q d next) idx →
                finiteInner f
                    (compatibleSignedThreeProjectionAverageLinear
                      (linearThreeRowParams p q d next) f) ≤
                  ((2 : Rat) / 3) * finiteInner f f)
    (hNonScalarRayleigh :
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
                  ((2 : Rat) / 3) * finiteInner f f) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) := by
  apply
    linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_sectorRayleigh
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
      D hProjectMeanZero
  exact
    compatibleHarmonicPairSectorRayleighUpperOnMeanZero_of_scalar_nonScalar
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      hScalarRayleigh hNonScalarRayleigh

/-- Constant-sector Rayleigh bridge for the three-projection operator.  The
scalar Rayleigh bound is derived from projection-resolution's constant-sector statement:
a mean-zero vector lying in a scalar sector is zero.  Thus the only remaining
sector-Rayleigh input is the non-scalar one. -/
theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_constantSector_nonScalar_rayleigh
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionConstantSectorProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hNonScalarRayleigh :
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
                  ((2 : Rat) / 3) * finiteInner f f) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) := by
  apply
    linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalar_nonScalar_rayleigh
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
      PR.decomposition PR.project_mean_zero
  · intro idx hidxScalar f hf0 hf
    have hzero : f = 0 := by
      have hProjZero := PR.scalar_mean_zero idx hidxScalar f hf0
      have hProjId := PR.decomposition.project_id_on_sector idx f hf
      simpa [hProjId] using hProjZero
    rw [hzero]
    simp [finiteInner]
  · exact hNonScalarRayleigh

/-- Three-row operator Poincare gap with the scalar part supplied by Section 5.2 scalar-count
in Rayleigh form, the fine-sector projection package supplied by projection-resolution, and
the non-scalar Rayleigh bounds produced from the Section 5.3/5.4 harmonic-sector sector spectral data.
This is the concrete bridge used to avoid a global `MeanZeroSpectralDecomposition`
or an opaque certificate-to-operator conversion. -/
theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorRayleigh_projectionResolution_nonScalarSpectral
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionCompatibleProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SC : ScalarCountSectorRayleighData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (NH : NonScalarHarmonicSpectralData
      (P := P) (Q := Q) p q d next) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
  linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalar_nonScalar_rayleigh
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
    PR.decomposition PR.project_mean_zero
    SC.scalar_rayleigh_upper
      (NonScalarHarmonicSpectralData.toRayleighData
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext NH).rayleigh_upper

theorem linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_constantSector_projectionResolution_nonScalarSpectral
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionConstantSectorProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (NH : NonScalarHarmonicSpectralData
      (P := P) (Q := Q) p q d next) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next) f)
      ((1 : Rat) / 3) :=
    linearThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_constantSector_nonScalar_rayleigh
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext PR
      (NonScalarHarmonicSpectralData.toRayleighData
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext NH).rayleigh_upper

end SignedAllocationState

end KTV.Johnson
