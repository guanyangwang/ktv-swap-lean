import KTV.Johnson.MixedCounting

open scoped BigOperators

namespace KTV.Johnson
namespace SignedAllocationState

open SectorParams

universe uSlice

/-- Generic non-scalar Section 5.3/5.4 harmonic-sector bridge for a compatible three-row sector.

Once the off-diagonal projection formula is available for a `SectorParams`
model, the generic coefficient extraction reduces non-scalar sector eigenvalues
to the coefficient matrix.  Row-pair domination then gives the `2/3` bound. -/
theorem compatibleHarmonicPairSectorEigenUpper_nonScalar_of_rowPairDomination
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hDom : θ.HasRowPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2) :
    ∀ lambdaK : Rat,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorSubmodule θ h g →
          f ≠ 0 →
            compatibleSignedThreeProjectionAverageLinear θ f =
              (fun x => lambdaK * f x) →
            lambdaK ≤ (2 : Rat) / 3 := by
  classical
  intro lambdaK f hf hfnz hEig
  have hExtract :
      CompatibleSectorCoefficientEigenExtraction
        (P := P) (Q := Q) θ h g
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) θ) :=
    CompatibleSectorCoefficientEigenExtraction_of_offDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g
      hOff hCardP hCardQ
  rcases hExtract lambdaK f hf hfnz hEig with
    ⟨coeff, mu, M, lambdaS, row0, hrow0, hOffEig, hMax, hAt, hMpos,
      hLambdaS, hLambdaK⟩
  let v : Fin 3 × Nat → Rat := fun row => coeff row.1 row.2
  have hCoeffEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)) =
          mu * v row0 := by
    have hrow0Active :
        row0.2 ∈ θ.activeCounts ell m row0.1 :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := ell) (m := m)
        (i := row0.1) (s := row0.2)).mp hrow0
    simpa [v, SectorParams.coeffMatrixEntry] using
      hOffEig row0.1 row0.2 hrow0Active
  have hMaxV :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        |v (j, t)| ≤ M := by
    intro j t ht
    exact hMax j t ht
  have hAtV : |v row0| = M := by
    simpa [v] using hAt
  exact
    k3Eigenvalue_le_two_thirds_of_rowPairDomination
      (θ := θ) hNonScalar hDom hNonnegNorm
      (v := v) (mu := mu) (M := M)
      (epsilon := (-1 : Rat) ^ (ell + m))
      (lambdaS := lambdaS) (lambdaK := lambdaK) (row0 := row0)
      (neg_one_pow_eq_one_or_neg_one (ell + m))
      hrow0 hCoeffEig hMaxV hAtV hMpos hLambdaS hLambdaK

/-- Real non-scalar Section 5.3/5.4 harmonic-sector bridge for a compatible three-row sector.

This is the real analogue of
`compatibleHarmonicPairSectorEigenUpper_nonScalar_of_rowPairDomination`; it is
the bridge needed to turn the mixed row-space certificate into an operator
Poincare gap through the canonical real spectral theorem. -/
theorem compatibleRealActiveSectorEigenUpper_nonScalar_of_rowPairDomination
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hDom : θ.HasRowPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {lambdaK : ℝ}
    {u : ActiveSectorIndex θ ell m → ℝ}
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
    lambdaK ≤ (2 : ℝ) / 3 := by
  classical
  rcases
    compatibleRealActiveSectorCoefficientEigenExtraction_of_offDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g
      hOff hCardP hCardQ
      (lambdaK := lambdaK) (u := u) hu_ne hEig with
    ⟨coeff, mu, M, lambdaS, row0, hrow0, hOffEig, hMax, hAt, hMpos,
      hLambdaS, hLambdaK⟩
  let v : Fin 3 × Nat → ℝ := fun row => coeff row.1 row.2
  have hCoeffEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)) =
          mu * v row0 := by
    have hrow0Active :
        row0.2 ∈ θ.activeCounts ell m row0.1 :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := ell) (m := m)
        (i := row0.1) (s := row0.2)).mp hrow0
    simpa [v, SectorParams.coeffMatrixEntry] using
      hOffEig row0.1 row0.2 hrow0Active
  have hMaxV :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        |v (j, t)| ≤ M := by
    intro j t ht
    exact hMax j t ht
  have hAtV : |v row0| = M := by
    simpa [v] using hAt
  exact
    k3RealEigenvalue_le_two_thirds_of_rowPairDomination
      (θ := θ) hNonScalar hDom hNonnegNorm
      (v := v) (mu := mu) (M := M)
      (epsilon := (-1 : ℝ) ^ (ell + m))
      (lambdaS := lambdaS) (lambdaK := lambdaK) (row0 := row0)
      (neg_one_pow_real_eq_one_or_neg_one (ell + m))
      hrow0 hCoeffEig hMaxV hAtV hMpos hLambdaS hLambdaK

theorem mixedThreeRowParams_compatibleRealActiveSectorEigenUpper_nonScalar_closed
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    {lambdaK : ℝ}
    {u : ActiveSectorIndex (mixedThreeRowParams p q δ next) ell m → ℝ}
    (hu_ne :
      ratLinearMapRealExtension
        (compatibleActiveSectorCombinationLinear
          (mixedThreeRowParams p q δ next) h g) u ≠ 0)
    (hEig :
      ratLinearMapRealExtension
          (compatibleSignedThreeProjectionAverageLinear
            (mixedThreeRowParams p q δ next))
          (ratLinearMapRealExtension
            (compatibleActiveSectorCombinationLinear
              (mixedThreeRowParams p q δ next) h g) u) =
        fun x =>
          lambdaK *
            ratLinearMapRealExtension
              (compatibleActiveSectorCombinationLinear
                (mixedThreeRowParams p q δ next) h g) u x) :
    lambdaK ≤ (2 : ℝ) / 3 := by
  classical
  let θ := mixedThreeRowParams p q δ next
  have hCountDom : θ.HasCountPairDomination ell m := by
    dsimp [θ]
    exact
      mixedThreeRowParams_hasCountPairDomination_of_left_remaining
        p q δ next hp hnext
  have hRowDom : θ.HasRowPairDomination ell m :=
    hasRowPairDomination_of_countPairDomination (θ := θ) hCountDom
  exact
    compatibleRealActiveSectorEigenUpper_nonScalar_of_rowPairDomination
      (P := P) (Q := Q) (θ := θ) h g hNonScalar
      (mixedThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
        (P := P) (Q := Q) p q δ next h g hp hCardP hCardQ hnext)
      (by simpa [θ, mixedThreeRowParams] using hCardP)
      (by simpa [θ, mixedThreeRowParams] using hCardQ)
      hRowDom
      (fun row _ => by
        simpa [θ] using mixedThreeRowParams_normalizer_nonneg p q δ next row)
      hu_ne hEig

theorem mixedThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (f : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next) → Rat)
    (hf : f ∈ compatibleHarmonicPairSectorSubmodule
      (mixedThreeRowParams p q δ next) h g) :
    compatibleSignedThreeProjectionAverageLinear
        (mixedThreeRowParams p q δ next) f ∈
      compatibleHarmonicPairSectorSubmodule
        (mixedThreeRowParams p q δ next) h g :=
  compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
    (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
    (ell := ell) (m := m) h g
    (mixedThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) p q δ next h g hp hCardP hCardQ hnext)
    (by simpa [mixedThreeRowParams] using hCardP)
    (by simpa [mixedThreeRowParams] using hCardQ)
    f hf

/-- A nonzero vector in the supplied Johnson slice decomposition can only
occur on an existing slice level. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.index_level_le_card
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (a : G.Index F k) :
    k ≤ Fintype.card F := by
  classical
  letI : Fintype (G.Index F k) := G.index_fintype F k
  by_contra hle
  have hlt : Fintype.card F < k := Nat.lt_of_not_ge hle
  have hzero : (G.decomposition F k).vec a = 0 := by
    funext x
    exact False.elim (by
      have hxle : x.1.card ≤ Fintype.card F := Finset.card_le_univ x.1
      have hxk : x.1.card = k := x.2
      omega)
  exact (G.decomposition F k).vec_ne_zero a hzero

/-- Every raw mixed row-product Johnson fine block carries an active sector
label.  The mixed integer offsets only enter through the `aSize = mixedLinearA`
feasibility bound, which follows from the existence of the Johnson slice basis
vector at that level. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_mem_activeCounts_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (row : Fin 3) (s : Nat) (hsq : s ≤ q)
    (idx : G.Index P (mixedLinearA p δ row s) × G.Index Q s) :
    s ∈ (mixedThreeRowParams p q δ next).activeCounts
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
        G P Q (mixedLinearA p δ row s) s idx).1
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
        G P Q (mixedLinearA p δ row s) s idx).2.1 row := by
  classical
  let label :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q (mixedLinearA p δ row s) s idx
  rw [mixedThreeRowParams_active_iff]
  refine ⟨?_, hsq, ?_, ?_, ?_, ?_⟩
  · have hLevel :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.index_level_le_card
        (G := G) P (mixedLinearA p δ row s) idx.1
    simpa [hCardP] using hLevel
  · change label.1 ≤ mixedLinearA p δ row s
    simpa [label] using
      G.degree_le_level P (mixedLinearA p δ row s) idx.1
  · change label.1 ≤ p - mixedLinearA p δ row s
    have hcomp :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.degree_le_complement_all
        (G := G) P (mixedLinearA p δ row s) idx.1
    simpa [label, hCardP] using hcomp
  · change label.2.1 ≤ s
    simpa [label] using G.degree_le_level Q s idx.2
  · change label.2.1 ≤ q - s
    have hcomp :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.degree_le_complement_all
        (G := G) Q s idx.2
    simpa [label, hCardQ] using hcomp

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_mixedThreeRowParams_fin
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (row : Fin 3) (s : Fin (Fintype.card Q + 1))
    (idx : G.Index P ((mixedThreeRowParams p q δ next).aSize row s.1) ×
      G.Index Q s.1) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q (mixedThreeRowParams p q δ next) row s.1 idx ∈
      compatibleHarmonicPairSectorOfIndex (mixedThreeRowParams p q δ next)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q ((mixedThreeRowParams p q δ next).aSize row s.1) s.1 idx) := by
  classical
  have hsqCard : s.1 ≤ Fintype.card Q := Nat.lt_succ_iff.mp s.2
  have hsq : s.1 ≤ q := by
    simpa [hCardQ] using hsqCard
  simpa [mixedThreeRowParams] using
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex
      (G := G) (P := P) (Q := Q)
      (θ := mixedThreeRowParams p q δ next) (row := row) (s := s.1)
      (idx := idx)
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_mem_activeCounts_mixedThreeRowParams
        (G := G) (P := P) (Q := Q)
        p q δ next hCardP hCardQ row s.1 hsq idx)

/-- Mixed support form of the row-space identity: the compatible row space is
spanned by exactly the harmonic-pair sector labels hit by raw all-row Johnson
product fine blocks. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_allRowProductFineLabelSupport_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    compatibleRowSpaceSubmodule (P := P) (Q := Q)
        (mixedThreeRowParams p q δ next) =
      ⨆ idx :
          {idx : HarmonicPairSectorIndex P Q //
            idx ∈
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
                G P Q (mixedThreeRowParams p q δ next)},
        compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) idx.1 := by
  classical
  apply le_antisymm
  · rw [
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_finiteFineSpan
        (G := G) (P := P) (Q := Q)
        (θ := mixedThreeRowParams p q δ next)]
    refine Submodule.span_le.mpr ?_
    intro v hv
    rcases hv with ⟨row, s, idx, rfl⟩
    let a :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
          G P Q (mixedThreeRowParams p q δ next) := ⟨row, ⟨s, idx⟩⟩
    have hmem :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) a ∈
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
            G P Q (mixedThreeRowParams p q δ next) :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel_mem_support
        (G := G) (P := P) (Q := Q)
        (θ := mixedThreeRowParams p q δ next) a
    have hvSector :
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q (mixedThreeRowParams p q δ next) row s.1 idx ∈
          compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
            (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q (mixedThreeRowParams p q δ next) a) := by
      simpa [
        a,
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel]
        using
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_mixedThreeRowParams_fin
            (G := G) (P := P) (Q := Q)
            p q δ next hCardP hCardQ row s idx
    exact
      Submodule.mem_iSup_of_mem
        (⟨
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) a,
          hmem⟩)
        hvSector
  · refine iSup_le ?_
    intro idx
    exact
      compatibleHarmonicPairSectorOfIndex_le_rowSpace
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) idx.1

/-- Support-local active-block orthogonality gives an internal direct sum of
the supported mixed harmonic-pair sectors inside the compatible row space. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_isInternal_allRowProductFineLabelSupport_activeBlockOrthogonal_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (mixedThreeRowParams p q δ next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (mixedThreeRowParams p q δ next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (mixedThreeRowParams p q δ next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (mixedThreeRowParams p q δ next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (mixedThreeRowParams p q δ next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (mixedThreeRowParams p q δ next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    DirectSum.IsInternal
      (fun idx :
          {idx : HarmonicPairSectorIndex P Q //
            idx ∈
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
                G P Q (mixedThreeRowParams p q δ next)} =>
        (compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) idx.1).comap
          (compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next)).subtype) := by
  classical
  let θ := mixedThreeRowParams p q δ next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q θ
  have hRowEqSub :
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ =
        ⨆ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
          compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1 := by
    simpa [θ, support] using
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_allRowProductFineLabelSupport_mixedThreeRowParams
        (G := G) (P := P) (Q := Q) p q δ next hCardP hCardQ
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

/-- The mixed three-projection average preserves every harmonic-pair sector in
the raw Johnson product support. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport_preserves_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    compatibleRowSpaceSupportSectorPreserves
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next))
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
        G P Q (mixedThreeRowParams p q δ next)) := by
  intro idx f hf
  exact
    mixedThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
      (P := P) (Q := Q) p q δ next
      idx.1.2.2.1 idx.1.2.2.2
      hp hCardP hCardQ hnext f hf

/-- Concrete mixed Johnson-support row-space invariant resolution generated
from support-local active-block orthogonality. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (mixedThreeRowParams p q δ next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (mixedThreeRowParams p q δ next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (mixedThreeRowParams p q δ next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (mixedThreeRowParams p q δ next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (mixedThreeRowParams p q δ next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (mixedThreeRowParams p q δ next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    FineSectorRowSpaceInvariantProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (mixedThreeRowParams p q δ next))
      (ι :=
        {idx : HarmonicPairSectorIndex P Q //
          idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (mixedThreeRowParams p q δ next)})
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)) := by
  classical
  let θ := mixedThreeRowParams p q δ next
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
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_isInternal_allRowProductFineLabelSupport_activeBlockOrthogonal_mixedThreeRowParams
        (G := G) (P := P) (Q := Q)
        p q δ next hCardP hCardQ hBlock
  · intro idx
    exact
      compatibleHarmonicPairSectorOfIndex_le_rowSpace
        (P := P) (Q := Q) θ idx.1
  · intro idx f hf
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport_preserves_mixedThreeRowParams
        (G := G) (P := P) (Q := Q)
        p q δ next hp hCardP hCardQ hnext idx f hf

theorem mixedThreeRowParams_rowBCount_mem_scalar_activeCounts
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3) :
    x.1.rowBCount i ∈ (mixedThreeRowParams p q δ next).activeCounts 0 0 i := by
  rw [mixedThreeRowParams_active_iff
    (p := p) (q := q) (δ := δ) (next := next)
    (ell := 0) (m := 0) (i := i) (s := x.1.rowBCount i)]
  have hCompat := x.2 i
  have hA :
      mixedLinearA p δ i (x.1.rowBCount i) ≤ p := by
    have hCardA : (x.1.rowA i).card ≤ Fintype.card P :=
      Finset.card_le_univ (x.1.rowA i)
    unfold SignedAllocationState.rowCompatible at hCompat
    have hMixed :
        mixedLinearA p δ i (x.1.rowBCount i) = (x.1.rowA i).card := by
      simpa [mixedThreeRowParams] using hCompat.symm
    calc
      mixedLinearA p δ i (x.1.rowBCount i) = (x.1.rowA i).card := hMixed
      _ ≤ Fintype.card P := hCardA
      _ = p := hCardP
  have hB : x.1.rowBCount i ≤ q := by
    rw [← hCardQ]
    exact SignedAllocationState.rowBCount_le_card (P := P) (Q := Q) x.1 i
  exact ⟨hA, hB, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem mixedThreeRowParams_compatibleHarmonicPairSectorOfIndex_scalar_constantOrZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (idx : HarmonicPairSectorIndex P Q)
    (hScalar : harmonicPairSectorIndexScalar (P := P) (Q := Q) idx) :
    ((fun _ : CompatibleSignedAllocationState P Q
        (mixedThreeRowParams p q δ next) => (1 : Rat)) ∈
        compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) idx) ∨
      ∀ f : CompatibleSignedAllocationState P Q
          (mixedThreeRowParams p q δ next) → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) idx → f = 0 := by
  classical
  rcases idx with ⟨ell, m, hg⟩
  rcases hg with ⟨h, g⟩
  change ell = 0 ∧ m = 0 at hScalar
  rcases hScalar with ⟨hell, hm⟩
  subst ell
  subst m
  let θ := mixedThreeRowParams p q δ next
  let c : Rat := h.lift (∅ : Finset P) * g.lift (∅ : Finset Q)
  by_cases hc : c = 0
  · right
    intro f hf
    rcases hf with ⟨coeff, hcoeff⟩
    rw [← hcoeff]
    funext x
    change compatibleSectorCombination θ h g coeff x = 0
    unfold compatibleSectorCombination sectorCombination
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro s hs
    have hBlock :
        blockGenerator h g i s x.1 =
          if x.1.rowBCount i = s then c else 0 := by
      simpa [c] using
        blockGenerator_zero_zero_eq_rowBCount_indicator
          (P := P) (Q := Q) h g i s x.1
    rw [hBlock]
    simp [hc]
  · left
    let i0 : Fin 3 := 0
    refine ⟨fun i s => if i = i0 then c⁻¹ else 0, ?_⟩
    funext x
    change compatibleSectorCombination θ h g
      (fun i s => if i = i0 then c⁻¹ else 0) x = 1
    unfold compatibleSectorCombination sectorCombination
    have hxActive :
        x.1.rowBCount i0 ∈ θ.activeCounts 0 0 i0 :=
      mixedThreeRowParams_rowBCount_mem_scalar_activeCounts
        (P := P) (Q := Q) p q δ next hCardP hCardQ x i0
    have hOuter :
        (∑ i : Fin 3, ∑ s ∈ θ.activeCounts 0 0 i,
          (if i = i0 then c⁻¹ else 0) * blockGenerator h g i s x.1) =
        ∑ s ∈ θ.activeCounts 0 0 i0,
          c⁻¹ * blockGenerator h g i0 s x.1 := by
      apply Finset.sum_eq_single i0
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro s _
        simp [hi]
      · intro hnot
        exact (hnot (Finset.mem_univ i0)).elim
    rw [hOuter]
    have hSingle :
        (∑ s ∈ θ.activeCounts 0 0 i0,
          c⁻¹ * blockGenerator h g i0 s x.1) =
        c⁻¹ * blockGenerator h g i0 (x.1.rowBCount i0) x.1 := by
      apply Finset.sum_eq_single (x.1.rowBCount i0)
      · intro s _ hs_ne
        have hCountNe : x.1.rowBCount i0 ≠ s := by
          intro hs
          exact hs_ne hs.symm
        have hBlock :
            blockGenerator h g i0 s x.1 =
              if x.1.rowBCount i0 = s then c else 0 := by
          simpa [c] using
            blockGenerator_zero_zero_eq_rowBCount_indicator
              (P := P) (Q := Q) h g i0 s x.1
        rw [hBlock]
        simp [hCountNe]
      · intro hnot
        exact (hnot hxActive).elim
    rw [hSingle]
    have hBlock :
        blockGenerator h g i0 (x.1.rowBCount i0) x.1 = c := by
      have h0 :
          x.1.rowBCount i0 = x.1.rowBCount i0 := rfl
      simpa [c, h0] using
        blockGenerator_zero_zero_eq_rowBCount_indicator
          (P := P) (Q := Q) h g i0 (x.1.rowBCount i0) x.1
    rw [hBlock]
    field_simp [hc]

theorem mixedThreeRowParams_compatibleBlockGenerator_finiteMeanZero_of_nonScalar
    {P : Type uSlice} {Q : Type uSlice}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0) :
    finiteMeanZero
      (compatibleBlockGenerator
        (mixedThreeRowParams p q δ next) h g i t) := by
  classical
  let θ := mixedThreeRowParams p q δ next
  let F : Slice P (mixedLinearA p δ i t) × Slice Q t → Rat :=
    fun z => h.lift z.1.1 * g.lift z.2.1
  let oneSlice : Slice P (mixedLinearA p δ i t) × Slice Q t → Rat := fun _ => 1
  have hBlock :
      compatibleBlockGenerator θ h g i t =
        compatibleRowSliceLift P Q θ i t F := by
    funext x
    by_cases ht : x.1.rowBCount i = t
    · simp [compatibleBlockGenerator, compatibleRowSliceLift, blockGenerator,
        F, θ, rowBCount]
    · simp [compatibleBlockGenerator, compatibleRowSliceLift, blockGenerator,
        F, θ, rowBCount]
  unfold finiteMeanZero
  rw [hBlock]
  let oneState : CompatibleSignedAllocationState P Q θ → Rat := fun _ => 1
  have hSumAsInner :
      (∑ x : CompatibleSignedAllocationState P Q θ,
          compatibleRowSliceLift P Q θ i t F x) =
        finiteInner (compatibleRowSliceLift P Q θ i t F) oneState := by
    unfold finiteInner
    simp [oneState]
  have hOne :
      finiteInner (compatibleRowSliceLift P Q θ i t F) oneState =
        finiteInner (compatibleRowSliceLift P Q θ i t F)
          (compatibleRowSliceLift P Q θ i t oneSlice) := by
    unfold finiteInner
    apply Finset.sum_congr rfl
    intro x _
    by_cases ht : x.1.rowBCount i = t
    · simp [oneState, oneSlice, compatibleRowSliceLift, ht]
    · simp [oneState, compatibleRowSliceLift, ht]
  rw [hSumAsInner]
  rw [hOne]
  rw [mixedThreeRowParams_compatibleRowSliceLift_inner_eq_normalizer_mul
    (P := P) (Q := Q) p q δ next i t
    (F := F) (H := oneSlice) hp hCardP hCardQ hnext]
  have hSlice : finiteInner F oneSlice = 0 := by
    rw [finiteInner_sliceProduct_eq_sum_powersetCardSubtype
      (P := P) (Q := Q) (a := mixedLinearA p δ i t) (b := t)
      (F := F) (H := oneSlice)]
    have hSubtype :
        (∑ A : {A : Finset P // A ∈
              (Finset.univ : Finset P).powersetCard (mixedLinearA p δ i t)},
            ∑ B : {B : Finset Q // B ∈
                (Finset.univ : Finset Q).powersetCard t},
              F (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
                ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩) *
              oneSlice (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
                ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩)) =
          ∑ A ∈ (Finset.univ : Finset P).powersetCard (mixedLinearA p δ i t),
            ∑ B ∈ (Finset.univ : Finset Q).powersetCard t,
              h.lift A * g.lift B := by
        let sP : Finset (Finset P) :=
          (Finset.univ : Finset P).powersetCard (mixedLinearA p δ i t)
        let sQ : Finset (Finset Q) :=
          (Finset.univ : Finset Q).powersetCard t
        change
            (∑ A : {A : Finset P // A ∈ sP},
              ∑ B : {B : Finset Q // B ∈ sQ},
                F (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
                  ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩) *
                oneSlice (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
                  ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩)) =
              ∑ A ∈ sP, ∑ B ∈ sQ, h.lift A * g.lift B
        calc
          (∑ A : {A : Finset P // A ∈ sP},
              ∑ B : {B : Finset Q // B ∈ sQ},
                F (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
                  ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩) *
                oneSlice (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
                  ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩))
              =
            ∑ A : {A : Finset P // A ∈ sP}, ∑ B ∈ sQ,
              h.lift A.1 * g.lift B := by
              apply Finset.sum_congr rfl
              intro A _
              simpa [F, oneSlice] using
                (Finset.sum_attach sQ (fun B => h.lift A.1 * g.lift B))
          _ = ∑ A ∈ sP, ∑ B ∈ sQ, h.lift A * g.lift B := by
              exact
                (Finset.sum_subtype sP (by intro A; rfl)
                  (fun A => ∑ B ∈ sQ, h.lift A * g.lift B)).symm
    rw [hSubtype]
    exact
      Harmonic.sum_product_lift_over_univ_powersetCard_eq_zero_of_nonScalar
        (P := P) (Q := Q) (ell := ell) (m := m)
        (a := mixedLinearA p δ i t) (b := t) hNonScalar h g
  rw [hSlice, mul_zero]

theorem mixedThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
    {P : Type uSlice} {Q : Type uSlice}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (idx : HarmonicPairSectorIndex P Q)
    (hNonScalar : harmonicPairSectorIndexNonScalar idx)
    {f : CompatibleSignedAllocationState P Q
        (mixedThreeRowParams p q δ next) → Rat}
    (hf : f ∈ compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) idx) :
    finiteMeanZero f := by
  exact
    finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_of_blockGenerators
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) idx
      (by
        intro row
        exact
          mixedThreeRowParams_compatibleBlockGenerator_finiteMeanZero_of_nonScalar
            (P := P) (Q := Q) p q δ next
            idx.2.2.1 idx.2.2.2 row.1.1 row.1.2
            hp hCardP hCardQ (hnext row.1.1) hNonScalar)
      hf

/-- Support-local active-block orthogonality is enough for the mixed row-space
projectors to preserve mean-zero functions on the compatible row space. -/
theorem FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_on_rowSpace_of_mixedThreeRow_activeBlockOrthogonal
    {P : Type uSlice} {Q : Type uSlice}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (hLabelInjective : Function.Injective label)
    (R :
      FineSectorRowSpaceInvariantProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (mixedThreeRowParams p q δ next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) (label a))
    (hBlock :
      ∀ a b : ι, a ≠ b →
        ∀ row : ActiveSectorIndex
            (mixedThreeRowParams p q δ next) (label a).1 (label a).2.1,
        ∀ row' : ActiveSectorIndex
            (mixedThreeRowParams p q δ next) (label b).1 (label b).2.1,
          finiteInner
            (compatibleBlockGenerator
              (mixedThreeRowParams p q δ next)
              (label a).2.2.1 (label a).2.2.2 row.1.1 row.1.2)
            (compatibleBlockGenerator
              (mixedThreeRowParams p q δ next)
              (label b).2.2.1 (label b).2.2.2 row'.1.1 row'.1.2) = 0) :
    ∀ a : ι,
      ∀ f : CompatibleSignedAllocationState P Q
          (mixedThreeRowParams p q δ next) → Rat,
        f ∈ compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) →
          finiteMeanZero f → finiteMeanZero (R.project a f) := by
  classical
  let θ := mixedThreeRowParams p q δ next
  intro a f hfRow hf0
  rcases harmonicPairSectorIndex_scalar_or_nonScalar
      (P := P) (Q := Q) (label a) with hScalar | hNonScalar
  · rcases
      mixedThreeRowParams_compatibleHarmonicPairSectorOfIndex_scalar_constantOrZero
        (P := P) (Q := Q) p q δ next hCardP hCardQ
        (label a) hScalar with hOne | hZero
    · let one : CompatibleSignedAllocationState P Q θ → Rat := fun _ => 1
      have hOne' :
          one ∈ compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) θ (label a) := by
        simpa [one, θ] using hOne
      have hfInner : finiteInner f one = 0 := by
        simpa [finiteMeanZero, finiteInner, one, θ] using hf0
      have hDecompInner :
          finiteInner f one =
            ∑ b : ι, finiteInner (R.project b f) one := by
        calc
          finiteInner f one =
              finiteInner (∑ b : ι, R.project b f) one := by
                rw [R.decomposes_on f hfRow]
          _ = ∑ b : ι, finiteInner (R.project b f) one := by
                exact finiteInner_sum_left
                  (Ω := CompatibleSignedAllocationState P Q θ)
                  (ι := ι) (fun b => R.project b f) one
      have hOnly :
          (∑ b : ι, finiteInner (R.project b f) one) =
            finiteInner (R.project a f) one := by
        apply Finset.sum_eq_single a
        · intro b _ hb
          have hLabelNe : label b ≠ label a := by
            intro hEq
            exact hb (hLabelInjective hEq)
          exact
            compatibleHarmonicPairSectors_orthogonal_of_activeBlockGenerator_orthogonal
              (P := P) (Q := Q) θ (label b) (label a) hLabelNe
              (by
                intro row row'
                exact hBlock b a hb row row')
              (R.project b f) (hSector_le b (R.project_mem b f))
              one hOne'
        · intro hnot
          exact (hnot (Finset.mem_univ a)).elim
      have hTargetInner : finiteInner (R.project a f) one = 0 := by
        calc
          finiteInner (R.project a f) one =
              ∑ b : ι, finiteInner (R.project b f) one := hOnly.symm
          _ = finiteInner f one := hDecompInner.symm
          _ = 0 := hfInner
      simpa [finiteMeanZero, finiteInner, one, θ] using hTargetInner
    · have hProjZero : R.project a f = 0 :=
        hZero (R.project a f) (hSector_le a (R.project_mem a f))
      rw [hProjZero]
      simp [finiteMeanZero]
  · exact
      mixedThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
        (P := P) (Q := Q) p q δ next
        hp hCardP hCardQ hnext
        (label a) hNonScalar
        (hSector_le a (R.project_mem a f))

/-- Mixed Section 5.2 scalar-count count-chain input in the exact weighted form induced by
the compatible signed-allocation count fibers.  This is the mixed analogue of
`ScalarCountSectorLinearCountWeightedRealRayleighData`, with the count operator replaced
by `mixedCountHeatBathOperatorReal`. -/
structure ScalarCountSectorMixedCountWeightedRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) where
  count_weighted_real_rayleigh_upper :
    ∀ G : CountSimplex3 q → ℝ,
      compatibleCountWeightedMeanZeroReal
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
          q hCardQ G →
        compatibleCountWeightedInnerReal
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
            q hCardQ G
            (mixedCountHeatBathOperatorReal p q δ next hnext G) ≤
          ((2 : ℝ) / 3) *
            compatibleCountWeightedInnerReal
              (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
              q hCardQ G G

/-- The real mixed count heat-bath operator preserves the exact weighted
mean-zero subspace induced by the compatible signed-allocation fibers. -/
theorem mixedCountHeatBathOperatorReal_preserves_compatibleCountWeightedMeanZeroReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {G : CountSimplex3 q → ℝ}
    (hG :
      compatibleCountWeightedMeanZeroReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ G) :
    compatibleCountWeightedMeanZeroReal
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
      q hCardQ
      (mixedCountHeatBathOperatorReal p q δ next hnext G) := by
  let θ := mixedThreeRowParams p q δ next
  let key : CompatibleSignedAllocationState P Q θ → CountSimplex3 q :=
    compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  have hPull0 : finiteMeanZeroReal (pullbackLinearReal key G) := by
    exact
      (finiteMeanZeroReal_pullbackLinearReal_iff_fiberWeightedMeanZeroReal
        (Ω := CompatibleSignedAllocationState P Q θ) key G).mpr hG
  have hOpPull :
      ratLinearMapRealExtension T (pullbackLinearReal key G) =
        pullbackLinearReal key
          (mixedCountHeatBathOperatorReal p q δ next hnext G) := by
    funext x
    exact
      compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_mixedCountHeatBathOperatorReal
        (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext G x
  have hPreserveRat :
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        finiteMeanZero f → finiteMeanZero (T f) := by
    intro f hf
    simpa [T, compatibleSignedThreeProjectionAverageLinear,
      threeProjectionAverageLinear] using
      (threeProjectionAverage_preserves_finiteMeanZero
        (Ω := CompatibleSignedAllocationState P Q θ)
        (key := fun i =>
          compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (f := f) hf)
  have hRealPres :
      finiteMeanZeroReal
        (ratLinearMapRealExtension T (pullbackLinearReal key G)) :=
    ratLinearMapRealExtension_preserves_finiteMeanZeroReal_of_preserves_finiteMeanZero
      (Ω := CompatibleSignedAllocationState P Q θ) T hPreserveRat
      (pullbackLinearReal key G) hPull0
  have hPullTarget :
      finiteMeanZeroReal
        (pullbackLinearReal key
          (mixedCountHeatBathOperatorReal p q δ next hnext G)) := by
    rwa [← hOpPull]
  exact
    (finiteMeanZeroReal_pullbackLinearReal_iff_fiberWeightedMeanZeroReal
      (Ω := CompatibleSignedAllocationState P Q θ) key
      (mixedCountHeatBathOperatorReal p q δ next hnext G)).mp
      hPullTarget

/-- The real mixed count heat-bath operator is self-adjoint for the exact
fiber-multiplicity weighted inner product induced from the compatible signed
allocation model. -/
theorem mixedCountHeatBathOperatorReal_compatibleCountWeightedInner_selfAdjoint
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F G : CountSimplex3 q → ℝ) :
    compatibleCountWeightedInnerReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ F
        (mixedCountHeatBathOperatorReal p q δ next hnext G) =
      compatibleCountWeightedInnerReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ
        (mixedCountHeatBathOperatorReal p q δ next hnext F) G := by
  let θ := mixedThreeRowParams p q δ next
  let key : CompatibleSignedAllocationState P Q θ → CountSimplex3 q :=
    compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  have hOpPullF :
      ratLinearMapRealExtension T (pullbackLinearReal key F) =
        pullbackLinearReal key
          (mixedCountHeatBathOperatorReal p q δ next hnext F) := by
    funext x
    exact
      compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_mixedCountHeatBathOperatorReal
        (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext F x
  have hOpPullG :
      ratLinearMapRealExtension T (pullbackLinearReal key G) =
        pullbackLinearReal key
          (mixedCountHeatBathOperatorReal p q δ next hnext G) := by
    funext x
    exact
      compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_mixedCountHeatBathOperatorReal
        (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext G x
  have hSelfRat :
      ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
        finiteInner f (T g) = finiteInner (T f) g := by
    intro f g
    simpa [T] using
      compatibleSignedThreeProjectionAverageLinear_selfAdjoint
        (P := P) (Q := Q) θ f g
  have hSelf :=
    ratLinearMapRealExtension_selfAdjoint
      (Ω := CompatibleSignedAllocationState P Q θ) T hSelfRat
      (pullbackLinearReal key F) (pullbackLinearReal key G)
  rw [hOpPullG, hOpPullF] at hSelf
  rw [finiteInnerReal_pullbackLinearReal_eq_fiberWeightedInnerReal
      (Ω := CompatibleSignedAllocationState P Q θ) key F
      (mixedCountHeatBathOperatorReal p q δ next hnext G)] at hSelf
  rw [finiteInnerReal_pullbackLinearReal_eq_fiberWeightedInnerReal
      (Ω := CompatibleSignedAllocationState P Q θ) key
      (mixedCountHeatBathOperatorReal p q δ next hnext F) G] at hSelf
  exact hSelf

theorem mixedFeasibleCountHeatBathOperatorReal_preserves_weightedMeanZeroReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (G : MixedFeasibleCountState p q δ → ℝ)
    (hG : mixedFeasibleCountWeightedMeanZeroReal p q δ G) :
    mixedFeasibleCountWeightedMeanZeroReal p q δ
      (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) := by
  let Gfull := mixedFeasibleCountExtendReal p q δ G
  have hCompat :
      compatibleCountWeightedMeanZeroReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ Gfull := by
    exact
      (mixedCompatibleCountWeightedMeanZeroReal_extend_iff
        (P := P) (Q := Q) p q δ next hp hCardP hCardQ G).mpr hG
  have hCompatTarget :=
    mixedCountHeatBathOperatorReal_preserves_compatibleCountWeightedMeanZeroReal
      (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext hCompat
  have hFeasibleTarget :
      mixedFeasibleCountWeightedMeanZeroReal p q δ
        (fun x : MixedFeasibleCountState p q δ =>
          mixedCountHeatBathOperatorReal p q δ next hnext Gfull x.1) := by
    exact
      (mixedCompatibleCountWeightedMeanZeroReal_iff_feasible
        (P := P) (Q := Q) p q δ next hp hCardP hCardQ
        (mixedCountHeatBathOperatorReal p q δ next hnext Gfull)).mp
        hCompatTarget
  simpa [Gfull, mixedFeasibleCountHeatBathOperatorReal] using hFeasibleTarget

theorem mixedFeasibleCountHeatBathOperatorReal_weightedInner_selfAdjoint
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F G : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountWeightedInnerReal p q δ F
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) =
      mixedFeasibleCountWeightedInnerReal p q δ
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) G := by
  let Ffull := mixedFeasibleCountExtendReal p q δ F
  let Gfull := mixedFeasibleCountExtendReal p q δ G
  have hSelf :=
    mixedCountHeatBathOperatorReal_compatibleCountWeightedInner_selfAdjoint
      (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext Ffull Gfull
  have hLeft :
      compatibleCountWeightedInnerReal
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
          q hCardQ Ffull
          (mixedCountHeatBathOperatorReal p q δ next hnext Gfull) =
        mixedFeasibleCountWeightedInnerReal p q δ F
          (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) := by
    simpa [Ffull, Gfull] using
      mixedCompatibleCountWeightedInnerReal_operator_eq_feasible_extend
        (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext F G
  have hFullComm :
      compatibleCountWeightedInnerReal
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
          q hCardQ
          (mixedCountHeatBathOperatorReal p q δ next hnext Ffull) Gfull =
        compatibleCountWeightedInnerReal
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
          q hCardQ Gfull
          (mixedCountHeatBathOperatorReal p q δ next hnext Ffull) := by
    unfold compatibleCountWeightedInnerReal fiberWeightedInnerReal
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hRight :
      compatibleCountWeightedInnerReal
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
          q hCardQ Gfull
          (mixedCountHeatBathOperatorReal p q δ next hnext Ffull) =
        mixedFeasibleCountWeightedInnerReal p q δ G
          (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) := by
    simpa [Ffull, Gfull] using
      mixedCompatibleCountWeightedInnerReal_operator_eq_feasible_extend
        (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext G F
  calc
    mixedFeasibleCountWeightedInnerReal p q δ F
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G)
        =
      compatibleCountWeightedInnerReal
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
          q hCardQ Ffull
          (mixedCountHeatBathOperatorReal p q δ next hnext Gfull) := hLeft.symm
    _ =
      compatibleCountWeightedInnerReal
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
          q hCardQ
          (mixedCountHeatBathOperatorReal p q δ next hnext Ffull) Gfull := hSelf
    _ =
      compatibleCountWeightedInnerReal
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
          q hCardQ Gfull
          (mixedCountHeatBathOperatorReal p q δ next hnext Ffull) := hFullComm
    _ =
      mixedFeasibleCountWeightedInnerReal p q δ G
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) := hRight
    _ =
      mixedFeasibleCountWeightedInnerReal p q δ
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) G := by
        exact mixedFeasibleCountWeightedInnerReal_comm p q δ G
          (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F)

noncomputable def ScalarCountSectorMixedCountWeightedRealRayleighData.of_feasibleContraction
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hContract :
      MixedFeasibleCountHeatBathContractsReal
        p q δ next hp hnext ((2 : ℝ) / 3)) :
    ScalarCountSectorMixedCountWeightedRealRayleighData
      (P := P) (Q := Q) p q δ next hCardQ hnext where
  count_weighted_real_rayleigh_upper := by
    intro G hG
    let Gfeas : MixedFeasibleCountState p q δ → ℝ := fun x => G x.1
    have hGfeas : mixedFeasibleCountWeightedMeanZeroReal p q δ Gfeas := by
      exact
        (mixedCompatibleCountWeightedMeanZeroReal_iff_feasible
          (P := P) (Q := Q) p q δ next hp hCardP hCardQ G).mp hG
    have hRay :=
      mixedFeasibleCountWeightedRealRayleigh_of_lipschitz_contraction
        p q δ next hp hnext
        (mixedFeasibleCountHeatBathOperatorReal_preserves_weightedMeanZeroReal
          (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext)
        (mixedFeasibleCountHeatBathOperatorReal_weightedInner_selfAdjoint
          (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext)
        hContract Gfeas hGfeas
    rw [mixedCompatibleCountWeightedInnerReal_operator_eq_feasible
      (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext G G]
    rw [mixedCompatibleCountWeightedInnerReal_eq_feasible
      (P := P) (Q := Q) p q δ next hp hCardP hCardQ G G]
    exact hRay

noncomputable def ScalarCountSectorMixedCountWeightedRealRayleighData.of_baseCdf
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    ScalarCountSectorMixedCountWeightedRealRayleighData
      (P := P) (Q := Q) p q δ next hCardQ hnext :=
  ScalarCountSectorMixedCountWeightedRealRayleighData.of_feasibleContraction
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext
    (mixedFeasibleCountHeatBathContractsReal_of_baseCdf
      (p := p) (q := q) (δ := δ) (next := next)
      (hp := hp) (hnext := hnext))

noncomputable def ScalarCountSectorMixedCountWeightedRealRayleighData.toCountDependentRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (SC : ScalarCountSectorMixedCountWeightedRealRayleighData
      (P := P) (Q := Q) p q δ next hCardQ hnext) :
    ScalarCountSectorCountDependentRealRayleighData
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) where
  count_dependent_real_rayleigh_upper := by
    intro F hF0 hFcount
    classical
    let θ := mixedThreeRowParams p q δ next
    let key : CompatibleSignedAllocationState P Q θ → CountSimplex3 q :=
      compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ
    let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
    rcases compatibleRealCountDependent_simplex
        (P := P) (Q := Q) θ hCardQ hFcount with
      ⟨G, hG⟩
    have hFpull : F = pullbackLinearReal key G := by
      funext x
      simpa [key, compatibleSignedCountKey, pullbackLinearReal] using hG x
    have hGMean :
        compatibleCountWeightedMeanZeroReal
          (P := P) (Q := Q) θ q hCardQ G := by
      have hF0pull : finiteMeanZeroReal (pullbackLinearReal key G) := by
        rw [← hFpull]
        exact hF0
      dsimp [compatibleCountWeightedMeanZeroReal]
      exact
        (finiteMeanZeroReal_pullback_iff_fiberWeightedMeanZeroReal
          (Ω := CompatibleSignedAllocationState P Q θ) key G).mp
          hF0pull
    have hOpPull :
        ratLinearMapRealExtension T (pullbackLinearReal key G) =
          pullbackLinearReal key
            (mixedCountHeatBathOperatorReal p q δ next hnext G) := by
      funext x
      exact
        compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_mixedCountHeatBathOperatorReal
          (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext G x
    rw [hFpull]
    change
      finiteInnerReal (pullbackLinearReal key G)
          (ratLinearMapRealExtension T (pullbackLinearReal key G)) ≤
        ((2 : ℝ) / 3) *
          finiteInnerReal (pullbackLinearReal key G) (pullbackLinearReal key G)
    rw [hOpPull]
    rw [finiteInnerReal_pullbackLinearReal_eq_fiberWeightedInnerReal
      (Ω := CompatibleSignedAllocationState P Q θ) key G
      (mixedCountHeatBathOperatorReal p q δ next hnext G)]
    rw [finiteInnerReal_pullbackLinearReal_eq_fiberWeightedInnerReal
      (Ω := CompatibleSignedAllocationState P Q θ) key G G]
    exact SC.count_weighted_real_rayleigh_upper G hGMean

noncomputable def ScalarCountSectorMixedCountWeightedRealRayleighData.toScalarSectorRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (SC : ScalarCountSectorMixedCountWeightedRealRayleighData
      (P := P) (Q := Q) p q δ next hCardQ hnext) :
    ScalarCountSectorRealRayleighData
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) :=
  (SC.toCountDependentRealRayleighData
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext).toScalarSectorRealRayleighData

noncomputable def ScalarCountSectorMixedCountWeightedRealRayleighData.toScalarSectorRealEigenData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (SC : ScalarCountSectorMixedCountWeightedRealRayleighData
      (P := P) (Q := Q) p q δ next hCardQ hnext) :
    ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) :=
  (SC.toScalarSectorRealRayleighData
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext).toRealEigenData

theorem mixedThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (mixedThreeRowParams p q δ next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (mixedThreeRowParams p q δ next) (label a))
    (hProjectMeanZeroOnRow :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (mixedThreeRowParams p q δ next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) →
          finiteMeanZero f → finiteMeanZero (R.project a f))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next)) :
    ∀ lambdaK : ℝ,
      ∀ F : CompatibleSignedAllocationState P Q
          (mixedThreeRowParams p q δ next) → ℝ,
        finiteMeanZeroReal F →
          F ≠ 0 →
            ratLinearMapRealExtension
                (compatibleSignedThreeProjectionAverageLinear
                  (P := P) (Q := Q) (mixedThreeRowParams p q δ next)) F =
              (fun x => lambdaK * F x) →
              lambdaK ≤ (2 : ℝ) / 3 := by
  intro lambdaK F hF0 hFne hEig
  classical
  let θ := mixedThreeRowParams p q δ next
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
      mixedThreeRowParams_compatibleRealActiveSectorEigenUpper_nonScalar_closed
        (P := P) (Q := Q) p q δ next
        (label a).2.2.1 (label a).2.2.2
        hp hCardP hCardQ hnext hNonScalar
        (lambdaK := lambdaK) (u := u) hu_ne huEig

theorem mixedThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (mixedThreeRowParams p q δ next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (mixedThreeRowParams p q δ next) (label a))
    (hProjectMeanZeroOnRow :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (mixedThreeRowParams p q δ next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) →
          finiteMeanZero f → finiteMeanZero (R.project a f))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next)) :
    ∀ μ : ℝ,
      Module.End.HasEigenvalue
        (finiteMeanZeroEuclideanRestriction
          (Ω := CompatibleSignedAllocationState P Q
            (mixedThreeRowParams p q δ next))
          (ratLinearMapEuclideanExtension
            (Ω := CompatibleSignedAllocationState P Q
              (mixedThreeRowParams p q δ next))
            (compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) (mixedThreeRowParams p q δ next)))
          (compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next))) μ →
          μ ≤ (((2 : Rat) / 3 : Rat) : ℝ) := by
  intro μ hμ
  classical
  let θ := mixedThreeRowParams p q δ next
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
    mixedThreeRowParams_compatibleSignedThreeProjection_realEigenvalueUpper_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
      (P := P) (Q := Q) (ι := ι)
      p q δ next hp hCardP hCardQ hnext
      label R hSector_le hProjectMeanZeroOnRow SC
      μ F hF0 hFne hEigF
  norm_num at hBound ⊢
  exact hBound

theorem mixedThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (mixedThreeRowParams p q δ next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (mixedThreeRowParams p q δ next) (label a))
    (hProjectMeanZeroOnRow :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (mixedThreeRowParams p q δ next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) →
          finiteMeanZero f → finiteMeanZero (R.project a f))
    (SC : ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q
        (mixedThreeRowParams p q δ next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) f)
      ((1 : Rat) / 3) :=
  compatibleSignedThreeProjectionAverageLinear_operatorGap_ge_one_third_of_canonicalRealEigenUpper
    (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
    (mixedThreeRowParams_compatibleSignedThreeProjection_canonicalRealEigenUpper_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
      (P := P) (Q := Q) (ι := ι)
      p q δ next hp hCardP hCardQ hnext
      label R hSector_le hProjectMeanZeroOnRow SC)

/-- Operator-gap version of the mixed row-space Section 5.3/5.4 harmonic-sector closure with the
Section 5.2 scalar-count scalar input discharged by the base CDF theorem. -/
theorem mixedThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_baseCdf_rowSpaceFineResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (mixedThreeRowParams p q δ next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (mixedThreeRowParams p q δ next) (label a))
    (hProjectMeanZeroOnRow :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q
            (mixedThreeRowParams p q δ next) → Rat,
          f ∈ compatibleRowSpaceSubmodule
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) →
          finiteMeanZero f → finiteMeanZero (R.project a f)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q
        (mixedThreeRowParams p q δ next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) f)
      ((1 : Rat) / 3) :=
  mixedThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_scalarCountSectorReal_rowSpaceFineResolution_onRowSpace
    (P := P) (Q := Q) (ι := ι)
    p q δ next hp hCardP hCardQ hnext
    label R hSector_le hProjectMeanZeroOnRow
    ((ScalarCountSectorMixedCountWeightedRealRayleighData.of_baseCdf
      (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext).toScalarSectorRealEigenData
        (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext)

/-- Closed mixed-offset local three-row compatible projection endpoint as an
operator spectral-gap statement.  This is the form needed for transport to
fixed-margin fibers. -/
theorem harmonicSectorsClosed_mixedThreeRowParams_compatibleSignedThreeProjection_operatorGap
    {P : Type uSlice} {Q : Type uSlice}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q
        (mixedThreeRowParams p q δ next))
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) f)
      ((1 : Rat) / 3) := by
  classical
  let C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice} :=
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toCoherentDegreeBlockBasisData
      canonicalSliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData
  let G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice, uSlice} :=
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C
  let θ := mixedThreeRowParams p q δ next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q θ
  have hResidual :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal
        G P Q θ := by
    dsimp [G, C, θ]
    exact
      SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_mixedThreeRowParams
        (C :=
          SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData.toCoherentDegreeBlockBasisData
            canonicalSliceJohnsonFullLiftedHarmonicCoherentDegreeBlockFinrankBasisData)
        (P := P) (Q := Q) p q δ next
        hp hCardP hCardQ hnext
  have hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈ support →
          idx' ∈ support →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator θ
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator θ
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0 := by
    intro idx idx' hidx hidx' hne row row'
    by_cases hWitness :
        ∃ a b :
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
              row'.1.2 = b.2.1.1
    · rcases hWitness with
        ⟨a, b, hlabel, hlabel', hrawRow, hrowLeft, hcountLeft,
          hrowRight, hcountRight⟩
      simpa [θ] using
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_raw_row_witness_mixedThreeRowParams
          (G := G) (P := P) (Q := Q)
          p q δ next hp hCardP hCardQ hnext
          idx idx' a b hlabel hlabel' hne hrawRow
          row row' hrowLeft hcountLeft hrowRight hcountRight
    · exact
        hResidual idx idx' hidx hidx' hne row row' hWitness
  let Rinv :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_mixedThreeRowParams
      (G := G) (P := P) (Q := Q) p q δ next
      hp hCardP hCardQ hnext hBlock
  exact
    mixedThreeRowParams_compatibleSignedThreeProjection_operatorGap_ge_one_third_of_baseCdf_rowSpaceFineResolution
      (P := P) (Q := Q)
      (ι := {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
      p q δ next hp hCardP hCardQ hnext
      (fun idx => idx.1)
      (FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution
        Rinv)
      (by
        intro idx
        exact le_rfl)
      (FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_on_rowSpace_of_mixedThreeRow_activeBlockOrthogonal
        (P := P) (Q := Q)
        (ι := {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
        p q δ next hp hCardP hCardQ hnext
        (fun idx => idx.1)
        (by
          intro a b h
          exact Subtype.ext h)
        Rinv
        (by
          intro idx
          exact le_rfl)
        (by
          intro a b hab row row'
          exact
            hBlock a.1 b.1
              (Finset.mem_coe.mp a.2)
              (Finset.mem_coe.mp b.2)
              (by
                intro h
                exact hab (Subtype.ext h))
              row row'))

end SignedAllocationState
end KTV.Johnson
