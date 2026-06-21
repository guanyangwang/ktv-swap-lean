import KTV.Johnson.SignedAllocation.SectorAction

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

noncomputable def conditionalBlockAverage
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (i j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q) : Rat :=
  θ.transitionProb i (x.rowBCount i) j t *
    productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t
      (x.rowA i)ᶜ (x.rowB i)ᶜ
      (fun A' B' => h.lift A' * g.lift B')

noncomputable def conditionalBlockProjection
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (i j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m) :
    SignedAllocationState P Q → Rat :=
  fun x => conditionalBlockAverage θ i j t h g x

noncomputable def threeProjectionBlockOperator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m) :
    SignedAllocationState P Q → Rat :=
  fun x =>
    blockGenerator h g j t x +
      ∑ i ∈ (Finset.univ.filter fun i : Fin 3 => i ≠ j),
        conditionalBlockProjection θ i j t h g x

noncomputable def threeProjectionSectorOperator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat) :
    SignedAllocationState P Q → Rat :=
  fun x =>
    ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
      coeff j t * threeProjectionBlockOperator θ j t h g x

noncomputable def rowProjectionBlockModel
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (i j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m) :
    SignedAllocationState P Q → Rat :=
  if i = j then blockGenerator h g j t else conditionalBlockProjection θ i j t h g

theorem finiteCondExp_rowSigmaKey_blockGenerator_self
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (j : Fin 3) (t : Nat) :
    finiteCondExp (rowSigmaKey (P := P) (Q := Q) j)
        (blockGenerator h g j t) =
      blockGenerator h g j t := by
  apply finiteCondExp_eq_of_factors
    (F := fun row : Finset P × Finset Q =>
      if row.2.card = t then h.lift row.1 * g.lift row.2 else 0)
  intro x
  simp [rowSigmaKey, blockGenerator]

/-- Compatibility with the affine row-size constraint encoded by `θ`.  The
finite-fiber counting formula for Section 5.3/5.4 harmonic-sector is naturally a statement on this
subtype, not on the full function space of arbitrary signed allocations. -/
def CompatibleWith
    [Fintype P] [Fintype Q] (θ : SectorParams)
    (x : SignedAllocationState P Q) : Prop :=
  ∀ i : Fin 3, x.rowCompatible θ i

abbrev CompatibleSignedAllocationState
    (P Q : Type*) [Fintype P] [Fintype Q] (θ : SectorParams) :=
  {x : SignedAllocationState P Q // x.CompatibleWith θ}

noncomputable instance instFintypeCompatibleSignedAllocationState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) :
    Fintype (CompatibleSignedAllocationState P Q θ) := by
  classical
  infer_instance

noncomputable instance instDecidableEqCompatibleSignedAllocationState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) :
    DecidableEq (CompatibleSignedAllocationState P Q θ) := by
  classical
  infer_instance

theorem rowSum_toBinaryMatrix_of_compatible_linear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = p)
    (hCompat : x.CompatibleWith (linearThreeRowParams p (Fintype.card Q) d next))
    (i : Fin 3) :
    rowSum (toBinaryMatrix x) i = p - d i := by
  rw [rowSum_eq_sum_ite]
  rw [Fintype.sum_sum_type]
  let plusCount : Nat :=
    ∑ p₀ : P, if toBinaryMatrix x i (Sum.inl p₀) = true then 1 else 0
  let minusCount : Nat :=
    ∑ q₀ : Q, if toBinaryMatrix x i (Sum.inr q₀) = true then 1 else 0
  change plusCount + minusCount = p - d i
  have hPlus :
      plusCount + (x.rowA i).card = Fintype.card P := by
    simpa [plusCount] using plus_row_count_add_rowA_card_toBinaryMatrix
      (P := P) (Q := Q) x i
  have hMinus : minusCount = x.rowBCount i := by
    simpa [minusCount] using minus_row_count_toBinaryMatrix
      (P := P) (Q := Q) x i
  have hCompatI := hCompat i
  have hRowA : (x.rowA i).card = x.rowBCount i + d i := by
    simpa [CompatibleWith, rowCompatible, rowBCount, linearThreeRowParams,
      linearA] using hCompatI
  rw [hMinus]
  omega

theorem toBinaryMatrix_isState_of_compatible_linear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hCompat : x.CompatibleWith (linearThreeRowParams p q d next)) :
    (signedFixedMarginModel P Q p d).IsState
      (toBinaryMatrix x) := by
  constructor
  · intro i
    have hCompat' :
        x.CompatibleWith
          (linearThreeRowParams p (Fintype.card Q) d next) := by
      simpa [hCardQ] using hCompat
    exact rowSum_toBinaryMatrix_of_compatible_linear
      (P := P) (Q := Q) p d next x hCardP hCompat' i
  · intro c
    cases c with
    | inl p₀ =>
        simp [signedFixedMarginModel,
          colSum_toBinaryMatrix_inl (P := P) (Q := Q) x p₀]
    | inr q₀ =>
        simp [signedFixedMarginModel,
          colSum_toBinaryMatrix_inr (P := P) (Q := Q) x q₀]

noncomputable def compatibleToFixedMarginState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next)) :
    FixedMarginState (signedFixedMarginModel P Q p d) :=
  ⟨toBinaryMatrix x.1,
    toBinaryMatrix_isState_of_compatible_linear
      (P := P) (Q := Q) p q d next x.1 hCardP hCardQ x.2⟩

theorem ofBinaryMatrix_rowCompatible_of_signedFixedMargin_isState_linear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hD : ∀ i : Fin 3, d i ≤ p)
    (X : BinaryMatrix (Fin 3) (P ⊕ Q))
    (hState : (signedFixedMarginModel P Q p d).IsState X)
    (i : Fin 3) :
    (ofBinaryMatrix X).rowCompatible (linearThreeRowParams p q d next) i := by
  let x : SignedAllocationState P Q := ofBinaryMatrix X
  have hRecover : toBinaryMatrix x = X := by
    exact toBinaryMatrix_ofBinaryMatrix_of_signedFixedMargin_isState
      (P := P) (Q := Q) p d X hState
  have hRow : rowSum (toBinaryMatrix x) i = p - d i := by
    rw [hRecover]
    exact hState.1 i
  rw [rowSum_eq_sum_ite] at hRow
  rw [Fintype.sum_sum_type] at hRow
  let plusCount : Nat :=
    ∑ p₀ : P, if toBinaryMatrix x i (Sum.inl p₀) = true then 1 else 0
  let minusCount : Nat :=
    ∑ q₀ : Q, if toBinaryMatrix x i (Sum.inr q₀) = true then 1 else 0
  change plusCount + minusCount = p - d i at hRow
  have hPlus : plusCount + (x.rowA i).card = p := by
    simpa [plusCount, hCardP] using
      plus_row_count_add_rowA_card_toBinaryMatrix (P := P) (Q := Q) x i
  have hMinus : minusCount = x.rowBCount i := by
    simpa [minusCount] using
      minus_row_count_toBinaryMatrix (P := P) (Q := Q) x i
  change x.rowCompatible (linearThreeRowParams p q d next) i
  unfold rowCompatible
  simp only [linearThreeRowParams, linearA]
  rw [hMinus] at hRow
  have hDi := hD i
  omega

theorem ofBinaryMatrix_compatible_of_signedFixedMargin_isState_linear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hD : ∀ i : Fin 3, d i ≤ p)
    (X : BinaryMatrix (Fin 3) (P ⊕ Q))
    (hState : (signedFixedMarginModel P Q p d).IsState X) :
    (ofBinaryMatrix X).CompatibleWith (linearThreeRowParams p q d next) := by
  intro i
  exact ofBinaryMatrix_rowCompatible_of_signedFixedMargin_isState_linear
    (P := P) (Q := Q) p q d next hCardP hD X hState i

noncomputable def fixedMarginToCompatibleSignedAllocationState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hD : ∀ i : Fin 3, d i ≤ p)
    (X : FixedMarginState (signedFixedMarginModel P Q p d)) :
    CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) :=
  ⟨ofBinaryMatrix X.1,
    ofBinaryMatrix_compatible_of_signedFixedMargin_isState_linear
      (P := P) (Q := Q) p q d next hCardP hD X.1 X.2⟩

theorem fixedMarginToCompatibleSignedAllocationState_compatibleToFixedMarginState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next)) :
    fixedMarginToCompatibleSignedAllocationState
        (P := P) (Q := Q) p q d next hCardP hD
        (compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ x) = x := by
  apply Subtype.ext
  simp [fixedMarginToCompatibleSignedAllocationState, compatibleToFixedMarginState,
    ofBinaryMatrix_toBinaryMatrix]

theorem compatibleToFixedMarginState_fixedMarginToCompatibleSignedAllocationState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p)
    (X : FixedMarginState (signedFixedMarginModel P Q p d)) :
    compatibleToFixedMarginState
        (P := P) (Q := Q) p q d next hCardP hCardQ
        (fixedMarginToCompatibleSignedAllocationState
          (P := P) (Q := Q) p q d next hCardP hD X) = X := by
  apply Subtype.ext
  exact toBinaryMatrix_ofBinaryMatrix_of_signedFixedMargin_isState
    (P := P) (Q := Q) p d X.1 X.2

noncomputable def compatibleSignedAllocationFixedMarginEquiv
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p) :
    CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) ≃
      FixedMarginState (signedFixedMarginModel P Q p d) where
  toFun := compatibleToFixedMarginState
    (P := P) (Q := Q) p q d next hCardP hCardQ
  invFun := fixedMarginToCompatibleSignedAllocationState
    (P := P) (Q := Q) p q d next hCardP hD
  left_inv :=
    fixedMarginToCompatibleSignedAllocationState_compatibleToFixedMarginState
      (P := P) (Q := Q) p q d next hCardP hCardQ hD
  right_inv :=
    compatibleToFixedMarginState_fixedMarginToCompatibleSignedAllocationState
      (P := P) (Q := Q) p q d next hCardP hCardQ hD

noncomputable def compatibleSignedOrderedRectangleSwapStep
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p)
    (idx : OrderedRectangleIndex (Fin 3) (P ⊕ Q))
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next)) :
    CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) :=
  fixedMarginToCompatibleSignedAllocationState
    (P := P) (Q := Q) p q d next hCardP hD
    ((FixedMarginSwapProposalData.allOrderedRectangles
      (signedFixedMarginModel P Q p d)).stepOnState idx
        (compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ x))

theorem compatibleSignedOrderedRectangleSwapStep_conjugates_fixedMargin
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p) :
    StepConjugates
      (compatibleSignedAllocationFixedMarginEquiv
        (P := P) (Q := Q) p q d next hCardP hCardQ hD)
      (compatibleSignedOrderedRectangleSwapStep
        (P := P) (Q := Q) p q d next hCardP hCardQ hD)
      ((FixedMarginSwapProposalData.allOrderedRectangles
        (signedFixedMarginModel P Q p d)).stepOnState) := by
  intro idx x
  unfold compatibleSignedOrderedRectangleSwapStep
  change
    ((FixedMarginSwapProposalData.allOrderedRectangles
      (signedFixedMarginModel P Q p d)).stepOnState idx
        (compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ x)) =
      compatibleToFixedMarginState
        (P := P) (Q := Q) p q d next hCardP hCardQ
        (fixedMarginToCompatibleSignedAllocationState
          (P := P) (Q := Q) p q d next hCardP hD
          ((FixedMarginSwapProposalData.allOrderedRectangles
            (signedFixedMarginModel P Q p d)).stepOnState idx
              (compatibleToFixedMarginState
                (P := P) (Q := Q) p q d next hCardP hCardQ x)))
  rw [compatibleToFixedMarginState_fixedMarginToCompatibleSignedAllocationState]

noncomputable def compatibleSignedOrderedRectangleSwapKernel
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Nonempty (P ⊕ Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p) :
    FiniteMarkovKernel
      (CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next)) :=
  deterministicProposalKernel
    (compatibleSignedOrderedRectangleSwapStep
      (P := P) (Q := Q) p q d next hCardP hCardQ hD)

noncomputable def compatibleSignedOrderedRectangleSwapOperator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Nonempty (P ⊕ Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p) :
    (CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) →
      (CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :=
  (compatibleSignedOrderedRectangleSwapKernel
    (P := P) (Q := Q) p q d next hCardP hCardQ hD).apply

theorem transportOperator_compatibleSignedOrderedRectangleSwapOperator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Nonempty (P ⊕ Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p) :
    transportOperator
        (compatibleSignedAllocationFixedMarginEquiv
          (P := P) (Q := Q) p q d next hCardP hCardQ hD)
        (compatibleSignedOrderedRectangleSwapOperator
          (P := P) (Q := Q) p q d next hCardP hCardQ hD) =
      fixedMarginOrderedRectangleSwapOperator
        (signedFixedMarginModel P Q p d) := by
  unfold compatibleSignedOrderedRectangleSwapOperator
    compatibleSignedOrderedRectangleSwapKernel
    fixedMarginOrderedRectangleSwapOperator
    fixedMarginOrderedRectangleSwapKernel
    FixedMarginSwapProposalData.kernel
  exact transportOperator_deterministicProposalKernel_apply_of_conjugates
    (Ω := CompatibleSignedAllocationState P Q
      (linearThreeRowParams p q d next))
    (Ω' := FixedMarginState (signedFixedMarginModel P Q p d))
    (compatibleSignedAllocationFixedMarginEquiv
      (P := P) (Q := Q) p q d next hCardP hCardQ hD)
    (compatibleSignedOrderedRectangleSwapStep_conjugates_fixedMargin
      (P := P) (Q := Q) p q d next hCardP hCardQ hD)

theorem compatibleSignedOrderedRectangleSwapOperator_eq_transport_symm_fixedMargin
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Nonempty (P ⊕ Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p) :
    compatibleSignedOrderedRectangleSwapOperator
        (P := P) (Q := Q) p q d next hCardP hCardQ hD =
      transportOperator
        (compatibleSignedAllocationFixedMarginEquiv
          (P := P) (Q := Q) p q d next hCardP hCardQ hD).symm
        (fixedMarginOrderedRectangleSwapOperator
          (signedFixedMarginModel P Q p d)) := by
  let e :=
    compatibleSignedAllocationFixedMarginEquiv
      (P := P) (Q := Q) p q d next hCardP hCardQ hD
  have h :=
    congrArg (fun T => transportOperator e.symm T)
      (transportOperator_compatibleSignedOrderedRectangleSwapOperator
        (P := P) (Q := Q) p q d next hCardP hCardQ hD)
  simpa [e, transportOperator_symm_transportOperator] using h

def compatibleRowSigmaKey
    [Fintype P] [Fintype Q] (θ : SectorParams) (i : Fin 3)
    (x : CompatibleSignedAllocationState P Q θ) : Finset P × Finset Q :=
  rowSigmaKey (P := P) (Q := Q) i x.1

theorem fixedMarginRowPairOutsideKey_compatibleToFixedMarginState_eq_iff_compatibleRowSigmaKey
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (pair : OrderedDistinctPair (Fin 3)) (i : Fin 3)
    (hi₁ : i ≠ pair.1.1) (hi₂ : i ≠ pair.1.2)
    (x y :
      CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next)) :
    fixedMarginRowPairOutsideKey
        (M := signedFixedMarginModel P Q p d) pair
        (compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ y) =
      fixedMarginRowPairOutsideKey
        (M := signedFixedMarginModel P Q p d) pair
        (compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ x) ↔
    compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i y =
      compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x := by
  constructor
  · intro hKey
    have hRows :=
      (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
        (M := signedFixedMarginModel P Q p d) pair
        (compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ x)
        (compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ y)).mp hKey
    have hBinary :
        ∀ c : P ⊕ Q, toBinaryMatrix y.1 i c = toBinaryMatrix x.1 i c := by
      intro c
      simpa [compatibleToFixedMarginState] using hRows i hi₁ hi₂ c
    have hRaw :
        rowSigmaKey (P := P) (Q := Q) i y.1 =
          rowSigmaKey (P := P) (Q := Q) i x.1 :=
      (rowSigmaKey_eq_iff_toBinaryMatrix_row_eq
        (P := P) (Q := Q) x.1 y.1 i).mpr hBinary
    simpa [compatibleRowSigmaKey] using hRaw
  · intro hSigma
    have hRaw :
        rowSigmaKey (P := P) (Q := Q) i y.1 =
          rowSigmaKey (P := P) (Q := Q) i x.1 := by
      simpa [compatibleRowSigmaKey] using hSigma
    have hBinary :
        ∀ c : P ⊕ Q, toBinaryMatrix y.1 i c = toBinaryMatrix x.1 i c :=
      (rowSigmaKey_eq_iff_toBinaryMatrix_row_eq
        (P := P) (Q := Q) x.1 y.1 i).mp hRaw
    apply
      (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
        (M := signedFixedMarginModel P Q p d) pair
        (compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ x)
        (compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ y)).mpr
    intro r hr₁ hr₂ c
    have hri : r = i :=
      fin3_eq_of_ne_two_rows
        (i := i) (left := pair.1.1) (right := pair.1.2) (r := r)
        hi₁ hi₂ pair.2 hr₁ hr₂
    subst r
    simpa [compatibleToFixedMarginState] using hBinary c

theorem fixedMarginRowPairHeatBathOperator_eq_transport_compatibleRowSigmaKey
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p)
    (pair : OrderedDistinctPair (Fin 3)) (i : Fin 3)
    (hi₁ : i ≠ pair.1.1) (hi₂ : i ≠ pair.1.2) :
    fixedMarginRowPairHeatBathOperator
        (M := signedFixedMarginModel P Q p d) pair =
      transportOperator
        (compatibleSignedAllocationFixedMarginEquiv
          (P := P) (Q := Q) p q d next hCardP hCardQ hD)
        (finiteCondExp
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) i)) := by
  let e :=
    compatibleSignedAllocationFixedMarginEquiv
      (P := P) (Q := Q) p q d next hCardP hCardQ hD
  unfold fixedMarginRowPairHeatBathOperator
  rw [transportOperator_finiteCondExp]
  funext f
  apply finiteCondExp_eq_of_same_fibers
  intro X Y
  have hBridge :=
    fixedMarginRowPairOutsideKey_compatibleToFixedMarginState_eq_iff_compatibleRowSigmaKey
      (P := P) (Q := Q) p q d next hCardP hCardQ pair i hi₁ hi₂
      (e.symm X) (e.symm Y)
  have hX :
      compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ (e.symm X) = X :=
    e.apply_symm_apply X
  have hY :
      compatibleToFixedMarginState
          (P := P) (Q := Q) p q d next hCardP hCardQ (e.symm Y) = Y :=
    e.apply_symm_apply Y
  simpa [e, hX, hY] using hBridge

theorem fixedMarginRowPairHeatBathGenerator_eq_transport_compatibleRowSigmaKey
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hD : ∀ i : Fin 3, d i ≤ p)
    (pair : OrderedDistinctPair (Fin 3)) (i : Fin 3)
    (hi₁ : i ≠ pair.1.1) (hi₂ : i ≠ pair.1.2) :
    fixedMarginRowPairHeatBathGenerator
        (M := signedFixedMarginModel P Q p d) pair =
      transportOperator
        (compatibleSignedAllocationFixedMarginEquiv
          (P := P) (Q := Q) p q d next hCardP hCardQ hD)
        (projectionGenerator
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) i)) := by
  funext f X
  let e :=
    compatibleSignedAllocationFixedMarginEquiv
      (P := P) (Q := Q) p q d next hCardP hCardQ hD
  have hOp :=
    congrFun
      (congrFun
        (fixedMarginRowPairHeatBathOperator_eq_transport_compatibleRowSigmaKey
          (P := P) (Q := Q) p q d next hCardP hCardQ hD pair i hi₁ hi₂)
        f) X
  have hOp' :
      finiteCondExp
          (fixedMarginRowPairOutsideKey
            (M := signedFixedMarginModel P Q p d) pair) f X =
        finiteCondExp
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
          (pullFunction e f) (e.symm X) := by
    simpa [fixedMarginRowPairHeatBathOperator, transportOperator,
      pushFunction, pullFunction, e] using hOp
  unfold fixedMarginRowPairHeatBathGenerator projectionGenerator
    transportOperator pushFunction
  rw [hOp']
  simp [pullFunction, e]


end SignedAllocationState

end KTV.Johnson
