import KTV.Johnson.SignedAllocation.HarmonicSectors

open scoped BigOperators

namespace KTV.Johnson

namespace SignedAllocationState

open SectorParams

variable {P Q : Type*}

/-- The fixed-margin model associated to signed allocations with integer
offsets.  A state with row minus-count `s_i` and plus false-owner count `a_i`
has row sum `p - a_i + s_i`; the mixed compatibility condition is
`a_i = s_i + delta_i`, hence row target `p - delta_i`. -/
def mixedSignedFixedMarginModel
    (P Q : Type*) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (delta : Fin 3 → Int) :
    FixedMarginModel (Fin 3) (P ⊕ Q) where
  rowTarget i := Int.toNat ((p : Int) - delta i)
  colTarget c :=
    match c with
    | Sum.inl _ => 2
    | Sum.inr _ => 1

theorem mixedSignedFixedMarginModel_colTarget_inl
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (delta : Fin 3 → Int) (a : P) :
    (mixedSignedFixedMarginModel P Q p delta).colTarget (Sum.inl a) = 2 := rfl

theorem mixedSignedFixedMarginModel_colTarget_inr
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (delta : Fin 3 → Int) (b : Q) :
    (mixedSignedFixedMarginModel P Q p delta).colTarget (Sum.inr b) = 1 := rfl

theorem rowSum_toBinaryMatrix_of_compatible_mixed
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = p)
    (hCompat :
      x.CompatibleWith (mixedThreeRowParams p (Fintype.card Q) delta next))
    (i : Fin 3) :
    rowSum (toBinaryMatrix x) i = Int.toNat ((p : Int) - delta i) := by
  rw [rowSum_eq_sum_ite]
  rw [Fintype.sum_sum_type]
  let plusCount : Nat :=
    ∑ p₀ : P, if toBinaryMatrix x i (Sum.inl p₀) = true then 1 else 0
  let minusCount : Nat :=
    ∑ q₀ : Q, if toBinaryMatrix x i (Sum.inr q₀) = true then 1 else 0
  change plusCount + minusCount = Int.toNat ((p : Int) - delta i)
  have hPlus :
      plusCount + (x.rowA i).card = p := by
    simpa [plusCount, hCardP] using
      plus_row_count_add_rowA_card_toBinaryMatrix (P := P) (Q := Q) x i
  have hMinus : minusCount = x.rowBCount i := by
    simpa [minusCount] using
      minus_row_count_toBinaryMatrix (P := P) (Q := Q) x i
  have hCompatI := hCompat i
  have hRowA :
      (x.rowA i).card =
        mixedLinearA p delta i (x.rowBCount i) := by
    simpa [CompatibleWith, rowCompatible, rowBCount, mixedThreeRowParams]
      using hCompatI
  have hALe : mixedLinearA p delta i (x.rowBCount i) ≤ p := by
    rw [← hRowA]
    simpa [hCardP] using Finset.card_le_univ (x.rowA i)
  have hMixed :=
    (mixedLinearA_le_p_iff (p := p) (δ := delta)
      (i := i) (s := x.rowBCount i)).mp hALe
  have hAcast :
      ((x.rowA i).card : Int) =
        (x.rowBCount i : Int) + delta i := by
    rw [hRowA]
    have hcast :=
      mixedLinearA_cast_eq_of_mixedFeasible
        (p := p) (q := Fintype.card Q) (δ := delta)
        (i := i) (s := x.rowBCount i)
        ⟨rowBCount_le_card (P := P) (Q := Q) x i, hMixed⟩
    simpa [mixedAInt] using hcast
  have hTargetNonneg : 0 ≤ (p : Int) - delta i := by
    have hsNonneg : (0 : Int) ≤ x.rowBCount i := by exact_mod_cast Nat.zero_le _
    omega
  have hTargetCast :
      ((Int.toNat ((p : Int) - delta i) : Nat) : Int) =
        (p : Int) - delta i :=
    Int.toNat_of_nonneg hTargetNonneg
  apply Int.ofNat.inj
  calc
    ((plusCount + minusCount : Nat) : Int) =
        (plusCount : Int) + (minusCount : Int) := by norm_num
    _ = (p : Int) - delta i := by
        rw [hMinus]
        omega
    _ = ((Int.toNat ((p : Int) - delta i) : Nat) : Int) := hTargetCast.symm

theorem toBinaryMatrix_isState_of_compatible_mixed
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hCompat : x.CompatibleWith (mixedThreeRowParams p q delta next)) :
    (mixedSignedFixedMarginModel P Q p delta).IsState
      (toBinaryMatrix x) := by
  constructor
  · intro i
    have hCompat' :
        x.CompatibleWith
          (mixedThreeRowParams p (Fintype.card Q) delta next) := by
      simpa [hCardQ] using hCompat
    simpa [mixedSignedFixedMarginModel] using
      rowSum_toBinaryMatrix_of_compatible_mixed
        (P := P) (Q := Q) p delta next x hCardP hCompat' i
  · intro c
    cases c with
    | inl a =>
        simp [mixedSignedFixedMarginModel,
          colSum_toBinaryMatrix_inl (P := P) (Q := Q) x a]
    | inr b =>
        simp [mixedSignedFixedMarginModel,
          colSum_toBinaryMatrix_inr (P := P) (Q := Q) x b]

noncomputable def mixedCompatibleToFixedMarginState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (x : CompatibleSignedAllocationState P Q
      (mixedThreeRowParams p q delta next)) :
    FixedMarginState (mixedSignedFixedMarginModel P Q p delta) :=
  ⟨toBinaryMatrix x.1,
    toBinaryMatrix_isState_of_compatible_mixed
      (P := P) (Q := Q) p q delta next x.1 hCardP hCardQ x.2⟩

theorem toBinaryMatrix_ofBinaryMatrix_of_mixedSigned_isState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (delta : Fin 3 → Int)
    (X : BinaryMatrix (Fin 3) (P ⊕ Q))
    (hState : (mixedSignedFixedMarginModel P Q p delta).IsState X) :
    toBinaryMatrix (ofBinaryMatrix X) = X := by
  funext i c
  cases c with
  | inl a =>
      exact toBinaryMatrix_ofBinaryMatrix_apply_inl_of_colSum_eq_two
        (P := P) (Q := Q) X a
        (by simpa [mixedSignedFixedMarginModel] using hState.2 (Sum.inl a)) i
  | inr b =>
      exact toBinaryMatrix_ofBinaryMatrix_apply_inr_of_colSum_eq_one
        (P := P) (Q := Q) X b
        (by simpa [mixedSignedFixedMarginModel] using hState.2 (Sum.inr b)) i

theorem ofBinaryMatrix_rowCompatible_of_mixedSigned_isState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p)
    (hRowTarget :
      ∀ i : Fin 3, 0 ≤ (p : Int) - delta i)
    (X : BinaryMatrix (Fin 3) (P ⊕ Q))
    (hState : (mixedSignedFixedMarginModel P Q p delta).IsState X)
    (i : Fin 3) :
    (ofBinaryMatrix X).rowCompatible (mixedThreeRowParams p q delta next) i := by
  let x : SignedAllocationState P Q := ofBinaryMatrix X
  have hRecover : toBinaryMatrix x = X := by
    exact toBinaryMatrix_ofBinaryMatrix_of_mixedSigned_isState
      (P := P) (Q := Q) p delta X hState
  have hRow : rowSum (toBinaryMatrix x) i =
      Int.toNat ((p : Int) - delta i) := by
    rw [hRecover]
    exact hState.1 i
  rw [rowSum_eq_sum_ite] at hRow
  rw [Fintype.sum_sum_type] at hRow
  let plusCount : Nat :=
    ∑ p₀ : P, if toBinaryMatrix x i (Sum.inl p₀) = true then 1 else 0
  let minusCount : Nat :=
    ∑ q₀ : Q, if toBinaryMatrix x i (Sum.inr q₀) = true then 1 else 0
  change plusCount + minusCount =
    Int.toNat ((p : Int) - delta i) at hRow
  have hPlus : plusCount + (x.rowA i).card = p := by
    simpa [plusCount, hCardP] using
      plus_row_count_add_rowA_card_toBinaryMatrix (P := P) (Q := Q) x i
  have hMinus : minusCount = x.rowBCount i := by
    simpa [minusCount] using
      minus_row_count_toBinaryMatrix (P := P) (Q := Q) x i
  have hTargetCast :
      ((Int.toNat ((p : Int) - delta i) : Nat) : Int) =
        (p : Int) - delta i :=
    Int.toNat_of_nonneg (hRowTarget i)
  have hAcast :
      ((x.rowA i).card : Int) =
        (x.rowBCount i : Int) + delta i := by
    have hRowInt :
        (plusCount : Int) + (minusCount : Int) =
          (p : Int) - delta i := by
      calc
        (plusCount : Int) + (minusCount : Int) =
            ((plusCount + minusCount : Nat) : Int) := by norm_num
        _ = ((Int.toNat ((p : Int) - delta i) : Nat) : Int) := by
              exact_mod_cast hRow
        _ = (p : Int) - delta i := hTargetCast
    rw [hMinus] at hRowInt
    omega
  have hMixedFeasible :
      0 ≤ mixedAInt delta i (x.rowBCount i) ∧
        mixedAInt delta i (x.rowBCount i) ≤ (p : Int) := by
    constructor
    · have hAcast' :
          mixedAInt delta i (x.rowBCount i) =
            ((x.rowA i).card : Int) := by
        simpa [mixedAInt] using hAcast.symm
      rw [hAcast']
      exact_mod_cast Nat.zero_le _
    · have hALe : (x.rowA i).card ≤ p := by
        simpa [hCardP] using Finset.card_le_univ (x.rowA i)
      have hAcast' : ((x.rowA i).card : Int) =
          mixedAInt delta i (x.rowBCount i) := by
        simpa [mixedAInt] using hAcast
      rw [← hAcast']
      exact_mod_cast hALe
  change (x.rowA i).card =
    (mixedThreeRowParams p q delta next).aSize i (x.rowBCount i)
  change (x.rowA i).card = mixedLinearA p delta i (x.rowBCount i)
  rw [mixedLinearA_eq_of_nonneg
    (p := p) (δ := delta) (i := i) (s := x.rowBCount i)
    hMixedFeasible.1]
  apply Int.ofNat.inj
  calc
    (((x.rowA i).card : Nat) : Int) =
        (x.rowBCount i : Int) + delta i := hAcast
    _ = ((Int.toNat (mixedAInt delta i (x.rowBCount i)) : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hMixedFeasible.1]
        simp [mixedAInt]

theorem ofBinaryMatrix_compatible_of_mixedSigned_isState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p)
    (hRowTarget :
      ∀ i : Fin 3, 0 ≤ (p : Int) - delta i)
    (X : BinaryMatrix (Fin 3) (P ⊕ Q))
    (hState : (mixedSignedFixedMarginModel P Q p delta).IsState X) :
    (ofBinaryMatrix X).CompatibleWith (mixedThreeRowParams p q delta next) := by
  intro i
  exact ofBinaryMatrix_rowCompatible_of_mixedSigned_isState
    (P := P) (Q := Q) p q delta next hCardP hRowTarget X hState i

noncomputable def mixedFixedMarginToCompatibleSignedAllocationState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p)
    (hRowTarget :
      ∀ i : Fin 3, 0 ≤ (p : Int) - delta i)
    (X : FixedMarginState (mixedSignedFixedMarginModel P Q p delta)) :
    CompatibleSignedAllocationState P Q (mixedThreeRowParams p q delta next) :=
  ⟨ofBinaryMatrix X.1,
    ofBinaryMatrix_compatible_of_mixedSigned_isState
      (P := P) (Q := Q) p q delta next hCardP hRowTarget X.1 X.2⟩

theorem mixedFixedMarginToCompatibleSignedAllocationState_compatibleToFixedMarginState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hRowTarget :
      ∀ i : Fin 3, 0 ≤ (p : Int) - delta i)
    (x : CompatibleSignedAllocationState P Q
      (mixedThreeRowParams p q delta next)) :
    mixedFixedMarginToCompatibleSignedAllocationState
        (P := P) (Q := Q) p q delta next hCardP hRowTarget
        (mixedCompatibleToFixedMarginState
          (P := P) (Q := Q) p q delta next hCardP hCardQ x) = x := by
  apply Subtype.ext
  simp [mixedFixedMarginToCompatibleSignedAllocationState,
    mixedCompatibleToFixedMarginState, ofBinaryMatrix_toBinaryMatrix]

theorem mixedCompatibleToFixedMarginState_fixedMarginToCompatibleSignedAllocationState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hRowTarget :
      ∀ i : Fin 3, 0 ≤ (p : Int) - delta i)
    (X : FixedMarginState (mixedSignedFixedMarginModel P Q p delta)) :
    mixedCompatibleToFixedMarginState
        (P := P) (Q := Q) p q delta next hCardP hCardQ
        (mixedFixedMarginToCompatibleSignedAllocationState
          (P := P) (Q := Q) p q delta next hCardP hRowTarget X) = X := by
  apply Subtype.ext
  exact toBinaryMatrix_ofBinaryMatrix_of_mixedSigned_isState
    (P := P) (Q := Q) p delta X.1 X.2

noncomputable def mixedCompatibleSignedAllocationFixedMarginEquiv
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hRowTarget :
      ∀ i : Fin 3, 0 ≤ (p : Int) - delta i) :
    CompatibleSignedAllocationState P Q (mixedThreeRowParams p q delta next) ≃
      FixedMarginState (mixedSignedFixedMarginModel P Q p delta) where
  toFun := mixedCompatibleToFixedMarginState
    (P := P) (Q := Q) p q delta next hCardP hCardQ
  invFun := mixedFixedMarginToCompatibleSignedAllocationState
    (P := P) (Q := Q) p q delta next hCardP hRowTarget
  left_inv :=
    mixedFixedMarginToCompatibleSignedAllocationState_compatibleToFixedMarginState
      (P := P) (Q := Q) p q delta next hCardP hCardQ hRowTarget
  right_inv :=
    mixedCompatibleToFixedMarginState_fixedMarginToCompatibleSignedAllocationState
      (P := P) (Q := Q) p q delta next hCardP hCardQ hRowTarget

theorem fixedMarginRowPairOutsideKey_mixedCompatibleToFixedMarginState_eq_iff_compatibleRowSigmaKey
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (pair : OrderedDistinctPair (Fin 3)) (i : Fin 3)
    (hi₁ : i ≠ pair.1.1) (hi₂ : i ≠ pair.1.2)
    (x y :
      CompatibleSignedAllocationState P Q (mixedThreeRowParams p q delta next)) :
    fixedMarginRowPairOutsideKey
        (M := mixedSignedFixedMarginModel P Q p delta) pair
        (mixedCompatibleToFixedMarginState
          (P := P) (Q := Q) p q delta next hCardP hCardQ y) =
      fixedMarginRowPairOutsideKey
        (M := mixedSignedFixedMarginModel P Q p delta) pair
        (mixedCompatibleToFixedMarginState
          (P := P) (Q := Q) p q delta next hCardP hCardQ x) ↔
    compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q delta next) i y =
      compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q delta next) i x := by
  constructor
  · intro hKey
    have hRows :=
      (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
        (M := mixedSignedFixedMarginModel P Q p delta) pair
        (mixedCompatibleToFixedMarginState
          (P := P) (Q := Q) p q delta next hCardP hCardQ x)
        (mixedCompatibleToFixedMarginState
          (P := P) (Q := Q) p q delta next hCardP hCardQ y)).mp hKey
    have hBinary :
        ∀ c : P ⊕ Q, toBinaryMatrix y.1 i c = toBinaryMatrix x.1 i c := by
      intro c
      simpa [mixedCompatibleToFixedMarginState] using hRows i hi₁ hi₂ c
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
        (M := mixedSignedFixedMarginModel P Q p delta) pair
        (mixedCompatibleToFixedMarginState
          (P := P) (Q := Q) p q delta next hCardP hCardQ x)
        (mixedCompatibleToFixedMarginState
          (P := P) (Q := Q) p q delta next hCardP hCardQ y)).mpr
    intro r hr₁ hr₂ c
    have hri : r = i :=
      fin3_eq_of_ne_two_rows
        (i := i) (left := pair.1.1) (right := pair.1.2) (r := r)
        hi₁ hi₂ pair.2 hr₁ hr₂
    subst r
    simpa [mixedCompatibleToFixedMarginState] using hBinary c

theorem fixedMarginRowPairHeatBathOperator_eq_transport_mixedCompatibleRowSigmaKey
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hRowTarget : ∀ i : Fin 3, 0 ≤ (p : Int) - delta i)
    (pair : OrderedDistinctPair (Fin 3)) (i : Fin 3)
    (hi₁ : i ≠ pair.1.1) (hi₂ : i ≠ pair.1.2) :
    fixedMarginRowPairHeatBathOperator
        (M := mixedSignedFixedMarginModel P Q p delta) pair =
      transportOperator
        (mixedCompatibleSignedAllocationFixedMarginEquiv
          (P := P) (Q := Q) p q delta next hCardP hCardQ hRowTarget)
        (finiteCondExp
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (mixedThreeRowParams p q delta next) i)) := by
  let e :=
    mixedCompatibleSignedAllocationFixedMarginEquiv
      (P := P) (Q := Q) p q delta next hCardP hCardQ hRowTarget
  unfold fixedMarginRowPairHeatBathOperator
  rw [transportOperator_finiteCondExp]
  funext f
  apply finiteCondExp_eq_of_same_fibers
  intro X Y
  have hBridge :=
    fixedMarginRowPairOutsideKey_mixedCompatibleToFixedMarginState_eq_iff_compatibleRowSigmaKey
      (P := P) (Q := Q) p q delta next hCardP hCardQ pair i hi₁ hi₂
      (e.symm X) (e.symm Y)
  have hX :
      mixedCompatibleToFixedMarginState
          (P := P) (Q := Q) p q delta next hCardP hCardQ (e.symm X) = X :=
    e.apply_symm_apply X
  have hY :
      mixedCompatibleToFixedMarginState
          (P := P) (Q := Q) p q delta next hCardP hCardQ (e.symm Y) = Y :=
    e.apply_symm_apply Y
  simpa [e, hX, hY] using hBridge

theorem fixedMarginDistinctRowPairHeatBathOperator_eq_transport_mixedCompatibleSignedThreeProjectionAverageLinear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (delta : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hRowTarget : ∀ i : Fin 3, 0 ≤ (p : Int) - delta i) :
    fixedMarginDistinctRowPairHeatBathOperator
        (mixedSignedFixedMarginModel P Q p delta) =
      transportOperator
        (mixedCompatibleSignedAllocationFixedMarginEquiv
          (P := P) (Q := Q) p q delta next hCardP hCardQ hRowTarget)
        (fun f => compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q delta next) f) := by
  let θ := mixedThreeRowParams p q delta next
  let M := mixedSignedFixedMarginModel P Q p delta
  let e :=
    mixedCompatibleSignedAllocationFixedMarginEquiv
      (P := P) (Q := Q) p q delta next hCardP hCardQ hRowTarget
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
              (fixedMarginRowPairHeatBathOperator_eq_transport_mixedCompatibleRowSigmaKey
                (P := P) (Q := Q) p q delta next hCardP hCardQ hRowTarget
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

end SignedAllocationState

end KTV.Johnson
