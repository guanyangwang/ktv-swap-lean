import KTV.Johnson.JohnsonHarmonic

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

noncomputable instance instFintypeSignedAllocationState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] :
    Fintype (SignedAllocationState P Q) :=
  Fintype.ofEquiv ((P → Fin 3) × (Q → Fin 3))
    (signedAllocationStateEquivProd (P := P) (Q := Q)).symm

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

def rowA [Fintype P] (x : SignedAllocationState P Q) (i : Fin 3) : Finset P :=
  Finset.univ.filter fun p => x.plusOwner p = i

def rowB [Fintype Q] (x : SignedAllocationState P Q) (i : Fin 3) : Finset Q :=
  Finset.univ.filter fun q => x.minusOwner q = i

def rowBCount [Fintype Q] (x : SignedAllocationState P Q) (i : Fin 3) : Nat :=
  (x.rowB i).card

theorem mem_rowA [Fintype P] (x : SignedAllocationState P Q) (i : Fin 3) (p : P) :
    p ∈ x.rowA i ↔ x.plusOwner p = i := by
  simp [rowA]

theorem mem_rowB [Fintype Q] (x : SignedAllocationState P Q) (i : Fin 3) (q : Q) :
    q ∈ x.rowB i ↔ x.minusOwner q = i := by
  simp [rowB]

theorem rowA_self_mem [Fintype P] (x : SignedAllocationState P Q) (p : P) :
    p ∈ x.rowA (x.plusOwner p) := by
  simp [rowA]

theorem rowB_self_mem [Fintype Q] (x : SignedAllocationState P Q) (q : Q) :
    q ∈ x.rowB (x.minusOwner q) := by
  simp [rowB]

theorem rowA_disjoint_of_ne [Fintype P] (x : SignedAllocationState P Q)
    {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (x.rowA i) (x.rowA j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rw [mem_rowA] at hpi hpj
  exact hij (hpi.symm.trans hpj)

theorem rowB_disjoint_of_ne [Fintype Q] (x : SignedAllocationState P Q)
    {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (x.rowB i) (x.rowB j) := by
  rw [Finset.disjoint_left]
  intro q hqi hqj
  rw [mem_rowB] at hqi hqj
  exact hij (hqi.symm.trans hqj)

theorem rowA_subset_compl_of_ne
    [Fintype P] [DecidableEq P] (x : SignedAllocationState P Q)
    {i j : Fin 3} (hij : j ≠ i) :
    x.rowA j ⊆ (x.rowA i)ᶜ := by
  exact Finset.subset_compl_iff_disjoint_right.mpr
    (rowA_disjoint_of_ne (P := P) (Q := Q) x hij)

theorem rowB_subset_compl_of_ne
    [Fintype Q] [DecidableEq Q] (x : SignedAllocationState P Q)
    {i j : Fin 3} (hij : j ≠ i) :
    x.rowB j ⊆ (x.rowB i)ᶜ := by
  exact Finset.subset_compl_iff_disjoint_right.mpr
    (rowB_disjoint_of_ne (P := P) (Q := Q) x hij)

def matchesRow [Fintype P] [Fintype Q] (x : SignedAllocationState P Q)
    (θ : SectorParams) (i : Fin 3) (s : Nat) : Prop :=
  (x.rowA i).card = θ.aSize i s ∧ (x.rowB i).card = s

def rowCompatible [Fintype P] [Fintype Q] (x : SignedAllocationState P Q)
    (θ : SectorParams) (i : Fin 3) : Prop :=
  (x.rowA i).card = θ.aSize i (x.rowBCount i)

def signedCountVector [Fintype Q] (x : SignedAllocationState P Q) : CountVector3 :=
  fun i => x.rowBCount i

theorem rowBCount_le_card [Fintype Q]
    (x : SignedAllocationState P Q) (i : Fin 3) :
    x.rowBCount i ≤ Fintype.card Q := by
  unfold rowBCount
  exact Finset.card_le_univ (x.rowB i)

theorem sum_rowBCount_eq_card [Fintype Q]
    (x : SignedAllocationState P Q) :
    (∑ i : Fin 3, x.rowBCount i) = Fintype.card Q := by
  classical
  unfold rowBCount rowB
  calc
    (∑ i : Fin 3,
        (Finset.univ.filter fun q : Q => x.minusOwner q = i).card)
        =
      ∑ i : Fin 3, ∑ q : Q, if x.minusOwner q = i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.card_filter]
    _ =
      ∑ q : Q, ∑ i : Fin 3, if x.minusOwner q = i then 1 else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ _q : Q, 1 := by
        apply Finset.sum_congr rfl
        intro q _
        generalize hk : x.minusOwner q = k
        fin_cases k <;> simp [Fin.sum_univ_three]
    _ = Fintype.card Q := by
        simp

theorem countTotal_signedCountVector [Fintype Q]
    (x : SignedAllocationState P Q) :
    countTotal (signedCountVector x) = Fintype.card Q := by
  unfold countTotal signedCountVector
  exact sum_rowBCount_eq_card (P := P) (Q := Q) x

def signedCountSimplexOfCard [Fintype Q]
    (q : Nat) (hCardQ : Fintype.card Q = q)
    (x : SignedAllocationState P Q) : CountSimplex3 q := by
  refine ⟨fun i => ⟨x.rowBCount i, ?_⟩, ?_⟩
  · have hle : x.rowBCount i ≤ q := by
      simpa [hCardQ] using rowBCount_le_card (P := P) (Q := Q) x i
    exact Nat.lt_succ_of_le hle
  · unfold boundedCountTotal
    change (∑ i : Fin 3, x.rowBCount i) = q
    simpa [hCardQ] using sum_rowBCount_eq_card (P := P) (Q := Q) x

@[simp]
theorem countCoord_signedCountSimplexOfCard [Fintype Q]
    (q : Nat) (hCardQ : Fintype.card Q = q)
    (x : SignedAllocationState P Q) (i : Fin 3) :
    countCoord i (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x) =
      x.rowBCount i := rfl

def countDependent [Fintype Q] (f : SignedAllocationState P Q → Rat) : Prop :=
  ∃ F : CountVector3 → Rat, ∀ x, f x = F (signedCountVector x)

def rowSigmaKey [Fintype P] [Fintype Q]
    (i : Fin 3) (x : SignedAllocationState P Q) : Finset P × Finset Q :=
  (x.rowA i, x.rowB i)

/-- The binary three-row encoding of a signed allocation.  A plus-column is
zero in its owner row and one in the other two rows; a minus-column is one in
its owner row and zero in the other two rows. -/
def toBinaryMatrix (x : SignedAllocationState P Q) :
    BinaryMatrix (Fin 3) (P ⊕ Q) :=
  fun i c =>
    match c with
    | Sum.inl p => decide (x.plusOwner p ≠ i)
    | Sum.inr q => decide (x.minusOwner q = i)

theorem toBinaryMatrix_inl_eq_false_iff [Fintype P]
    (x : SignedAllocationState P Q) (i : Fin 3) (p₀ : P) :
    toBinaryMatrix x i (Sum.inl p₀) = false ↔ p₀ ∈ x.rowA i := by
  simp [toBinaryMatrix, rowA]

theorem toBinaryMatrix_inr_eq_true_iff [Fintype Q]
    (x : SignedAllocationState P Q) (i : Fin 3) (q₀ : Q) :
    toBinaryMatrix x i (Sum.inr q₀) = true ↔ q₀ ∈ x.rowB i := by
  simp [toBinaryMatrix, rowB]

theorem toBinaryMatrix_inl_eq_iff_rowA_mem_iff [Fintype P]
    (x y : SignedAllocationState P Q) (i : Fin 3) (p₀ : P) :
    toBinaryMatrix y i (Sum.inl p₀) =
        toBinaryMatrix x i (Sum.inl p₀) ↔
      (p₀ ∈ y.rowA i ↔ p₀ ∈ x.rowA i) := by
  rw [← toBinaryMatrix_inl_eq_false_iff y i p₀,
    ← toBinaryMatrix_inl_eq_false_iff x i p₀]
  cases toBinaryMatrix y i (Sum.inl p₀) <;>
    cases toBinaryMatrix x i (Sum.inl p₀) <;> simp

theorem toBinaryMatrix_inr_eq_iff_rowB_mem_iff [Fintype Q]
    (x y : SignedAllocationState P Q) (i : Fin 3) (q₀ : Q) :
    toBinaryMatrix y i (Sum.inr q₀) =
        toBinaryMatrix x i (Sum.inr q₀) ↔
      (q₀ ∈ y.rowB i ↔ q₀ ∈ x.rowB i) := by
  rw [← toBinaryMatrix_inr_eq_true_iff y i q₀,
    ← toBinaryMatrix_inr_eq_true_iff x i q₀]
  cases toBinaryMatrix y i (Sum.inr q₀) <;>
    cases toBinaryMatrix x i (Sum.inr q₀) <;> simp

theorem rowSigmaKey_eq_iff_toBinaryMatrix_row_eq
    [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (x y : SignedAllocationState P Q) (i : Fin 3) :
    rowSigmaKey (P := P) (Q := Q) i y =
        rowSigmaKey (P := P) (Q := Q) i x ↔
      ∀ c : P ⊕ Q, toBinaryMatrix y i c = toBinaryMatrix x i c := by
  constructor
  · intro h c
    cases c with
    | inl p₀ =>
        have hA : y.rowA i = x.rowA i := congrArg Prod.fst h
        exact (toBinaryMatrix_inl_eq_iff_rowA_mem_iff x y i p₀).mpr
          (by rw [hA])
    | inr q₀ =>
        have hB : y.rowB i = x.rowB i := congrArg Prod.snd h
        exact (toBinaryMatrix_inr_eq_iff_rowB_mem_iff x y i q₀).mpr
          (by rw [hB])
  · intro h
    apply Prod.ext
    · ext p₀
      exact (toBinaryMatrix_inl_eq_iff_rowA_mem_iff x y i p₀).mp
        (h (Sum.inl p₀))
    · ext q₀
      exact (toBinaryMatrix_inr_eq_iff_rowB_mem_iff x y i q₀).mp
        (h (Sum.inr q₀))

/-- The fixed-margin model naturally associated with the signed-allocation
encoding for the linear three-row parameters. -/
def signedFixedMarginModel
    (P Q : Type*) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (d : Fin 3 → Nat) :
    FixedMarginModel (Fin 3) (P ⊕ Q) where
  rowTarget i := p - d i
  colTarget c :=
    match c with
    | Sum.inl _ => 2
    | Sum.inr _ => 1

theorem fin3_sum_ite_ne_eq_two (k : Fin 3) :
    (∑ r : Fin 3, if k ≠ r then (1 : Nat) else 0) = 2 := by
  fin_cases k <;> decide

theorem fin3_sum_ite_eq_eq_one (k : Fin 3) :
    (∑ r : Fin 3, if k = r then (1 : Nat) else 0) = 1 := by
  fin_cases k <;> decide

theorem fin3_false_owner_pattern_eq (k : Fin 3) :
    (if (decide (k ≠ (0 : Fin 3)) : Bool) = false then (0 : Fin 3)
      else if (decide (k ≠ (1 : Fin 3)) : Bool) = false then (1 : Fin 3)
      else (2 : Fin 3)) = k := by
  fin_cases k <;> decide

theorem fin3_true_owner_pattern_eq (k : Fin 3) :
    (if (decide (k = (0 : Fin 3)) : Bool) = true then (0 : Fin 3)
      else if (decide (k = (1 : Fin 3)) : Bool) = true then (1 : Fin 3)
      else (2 : Fin 3)) = k := by
  fin_cases k <;> decide

def plusOwnerOfBinaryMatrix (X : BinaryMatrix (Fin 3) (P ⊕ Q)) (p : P) :
    Fin 3 :=
  if X 0 (Sum.inl p) = false then 0
  else if X 1 (Sum.inl p) = false then 1
  else 2

def minusOwnerOfBinaryMatrix (X : BinaryMatrix (Fin 3) (P ⊕ Q)) (q : Q) :
    Fin 3 :=
  if X 0 (Sum.inr q) = true then 0
  else if X 1 (Sum.inr q) = true then 1
  else 2

def ofBinaryMatrix (X : BinaryMatrix (Fin 3) (P ⊕ Q)) :
    SignedAllocationState P Q where
  plusOwner := plusOwnerOfBinaryMatrix X
  minusOwner := minusOwnerOfBinaryMatrix X

theorem plusOwnerOfBinaryMatrix_toBinaryMatrix
    (x : SignedAllocationState P Q) (p : P) :
    plusOwnerOfBinaryMatrix (toBinaryMatrix x) p = x.plusOwner p := by
  unfold plusOwnerOfBinaryMatrix toBinaryMatrix
  exact fin3_false_owner_pattern_eq (x.plusOwner p)

theorem minusOwnerOfBinaryMatrix_toBinaryMatrix
    (x : SignedAllocationState P Q) (q : Q) :
    minusOwnerOfBinaryMatrix (toBinaryMatrix x) q = x.minusOwner q := by
  unfold minusOwnerOfBinaryMatrix toBinaryMatrix
  exact fin3_true_owner_pattern_eq (x.minusOwner q)

theorem ofBinaryMatrix_toBinaryMatrix
    (x : SignedAllocationState P Q) :
    ofBinaryMatrix (toBinaryMatrix x) = x := by
  cases x with
  | mk plusOwner minusOwner =>
      let y : SignedAllocationState P Q :=
        { plusOwner := plusOwner, minusOwner := minusOwner }
      change ofBinaryMatrix (toBinaryMatrix y) = y
      unfold ofBinaryMatrix
      have hPlus :
          plusOwnerOfBinaryMatrix (toBinaryMatrix y) = plusOwner := by
        funext p
        exact plusOwnerOfBinaryMatrix_toBinaryMatrix y p
      have hMinus :
          minusOwnerOfBinaryMatrix (toBinaryMatrix y) = minusOwner := by
        funext q
        exact minusOwnerOfBinaryMatrix_toBinaryMatrix y q
      rw [hPlus, hMinus]

theorem toBinaryMatrix_ofBinaryMatrix_apply_inl_of_colSum_eq_two
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (X : BinaryMatrix (Fin 3) (P ⊕ Q)) (p₀ : P)
    (hcol : colSum X (Sum.inl p₀) = 2) (i : Fin 3) :
    toBinaryMatrix (ofBinaryMatrix X) i (Sum.inl p₀) =
      X i (Sum.inl p₀) := by
  have hsum := hcol
  rw [colSum_eq_sum_ite, Fin.sum_univ_three] at hsum
  fin_cases i <;>
    cases h0 : X (0 : Fin 3) (Sum.inl p₀) <;>
    cases h1 : X (1 : Fin 3) (Sum.inl p₀) <;>
    cases h2 : X (2 : Fin 3) (Sum.inl p₀) <;>
    simp [toBinaryMatrix, ofBinaryMatrix, plusOwnerOfBinaryMatrix,
      h0, h1, h2] at hsum ⊢

theorem toBinaryMatrix_ofBinaryMatrix_apply_inr_of_colSum_eq_one
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (X : BinaryMatrix (Fin 3) (P ⊕ Q)) (q₀ : Q)
    (hcol : colSum X (Sum.inr q₀) = 1) (i : Fin 3) :
    toBinaryMatrix (ofBinaryMatrix X) i (Sum.inr q₀) =
      X i (Sum.inr q₀) := by
  have hsum := hcol
  rw [colSum_eq_sum_ite, Fin.sum_univ_three] at hsum
  fin_cases i <;>
    cases h0 : X (0 : Fin 3) (Sum.inr q₀) <;>
    cases h1 : X (1 : Fin 3) (Sum.inr q₀) <;>
    cases h2 : X (2 : Fin 3) (Sum.inr q₀) <;>
    simp [toBinaryMatrix, ofBinaryMatrix, minusOwnerOfBinaryMatrix,
      h0, h1, h2] at hsum ⊢

theorem toBinaryMatrix_ofBinaryMatrix_of_signedFixedMargin_isState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (d : Fin 3 → Nat)
    (X : BinaryMatrix (Fin 3) (P ⊕ Q))
    (hState : (signedFixedMarginModel P Q p d).IsState X) :
    toBinaryMatrix (ofBinaryMatrix X) = X := by
  funext i c
  cases c with
  | inl p₀ =>
      exact toBinaryMatrix_ofBinaryMatrix_apply_inl_of_colSum_eq_two
        (P := P) (Q := Q) X p₀
        (by simpa [signedFixedMarginModel] using hState.2 (Sum.inl p₀)) i
  | inr q₀ =>
      exact toBinaryMatrix_ofBinaryMatrix_apply_inr_of_colSum_eq_one
        (P := P) (Q := Q) X q₀
        (by simpa [signedFixedMarginModel] using hState.2 (Sum.inr q₀)) i

theorem colSum_toBinaryMatrix_inl
    [Fintype P] [Fintype Q] [DecidableEq (P ⊕ Q)]
    (x : SignedAllocationState P Q) (p₀ : P) :
    colSum (toBinaryMatrix x) (Sum.inl p₀) = 2 := by
  rw [colSum_eq_sum_ite]
  simpa [toBinaryMatrix] using fin3_sum_ite_ne_eq_two (x.plusOwner p₀)

theorem colSum_toBinaryMatrix_inr
    [Fintype P] [Fintype Q] [DecidableEq (P ⊕ Q)]
    (x : SignedAllocationState P Q) (q₀ : Q) :
  colSum (toBinaryMatrix x) (Sum.inr q₀) = 1 := by
  rw [colSum_eq_sum_ite]
  simp [toBinaryMatrix]

theorem minus_row_count_toBinaryMatrix
    [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) (i : Fin 3) :
    (∑ q : Q,
      if toBinaryMatrix x i (Sum.inr q) = true then 1 else 0) =
        x.rowBCount i := by
  unfold rowBCount rowB
  rw [Finset.card_filter]
  simp [toBinaryMatrix]

theorem plus_row_count_add_rowA_card_toBinaryMatrix
    [Fintype P] [DecidableEq P]
    (x : SignedAllocationState P Q) (i : Fin 3) :
    (∑ p : P,
      if toBinaryMatrix x i (Sum.inl p) = true then 1 else 0) +
        (x.rowA i).card = Fintype.card P := by
  unfold rowA
  rw [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  calc
    (∑ p : P,
        ((if toBinaryMatrix x i (Sum.inl p) = true then 1 else 0) +
          if x.plusOwner p = i then 1 else 0)) =
        ∑ _p : P, 1 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : x.plusOwner p = i <;> simp [toBinaryMatrix, h]
    _ = Fintype.card P := by
        simp

noncomputable def signedThreeProjectionAverage
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (f : SignedAllocationState P Q → Rat) :
    SignedAllocationState P Q → Rat :=
  threeProjectionAverage (fun i => rowSigmaKey (P := P) (Q := Q) i) f

noncomputable def signedThreeProjectionAverageLinear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] :
    (SignedAllocationState P Q → Rat) →ₗ[Rat]
      (SignedAllocationState P Q → Rat) :=
  threeProjectionAverageLinear (fun i => rowSigmaKey (P := P) (Q := Q) i)

@[simp]
theorem signedThreeProjectionAverageLinear_apply
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (f : SignedAllocationState P Q → Rat) (x : SignedAllocationState P Q) :
    signedThreeProjectionAverageLinear (P := P) (Q := Q) f x =
      signedThreeProjectionAverage (P := P) (Q := Q) f x := rfl

end SignedAllocationState

end KTV.Johnson
