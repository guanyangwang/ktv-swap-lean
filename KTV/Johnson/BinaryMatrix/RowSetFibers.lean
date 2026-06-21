import KTV.Johnson.BinaryMatrix.Proposals

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

section BinaryMatrixModel

variable {Row Col : Type*} [Fintype Row] [DecidableEq Row]
  [Fintype Col] [DecidableEq Col]

/-- The row-pair heat-bath key: for a chosen ordered distinct row pair, remember
all entries outside the two chosen rows and forget the two active rows.  The
uniform conditional expectation on this key is the finite two-row heat bath. -/
def fixedMarginRowPairOutsideKey
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) :
    Row → Col → Option Bool :=
  fun r c =>
    if r = p.1.1 ∨ r = p.1.2 then
      none
    else
      some (X.1 r c)

/-- For a set of active rows, remember all rows outside the set and forget the
rows in the set.  This is the conditional-fiber key for the all-row three-row
reduction. -/
def fixedMarginRowSetOutsideKey
    {M : FixedMarginModel Row Col}
    (T : Finset Row) (X : FixedMarginState M) :
    Row → Col → Option Bool :=
  fun r c =>
    if r ∈ T then
      none
    else
      some (X.1 r c)

theorem fixedMarginRowPairOutsideKey_eq_iff_outside_rows
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X Y : FixedMarginState M) :
    fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X ↔
      ∀ r : Row, r ≠ p.1.1 → r ≠ p.1.2 →
        ∀ c : Col, Y.1 r c = X.1 r c := by
  constructor
  · intro h r hr₁ hr₂ c
    have hrc := congrFun (congrFun h r) c
    have hrow : ¬(r = p.1.1 ∨ r = p.1.2) := by
      intro hr
      exact hr.elim hr₁ hr₂
    simpa [fixedMarginRowPairOutsideKey, hrow] using hrc
  · intro h
    funext r c
    by_cases hrow : r = p.1.1 ∨ r = p.1.2
    · simp [fixedMarginRowPairOutsideKey, hrow]
    · have hr₁ : r ≠ p.1.1 := fun hr => hrow (Or.inl hr)
      have hr₂ : r ≠ p.1.2 := fun hr => hrow (Or.inr hr)
      simp [fixedMarginRowPairOutsideKey, hrow, h r hr₁ hr₂ c]

theorem fixedMarginRowSetOutsideKey_eq_iff_outside_rows
    {M : FixedMarginModel Row Col}
    (T : Finset Row) (X Y : FixedMarginState M) :
    fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T X ↔
      ∀ r : Row, r ∉ T → ∀ c : Col, Y.1 r c = X.1 r c := by
  constructor
  · intro h r hr c
    have hrc := congrFun (congrFun h r) c
    simpa [fixedMarginRowSetOutsideKey, hr] using hrc
  · intro h
    funext r c
    by_cases hr : r ∈ T
    · simp [fixedMarginRowSetOutsideKey, hr]
    · simp [fixedMarginRowSetOutsideKey, hr, h r hr c]

theorem rowSetOutsideColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
    {M : FixedMarginModel Row Col}
    (T : Finset Row) {X Y : FixedMarginState M}
    (h :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T X)
    (c : Col) :
    rowSetOutsideColumnCount Y.1 T c =
      rowSetOutsideColumnCount X.1 T c := by
  classical
  have hOutside :
      ∀ r : Row, r ∉ T → ∀ c : Col, Y.1 r c = X.1 r c :=
    (fixedMarginRowSetOutsideKey_eq_iff_outside_rows
      (M := M) T X Y).mp h
  unfold rowSetOutsideColumnCount
  apply Finset.sum_congr rfl
  intro r hr
  have hrT : r ∉ T := (Finset.mem_filter.mp hr).2
  rw [hOutside r hrT c]

theorem rowSetColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
    {M : FixedMarginModel Row Col}
    (T : Finset Row) {X Y : FixedMarginState M}
    (h :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T X)
    (c : Col) :
    rowSetColumnCount Y.1 T c =
      rowSetColumnCount X.1 T c := by
  have hCol : colSum Y.1 c = colSum X.1 c := by
    rw [Y.2.2 c, X.2.2 c]
  rw [colSum_eq_rowSetColumnCount_add_outside Y.1 T c,
    colSum_eq_rowSetColumnCount_add_outside X.1 T c] at hCol
  have hOutside :=
    rowSetOutsideColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
      (M := M) T h c
  omega

theorem fixedMarginRowSetColumnsWithActiveCount_eq_of_outsideKey_eq
    {M : FixedMarginModel Row Col}
    (T : Finset Row) {X Y : FixedMarginState M}
    (h :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T X)
    (k : Nat) :
    fixedMarginRowSetColumnsWithActiveCount Y.1 T k =
      fixedMarginRowSetColumnsWithActiveCount X.1 T k := by
  ext c
  simp [fixedMarginRowSetColumnsWithActiveCount,
    rowSetColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
      (M := M) T h c]

theorem fixedMarginRowSetSignedQColumns_eq_of_outsideKey_eq
    {M : FixedMarginModel Row Col}
    (T : Finset Row) {X Y : FixedMarginState M}
    (h :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T X) :
    fixedMarginRowSetSignedQColumns Y.1 T =
      fixedMarginRowSetSignedQColumns X.1 T :=
  fixedMarginRowSetColumnsWithActiveCount_eq_of_outsideKey_eq
    (M := M) T h 1

theorem fixedMarginRowSetSignedPColumns_eq_of_outsideKey_eq
    {M : FixedMarginModel Row Col}
    (T : Finset Row) {X Y : FixedMarginState M}
    (h :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T X) :
    fixedMarginRowSetSignedPColumns Y.1 T =
      fixedMarginRowSetSignedPColumns X.1 T :=
  fixedMarginRowSetColumnsWithActiveCount_eq_of_outsideKey_eq
    (M := M) T h 2

theorem fixedMarginRowSetForcedZeroColumns_eq_of_outsideKey_eq
    {M : FixedMarginModel Row Col}
    (T : Finset Row) {X Y : FixedMarginState M}
    (h :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T X) :
    fixedMarginRowSetForcedZeroColumns Y.1 T =
      fixedMarginRowSetForcedZeroColumns X.1 T :=
  fixedMarginRowSetColumnsWithActiveCount_eq_of_outsideKey_eq
    (M := M) T h 0

theorem fixedMarginRowSetForcedOneColumns_eq_of_outsideKey_eq
    {M : FixedMarginModel Row Col}
    (T : Finset Row) {X Y : FixedMarginState M}
    (h :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T X) :
    fixedMarginRowSetForcedOneColumns Y.1 T =
      fixedMarginRowSetForcedOneColumns X.1 T :=
  fixedMarginRowSetColumnsWithActiveCount_eq_of_outsideKey_eq
    (M := M) T h 3

abbrev FixedMarginRowSetSignedPType
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) :=
  {c : Col // c ∈ fixedMarginRowSetSignedPColumns X.1 T}

abbrev FixedMarginRowSetSignedQType
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) :=
  {c : Col // c ∈ fixedMarginRowSetSignedQColumns X.1 T}

noncomputable def fixedMarginRowSetDynamicColumns
    (X : BinaryMatrix Row Col) (T : Finset Row) : Finset Col :=
  fixedMarginRowSetSignedQColumns X T ∪
    fixedMarginRowSetSignedPColumns X T

abbrev FixedMarginRowSetAllPlusPType
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) :=
  {c : Col // c ∈ fixedMarginRowSetDynamicColumns X.1 T}

theorem fixedMarginRowSetSignedPType_card
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) :
    Fintype.card (FixedMarginRowSetSignedPType M T X) =
      (fixedMarginRowSetSignedPColumns X.1 T).card := by
  simp [FixedMarginRowSetSignedPType]

theorem fixedMarginRowSetSignedQType_card
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) :
    Fintype.card (FixedMarginRowSetSignedQType M T X) =
      (fixedMarginRowSetSignedQColumns X.1 T).card := by
  simp [FixedMarginRowSetSignedQType]

theorem fixedMarginRowSetAllPlusPType_card
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) :
    Fintype.card (FixedMarginRowSetAllPlusPType M T X) =
      (fixedMarginRowSetDynamicColumns X.1 T).card := by
  simp [FixedMarginRowSetAllPlusPType]

noncomputable def fixedMarginRowSetSignedPCard
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) : Nat :=
  (fixedMarginRowSetSignedPColumns X.1 T).card

noncomputable def fixedMarginRowSetSignedQCard
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) : Nat :=
  (fixedMarginRowSetSignedQColumns X.1 T).card

noncomputable def fixedMarginRowSetAllPlusPCard
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) : Nat :=
  (fixedMarginRowSetDynamicColumns X.1 T).card

noncomputable def fixedMarginRowSetForcedOneCard
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) : Nat :=
  (fixedMarginRowSetForcedOneColumns X.1 T).card

noncomputable def fixedMarginRowSetDynamicRowTarget
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T) (i : Fin 3) : Nat :=
  M.rowTarget (O.rowOf i) - fixedMarginRowSetForcedOneCard M T X

noncomputable def fixedMarginRowSetSignedD
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T) : Fin 3 → Nat :=
  fun i =>
    fixedMarginRowSetSignedPCard M T X -
      fixedMarginRowSetDynamicRowTarget M T X O i

def fin3Total (d : Fin 3 → Nat) : Nat :=
  d 0 + d 1 + d 2

theorem fin3_bool_false_sum_eq_two_of_true_sum_eq_one
    (b : Fin 3 → Bool)
    (hTrue :
      (∑ i : Fin 3, if b i = true then (1 : Nat) else 0) = 1) :
    (∑ i : Fin 3, if b i = false then (1 : Nat) else 0) = 2 := by
  rw [Fin.sum_univ_three] at hTrue ⊢
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    simp [h0, h1, h2] at hTrue ⊢

theorem fin3_bool_false_sum_eq_one_of_true_sum_eq_two
    (b : Fin 3 → Bool)
    (hTrue :
      (∑ i : Fin 3, if b i = true then (1 : Nat) else 0) = 2) :
    (∑ i : Fin 3, if b i = false then (1 : Nat) else 0) = 1 := by
  rw [Fin.sum_univ_three] at hTrue ⊢
  cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
    simp [h0, h1, h2] at hTrue ⊢

noncomputable def fixedMarginRowSetAllPlusBit
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (i : Fin 3) (c : FixedMarginRowSetAllPlusPType M T base) : Bool :=
  if c.1 ∈ fixedMarginRowSetSignedQColumns base.1 T then
    !(Y.1 (O.rowOf i) c.1)
  else
    Y.1 (O.rowOf i) c.1

noncomputable def fixedMarginRowSetAllPlusD
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T) : Fin 3 → Nat :=
  fun i =>
    (Finset.univ.filter
      (fun c : FixedMarginRowSetAllPlusPType M T X =>
        fixedMarginRowSetAllPlusBit M T X X O i c = false)).card

theorem fixedMarginRowSetAllPlusBit_true_sum_base_eq_two
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T)
    (c : FixedMarginRowSetAllPlusPType M T X) :
    (∑ i : Fin 3,
        if fixedMarginRowSetAllPlusBit M T X X O i c = true then 1 else 0) = 2 := by
  classical
  have hcDyn : c.1 ∈ fixedMarginRowSetDynamicColumns X.1 T := c.2
  have hcUnion :
      c.1 ∈ fixedMarginRowSetSignedQColumns X.1 T ∨
        c.1 ∈ fixedMarginRowSetSignedPColumns X.1 T := by
    simpa [fixedMarginRowSetDynamicColumns] using
      (Finset.mem_union.mp hcDyn)
  by_cases hQ : c.1 ∈ fixedMarginRowSetSignedQColumns X.1 T
  · have hOrig :=
      fixedMarginRowSetSignedQ_colSum_order3 X.1 T O hQ
    have hFalse :=
      fin3_bool_false_sum_eq_two_of_true_sum_eq_one
        (fun i : Fin 3 => X.1 (O.rowOf i) c.1) hOrig
    simpa [fixedMarginRowSetAllPlusBit, hQ] using
      hFalse
  · have hP : c.1 ∈ fixedMarginRowSetSignedPColumns X.1 T := by
      exact hcUnion.elim (fun h => False.elim (hQ h)) id
    have hOrig :=
      fixedMarginRowSetSignedP_colSum_order3 X.1 T O hP
    simpa [fixedMarginRowSetAllPlusBit, hQ] using hOrig

theorem fixedMarginRowSetAllPlusBit_true_sum_eq_two_of_outsideKey_eq
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base)
    (c : FixedMarginRowSetAllPlusPType M T base) :
    (∑ i : Fin 3,
        if fixedMarginRowSetAllPlusBit M T base Y O i c = true then 1 else 0) = 2 := by
  classical
  have hcDyn : c.1 ∈ fixedMarginRowSetDynamicColumns base.1 T := c.2
  have hcUnion :
      c.1 ∈ fixedMarginRowSetSignedQColumns base.1 T ∨
        c.1 ∈ fixedMarginRowSetSignedPColumns base.1 T := by
    simpa [fixedMarginRowSetDynamicColumns] using
      (Finset.mem_union.mp hcDyn)
  by_cases hQ : c.1 ∈ fixedMarginRowSetSignedQColumns base.1 T
  · have hBaseCount : rowSetColumnCount base.1 T c.1 = 1 := by
      simpa [fixedMarginRowSetSignedQColumns] using
        (mem_fixedMarginRowSetColumnsWithActiveCount_iff base.1 T 1 c.1).mp hQ
    have hYCount : rowSetColumnCount Y.1 T c.1 = 1 := by
      rw [rowSetColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
        (M := M) T hY c.1, hBaseCount]
    have hOrig :
        (∑ i : Fin 3, if Y.1 (O.rowOf i) c.1 = true then 1 else 0) = 1 := by
      rw [← rowSetColumnCount_eq_sum_order3 Y.1 T O c.1]
      exact hYCount
    have hFalse :=
      fin3_bool_false_sum_eq_two_of_true_sum_eq_one
        (fun i : Fin 3 => Y.1 (O.rowOf i) c.1) hOrig
    simpa [fixedMarginRowSetAllPlusBit, hQ] using
      hFalse
  · have hP : c.1 ∈ fixedMarginRowSetSignedPColumns base.1 T := by
      exact hcUnion.elim (fun h => False.elim (hQ h)) id
    have hBaseCount : rowSetColumnCount base.1 T c.1 = 2 := by
      simpa [fixedMarginRowSetSignedPColumns] using
        (mem_fixedMarginRowSetColumnsWithActiveCount_iff base.1 T 2 c.1).mp hP
    have hYCount : rowSetColumnCount Y.1 T c.1 = 2 := by
      rw [rowSetColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
        (M := M) T hY c.1, hBaseCount]
    have hOrig :
        (∑ i : Fin 3, if Y.1 (O.rowOf i) c.1 = true then 1 else 0) = 2 := by
      rw [← rowSetColumnCount_eq_sum_order3 Y.1 T O c.1]
      exact hYCount
    simpa [fixedMarginRowSetAllPlusBit, hQ] using hOrig

theorem fixedMarginRowSetAllPlusBit_false_sum_base_eq_one
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T)
    (c : FixedMarginRowSetAllPlusPType M T X) :
    (∑ i : Fin 3,
        if fixedMarginRowSetAllPlusBit M T X X O i c = false then 1 else 0) = 1 := by
  classical
  have hTrue :=
    fixedMarginRowSetAllPlusBit_true_sum_base_eq_two
      (M := M) T X O c
  exact
    fin3_bool_false_sum_eq_one_of_true_sum_eq_two
      (fun i : Fin 3 => fixedMarginRowSetAllPlusBit M T X X O i c)
      hTrue

theorem fixedMarginRowSetAllPlusBit_false_sum_eq_one_of_outsideKey_eq
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base)
    (c : FixedMarginRowSetAllPlusPType M T base) :
    (∑ i : Fin 3,
        if fixedMarginRowSetAllPlusBit M T base Y O i c = false then 1 else 0) = 1 := by
  classical
  have hTrue :=
    fixedMarginRowSetAllPlusBit_true_sum_eq_two_of_outsideKey_eq
      (M := M) T base Y O hY c
  exact
    fin3_bool_false_sum_eq_one_of_true_sum_eq_two
      (fun i : Fin 3 => fixedMarginRowSetAllPlusBit M T base Y O i c)
      hTrue

theorem fin3Total_fixedMarginRowSetAllPlusD_eq_card
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T) :
  fin3Total (fixedMarginRowSetAllPlusD M T X O) =
      fixedMarginRowSetAllPlusPCard M T X := by
  classical
  let bit : Fin 3 → FixedMarginRowSetAllPlusPType M T X → Bool :=
    fun i c => fixedMarginRowSetAllPlusBit M T X X O i c
  have hEach :
      ∀ c : FixedMarginRowSetAllPlusPType M T X,
        (if bit 0 c = false then 1 else 0) +
            (if bit 1 c = false then 1 else 0) +
          (if bit 2 c = false then 1 else 0) = 1 := by
    intro c
    have h :=
      fixedMarginRowSetAllPlusBit_false_sum_base_eq_one
        (M := M) T X O c
    rw [Fin.sum_univ_three] at h
    simpa [bit] using h
  unfold fixedMarginRowSetAllPlusD fin3Total
  change
    (Finset.univ.filter
          (fun c : FixedMarginRowSetAllPlusPType M T X => bit 0 c = false)).card +
          (Finset.univ.filter
            (fun c : FixedMarginRowSetAllPlusPType M T X => bit 1 c = false)).card +
        (Finset.univ.filter
          (fun c : FixedMarginRowSetAllPlusPType M T X => bit 2 c = false)).card =
      fixedMarginRowSetAllPlusPCard M T X
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  calc
    (∑ c : FixedMarginRowSetAllPlusPType M T X, if bit 0 c = false then 1 else 0) +
          (∑ c : FixedMarginRowSetAllPlusPType M T X, if bit 1 c = false then 1 else 0) +
        (∑ c : FixedMarginRowSetAllPlusPType M T X, if bit 2 c = false then 1 else 0)
        =
      ∑ c : FixedMarginRowSetAllPlusPType M T X,
        ((if bit 0 c = false then 1 else 0) +
            (if bit 1 c = false then 1 else 0) +
          (if bit 2 c = false then 1 else 0)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = ∑ _c : FixedMarginRowSetAllPlusPType M T X, 1 := by
          apply Finset.sum_congr rfl
          intro c _
          exact hEach c
    _ = Fintype.card (FixedMarginRowSetAllPlusPType M T X) := by
          simp
    _ = fixedMarginRowSetAllPlusPCard M T X := by
          simp [fixedMarginRowSetAllPlusPCard,
            fixedMarginRowSetAllPlusPType_card M T X]

theorem fixedMarginRowSetAllPlus_hp
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T) :
    fixedMarginRowSetAllPlusPCard M T X =
      0 + fin3Total (fixedMarginRowSetAllPlusD M T X O) := by
  rw [Nat.zero_add]
  exact (fin3Total_fixedMarginRowSetAllPlusD_eq_card M T X O).symm

noncomputable def fixedMarginRowSetAllPlusToSignedMatrix
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T) :
    BinaryMatrix (Fin 3) (FixedMarginRowSetAllPlusPType M T base ⊕ PEmpty) :=
  fun i c =>
    match c with
    | Sum.inl pcol =>
        fixedMarginRowSetAllPlusBit M T base Y O i pcol
    | Sum.inr emptyCol =>
        PEmpty.elim emptyCol

noncomputable def fixedMarginRowSetAllPlusOfSignedMatrix
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetAllPlusPType M T base ⊕ PEmpty)) :
    BinaryMatrix Row Col := by
  classical
  exact fun r c =>
    if hr : r ∈ T then
      let i := O.indexOf r hr
      if hDyn : c ∈ fixedMarginRowSetDynamicColumns base.1 T then
        let pcol : FixedMarginRowSetAllPlusPType M T base := ⟨c, hDyn⟩
        if c ∈ fixedMarginRowSetSignedQColumns base.1 T then
          !(Y i (Sum.inl pcol))
        else
          Y i (Sum.inl pcol)
      else if c ∈ fixedMarginRowSetForcedOneColumns base.1 T then
        true
      else
        false
    else
      base.1 r c

theorem fixedMarginRowSetAllPlusToSignedMatrix_apply_inl
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (i : Fin 3) (c : FixedMarginRowSetAllPlusPType M T base) :
    fixedMarginRowSetAllPlusToSignedMatrix M T base Y O i (Sum.inl c) =
      fixedMarginRowSetAllPlusBit M T base Y O i c := by
  rfl

theorem fixedMarginRowSetAllPlusOfSignedMatrix_apply_of_not_mem
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetAllPlusPType M T base ⊕ PEmpty))
    {r : Row} (hr : r ∉ T) (c : Col) :
    fixedMarginRowSetAllPlusOfSignedMatrix M T base O Y r c =
      base.1 r c := by
  classical
  simp [fixedMarginRowSetAllPlusOfSignedMatrix, hr]

theorem fixedMarginRowSetSignedD_hp_of_dynamicRowTarget_sum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T)
    (hLe :
      ∀ i : Fin 3,
        fixedMarginRowSetDynamicRowTarget M T X O i ≤
          fixedMarginRowSetSignedPCard M T X)
    (hSum :
      (∑ i : Fin 3, fixedMarginRowSetDynamicRowTarget M T X O i) =
        2 * fixedMarginRowSetSignedPCard M T X +
          fixedMarginRowSetSignedQCard M T X) :
    fixedMarginRowSetSignedPCard M T X =
      fixedMarginRowSetSignedQCard M T X +
        fin3Total (fixedMarginRowSetSignedD M T X O) := by
  classical
  let p := fixedMarginRowSetSignedPCard M T X
  let q := fixedMarginRowSetSignedQCard M T X
  let dyn : Fin 3 → Nat :=
    fun i => fixedMarginRowSetDynamicRowTarget M T X O i
  have h0 : dyn 0 ≤ p := by simpa [dyn, p] using hLe 0
  have h1 : dyn 1 ≤ p := by simpa [dyn, p] using hLe 1
  have h2 : dyn 2 ≤ p := by simpa [dyn, p] using hLe 2
  have hSum3 : dyn 0 + dyn 1 + dyn 2 = 2 * p + q := by
    simpa [dyn, p, q, Fin.sum_univ_three] using hSum
  change
    p =
      q +
        ((p - dyn 0) + (p - dyn 1) + (p - dyn 2))
  have hSub0 : p - dyn 0 + dyn 0 = p := Nat.sub_add_cancel h0
  have hSub1 : p - dyn 1 + dyn 1 = p := Nat.sub_add_cancel h1
  have hSub2 : p - dyn 2 + dyn 2 = p := Nat.sub_add_cancel h2
  omega

noncomputable def fixedMarginRowSetMixedOffset
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T) : Fin 3 → Int :=
  fun i =>
    (fixedMarginRowSetSignedPCard M T X : Int) -
      (fixedMarginRowSetDynamicRowTarget M T X O i : Int)

theorem fixedMarginRowSetMixedOffset_nonneg_iff
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T) (i : Fin 3) :
    0 ≤ fixedMarginRowSetMixedOffset M T X O i ↔
      fixedMarginRowSetDynamicRowTarget M T X O i ≤
        fixedMarginRowSetSignedPCard M T X := by
  simp [fixedMarginRowSetMixedOffset]

theorem fixedMarginRowSetSignedD_cast_eq_mixedOffset_of_le
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T)
    (hLe :
      ∀ i : Fin 3,
        fixedMarginRowSetDynamicRowTarget M T X O i ≤
          fixedMarginRowSetSignedPCard M T X)
    (i : Fin 3) :
    (fixedMarginRowSetSignedD M T X O i : Int) =
      fixedMarginRowSetMixedOffset M T X O i := by
  simp [fixedMarginRowSetSignedD, fixedMarginRowSetMixedOffset,
    Nat.cast_sub (hLe i)]

theorem fixedMarginRowSetMixedOffset_sum_of_dynamicRowTarget_sum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T)
    (hSum :
      (∑ i : Fin 3, fixedMarginRowSetDynamicRowTarget M T X O i) =
        2 * fixedMarginRowSetSignedPCard M T X +
          fixedMarginRowSetSignedQCard M T X) :
    (∑ i : Fin 3, fixedMarginRowSetMixedOffset M T X O i) =
      (fixedMarginRowSetSignedPCard M T X : Int) -
        (fixedMarginRowSetSignedQCard M T X : Int) := by
  classical
  let p := fixedMarginRowSetSignedPCard M T X
  let q := fixedMarginRowSetSignedQCard M T X
  let dyn : Fin 3 → Nat :=
    fun i => fixedMarginRowSetDynamicRowTarget M T X O i
  have hSum3 : dyn 0 + dyn 1 + dyn 2 = 2 * p + q := by
    simpa [dyn, p, q, Fin.sum_univ_three] using hSum
  have hSumInt : (dyn 0 : Int) + (dyn 1 : Int) + (dyn 2 : Int) =
      2 * (p : Int) + (q : Int) := by
    exact_mod_cast hSum3
  calc
    (∑ i : Fin 3, fixedMarginRowSetMixedOffset M T X O i) =
        ((p : Int) - dyn 0) + ((p : Int) - dyn 1) +
          ((p : Int) - dyn 2) := by
          simp [fixedMarginRowSetMixedOffset, dyn, p, Fin.sum_univ_three]
          ring
    _ = (p : Int) - (q : Int) := by
          omega

/-- The natural signed-offset parameters attached to a three-row outside fiber.
For active-count-2 columns (`P`) and active-count-1 columns (`Q`), the fixed
dynamic row target is encoded by the integer equations
`A_i - B_i = offset_i`, where `A_i` is the plus false-owner count and `B_i` is
the minus true-owner count.  The existing Section 5.3/5.4 harmonic-sector linear model covers only
the chamber where all offsets are nonnegative. -/
structure FixedMarginRowSetMixedOffsetData
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T) where
  offset : Fin 3 → Int
  offset_eq : offset = fixedMarginRowSetMixedOffset M T X O
  sum_offset :
    (∑ i : Fin 3, offset i) =
      (fixedMarginRowSetSignedPCard M T X : Int) -
        (fixedMarginRowSetSignedQCard M T X : Int)

noncomputable def FixedMarginRowSetMixedOffsetData.of_dynamicRowTarget_sum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (X : FixedMarginState M) (O : FinsetOrder3 T)
    (hSum :
      (∑ i : Fin 3, fixedMarginRowSetDynamicRowTarget M T X O i) =
        2 * fixedMarginRowSetSignedPCard M T X +
          fixedMarginRowSetSignedQCard M T X) :
    FixedMarginRowSetMixedOffsetData M T X O where
  offset := fixedMarginRowSetMixedOffset M T X O
  offset_eq := rfl
  sum_offset :=
    fixedMarginRowSetMixedOffset_sum_of_dynamicRowTarget_sum
      (M := M) T X O hSum

end BinaryMatrixModel

end KTV.Johnson
