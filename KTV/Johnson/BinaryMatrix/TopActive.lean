import KTV.Johnson.BinaryMatrix.RowSetFibers

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

section BinaryMatrixModel

variable {Row Col : Type*} [Fintype Row] [DecidableEq Row]
  [Fintype Col] [DecidableEq Col]

/-- If an ordered row pair lies inside `T`, then its outside-key fibers refine
the row-set outside-key fibers. -/
theorem fixedMarginRowSetOutsideKey_eq_of_rowPairOutsideKey_eq
    {M : FixedMarginModel Row Col}
    {T : Finset Row} {p : OrderedDistinctPair Row}
    (hpT : orderedPairRowSet p ⊆ T) {X Y : FixedMarginState M}
    (h :
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X) :
    fixedMarginRowSetOutsideKey (M := M) T Y =
      fixedMarginRowSetOutsideKey (M := M) T X := by
  apply
    (fixedMarginRowSetOutsideKey_eq_iff_outside_rows
      (M := M) T X Y).mpr
  intro r hrT c
  have hOutside :
      ∀ r : Row, r ≠ p.1.1 → r ≠ p.1.2 →
        ∀ c : Col, Y.1 r c = X.1 r c :=
    (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
      (M := M) p X Y).mp h
  have hrLeft : r ≠ p.1.1 := by
    intro hr
    exact hrT (by
      rw [hr]
      exact hpT (mem_orderedPairRowSet_left p))
  have hrRight : r ≠ p.1.2 := by
    intro hr
    exact hrT (by
      rw [hr]
      exact hpT (mem_orderedPairRowSet_right p))
  exact hOutside r hrLeft hrRight c

/-- The row-triple heat-bath key: for a chosen ordered distinct triple of rows,
remember all entries outside the three chosen rows and forget the three active
rows.  This is the arbitrary-row Section 4 analogue of the three-row signed
allocation projection keys. -/
def fixedMarginRowTripleOutsideKey
    {M : FixedMarginModel Row Col}
    (t : OrderedDistinctTriple Row) (X : FixedMarginState M) :
    Row → Col → Option Bool :=
  fun r c =>
    if r ∈ OrderedDistinctTriple.rowSet t then
      none
    else
      some (X.1 r c)

theorem fixedMarginRowTripleOutsideKey_eq_iff_outside_rows
    {M : FixedMarginModel Row Col}
    (t : OrderedDistinctTriple Row) (X Y : FixedMarginState M) :
    fixedMarginRowTripleOutsideKey (M := M) t Y =
        fixedMarginRowTripleOutsideKey (M := M) t X ↔
      ∀ r : Row, r ∉ OrderedDistinctTriple.rowSet t →
        ∀ c : Col, Y.1 r c = X.1 r c := by
  constructor
  · intro h r hr c
    have hrc := congrFun (congrFun h r) c
    simpa [fixedMarginRowTripleOutsideKey, hr] using hrc
  · intro h
    funext r c
    by_cases hr : r ∈ OrderedDistinctTriple.rowSet t
    · simp [fixedMarginRowTripleOutsideKey, hr]
    · simp [fixedMarginRowTripleOutsideKey, hr, h r hr c]

theorem rowPairOutsideColumnCount_eq_of_fixedMarginRowPairOutsideKey_eq
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) {X Y : FixedMarginState M}
    (hkey :
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X)
    (c : Col) :
    rowPairOutsideColumnCount Y.1 p c =
      rowPairOutsideColumnCount X.1 p c := by
  classical
  have hOutside :
      ∀ r : Row, r ≠ p.1.1 → r ≠ p.1.2 →
        ∀ c : Col, Y.1 r c = X.1 r c :=
    (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
      (M := M) p X Y).mp hkey
  unfold rowPairOutsideColumnCount
  apply Finset.sum_congr rfl
  intro r hr
  have hr₂ : r ≠ p.1.2 := (Finset.mem_erase.mp hr).1
  have hrMem : r ∈ ((Finset.univ : Finset Row).erase p.1.1) :=
    (Finset.mem_erase.mp hr).2
  have hr₁ : r ≠ p.1.1 := (Finset.mem_erase.mp hrMem).1
  rw [hOutside r hr₁ hr₂ c]

theorem rowPairColumnCount_eq_of_fixedMarginRowPairOutsideKey_eq
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) {X Y : FixedMarginState M}
    (hkey :
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X)
    (c : Col) :
    rowPairColumnCount Y.1 p c = rowPairColumnCount X.1 p c := by
  have hColEq : colSum Y.1 c = colSum X.1 c := by
    rw [Y.2.2 c, X.2.2 c]
  rw [colSum_eq_rowPairColumnCount_add_outside Y.1 p c,
    colSum_eq_rowPairColumnCount_add_outside X.1 p c] at hColEq
  have hOutside :=
    rowPairOutsideColumnCount_eq_of_fixedMarginRowPairOutsideKey_eq
      (M := M) p hkey c
  omega

theorem fixedMarginRowPairActiveColumns_eq_of_outsideKey_eq
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) {X Y : FixedMarginState M}
    (hkey :
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X) :
    fixedMarginRowPairActiveColumns Y.1 p =
      fixedMarginRowPairActiveColumns X.1 p := by
  ext c
  simp [fixedMarginRowPairActiveColumns,
    rowPairColumnCount_eq_of_fixedMarginRowPairOutsideKey_eq
      (M := M) p hkey c]

theorem fixedMarginRowPairFullColumns_eq_of_outsideKey_eq
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) {X Y : FixedMarginState M}
    (hkey :
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X) :
    fixedMarginRowPairFullColumns Y.1 p =
      fixedMarginRowPairFullColumns X.1 p := by
  ext c
  simp [fixedMarginRowPairFullColumns,
    rowPairColumnCount_eq_of_fixedMarginRowPairOutsideKey_eq
      (M := M) p hkey c]

theorem fixedMarginRowPairTopActiveColumns_card_eq_of_outsideKey_eq
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) {X Y : FixedMarginState M}
    (hkey :
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X) :
    (fixedMarginRowPairTopActiveColumns Y.1 p).card =
      (fixedMarginRowPairTopActiveColumns X.1 p).card := by
  have hY :=
    fixedMarginRowPairTopActiveColumns_card_add_fullColumns_card_eq_rowSum
      Y.1 p
  have hX :=
    fixedMarginRowPairTopActiveColumns_card_add_fullColumns_card_eq_rowSum
      X.1 p
  have hFull :
      (fixedMarginRowPairFullColumns Y.1 p).card =
        (fixedMarginRowPairFullColumns X.1 p).card := by
    rw [fixedMarginRowPairFullColumns_eq_of_outsideKey_eq
      (M := M) p hkey]
  have hRow : rowSum Y.1 p.1.1 = rowSum X.1 p.1.1 := by
    rw [Y.2.1 p.1.1, X.2.1 p.1.1]
  omega

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem rowPair_rows_eq_of_columnCount_eq_and_topActive_eq
    (p : OrderedDistinctPair Row) {X Y : BinaryMatrix Row Col}
    (hCount :
      ∀ c : Col, rowPairColumnCount Y p c = rowPairColumnCount X p c)
    (hTop :
      fixedMarginRowPairTopActiveColumns Y p =
        fixedMarginRowPairTopActiveColumns X p)
    (c : Col) :
    Y p.1.1 c = X p.1.1 c ∧
      Y p.1.2 c = X p.1.2 c := by
  have hTopMem :
      c ∈ fixedMarginRowPairTopActiveColumns Y p ↔
        c ∈ fixedMarginRowPairTopActiveColumns X p := by
    rw [hTop]
  have hCountc := hCount c
  cases hy₁ : Y p.1.1 c <;> cases hy₂ : Y p.1.2 c <;>
    cases hx₁ : X p.1.1 c <;> cases hx₂ : X p.1.2 c <;>
      simp [fixedMarginRowPairTopActiveColumns,
        fixedMarginRowPairActiveColumns, rowPairColumnCount,
        hy₁, hy₂, hx₁, hx₂] at hCountc hTopMem ⊢

theorem fixedMarginState_eq_of_outsideKey_eq_and_topActive_eq
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) {X Y : FixedMarginState M}
    (hkey :
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X)
    (hTop :
      fixedMarginRowPairTopActiveColumns Y.1 p =
        fixedMarginRowPairTopActiveColumns X.1 p) :
    Y = X := by
  apply Subtype.ext
  funext r c
  by_cases hr₁ : r = p.1.1
  · subst r
    exact
      (rowPair_rows_eq_of_columnCount_eq_and_topActive_eq
        (p := p)
        (X := X.1) (Y := Y.1)
        (fun c =>
          rowPairColumnCount_eq_of_fixedMarginRowPairOutsideKey_eq
            (M := M) p hkey c)
        hTop c).1
  · by_cases hr₂ : r = p.1.2
    · subst r
      exact
        (rowPair_rows_eq_of_columnCount_eq_and_topActive_eq
          (p := p)
          (X := X.1) (Y := Y.1)
          (fun c =>
            rowPairColumnCount_eq_of_fixedMarginRowPairOutsideKey_eq
              (M := M) p hkey c)
          hTop c).2
    · exact
        (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
          (M := M) p X Y).mp hkey r hr₁ hr₂ c

noncomputable def fixedMarginRowPairFiberTopActiveSubtype
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (Y : {Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X}) :
    {S : Finset Col // S ⊆ fixedMarginRowPairActiveColumns X.1 p} :=
  ⟨fixedMarginRowPairTopActiveColumns Y.1.1 p, by
    intro c hc
    have hcActiveY :
        c ∈ fixedMarginRowPairActiveColumns Y.1.1 p :=
      (mem_fixedMarginRowPairTopActiveColumns_iff Y.1.1 p c).mp hc |>.1
    have hActive :
        fixedMarginRowPairActiveColumns Y.1.1 p =
          fixedMarginRowPairActiveColumns X.1 p :=
      fixedMarginRowPairActiveColumns_eq_of_outsideKey_eq
        (M := M) p Y.2
    simpa [hActive] using hcActiveY⟩

theorem fixedMarginRowPairFiberTopActiveSubtype_injective
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) :
    Function.Injective
      (fixedMarginRowPairFiberTopActiveSubtype (M := M) p X) := by
  intro Y Z hYZ
  apply Subtype.ext
  have hTop :
      fixedMarginRowPairTopActiveColumns Y.1.1 p =
        fixedMarginRowPairTopActiveColumns Z.1.1 p :=
    congrArg Subtype.val hYZ
  have hkey :
      fixedMarginRowPairOutsideKey (M := M) p Y.1 =
        fixedMarginRowPairOutsideKey (M := M) p Z.1 := by
    rw [Y.2, Z.2]
  exact
    fixedMarginState_eq_of_outsideKey_eq_and_topActive_eq
      (M := M) p (X := Z.1) (Y := Y.1) hkey hTop

noncomputable def fixedMarginRowPairFiberTopActiveFixedCardSubtype
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (Y : {Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X}) :
    {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card} :=
  ⟨fixedMarginRowPairTopActiveColumns Y.1.1 p, by
    constructor
    · exact
        (fixedMarginRowPairFiberTopActiveSubtype (M := M) p X Y).2
    · exact
        fixedMarginRowPairTopActiveColumns_card_eq_of_outsideKey_eq
          (M := M) p Y.2⟩

theorem fixedMarginRowPairFiberTopActiveFixedCardSubtype_injective
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) :
    Function.Injective
      (fixedMarginRowPairFiberTopActiveFixedCardSubtype (M := M) p X) := by
  intro Y Z hYZ
  apply Subtype.ext
  have hTop :
      fixedMarginRowPairTopActiveColumns Y.1.1 p =
        fixedMarginRowPairTopActiveColumns Z.1.1 p :=
    congrArg Subtype.val hYZ
  have hkey :
      fixedMarginRowPairOutsideKey (M := M) p Y.1 =
        fixedMarginRowPairOutsideKey (M := M) p Z.1 := by
    rw [Y.2, Z.2]
  exact
    fixedMarginState_eq_of_outsideKey_eq_and_topActive_eq
      (M := M) p (X := Z.1) (Y := Y.1) hkey hTop

noncomputable def fixedMarginRowPairStateWithTopActive
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card}) :
    FixedMarginState M :=
  ⟨rowPairSetTopActive X.1 p S.1, by
    constructor
    · intro r
      by_cases hr₁ : r = p.1.1
      · subst r
        rw [rowSum_rowPairSetTopActive_left X.1 p S.2.1 S.2.2]
        exact X.2.1 p.1.1
      · by_cases hr₂ : r = p.1.2
        · subst r
          rw [rowSum_rowPairSetTopActive_right X.1 p S.2.1 S.2.2]
          exact X.2.1 p.1.2
        · rw [rowSum_rowPairSetTopActive_of_row_ne X.1 p S.1 hr₁ hr₂]
          exact X.2.1 r
    · intro c
      rw [colSum_rowPairSetTopActive X.1 p S.2.1 c]
      exact X.2.2 c⟩

theorem fixedMarginRowPairStateWithTopActive_outsideKey
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card}) :
    fixedMarginRowPairOutsideKey (M := M) p
        (fixedMarginRowPairStateWithTopActive (M := M) p X S) =
      fixedMarginRowPairOutsideKey (M := M) p X := by
  funext r c
  unfold fixedMarginRowPairOutsideKey
  by_cases hrow : r = p.1.1 ∨ r = p.1.2
  · simp [hrow]
  · have hr₁ : r ≠ p.1.1 := fun h => hrow (Or.inl h)
    have hr₂ : r ≠ p.1.2 := fun h => hrow (Or.inr h)
    simp [hrow, fixedMarginRowPairStateWithTopActive,
      rowPairSetTopActive_apply_of_row_ne X.1 p S.1 hr₁ hr₂ c]

theorem fixedMarginRowPairStateWithTopActive_topActive
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card}) :
    fixedMarginRowPairTopActiveColumns
        (fixedMarginRowPairStateWithTopActive (M := M) p X S).1 p =
      S.1 := by
  simpa [fixedMarginRowPairStateWithTopActive] using
    fixedMarginRowPairTopActiveColumns_rowPairSetTopActive X.1 p S.2.1

theorem fixedMarginRowPairFiberTopActiveFixedCardSubtype_surjective
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) :
    Function.Surjective
      (fixedMarginRowPairFiberTopActiveFixedCardSubtype (M := M) p X) := by
  intro S
  let Y : FixedMarginState M :=
    fixedMarginRowPairStateWithTopActive (M := M) p X S
  refine ⟨⟨Y, ?_⟩, ?_⟩
  · exact fixedMarginRowPairStateWithTopActive_outsideKey (M := M) p X S
  · apply Subtype.ext
    exact fixedMarginRowPairStateWithTopActive_topActive (M := M) p X S

noncomputable def fixedMarginRowPairFiberTopActiveFixedCardEquiv
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M) :
    {Y : FixedMarginState M //
      fixedMarginRowPairOutsideKey (M := M) p Y =
        fixedMarginRowPairOutsideKey (M := M) p X} ≃
      {S : Finset Col //
        S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
          S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card} :=
  Equiv.ofBijective
    (fixedMarginRowPairFiberTopActiveFixedCardSubtype (M := M) p X)
    ⟨fixedMarginRowPairFiberTopActiveFixedCardSubtype_injective (M := M) p X,
      fixedMarginRowPairFiberTopActiveFixedCardSubtype_surjective (M := M) p X⟩

theorem fixedMarginRowPairFiberTopActiveFixedCardEquiv_symm_apply_val
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card}) :
    ((fixedMarginRowPairFiberTopActiveFixedCardEquiv (M := M) p X).symm S).1 =
      fixedMarginRowPairStateWithTopActive (M := M) p X S := by
  have hSubtype :
      (fixedMarginRowPairFiberTopActiveFixedCardEquiv (M := M) p X).symm S =
        ⟨fixedMarginRowPairStateWithTopActive (M := M) p X S,
          fixedMarginRowPairStateWithTopActive_outsideKey (M := M) p X S⟩ := by
    apply
      fixedMarginRowPairFiberTopActiveFixedCardSubtype_injective
        (M := M) p X
    change
      (fixedMarginRowPairFiberTopActiveFixedCardEquiv (M := M) p X)
          ((fixedMarginRowPairFiberTopActiveFixedCardEquiv (M := M) p X).symm S) =
        fixedMarginRowPairFiberTopActiveFixedCardSubtype
          (M := M) p X
          ⟨fixedMarginRowPairStateWithTopActive (M := M) p X S,
            fixedMarginRowPairStateWithTopActive_outsideKey (M := M) p X S⟩
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact (fixedMarginRowPairStateWithTopActive_topActive (M := M) p X S).symm
  exact congrArg Subtype.val hSubtype

noncomputable def fixedMarginRowPairTopActiveSubtypeCast
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X Y : FixedMarginState M)
    (hActive :
      fixedMarginRowPairActiveColumns Y.1 p =
        fixedMarginRowPairActiveColumns X.1 p)
    (hTopCard :
      (fixedMarginRowPairTopActiveColumns Y.1 p).card =
        (fixedMarginRowPairTopActiveColumns X.1 p).card)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card}) :
    {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns Y.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns Y.1 p).card} :=
  ⟨S.1, by
    constructor
    · rw [hActive]
      exact S.2.1
    · rw [hTopCard]
      exact S.2.2⟩

@[simp]
theorem fixedMarginRowPairTopActiveSubtypeCast_val
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X Y : FixedMarginState M)
    (hActive :
      fixedMarginRowPairActiveColumns Y.1 p =
        fixedMarginRowPairActiveColumns X.1 p)
    (hTopCard :
      (fixedMarginRowPairTopActiveColumns Y.1 p).card =
        (fixedMarginRowPairTopActiveColumns X.1 p).card)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card}) :
    (fixedMarginRowPairTopActiveSubtypeCast
      (M := M) p X Y hActive hTopCard S).1 = S.1 := rfl

noncomputable def fixedMarginRowPairTopActiveSubtypeEquiv
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X Y : FixedMarginState M)
    (hActive :
      fixedMarginRowPairActiveColumns Y.1 p =
        fixedMarginRowPairActiveColumns X.1 p)
    (hTopCard :
      (fixedMarginRowPairTopActiveColumns Y.1 p).card =
        (fixedMarginRowPairTopActiveColumns X.1 p).card) :
    {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card} ≃
    {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns Y.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns Y.1 p).card} where
  toFun :=
    fixedMarginRowPairTopActiveSubtypeCast (M := M) p X Y hActive hTopCard
  invFun :=
    fixedMarginRowPairTopActiveSubtypeCast (M := M) p Y X
      hActive.symm hTopCard.symm
  left_inv := by
    intro S
    apply Subtype.ext
    rfl
  right_inv := by
    intro S
    apply Subtype.ext
    rfl

noncomputable def fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
    (X : FixedMarginState M)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card})
    (T : {T : Finset Col //
      T ⊆ fixedMarginRowPairActiveColumns X.1 q ∧
        T.card = (fixedMarginRowPairTopActiveColumns X.1 q).card}) :
    {T : Finset Col //
      T ⊆ fixedMarginRowPairActiveColumns
          (fixedMarginRowPairStateWithTopActive (M := M) p X S).1 q ∧
        T.card =
          (fixedMarginRowPairTopActiveColumns
            (fixedMarginRowPairStateWithTopActive (M := M) p X S).1 q).card} :=
  fixedMarginRowPairTopActiveSubtypeCast (M := M) q X
    (fixedMarginRowPairStateWithTopActive (M := M) p X S)
    (by
      simpa [fixedMarginRowPairStateWithTopActive] using
        fixedMarginRowPairActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
          X.1 p q S.1 hpq)
    (by
      have hTop :
          fixedMarginRowPairTopActiveColumns
              (fixedMarginRowPairStateWithTopActive (M := M) p X S).1 q =
            fixedMarginRowPairTopActiveColumns X.1 q := by
        simpa [fixedMarginRowPairStateWithTopActive] using
          fixedMarginRowPairTopActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
            X.1 p q S.1 hpq
      exact congrArg Finset.card hTop)
    T

@[simp]
theorem fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint_val
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
    (X : FixedMarginState M)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card})
    (T : {T : Finset Col //
      T ⊆ fixedMarginRowPairActiveColumns X.1 q ∧
        T.card = (fixedMarginRowPairTopActiveColumns X.1 q).card}) :
    (fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
      (M := M) p q hpq X S T).1 = T.1 := rfl

omit [Fintype Row] [DecidableEq Row] [Fintype Col] in
theorem finset_mem_swap_iff_of_mem
    (A : Finset Col) {c₁ c₂ x : Col}
    (hc₁ : c₁ ∈ A) (hc₂ : c₂ ∈ A) :
    (Equiv.swap c₁ c₂ x) ∈ A ↔ x ∈ A := by
  by_cases hx₁ : x = c₁
  · subst x
    simp [Equiv.swap_apply_left, hc₁, hc₂]
  · by_cases hx₂ : x = c₂
    · subst x
      simp [Equiv.swap_apply_right, hc₁, hc₂]
    · rw [Equiv.swap_apply_of_ne_of_ne hx₁ hx₂]

omit [Fintype Row] [DecidableEq Row] [Fintype Col] in
theorem finset_image_swap_eq_self_of_mem
    (A : Finset Col) {c₁ c₂ : Col}
    (hc₁ : c₁ ∈ A) (hc₂ : c₂ ∈ A) :
    A.image (Equiv.swap c₁ c₂) = A := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
    rw [← hyx]
    exact (finset_mem_swap_iff_of_mem A hc₁ hc₂).mpr hy
  · intro hx
    refine Finset.mem_image.mpr ⟨Equiv.swap c₁ c₂ x, ?_, ?_⟩
    · exact (finset_mem_swap_iff_of_mem A hc₁ hc₂).mpr hx
    · simp

omit [Fintype Row] [DecidableEq Row] [Fintype Col] in
theorem mem_image_swap_iff
    (S : Finset Col) (c₁ c₂ x : Col) :
    x ∈ S.image (Equiv.swap c₁ c₂) ↔
      (Equiv.swap c₁ c₂ x) ∈ S := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
    have hxy : Equiv.swap c₁ c₂ x = y := by
      rw [← hyx]
      simp
    simpa [hxy] using hy
  · intro hx
    refine Finset.mem_image.mpr ⟨Equiv.swap c₁ c₂ x, hx, ?_⟩
    simp

omit [Fintype Row] [DecidableEq Row] [Fintype Col] in
theorem finset_image_swap_eq_insert_erase_of_mem_not_mem
    (A : Finset Col) {x y : Col}
    (hx : x ∈ A) (hy : y ∉ A) :
    A.image (Equiv.swap x y) = insert y (A.erase x) := by
  ext z
  rw [mem_image_swap_iff A x y z]
  by_cases hzy : z = y
  · subst z
    simp [hx]
  · by_cases hzx : z = x
    · subst z
      simp [Equiv.swap_apply_left, hy, hzy]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      simp [hzy, hzx]

noncomputable def fixedCardSubsetSwapFinset
    (A : Finset Col) (c : OrderedDistinctPair Col) (S : Finset Col) :
    Finset Col :=
  if c.1.1 ∈ A ∧ c.1.2 ∈ A ∧
      ((c.1.1 ∈ S ∧ c.1.2 ∉ S) ∨ (c.1.1 ∉ S ∧ c.1.2 ∈ S)) then
    S.image (Equiv.swap c.1.1 c.1.2)
  else
    S

omit [Fintype Col] in
theorem fixedCardSubsetSwapFinset_subset
    (A : Finset Col) (c : OrderedDistinctPair Col)
    {S : Finset Col} (hS : S ⊆ A) :
    fixedCardSubsetSwapFinset A c S ⊆ A := by
  unfold fixedCardSubsetSwapFinset
  by_cases h :
      c.1.1 ∈ A ∧ c.1.2 ∈ A ∧
        ((c.1.1 ∈ S ∧ c.1.2 ∉ S) ∨ (c.1.1 ∉ S ∧ c.1.2 ∈ S))
  · rw [if_pos h]
    have hA :
        A.image (Equiv.swap c.1.1 c.1.2) = A :=
      finset_image_swap_eq_self_of_mem A h.1 h.2.1
    rw [← hA]
    exact Finset.image_subset_image hS
  · rw [if_neg h]
    exact hS

omit [Fintype Col] in
theorem fixedCardSubsetSwapFinset_card
    (A : Finset Col) (c : OrderedDistinctPair Col)
    {S : Finset Col} :
    (fixedCardSubsetSwapFinset A c S).card = S.card := by
  unfold fixedCardSubsetSwapFinset
  by_cases h :
      c.1.1 ∈ A ∧ c.1.2 ∈ A ∧
        ((c.1.1 ∈ S ∧ c.1.2 ∉ S) ∨ (c.1.1 ∉ S ∧ c.1.2 ∈ S))
  · rw [if_pos h, Finset.card_image_of_injective]
    exact (Equiv.swap c.1.1 c.1.2).injective
  · rw [if_neg h]

noncomputable def fixedCardSubsetSwapStep
    (A : Finset Col) (k : Nat) (c : OrderedDistinctPair Col)
    (S : {S : Finset Col // S ⊆ A ∧ S.card = k}) :
    {S : Finset Col // S ⊆ A ∧ S.card = k} :=
  ⟨fixedCardSubsetSwapFinset A c S.1, by
    constructor
    · exact fixedCardSubsetSwapFinset_subset A c S.2.1
    · rw [fixedCardSubsetSwapFinset_card A c, S.2.2]⟩

noncomputable def fixedCardSubsetSwapStepList
    (A : Finset Col) (k : Nat) :
    List (OrderedDistinctPair Col) →
      {S : Finset Col // S ⊆ A ∧ S.card = k} →
        {S : Finset Col // S ⊆ A ∧ S.card = k}
  | [], S => S
  | c :: steps, S =>
      fixedCardSubsetSwapStepList A k steps
        (fixedCardSubsetSwapStep A k c S)

def FixedCardSubsetOrderedDistinctSwapStepConnected
    (A : Finset Col) (k : Nat) : Prop :=
  ∀ S T : {S : Finset Col // S ⊆ A ∧ S.card = k},
    ∃ steps : List (OrderedDistinctPair Col),
      fixedCardSubsetSwapStepList A k steps S = T

omit [Fintype Col] in
theorem fixedCardSubsetSwapStep_val_of_left_mem_right_not_mem
    (A : Finset Col) (k : Nat) (c : OrderedDistinctPair Col)
    (S : {S : Finset Col // S ⊆ A ∧ S.card = k})
    (hc₁A : c.1.1 ∈ A) (hc₂A : c.1.2 ∈ A)
    (hc₁S : c.1.1 ∈ S.1) (hc₂S : c.1.2 ∉ S.1) :
    (fixedCardSubsetSwapStep A k c S).1 =
      insert c.1.2 (S.1.erase c.1.1) := by
  simp [fixedCardSubsetSwapStep, fixedCardSubsetSwapFinset,
    hc₁A, hc₂A, hc₁S, hc₂S,
    finset_image_swap_eq_insert_erase_of_mem_not_mem S.1 hc₁S hc₂S]

omit [Fintype Col] in
theorem fixedCardSubsetSwapStep_val_of_right_mem_left_not_mem
    (A : Finset Col) (k : Nat) (c : OrderedDistinctPair Col)
    (S : {S : Finset Col // S ⊆ A ∧ S.card = k})
    (hc₁A : c.1.1 ∈ A) (hc₂A : c.1.2 ∈ A)
    (hc₁S : c.1.1 ∉ S.1) (hc₂S : c.1.2 ∈ S.1) :
    (fixedCardSubsetSwapStep A k c S).1 =
      insert c.1.1 (S.1.erase c.1.2) := by
  have hSwap : Equiv.swap c.1.1 c.1.2 = Equiv.swap c.1.2 c.1.1 := by
    ext z
    by_cases hz₁ : z = c.1.1
    · subst z
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases hz₂ : z = c.1.2
      · subst z
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne hz₁ hz₂,
          Equiv.swap_apply_of_ne_of_ne hz₂ hz₁]
  have hImage :
      S.1.image (Equiv.swap c.1.1 c.1.2) =
        insert c.1.1 (S.1.erase c.1.2) := by
    rw [hSwap]
    exact
      finset_image_swap_eq_insert_erase_of_mem_not_mem
        S.1 (x := c.1.2) (y := c.1.1) hc₂S hc₁S
  simp [fixedCardSubsetSwapStep, fixedCardSubsetSwapFinset,
    hc₁A, hc₂A, hc₁S, hc₂S, hImage]

omit [Fintype Col] in
theorem fixedCardSubsetSwapStep_val_of_not_crossing
    (A : Finset Col) (k : Nat) (c : OrderedDistinctPair Col)
    (S : {S : Finset Col // S ⊆ A ∧ S.card = k})
    (h :
      ¬ (c.1.1 ∈ A ∧ c.1.2 ∈ A ∧
        ((c.1.1 ∈ S.1 ∧ c.1.2 ∉ S.1) ∨
          (c.1.1 ∉ S.1 ∧ c.1.2 ∈ S.1)))) :
    (fixedCardSubsetSwapStep A k c S).1 = S.1 := by
  simp [fixedCardSubsetSwapStep, fixedCardSubsetSwapFinset, h]

omit [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col] in
theorem rowPairColumnCount_eq_one_of_switchable
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ : Col}
    (h : switchableRowsCols X p.1.1 p.1.2 c₁ c₂) :
    rowPairColumnCount X p c₁ = 1 ∧
      rowPairColumnCount X p c₂ = 1 := by
  rcases h with ⟨_hr, _hc, hpat⟩
  rcases hpat with hpat | hpat
  · rcases hpat with ⟨h11, h12, h21, h22⟩
    constructor <;> simp [rowPairColumnCount, h11, h12, h21, h22]
  · rcases hpat with ⟨h11, h12, h21, h22⟩
    constructor <;> simp [rowPairColumnCount, h11, h12, h21, h22]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem switchableRowsCols_iff_activeColumns_top_ne
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ : Col} :
    switchableRowsCols X p.1.1 p.1.2 c₁ c₂ ↔
      c₁ ≠ c₂ ∧
        c₁ ∈ fixedMarginRowPairActiveColumns X p ∧
          c₂ ∈ fixedMarginRowPairActiveColumns X p ∧
            X p.1.1 c₁ ≠ X p.1.1 c₂ := by
  constructor
  · intro h
    rcases h with ⟨_hr, hc, hpat⟩
    have hSwitch : switchableRowsCols X p.1.1 p.1.2 c₁ c₂ :=
      ⟨p.2, hc, hpat⟩
    have hCounts := rowPairColumnCount_eq_one_of_switchable X p hSwitch
    refine ⟨hc, ?_, ?_, ?_⟩
    · simp [fixedMarginRowPairActiveColumns, hCounts.1]
    · simp [fixedMarginRowPairActiveColumns, hCounts.2]
    · rcases hpat with hpat | hpat
      · rcases hpat with ⟨h11, h12, _h21, _h22⟩
        simp [h11, h12]
      · rcases hpat with ⟨h11, h12, _h21, _h22⟩
        simp [h11, h12]
  · intro h
    rcases h with ⟨hc, hc₁, hc₂, hTop⟩
    have hCount₁ : rowPairColumnCount X p c₁ = 1 := by
      simpa [fixedMarginRowPairActiveColumns] using hc₁
    have hCount₂ : rowPairColumnCount X p c₂ = 1 := by
      simpa [fixedMarginRowPairActiveColumns] using hc₂
    have hPat₁ := (rowPairColumnCount_eq_one_iff X p c₁).mp hCount₁
    have hPat₂ := (rowPairColumnCount_eq_one_iff X p c₂).mp hCount₂
    refine ⟨p.2, hc, ?_⟩
    rcases hPat₁ with hPat₁ | hPat₁
    · rcases hPat₁ with ⟨h11, h21⟩
      rcases hPat₂ with hPat₂ | hPat₂
      · rcases hPat₂ with ⟨h12, _h22⟩
        exfalso
        exact hTop (by rw [h11, h12])
      · rcases hPat₂ with ⟨h12, h22⟩
        left
        exact ⟨h11, h12, h21, h22⟩
    · rcases hPat₁ with ⟨h11, h21⟩
      rcases hPat₂ with hPat₂ | hPat₂
      · rcases hPat₂ with ⟨h12, h22⟩
        right
        exact ⟨h11, h12, h21, h22⟩
      · rcases hPat₂ with ⟨h12, _h22⟩
        exfalso
        exact hTop (by rw [h11, h12])

omit [Fintype Row] [Fintype Col] in
theorem rowPairColumnCount_swapToggle_of_switchable
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ c : Col}
    (h : switchableRowsCols X p.1.1 p.1.2 c₁ c₂) :
    rowPairColumnCount (swapToggle X p.1.1 p.1.2 c₁ c₂) p c =
      rowPairColumnCount X p ((Equiv.swap c₁ c₂) c) := by
  unfold rowPairColumnCount
  rw [swapToggle_apply_row_left_of_switchable X h,
    swapToggle_apply_row_right_of_switchable X h]

omit [Fintype Row] in
theorem mem_fixedMarginRowPairTopActiveColumns_swapToggle_iff_of_switchable
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ c : Col}
    (h : switchableRowsCols X p.1.1 p.1.2 c₁ c₂) :
    c ∈ fixedMarginRowPairTopActiveColumns
        (swapToggle X p.1.1 p.1.2 c₁ c₂) p ↔
      (Equiv.swap c₁ c₂) c ∈ fixedMarginRowPairTopActiveColumns X p := by
  rw [mem_fixedMarginRowPairTopActiveColumns_iff,
    mem_fixedMarginRowPairTopActiveColumns_iff,
    mem_fixedMarginRowPairActiveColumns_iff,
    mem_fixedMarginRowPairActiveColumns_iff,
    rowPairColumnCount_swapToggle_of_switchable X p h,
    swapToggle_apply_row_left_of_switchable X h]

omit [Fintype Row] in
theorem mem_fixedMarginRowPairTopActiveColumns_swapStep_iff_of_switchable
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ c : Col}
    (h : switchableRowsCols X p.1.1 p.1.2 c₁ c₂) :
    c ∈ fixedMarginRowPairTopActiveColumns
        (swapStep X p.1.1 p.1.2 c₁ c₂) p ↔
      (Equiv.swap c₁ c₂) c ∈ fixedMarginRowPairTopActiveColumns X p := by
  rw [swapStep_eq_toggle_of_switchable X h]
  exact mem_fixedMarginRowPairTopActiveColumns_swapToggle_iff_of_switchable
    X p h

omit [Fintype Row] in
theorem mem_fixedMarginRowPairTopActiveColumns_swapStep_iff_of_not_switchable
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ c : Col}
    (h : ¬ switchableRowsCols X p.1.1 p.1.2 c₁ c₂) :
    c ∈ fixedMarginRowPairTopActiveColumns
        (swapStep X p.1.1 p.1.2 c₁ c₂) p ↔
      c ∈ fixedMarginRowPairTopActiveColumns X p := by
  rw [swapStep_eq_self_of_not_switchable X h]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem left_mem_fixedMarginRowPairActiveColumns_of_switchable
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ : Col}
    (h : switchableRowsCols X p.1.1 p.1.2 c₁ c₂) :
    c₁ ∈ fixedMarginRowPairActiveColumns X p := by
  have hCount := (rowPairColumnCount_eq_one_of_switchable X p h).1
  simp [fixedMarginRowPairActiveColumns, hCount]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem right_mem_fixedMarginRowPairActiveColumns_of_switchable
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ : Col}
    (h : switchableRowsCols X p.1.1 p.1.2 c₁ c₂) :
    c₂ ∈ fixedMarginRowPairActiveColumns X p := by
  have hCount := (rowPairColumnCount_eq_one_of_switchable X p h).2
  simp [fixedMarginRowPairActiveColumns, hCount]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem fixedMarginRowPairTopActiveColumns_xor_of_switchable
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ : Col}
    (h : switchableRowsCols X p.1.1 p.1.2 c₁ c₂) :
    (c₁ ∈ fixedMarginRowPairTopActiveColumns X p ∧
        c₂ ∉ fixedMarginRowPairTopActiveColumns X p) ∨
      (c₁ ∉ fixedMarginRowPairTopActiveColumns X p ∧
        c₂ ∈ fixedMarginRowPairTopActiveColumns X p) := by
  rcases h with ⟨_hr, _hc, hpat⟩
  rcases hpat with hpat | hpat
  · rcases hpat with ⟨h11, h12, h21, h22⟩
    left
    constructor <;>
      simp [fixedMarginRowPairTopActiveColumns,
        fixedMarginRowPairActiveColumns, rowPairColumnCount,
        h11, h12, h21, h22]
  · rcases hpat with ⟨h11, h12, h21, h22⟩
    right
    constructor <;>
      simp [fixedMarginRowPairTopActiveColumns,
        fixedMarginRowPairActiveColumns, rowPairColumnCount,
        h11, h12, h21, h22]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem switchableRowsCols_of_activeColumns_topActive_xor
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    {c₁ c₂ : Col}
    (hc : c₁ ≠ c₂)
    (hc₁ : c₁ ∈ fixedMarginRowPairActiveColumns X p)
    (hc₂ : c₂ ∈ fixedMarginRowPairActiveColumns X p)
    (hxor :
      (c₁ ∈ fixedMarginRowPairTopActiveColumns X p ∧
          c₂ ∉ fixedMarginRowPairTopActiveColumns X p) ∨
        (c₁ ∉ fixedMarginRowPairTopActiveColumns X p ∧
          c₂ ∈ fixedMarginRowPairTopActiveColumns X p)) :
    switchableRowsCols X p.1.1 p.1.2 c₁ c₂ := by
  rw [switchableRowsCols_iff_activeColumns_top_ne]
  refine ⟨hc, hc₁, hc₂, ?_⟩
  intro hEq
  rcases hxor with hxor | hxor
  · rcases hxor with ⟨hTop₁, hNotTop₂⟩
    have hVal₁ :
        X p.1.1 c₁ = true :=
      (mem_fixedMarginRowPairTopActiveColumns_iff X p c₁).mp hTop₁ |>.2
    have hVal₂ : X p.1.1 c₂ = true := by
      rw [← hEq]
      exact hVal₁
    exact hNotTop₂
      ((mem_fixedMarginRowPairTopActiveColumns_iff X p c₂).mpr
        ⟨hc₂, hVal₂⟩)
  · rcases hxor with ⟨hNotTop₁, hTop₂⟩
    have hVal₂ :
        X p.1.1 c₂ = true :=
      (mem_fixedMarginRowPairTopActiveColumns_iff X p c₂).mp hTop₂ |>.2
    have hVal₁ : X p.1.1 c₁ = true := by
      rw [hEq]
      exact hVal₂
    exact hNotTop₁
      ((mem_fixedMarginRowPairTopActiveColumns_iff X p c₁).mpr
        ⟨hc₁, hVal₁⟩)

omit [Fintype Row] in
theorem fixedMarginRowPairTopActiveColumns_swapStep_eq_fixedCardSubsetSwapFinset
    (X : BinaryMatrix Row Col) (p : OrderedDistinctPair Row)
    (c : OrderedDistinctPair Col) :
    fixedMarginRowPairTopActiveColumns
        (swapStep X p.1.1 p.1.2 c.1.1 c.1.2) p =
      fixedCardSubsetSwapFinset
        (fixedMarginRowPairActiveColumns X p) c
        (fixedMarginRowPairTopActiveColumns X p) := by
  by_cases hSwitch : switchableRowsCols X p.1.1 p.1.2 c.1.1 c.1.2
  · have hCond :
      c.1.1 ∈ fixedMarginRowPairActiveColumns X p ∧
        c.1.2 ∈ fixedMarginRowPairActiveColumns X p ∧
          ((c.1.1 ∈ fixedMarginRowPairTopActiveColumns X p ∧
              c.1.2 ∉ fixedMarginRowPairTopActiveColumns X p) ∨
            (c.1.1 ∉ fixedMarginRowPairTopActiveColumns X p ∧
              c.1.2 ∈ fixedMarginRowPairTopActiveColumns X p)) := by
      exact
        ⟨left_mem_fixedMarginRowPairActiveColumns_of_switchable X p hSwitch,
          right_mem_fixedMarginRowPairActiveColumns_of_switchable X p hSwitch,
          fixedMarginRowPairTopActiveColumns_xor_of_switchable X p hSwitch⟩
    ext d
    rw [mem_fixedMarginRowPairTopActiveColumns_swapStep_iff_of_switchable
      X p hSwitch]
    simpa [fixedCardSubsetSwapFinset, hCond] using
      (mem_image_swap_iff
        (fixedMarginRowPairTopActiveColumns X p)
        c.1.1 c.1.2 d).symm
  · have hCondFalse :
      ¬ (c.1.1 ∈ fixedMarginRowPairActiveColumns X p ∧
        c.1.2 ∈ fixedMarginRowPairActiveColumns X p ∧
          ((c.1.1 ∈ fixedMarginRowPairTopActiveColumns X p ∧
              c.1.2 ∉ fixedMarginRowPairTopActiveColumns X p) ∨
            (c.1.1 ∉ fixedMarginRowPairTopActiveColumns X p ∧
              c.1.2 ∈ fixedMarginRowPairTopActiveColumns X p))) := by
      intro hCond
      exact hSwitch
        (switchableRowsCols_of_activeColumns_topActive_xor
          X p c.2 hCond.1 hCond.2.1 hCond.2.2)
    ext d
    rw [mem_fixedMarginRowPairTopActiveColumns_swapStep_iff_of_not_switchable
      X p hSwitch]
    simp [fixedCardSubsetSwapFinset, hCondFalse]


end BinaryMatrixModel

end KTV.Johnson
