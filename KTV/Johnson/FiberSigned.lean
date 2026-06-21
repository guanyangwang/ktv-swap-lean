import KTV.Johnson.MixedThreeRowProjection
import KTV.Johnson.MixedSigned

open scoped BigOperators

namespace KTV.Johnson

section CanonicalFiberSigned

variable {Row Col : Type*} [Fintype Row] [DecidableEq Row]
  [Fintype Col] [DecidableEq Col]

/-- Canonical signed encoding of a three-row outside fiber.  Columns with active
count two are the plus columns, columns with active count one are the minus
columns. -/
noncomputable def fixedMarginRowSetSignedToSignedMatrix
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T) :
    BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base) :=
  fun i c =>
    match c with
    | Sum.inl pcol => Y.1 (O.rowOf i) pcol.1
    | Sum.inr qcol => Y.1 (O.rowOf i) qcol.1

/-- Decode a canonical signed three-row matrix back into the original row set,
using the outside rows from `base` and the forced active columns determined by
`base`. -/
noncomputable def fixedMarginRowSetSignedOfSignedMatrix
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base)) :
    BinaryMatrix Row Col := by
  classical
  exact fun r c =>
    if hr : r ∈ T then
      let i := O.indexOf r hr
      if hP : c ∈ fixedMarginRowSetSignedPColumns base.1 T then
        Y i (Sum.inl ⟨c, hP⟩)
      else if hQ : c ∈ fixedMarginRowSetSignedQColumns base.1 T then
        Y i (Sum.inr ⟨c, hQ⟩)
      else if c ∈ fixedMarginRowSetForcedOneColumns base.1 T then
        true
      else
        false
    else
      base.1 r c

theorem fixedMarginRowSetSignedToSignedMatrix_apply_inl
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (i : Fin 3) (c : FixedMarginRowSetSignedPType M T base) :
    fixedMarginRowSetSignedToSignedMatrix M T base Y O i (Sum.inl c) =
      Y.1 (O.rowOf i) c.1 := by
  rfl

theorem fixedMarginRowSetSignedToSignedMatrix_apply_inr
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (i : Fin 3) (c : FixedMarginRowSetSignedQType M T base) :
    fixedMarginRowSetSignedToSignedMatrix M T base Y O i (Sum.inr c) =
      Y.1 (O.rowOf i) c.1 := by
  rfl

theorem fixedMarginRowSetSignedToSignedMatrix_colSum_inl
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base)
    (c : FixedMarginRowSetSignedPType M T base) :
    colSum (fixedMarginRowSetSignedToSignedMatrix M T base Y O) (Sum.inl c) =
      2 := by
  classical
  rw [colSum_eq_sum_ite]
  have hBase : rowSetColumnCount base.1 T c.1 = 2 := by
    simpa [fixedMarginRowSetSignedPColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff base.1 T 2 c.1).mp c.2
  have hCount : rowSetColumnCount Y.1 T c.1 = 2 := by
    rw [rowSetColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
      (M := M) T hY c.1, hBase]
  have hSum :
      (∑ i : Fin 3, if Y.1 (O.rowOf i) c.1 = true then 1 else 0) = 2 := by
    rw [← rowSetColumnCount_eq_sum_order3 Y.1 T O c.1]
    exact hCount
  change (∑ i : Fin 3, if Y.1 (O.rowOf i) c.1 = true then 1 else 0) = 2
  exact hSum

theorem fixedMarginRowSetSignedToSignedMatrix_colSum_inr
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base)
    (c : FixedMarginRowSetSignedQType M T base) :
    colSum (fixedMarginRowSetSignedToSignedMatrix M T base Y O) (Sum.inr c) =
      1 := by
  classical
  rw [colSum_eq_sum_ite]
  have hBase : rowSetColumnCount base.1 T c.1 = 1 := by
    simpa [fixedMarginRowSetSignedQColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff base.1 T 1 c.1).mp c.2
  have hCount : rowSetColumnCount Y.1 T c.1 = 1 := by
    rw [rowSetColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
      (M := M) T hY c.1, hBase]
  have hSum :
      (∑ i : Fin 3, if Y.1 (O.rowOf i) c.1 = true then 1 else 0) = 1 := by
    rw [← rowSetColumnCount_eq_sum_order3 Y.1 T O c.1]
    exact hCount
  change (∑ i : Fin 3, if Y.1 (O.rowOf i) c.1 = true then 1 else 0) = 1
  exact hSum

theorem sum_indicator_mem_finset_eq_subtype
    (S : Finset Col) (f : Col → Nat) :
    (∑ c : Col, if c ∈ S then f c else 0) =
      ∑ c : {c : Col // c ∈ S}, f c.1 := by
  classical
  calc
    (∑ c : Col, if c ∈ S then f c else 0) =
        ∑ c ∈ S, f c := by
          rw [← Finset.sum_filter]
          simp
    _ = ∑ c : {c : Col // c ∈ S}, f c.1 := by
          rw [Finset.sum_subtype
            (s := S) (h := by intro c; rfl) (f := f)]

theorem card_eq_sum_indicator_mem (S : Finset Col) :
    S.card = ∑ c : Col, if c ∈ S then (1 : Nat) else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp

omit [DecidableEq Row] [DecidableEq Col] in
theorem sum_rowSum_eq_sum_colSum
    (X : BinaryMatrix Row Col) :
    (∑ r : Row, rowSum X r) = ∑ c : Col, colSum X c := by
  classical
  calc
    (∑ r : Row, rowSum X r) =
        ∑ r : Row, ∑ c : Col, if X r c = true then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro r _
          exact rowSum_eq_sum_ite X r
    _ = ∑ c : Col, ∑ r : Row, if X r c = true then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ c : Col, colSum X c := by
          apply Finset.sum_congr rfl
          intro c _
          exact (colSum_eq_sum_ite X c).symm

theorem fixedMarginRowSetSigned_row_indicator_partition
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base)
    (i : Fin 3) (c : Col) :
    (if Y.1 (O.rowOf i) c = true then 1 else 0) =
      (if c ∈ fixedMarginRowSetSignedPColumns base.1 T then
          if Y.1 (O.rowOf i) c = true then 1 else 0
        else 0) +
        (if c ∈ fixedMarginRowSetSignedQColumns base.1 T then
          if Y.1 (O.rowOf i) c = true then 1 else 0
        else 0) +
        (if c ∈ fixedMarginRowSetForcedOneColumns base.1 T then 1 else 0) := by
  classical
  have hCountEq :
      rowSetColumnCount Y.1 T c = rowSetColumnCount base.1 T c :=
    rowSetColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
      (M := M) T hY c
  have hBase :
      rowSetColumnCount base.1 T c =
        (if Y.1 (O.rowOf 0) c = true then 1 else 0) +
          (if Y.1 (O.rowOf 1) c = true then 1 else 0) +
            (if Y.1 (O.rowOf 2) c = true then 1 else 0) := by
    rw [← hCountEq, rowSetColumnCount_eq_sum_order3 Y.1 T O c,
      Fin.sum_univ_three]
  fin_cases i <;>
    cases h0 : Y.1 (O.rowOf 0) c <;>
    cases h1 : Y.1 (O.rowOf 1) c <;>
    cases h2 : Y.1 (O.rowOf 2) c <;>
    simp [fixedMarginRowSetSignedPColumns,
      fixedMarginRowSetSignedQColumns,
      fixedMarginRowSetForcedOneColumns,
      fixedMarginRowSetColumnsWithActiveCount,
      hBase, h0, h1, h2]

theorem fixedMarginRowSetSignedToSignedMatrix_rowSum_add_forcedOneCard
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base)
    (i : Fin 3) :
    rowSum (fixedMarginRowSetSignedToSignedMatrix M T base Y O) i +
        fixedMarginRowSetForcedOneCard M T base =
      M.rowTarget (O.rowOf i) := by
  classical
  let Xloc := fixedMarginRowSetSignedToSignedMatrix M T base Y O
  let Pset := fixedMarginRowSetSignedPColumns base.1 T
  let Qset := fixedMarginRowSetSignedQColumns base.1 T
  let Oneset := fixedMarginRowSetForcedOneColumns base.1 T
  let f : Col → Nat := fun c =>
    if Y.1 (O.rowOf i) c = true then 1 else 0
  have hLocal :
      rowSum Xloc i =
        (∑ p : FixedMarginRowSetSignedPType M T base, f p.1) +
          ∑ q : FixedMarginRowSetSignedQType M T base, f q.1 := by
    rw [rowSum_eq_sum_ite, Fintype.sum_sum_type]
    simp [Xloc, f, fixedMarginRowSetSignedToSignedMatrix]
  have hPsum :
      (∑ p : FixedMarginRowSetSignedPType M T base, f p.1) =
        ∑ c : Col, if c ∈ Pset then f c else 0 := by
    symm
    simpa [Pset] using
      (sum_indicator_mem_finset_eq_subtype (S := Pset) (f := f))
  have hQsum :
      (∑ q : FixedMarginRowSetSignedQType M T base, f q.1) =
        ∑ c : Col, if c ∈ Qset then f c else 0 := by
    symm
    simpa [Qset] using
      (sum_indicator_mem_finset_eq_subtype (S := Qset) (f := f))
  have hOneSum :
      fixedMarginRowSetForcedOneCard M T base =
        ∑ c : Col, if c ∈ Oneset then (1 : Nat) else 0 := by
    simp [Oneset, fixedMarginRowSetForcedOneCard]
  have hSplit :
      (∑ c : Col, f c) =
        (∑ c : Col, if c ∈ Pset then f c else 0) +
          (∑ c : Col, if c ∈ Qset then f c else 0) +
            (∑ c : Col, if c ∈ Oneset then (1 : Nat) else 0) := by
    calc
      (∑ c : Col, f c) =
          ∑ c : Col,
            ((if c ∈ Pset then f c else 0) +
              (if c ∈ Qset then f c else 0) +
                (if c ∈ Oneset then (1 : Nat) else 0)) := by
            apply Finset.sum_congr rfl
            intro c _
            simpa [Pset, Qset, Oneset, f] using
              fixedMarginRowSetSigned_row_indicator_partition
                (M := M) T base Y O hY i c
      _ =
          (∑ c : Col, if c ∈ Pset then f c else 0) +
            (∑ c : Col, if c ∈ Qset then f c else 0) +
              (∑ c : Col, if c ∈ Oneset then (1 : Nat) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  calc
    rowSum Xloc i + fixedMarginRowSetForcedOneCard M T base =
        ((∑ p : FixedMarginRowSetSignedPType M T base, f p.1) +
          ∑ q : FixedMarginRowSetSignedQType M T base, f q.1) +
            fixedMarginRowSetForcedOneCard M T base := by
          rw [hLocal]
    _ =
        (∑ c : Col, if c ∈ Pset then f c else 0) +
          (∑ c : Col, if c ∈ Qset then f c else 0) +
            (∑ c : Col, if c ∈ Oneset then (1 : Nat) else 0) := by
          rw [hPsum, hQsum, hOneSum]
    _ = ∑ c : Col, f c := hSplit.symm
    _ = rowSum Y.1 (O.rowOf i) := by
          rw [rowSum_eq_sum_ite]
    _ = M.rowTarget (O.rowOf i) := Y.2.1 (O.rowOf i)

theorem fixedMarginRowSetSignedToSignedMatrix_rowSum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base)
    (i : Fin 3) :
    rowSum (fixedMarginRowSetSignedToSignedMatrix M T base Y O) i =
      fixedMarginRowSetDynamicRowTarget M T base O i := by
  classical
  have hAdd :=
    fixedMarginRowSetSignedToSignedMatrix_rowSum_add_forcedOneCard
      (M := M) T base Y O hY i
  unfold fixedMarginRowSetDynamicRowTarget
  omega

theorem fixedMarginRowSetSignedToSignedMatrix_isState_of_rowSum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base)
    (hLe :
      ∀ i : Fin 3,
        fixedMarginRowSetDynamicRowTarget M T base O i ≤
          fixedMarginRowSetSignedPCard M T base)
    (hRow :
      ∀ i : Fin 3,
        rowSum (fixedMarginRowSetSignedToSignedMatrix M T base Y O) i =
          fixedMarginRowSetDynamicRowTarget M T base O i) :
    (SignedAllocationState.signedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base)
        (FixedMarginRowSetSignedQType M T base)
        (fixedMarginRowSetSignedPCard M T base)
        (fixedMarginRowSetSignedD M T base O)).IsState
      (fixedMarginRowSetSignedToSignedMatrix M T base Y O) := by
  classical
  constructor
  · intro i
    rw [hRow i]
    simp [SignedAllocationState.signedFixedMarginModel, fixedMarginRowSetSignedD]
    exact (Nat.sub_sub_self (hLe i)).symm
  · intro c
    cases c with
    | inl pcol =>
        simp [SignedAllocationState.signedFixedMarginModel,
          fixedMarginRowSetSignedToSignedMatrix_colSum_inl
            (M := M) T base Y O hY pcol]
    | inr qcol =>
        simp [SignedAllocationState.signedFixedMarginModel,
          fixedMarginRowSetSignedToSignedMatrix_colSum_inr
            (M := M) T base Y O hY qcol]

theorem fixedMarginRowSetSigned_dynamicRowTarget_sum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T) :
    (∑ i : Fin 3, fixedMarginRowSetDynamicRowTarget M T base O i) =
      2 * fixedMarginRowSetSignedPCard M T base +
        fixedMarginRowSetSignedQCard M T base := by
  classical
  let Xloc := fixedMarginRowSetSignedToSignedMatrix M T base base O
  have hRows :
      ∀ i : Fin 3,
        rowSum Xloc i = fixedMarginRowSetDynamicRowTarget M T base O i := by
    intro i
    exact fixedMarginRowSetSignedToSignedMatrix_rowSum
      (M := M) T base base O rfl i
  calc
    (∑ i : Fin 3, fixedMarginRowSetDynamicRowTarget M T base O i) =
        ∑ i : Fin 3, rowSum Xloc i := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hRows i).symm
    _ = ∑ c : FixedMarginRowSetSignedPType M T base ⊕
          FixedMarginRowSetSignedQType M T base, colSum Xloc c := by
          exact sum_rowSum_eq_sum_colSum Xloc
    _ =
        (∑ p : FixedMarginRowSetSignedPType M T base,
          colSum Xloc (Sum.inl p)) +
          ∑ q : FixedMarginRowSetSignedQType M T base,
            colSum Xloc (Sum.inr q) := by
          rw [Fintype.sum_sum_type]
    _ =
        (∑ _p : FixedMarginRowSetSignedPType M T base, 2) +
          ∑ _q : FixedMarginRowSetSignedQType M T base, 1 := by
          rw [show
              (∑ p : FixedMarginRowSetSignedPType M T base,
                  colSum Xloc (Sum.inl p)) =
                ∑ _p : FixedMarginRowSetSignedPType M T base, 2 by
                apply Finset.sum_congr rfl
                intro p _
                exact fixedMarginRowSetSignedToSignedMatrix_colSum_inl
                  (M := M) T base base O rfl p,
            show
              (∑ q : FixedMarginRowSetSignedQType M T base,
                  colSum Xloc (Sum.inr q)) =
                ∑ _q : FixedMarginRowSetSignedQType M T base, 1 by
                apply Finset.sum_congr rfl
                intro q _
                exact fixedMarginRowSetSignedToSignedMatrix_colSum_inr
                  (M := M) T base base O rfl q]
    _ =
        2 * fixedMarginRowSetSignedPCard M T base +
          fixedMarginRowSetSignedQCard M T base := by
          simp [fixedMarginRowSetSignedPCard, fixedMarginRowSetSignedQCard,
            Nat.mul_comm]

/-- The canonical signed row-set offsets are intrinsically integer-valued:
`p - dynamicRowTarget i`.  This is the unconditional data available for an
arbitrary three-row outside fiber; no nonnegativity chamber is assumed here. -/
noncomputable def fixedMarginRowSetCanonicalMixedOffsetData
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T) :
    FixedMarginRowSetMixedOffsetData M T base O :=
  FixedMarginRowSetMixedOffsetData.of_dynamicRowTarget_sum
    (M := M) T base O
    (fixedMarginRowSetSigned_dynamicRowTarget_sum (M := M) T base O)

theorem fixedMarginRowSetSigned_mixedOffset_sum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T) :
    (∑ i : Fin 3, fixedMarginRowSetMixedOffset M T base O i) =
      (fixedMarginRowSetSignedPCard M T base : Int) -
        (fixedMarginRowSetSignedQCard M T base : Int) :=
  fixedMarginRowSetMixedOffset_sum_of_dynamicRowTarget_sum
    (M := M) T base O
    (fixedMarginRowSetSigned_dynamicRowTarget_sum (M := M) T base O)

/-- Canonical mixed offsets encode the dynamic row target exactly. -/
theorem fixedMarginRowSetMixed_rowTarget_eq_dynamic
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T) (i : Fin 3) :
    Int.toNat
        ((fixedMarginRowSetSignedPCard M T base : Int) -
          fixedMarginRowSetMixedOffset M T base O i) =
      fixedMarginRowSetDynamicRowTarget M T base O i := by
  let p := fixedMarginRowSetSignedPCard M T base
  let dyn := fixedMarginRowSetDynamicRowTarget M T base O i
  have hInt : (p : Int) - ((p : Int) - (dyn : Int)) = (dyn : Int) := by
    ring
  simp [fixedMarginRowSetMixedOffset, p, dyn, hInt]

theorem fixedMarginRowSetSigned_mixed_hp
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T) :
    (fixedMarginRowSetSignedPCard M T base : Int) =
      (fixedMarginRowSetSignedQCard M T base : Int) +
        SectorParams.fin3IntTotal
          (fixedMarginRowSetMixedOffset M T base O) := by
  let δ := fixedMarginRowSetMixedOffset M T base O
  let p : Int := fixedMarginRowSetSignedPCard M T base
  let q : Int := fixedMarginRowSetSignedQCard M T base
  have hsum :
      δ 0 + δ 1 + δ 2 = p - q := by
    simpa [δ, p, q, Fin.sum_univ_three] using
      fixedMarginRowSetSigned_mixedOffset_sum (M := M) T base O
  change p = q + SectorParams.fin3IntTotal δ
  rw [SectorParams.fin3IntTotal, hsum]
  omega

theorem fixedMarginRowSetSigned_mixed_rowTarget_nonneg
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T) :
    ∀ i : Fin 3,
      0 ≤
        (fixedMarginRowSetSignedPCard M T base : Int) -
          fixedMarginRowSetMixedOffset M T base O i := by
  intro i
  let p := fixedMarginRowSetSignedPCard M T base
  let dyn := fixedMarginRowSetDynamicRowTarget M T base O i
  have hInt : (p : Int) - ((p : Int) - (dyn : Int)) = (dyn : Int) := by
    ring
  rw [fixedMarginRowSetMixedOffset]
  simp [p, dyn, hInt]

/-- A row-set fiber point maps canonically to the mixed-offset signed fixed
margin state. -/
theorem fixedMarginRowSetSignedToSignedMatrix_isMixedState
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base) :
    (SignedAllocationState.mixedSignedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base)
        (FixedMarginRowSetSignedQType M T base)
        (fixedMarginRowSetSignedPCard M T base)
        (fixedMarginRowSetMixedOffset M T base O)).IsState
      (fixedMarginRowSetSignedToSignedMatrix M T base Y O) := by
  classical
  constructor
  · intro i
    rw [fixedMarginRowSetSignedToSignedMatrix_rowSum
      (M := M) T base Y O hY i]
    simp [SignedAllocationState.mixedSignedFixedMarginModel,
      fixedMarginRowSetMixed_rowTarget_eq_dynamic]
  · intro c
    cases c with
    | inl pcol =>
        simp [SignedAllocationState.mixedSignedFixedMarginModel,
          fixedMarginRowSetSignedToSignedMatrix_colSum_inl
            (M := M) T base Y O hY pcol]
    | inr qcol =>
        simp [SignedAllocationState.mixedSignedFixedMarginModel,
          fixedMarginRowSetSignedToSignedMatrix_colSum_inr
            (M := M) T base Y O hY qcol]

/-- Forward map for the canonical mixed-offset fiber identification. -/
noncomputable def fixedMarginRowSetMixedForwardState
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (Y : FixedMarginRowSetFiber M T b) :
    FixedMarginState
      (SignedAllocationState.mixedSignedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base.1)
        (FixedMarginRowSetSignedQType M T base.1)
        (fixedMarginRowSetSignedPCard M T base.1)
        (fixedMarginRowSetMixedOffset M T base.1 O)) := by
  classical
  have hOutside :
      fixedMarginRowSetOutsideKey (M := M) T Y.1 =
        fixedMarginRowSetOutsideKey (M := M) T base.1 := by
    rw [Y.2, base.2]
  exact
    ⟨fixedMarginRowSetSignedToSignedMatrix M T base.1 Y.1 O,
      fixedMarginRowSetSignedToSignedMatrix_isMixedState
        (M := M) T base.1 Y.1 O hOutside⟩

/-- Nonnegative-offset chamber identity.  This is not available for arbitrary
row-set fibers; callers must supply the genuine chamber hypothesis `hLe`. -/
theorem fixedMarginRowSetSigned_hp_of_le
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (hLe :
      ∀ i : Fin 3,
        fixedMarginRowSetDynamicRowTarget M T base O i ≤
          fixedMarginRowSetSignedPCard M T base) :
    fixedMarginRowSetSignedPCard M T base =
      fixedMarginRowSetSignedQCard M T base +
        fin3Total (fixedMarginRowSetSignedD M T base O) :=
  fixedMarginRowSetSignedD_hp_of_dynamicRowTarget_sum
    (M := M) T base O hLe
    (fixedMarginRowSetSigned_dynamicRowTarget_sum (M := M) T base O)

/-- Forward map in the nonnegative-offset chamber.  This is deliberately not a
general fiber equivalence constructor: arbitrary canonical offsets may be
negative, in which case the mixed-offset route is required. -/
noncomputable def fixedMarginRowSetSignedForwardState
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (hLe :
      ∀ i : Fin 3,
        fixedMarginRowSetDynamicRowTarget M T base.1 O i ≤
          fixedMarginRowSetSignedPCard M T base.1)
    (Y : FixedMarginRowSetFiber M T b) :
    FixedMarginState
      (SignedAllocationState.signedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base.1)
        (FixedMarginRowSetSignedQType M T base.1)
        (fixedMarginRowSetSignedPCard M T base.1)
        (fixedMarginRowSetSignedD M T base.1 O)) := by
  classical
  have hOutside :
      fixedMarginRowSetOutsideKey (M := M) T Y.1 =
        fixedMarginRowSetOutsideKey (M := M) T base.1 := by
    rw [Y.2, base.2]
  exact
    ⟨fixedMarginRowSetSignedToSignedMatrix M T base.1 Y.1 O,
      fixedMarginRowSetSignedToSignedMatrix_isState_of_rowSum
        (M := M) T base.1 Y.1 O hOutside hLe
        (fun i =>
          fixedMarginRowSetSignedToSignedMatrix_rowSum
            (M := M) T base.1 Y.1 O hOutside i)⟩

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem not_mem_fixedMarginRowSetSignedPColumns_of_mem_Q
    (X : BinaryMatrix Row Col) (T : Finset Row) {c : Col}
    (hQ : c ∈ fixedMarginRowSetSignedQColumns X T) :
    c ∉ fixedMarginRowSetSignedPColumns X T := by
  classical
  intro hP
  have hQcount : rowSetColumnCount X T c = 1 := by
    simpa [fixedMarginRowSetSignedQColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 1 c).mp hQ
  have hPcount : rowSetColumnCount X T c = 2 := by
    simpa [fixedMarginRowSetSignedPColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 2 c).mp hP
  omega

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem not_mem_fixedMarginRowSetSignedPColumns_of_mem_forcedOne
    (X : BinaryMatrix Row Col) (T : Finset Row) {c : Col}
    (hOne : c ∈ fixedMarginRowSetForcedOneColumns X T) :
    c ∉ fixedMarginRowSetSignedPColumns X T := by
  classical
  intro hP
  have hOneCount : rowSetColumnCount X T c = 3 := by
    simpa [fixedMarginRowSetForcedOneColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 3 c).mp hOne
  have hPcount : rowSetColumnCount X T c = 2 := by
    simpa [fixedMarginRowSetSignedPColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 2 c).mp hP
  omega

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem not_mem_fixedMarginRowSetSignedQColumns_of_mem_forcedOne
    (X : BinaryMatrix Row Col) (T : Finset Row) {c : Col}
    (hOne : c ∈ fixedMarginRowSetForcedOneColumns X T) :
    c ∉ fixedMarginRowSetSignedQColumns X T := by
  classical
  intro hQ
  have hOneCount : rowSetColumnCount X T c = 3 := by
    simpa [fixedMarginRowSetForcedOneColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 3 c).mp hOne
  have hQcount : rowSetColumnCount X T c = 1 := by
    simpa [fixedMarginRowSetSignedQColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 1 c).mp hQ
  omega

theorem fixedMarginRowSetSignedOfSignedMatrix_apply_of_not_mem
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    {r : Row} (hr : r ∉ T) (c : Col) :
    fixedMarginRowSetSignedOfSignedMatrix M T base O Y r c =
      base.1 r c := by
  classical
  simp [fixedMarginRowSetSignedOfSignedMatrix, hr]

theorem fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_inl
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    (i : Fin 3) {c : Col}
    (hP : c ∈ fixedMarginRowSetSignedPColumns base.1 T) :
    fixedMarginRowSetSignedOfSignedMatrix M T base O Y (O.rowOf i) c =
      Y i (Sum.inl ⟨c, hP⟩) := by
  classical
  simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf i, hP,
    FinsetOrder3.indexOf_rowOf]

theorem fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_inr
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    (i : Fin 3) {c : Col}
    (hQ : c ∈ fixedMarginRowSetSignedQColumns base.1 T) :
    fixedMarginRowSetSignedOfSignedMatrix M T base O Y (O.rowOf i) c =
      Y i (Sum.inr ⟨c, hQ⟩) := by
  classical
  have hNotP :
      c ∉ fixedMarginRowSetSignedPColumns base.1 T :=
    not_mem_fixedMarginRowSetSignedPColumns_of_mem_Q base.1 T hQ
  simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf i, hNotP, hQ,
    FinsetOrder3.indexOf_rowOf]

theorem fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_forcedOne
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    (i : Fin 3) {c : Col}
    (hOne : c ∈ fixedMarginRowSetForcedOneColumns base.1 T) :
    fixedMarginRowSetSignedOfSignedMatrix M T base O Y (O.rowOf i) c = true := by
  classical
  have hNotP :
      c ∉ fixedMarginRowSetSignedPColumns base.1 T :=
    not_mem_fixedMarginRowSetSignedPColumns_of_mem_forcedOne base.1 T hOne
  have hNotQ :
      c ∉ fixedMarginRowSetSignedQColumns base.1 T :=
    not_mem_fixedMarginRowSetSignedQColumns_of_mem_forcedOne base.1 T hOne
  simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf i, hNotP, hNotQ, hOne]

theorem fixedMarginRowSetSignedOfSignedMatrix_row_indicator_partition
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    (i : Fin 3) (c : Col) :
    (if fixedMarginRowSetSignedOfSignedMatrix M T base O Y
          (O.rowOf i) c = true then 1 else 0) =
      (if hP : c ∈ fixedMarginRowSetSignedPColumns base.1 T then
          if Y i (Sum.inl ⟨c, hP⟩) = true then 1 else 0
        else 0) +
        (if hQ : c ∈ fixedMarginRowSetSignedQColumns base.1 T then
          if Y i (Sum.inr ⟨c, hQ⟩) = true then 1 else 0
        else 0) +
        (if c ∈ fixedMarginRowSetForcedOneColumns base.1 T then 1 else 0) := by
  classical
  by_cases hP : c ∈ fixedMarginRowSetSignedPColumns base.1 T
  · have hNotQ : c ∉ fixedMarginRowSetSignedQColumns base.1 T := by
      intro hQ
      exact not_mem_fixedMarginRowSetSignedPColumns_of_mem_Q base.1 T hQ hP
    have hNotOne : c ∉ fixedMarginRowSetForcedOneColumns base.1 T := by
      intro hOne
      exact not_mem_fixedMarginRowSetSignedPColumns_of_mem_forcedOne
        base.1 T hOne hP
    simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf i, hP, hNotQ,
      hNotOne,
      FinsetOrder3.indexOf_rowOf]
  · by_cases hQ : c ∈ fixedMarginRowSetSignedQColumns base.1 T
    · have hNotOne : c ∉ fixedMarginRowSetForcedOneColumns base.1 T := by
        intro hOne
        exact not_mem_fixedMarginRowSetSignedQColumns_of_mem_forcedOne
          base.1 T hOne hQ
      simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf i, hP, hQ,
        hNotOne,
        FinsetOrder3.indexOf_rowOf]
    · by_cases hOne : c ∈ fixedMarginRowSetForcedOneColumns base.1 T
      · simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf i, hP, hQ,
          hOne]
      · simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf i, hP, hQ,
          hOne]

theorem fixedMarginRowSetSignedOfSignedMatrix_rowSum_add_forcedOneCard
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    (i : Fin 3) :
    rowSum (fixedMarginRowSetSignedOfSignedMatrix M T base O Y)
        (O.rowOf i) =
      rowSum Y i + fixedMarginRowSetForcedOneCard M T base := by
  classical
  let Z := fixedMarginRowSetSignedOfSignedMatrix M T base O Y
  let Pset := fixedMarginRowSetSignedPColumns base.1 T
  let Qset := fixedMarginRowSetSignedQColumns base.1 T
  let Oneset := fixedMarginRowSetForcedOneColumns base.1 T
  let fP : Col → Nat := fun c =>
    if hP : c ∈ Pset then
      if Y i (Sum.inl ⟨c, by simpa [Pset] using hP⟩) = true then 1 else 0
    else 0
  let fQ : Col → Nat := fun c =>
    if hQ : c ∈ Qset then
      if Y i (Sum.inr ⟨c, by simpa [Qset] using hQ⟩) = true then 1 else 0
    else 0
  let fOne : Col → Nat := fun c => if c ∈ Oneset then (1 : Nat) else 0
  have hLocal :
      rowSum Y i =
        (∑ p : FixedMarginRowSetSignedPType M T base,
          if Y i (Sum.inl p) = true then 1 else 0) +
          ∑ q : FixedMarginRowSetSignedQType M T base,
            if Y i (Sum.inr q) = true then 1 else 0 := by
    rw [rowSum_eq_sum_ite, Fintype.sum_sum_type]
  have hPsum :
      (∑ c : Col, fP c) =
        ∑ p : FixedMarginRowSetSignedPType M T base,
          if Y i (Sum.inl p) = true then 1 else 0 := by
    let g : Col → Nat := fun c =>
      if hP : c ∈ Pset then
        if Y i (Sum.inl ⟨c, by simpa [Pset] using hP⟩) = true then 1 else 0
      else 0
    change (∑ c : Col, g c) =
      ∑ p : FixedMarginRowSetSignedPType M T base,
        if Y i (Sum.inl p) = true then 1 else 0
    calc
      (∑ c : Col, g c) =
          ∑ c : Col, if c ∈ Pset then g c else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : c ∈ Pset <;> simp [g, hc]
      _ = ∑ c ∈ Pset, g c := by
          rw [← Finset.sum_filter]
          simp
      _ =
          ∑ p : FixedMarginRowSetSignedPType M T base,
            if Y i (Sum.inl p) = true then 1 else 0 := by
          rw [Finset.sum_subtype
            (s := Pset)
            (h := by intro c; rfl)
            (f := g)]
          apply Finset.sum_congr rfl
          intro p _
          simp [g, Pset]
  have hQsum :
      (∑ c : Col, fQ c) =
        ∑ q : FixedMarginRowSetSignedQType M T base,
          if Y i (Sum.inr q) = true then 1 else 0 := by
    let g : Col → Nat := fun c =>
      if hQ : c ∈ Qset then
        if Y i (Sum.inr ⟨c, by simpa [Qset] using hQ⟩) = true then 1 else 0
      else 0
    change (∑ c : Col, g c) =
      ∑ q : FixedMarginRowSetSignedQType M T base,
        if Y i (Sum.inr q) = true then 1 else 0
    calc
      (∑ c : Col, g c) =
          ∑ c : Col, if c ∈ Qset then g c else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : c ∈ Qset <;> simp [g, hc]
      _ = ∑ c ∈ Qset, g c := by
          rw [← Finset.sum_filter]
          simp
      _ =
          ∑ q : FixedMarginRowSetSignedQType M T base,
            if Y i (Sum.inr q) = true then 1 else 0 := by
          rw [Finset.sum_subtype
            (s := Qset)
            (h := by intro c; rfl)
            (f := g)]
          apply Finset.sum_congr rfl
          intro q _
          simp [g, Qset]
  have hOne :
      fixedMarginRowSetForcedOneCard M T base = ∑ c : Col, fOne c := by
    simp [fOne, Oneset, fixedMarginRowSetForcedOneCard]
  calc
    rowSum Z (O.rowOf i) =
        ∑ c : Col,
          (fP c + fQ c + fOne c) := by
          rw [rowSum_eq_sum_ite]
          apply Finset.sum_congr rfl
          intro c _
          simpa [Z, fP, fQ, fOne, Pset, Qset, Oneset] using
            fixedMarginRowSetSignedOfSignedMatrix_row_indicator_partition
              (M := M) T base O Y i c
    _ = (∑ c : Col, fP c) + (∑ c : Col, fQ c) +
          ∑ c : Col, fOne c := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = rowSum Y i + fixedMarginRowSetForcedOneCard M T base := by
          rw [hPsum, hQsum, ← hLocal, ← hOne]

theorem fixedMarginRowSetForcedOneCard_le_rowTarget
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T) (i : Fin 3) :
    fixedMarginRowSetForcedOneCard M T base ≤ M.rowTarget (O.rowOf i) := by
  classical
  let Support : Finset Col :=
    (Finset.univ : Finset Col).filter fun c => base.1 (O.rowOf i) c = true
  have hSub :
      fixedMarginRowSetForcedOneColumns base.1 T ⊆ Support := by
    intro c hc
    have hTrue :=
      fixedMarginRowSetForcedOne_apply_order3 base.1 T O hc i
    simp [Support, hTrue]
  have hCard :
      fixedMarginRowSetForcedOneCard M T base ≤ Support.card := by
    simpa [fixedMarginRowSetForcedOneCard] using Finset.card_le_card hSub
  have hSupport :
      Support.card = rowSum base.1 (O.rowOf i) := by
    rw [rowSum_eq_sum_ite]
    simp [Support]
  rw [hSupport, base.2.1 (O.rowOf i)] at hCard
  exact hCard

theorem fixedMarginRowSetDynamicRowTarget_add_forcedOneCard
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T) (i : Fin 3) :
    fixedMarginRowSetDynamicRowTarget M T base O i +
        fixedMarginRowSetForcedOneCard M T base =
      M.rowTarget (O.rowOf i) := by
  unfold fixedMarginRowSetDynamicRowTarget
  exact Nat.sub_add_cancel
    (fixedMarginRowSetForcedOneCard_le_rowTarget (M := M) T base O i)

theorem fixedMarginRowSetSignedOfSignedMatrix_rowSum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : FixedMarginState
      (SignedAllocationState.mixedSignedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base)
        (FixedMarginRowSetSignedQType M T base)
        (fixedMarginRowSetSignedPCard M T base)
        (fixedMarginRowSetMixedOffset M T base O)))
    (r : Row) :
    rowSum (fixedMarginRowSetSignedOfSignedMatrix M T base O Y.1) r =
      M.rowTarget r := by
  classical
  by_cases hr : r ∈ T
  · let i := O.indexOf r hr
    have hrow : O.rowOf i = r := O.rowOf_indexOf r hr
    have hAdd :=
      fixedMarginRowSetSignedOfSignedMatrix_rowSum_add_forcedOneCard
        (M := M) T base O Y.1 i
    have hYrow :
        rowSum Y.1 i =
          fixedMarginRowSetDynamicRowTarget M T base O i := by
      have hLocal := Y.2.1 i
      simpa [SignedAllocationState.mixedSignedFixedMarginModel,
        fixedMarginRowSetMixed_rowTarget_eq_dynamic]
        using hLocal
    rw [hYrow] at hAdd
    have hTarget :=
      fixedMarginRowSetDynamicRowTarget_add_forcedOneCard
        (M := M) T base O i
    rw [hTarget] at hAdd
    simpa [i, hrow] using hAdd
  · have hApply :
      ∀ c : Col,
        fixedMarginRowSetSignedOfSignedMatrix M T base O Y.1 r c =
          base.1 r c := by
      intro c
      exact fixedMarginRowSetSignedOfSignedMatrix_apply_of_not_mem
        (M := M) T base O Y.1 hr c
    calc
      rowSum (fixedMarginRowSetSignedOfSignedMatrix M T base O Y.1) r =
          rowSum base.1 r := by
          rw [rowSum_eq_sum_ite, rowSum_eq_sum_ite]
          apply Finset.sum_congr rfl
          intro c _
          rw [hApply c]
      _ = M.rowTarget r := base.2.1 r

omit [Fintype Row] [DecidableEq Col] in
theorem rowSetColumnCount_eq_zero_of_not_mem_signed_parts_order3
    (X : BinaryMatrix Row Col) (T : Finset Row)
    (O : FinsetOrder3 T) {c : Col}
    (hP : c ∉ fixedMarginRowSetSignedPColumns X T)
    (hQ : c ∉ fixedMarginRowSetSignedQColumns X T)
    (hOne : c ∉ fixedMarginRowSetForcedOneColumns X T) :
    rowSetColumnCount X T c = 0 := by
  classical
  have hPcount : rowSetColumnCount X T c ≠ 2 := by
    simpa [fixedMarginRowSetSignedPColumns,
      fixedMarginRowSetColumnsWithActiveCount] using hP
  have hQcount : rowSetColumnCount X T c ≠ 1 := by
    simpa [fixedMarginRowSetSignedQColumns,
      fixedMarginRowSetColumnsWithActiveCount] using hQ
  have hOnecount : rowSetColumnCount X T c ≠ 3 := by
    simpa [fixedMarginRowSetForcedOneColumns,
      fixedMarginRowSetColumnsWithActiveCount] using hOne
  have hCount := rowSetColumnCount_eq_sum_order3 X T O c
  rw [hCount] at hPcount hQcount hOnecount ⊢
  rw [Fin.sum_univ_three] at hPcount hQcount hOnecount ⊢
  cases h0 : X (O.rowOf 0) c <;>
    cases h1 : X (O.rowOf 1) c <;>
    cases h2 : X (O.rowOf 2) c <;>
    simp [h0, h1, h2] at hPcount hQcount hOnecount ⊢

theorem fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_inl
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    (c : FixedMarginRowSetSignedPType M T base) :
    rowSetColumnCount (fixedMarginRowSetSignedOfSignedMatrix M T base O Y)
        T c.1 =
      colSum Y (Sum.inl c) := by
  classical
  rw [rowSetColumnCount_eq_sum_order3, colSum_eq_sum_ite]
  apply Finset.sum_congr rfl
  intro i _
  rw [fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_inl
    (M := M) T base O Y i c.2]

theorem fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_inr
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    (c : FixedMarginRowSetSignedQType M T base) :
    rowSetColumnCount (fixedMarginRowSetSignedOfSignedMatrix M T base O Y)
        T c.1 =
      colSum Y (Sum.inr c) := by
  classical
  rw [rowSetColumnCount_eq_sum_order3, colSum_eq_sum_ite]
  apply Finset.sum_congr rfl
  intro i _
  rw [fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_inr
    (M := M) T base O Y i c.2]

theorem fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_forcedOne
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    {c : Col}
    (hOne : c ∈ fixedMarginRowSetForcedOneColumns base.1 T) :
    rowSetColumnCount (fixedMarginRowSetSignedOfSignedMatrix M T base O Y)
        T c = 3 := by
  classical
  rw [rowSetColumnCount_eq_sum_order3
    (fixedMarginRowSetSignedOfSignedMatrix M T base O Y) T O c,
    Fin.sum_univ_three]
  have h0 :=
    fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_forcedOne
      (M := M) T base O Y 0 hOne
  have h1 :=
    fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_forcedOne
      (M := M) T base O Y 1 hOne
  have h2 :=
    fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_forcedOne
      (M := M) T base O Y 2 hOne
  simp [h0, h1, h2]

theorem fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_other
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    {c : Col}
    (hP : c ∉ fixedMarginRowSetSignedPColumns base.1 T)
    (hQ : c ∉ fixedMarginRowSetSignedQColumns base.1 T)
    (hOne : c ∉ fixedMarginRowSetForcedOneColumns base.1 T) :
    rowSetColumnCount (fixedMarginRowSetSignedOfSignedMatrix M T base O Y)
        T c = 0 := by
  classical
  rw [rowSetColumnCount_eq_sum_order3
    (fixedMarginRowSetSignedOfSignedMatrix M T base O Y) T O c,
    Fin.sum_univ_three]
  have h0 :
      fixedMarginRowSetSignedOfSignedMatrix M T base O Y (O.rowOf 0) c =
        false := by
    simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf 0,
      hP, hQ, hOne]
  have h1 :
      fixedMarginRowSetSignedOfSignedMatrix M T base O Y (O.rowOf 1) c =
        false := by
    simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf 1,
      hP, hQ, hOne]
  have h2 :
      fixedMarginRowSetSignedOfSignedMatrix M T base O Y (O.rowOf 2) c =
        false := by
    simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf 2,
      hP, hQ, hOne]
  simp [h0, h1, h2]

theorem fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_eq_base
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : FixedMarginState
      (SignedAllocationState.mixedSignedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base)
        (FixedMarginRowSetSignedQType M T base)
        (fixedMarginRowSetSignedPCard M T base)
        (fixedMarginRowSetMixedOffset M T base O)))
    (c : Col) :
    rowSetColumnCount (fixedMarginRowSetSignedOfSignedMatrix M T base O Y.1)
        T c =
      rowSetColumnCount base.1 T c := by
  classical
  by_cases hP : c ∈ fixedMarginRowSetSignedPColumns base.1 T
  · have hLeft :=
      fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_inl
        (M := M) T base O Y.1 ⟨c, hP⟩
    have hLocal : colSum Y.1 (Sum.inl ⟨c, hP⟩) = 2 := by
      simpa [SignedAllocationState.mixedSignedFixedMarginModel] using
        Y.2.2 (Sum.inl ⟨c, hP⟩)
    have hBase : rowSetColumnCount base.1 T c = 2 := by
      simpa [fixedMarginRowSetSignedPColumns] using
        (mem_fixedMarginRowSetColumnsWithActiveCount_iff base.1 T 2 c).mp hP
    simpa [hLocal, hBase] using hLeft
  · by_cases hQ : c ∈ fixedMarginRowSetSignedQColumns base.1 T
    · have hLeft :=
        fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_inr
          (M := M) T base O Y.1 ⟨c, hQ⟩
      have hLocal : colSum Y.1 (Sum.inr ⟨c, hQ⟩) = 1 := by
        simpa [SignedAllocationState.mixedSignedFixedMarginModel] using
          Y.2.2 (Sum.inr ⟨c, hQ⟩)
      have hBase : rowSetColumnCount base.1 T c = 1 := by
        simpa [fixedMarginRowSetSignedQColumns] using
          (mem_fixedMarginRowSetColumnsWithActiveCount_iff base.1 T 1 c).mp hQ
      simpa [hLocal, hBase] using hLeft
    · by_cases hOne : c ∈ fixedMarginRowSetForcedOneColumns base.1 T
      · have hLeft :=
          fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_forcedOne
            (M := M) T base O Y.1 hOne
        have hBase : rowSetColumnCount base.1 T c = 3 := by
          simpa [fixedMarginRowSetForcedOneColumns] using
            (mem_fixedMarginRowSetColumnsWithActiveCount_iff base.1 T 3 c).mp hOne
        simpa [hBase] using hLeft
      · have hLeft :=
          fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_other
            (M := M) T base O Y.1 hP hQ hOne
        have hBase :=
          rowSetColumnCount_eq_zero_of_not_mem_signed_parts_order3
            base.1 T O hP hQ hOne
        simpa [hBase] using hLeft

theorem fixedMarginRowSetSignedOfSignedMatrix_outsideColumnCount_eq_base
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : BinaryMatrix (Fin 3)
      (FixedMarginRowSetSignedPType M T base ⊕
        FixedMarginRowSetSignedQType M T base))
    (c : Col) :
    rowSetOutsideColumnCount
        (fixedMarginRowSetSignedOfSignedMatrix M T base O Y) T c =
      rowSetOutsideColumnCount base.1 T c := by
  classical
  unfold rowSetOutsideColumnCount
  apply Finset.sum_congr rfl
  intro r hr
  have hrT : r ∉ T := (Finset.mem_filter.mp hr).2
  rw [fixedMarginRowSetSignedOfSignedMatrix_apply_of_not_mem
    (M := M) T base O Y hrT c]

theorem fixedMarginRowSetSignedOfSignedMatrix_colSum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : FixedMarginState
      (SignedAllocationState.mixedSignedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base)
        (FixedMarginRowSetSignedQType M T base)
        (fixedMarginRowSetSignedPCard M T base)
        (fixedMarginRowSetMixedOffset M T base O)))
    (c : Col) :
    colSum (fixedMarginRowSetSignedOfSignedMatrix M T base O Y.1) c =
      M.colTarget c := by
  classical
  rw [colSum_eq_rowSetColumnCount_add_outside,
    fixedMarginRowSetSignedOfSignedMatrix_rowSetColumnCount_eq_base
      (M := M) T base O Y c,
    fixedMarginRowSetSignedOfSignedMatrix_outsideColumnCount_eq_base
      (M := M) T base O Y.1 c]
  rw [← colSum_eq_rowSetColumnCount_add_outside base.1 T c]
  exact base.2.2 c

theorem fixedMarginRowSetSignedOfSignedMatrix_isMixedFixedMarginState
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base : FixedMarginState M) (O : FinsetOrder3 T)
    (Y : FixedMarginState
      (SignedAllocationState.mixedSignedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base)
        (FixedMarginRowSetSignedQType M T base)
        (fixedMarginRowSetSignedPCard M T base)
        (fixedMarginRowSetMixedOffset M T base O))) :
    M.IsState (fixedMarginRowSetSignedOfSignedMatrix M T base O Y.1) := by
  constructor
  · intro r
    exact fixedMarginRowSetSignedOfSignedMatrix_rowSum (M := M) T base O Y r
  · intro c
    exact fixedMarginRowSetSignedOfSignedMatrix_colSum (M := M) T base O Y c

/-- Backward map for the canonical mixed-offset fiber identification. -/
noncomputable def fixedMarginRowSetMixedBackwardState
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (Y : FixedMarginState
      (SignedAllocationState.mixedSignedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base.1)
        (FixedMarginRowSetSignedQType M T base.1)
        (fixedMarginRowSetSignedPCard M T base.1)
        (fixedMarginRowSetMixedOffset M T base.1 O))) :
    FixedMarginRowSetFiber M T b := by
  classical
  let Z : FixedMarginState M :=
    ⟨fixedMarginRowSetSignedOfSignedMatrix M T base.1 O Y.1,
      fixedMarginRowSetSignedOfSignedMatrix_isMixedFixedMarginState
        (M := M) T base.1 O Y⟩
  refine ⟨Z, ?_⟩
  have hOutside :
      fixedMarginRowSetOutsideKey (M := M) T Z =
        fixedMarginRowSetOutsideKey (M := M) T base.1 := by
    apply
      (fixedMarginRowSetOutsideKey_eq_iff_outside_rows
        (M := M) T base.1 Z).mpr
    intro r hr c
    exact fixedMarginRowSetSignedOfSignedMatrix_apply_of_not_mem
      (M := M) T base.1 O Y.1 hr c
  rw [hOutside, base.2]

theorem fixedMarginRowSetMixedForward_backward
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (Y : FixedMarginState
      (SignedAllocationState.mixedSignedFixedMarginModel
        (FixedMarginRowSetSignedPType M T base.1)
        (FixedMarginRowSetSignedQType M T base.1)
        (fixedMarginRowSetSignedPCard M T base.1)
        (fixedMarginRowSetMixedOffset M T base.1 O))) :
    fixedMarginRowSetMixedForwardState M T b base O
        (fixedMarginRowSetMixedBackwardState M T b base O Y) = Y := by
  classical
  apply Subtype.ext
  funext i c
  cases c with
  | inl pcol =>
      simp [fixedMarginRowSetMixedForwardState,
        fixedMarginRowSetMixedBackwardState,
        fixedMarginRowSetSignedToSignedMatrix,
        fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_inl]
  | inr qcol =>
      simp [fixedMarginRowSetMixedForwardState,
        fixedMarginRowSetMixedBackwardState,
        fixedMarginRowSetSignedToSignedMatrix,
        fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_inr]

theorem fixedMarginRowSetSignedOfSignedMatrix_toSignedMatrix
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (base Y : FixedMarginState M) (O : FinsetOrder3 T)
    (hY :
      fixedMarginRowSetOutsideKey (M := M) T Y =
        fixedMarginRowSetOutsideKey (M := M) T base) :
    fixedMarginRowSetSignedOfSignedMatrix M T base O
        (fixedMarginRowSetSignedToSignedMatrix M T base Y O) =
      Y.1 := by
  classical
  funext r c
  by_cases hr : r ∈ T
  · let i := O.indexOf r hr
    have hrow : O.rowOf i = r := O.rowOf_indexOf r hr
    rw [← hrow]
    by_cases hP : c ∈ fixedMarginRowSetSignedPColumns base.1 T
    · rw [fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_inl
        (M := M) T base O
        (fixedMarginRowSetSignedToSignedMatrix M T base Y O) i hP]
      rfl
    · by_cases hQ : c ∈ fixedMarginRowSetSignedQColumns base.1 T
      · rw [fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_inr
          (M := M) T base O
          (fixedMarginRowSetSignedToSignedMatrix M T base Y O) i hQ]
        rfl
      · by_cases hOne : c ∈ fixedMarginRowSetForcedOneColumns base.1 T
        · rw [fixedMarginRowSetSignedOfSignedMatrix_apply_rowOf_forcedOne
            (M := M) T base O
            (fixedMarginRowSetSignedToSignedMatrix M T base Y O) i hOne]
          have hOneY : c ∈ fixedMarginRowSetForcedOneColumns Y.1 T := by
            have hEq :=
              fixedMarginRowSetForcedOneColumns_eq_of_outsideKey_eq
                (M := M) T hY
            simpa [hEq] using hOne
          exact (fixedMarginRowSetForcedOne_apply_order3 Y.1 T O hOneY i).symm
        · have hBaseZero :
              rowSetColumnCount base.1 T c = 0 :=
            rowSetColumnCount_eq_zero_of_not_mem_signed_parts_order3
              base.1 T O hP hQ hOne
          have hYZeroCount :
              rowSetColumnCount Y.1 T c = 0 := by
            rw [rowSetColumnCount_eq_of_fixedMarginRowSetOutsideKey_eq
              (M := M) T hY c, hBaseZero]
          have hZeroY : c ∈ fixedMarginRowSetForcedZeroColumns Y.1 T := by
            simpa [fixedMarginRowSetForcedZeroColumns] using
              (mem_fixedMarginRowSetColumnsWithActiveCount_iff Y.1 T 0 c).mpr
                hYZeroCount
          have hYfalse := fixedMarginRowSetForcedZero_apply_order3 Y.1 T O hZeroY i
          simp [fixedMarginRowSetSignedOfSignedMatrix, O.mem_rowOf i,
            hP, hQ, hOne, hYfalse]
  · have hOutside :
        Y.1 r c = base.1 r c :=
      (fixedMarginRowSetOutsideKey_eq_iff_outside_rows
        (M := M) T base Y).mp hY r hr c
    rw [fixedMarginRowSetSignedOfSignedMatrix_apply_of_not_mem
      (M := M) T base O
      (fixedMarginRowSetSignedToSignedMatrix M T base Y O) hr c]
    exact hOutside.symm

theorem fixedMarginRowSetMixedBackward_forward
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (X : FixedMarginRowSetFiber M T b) :
    fixedMarginRowSetMixedBackwardState M T b base O
        (fixedMarginRowSetMixedForwardState M T b base O X) = X := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  have hOutside :
      fixedMarginRowSetOutsideKey (M := M) T X.1 =
        fixedMarginRowSetOutsideKey (M := M) T base.1 := by
    rw [X.2, base.2]
  exact
    fixedMarginRowSetSignedOfSignedMatrix_toSignedMatrix
      (M := M) T base.1 X.1 O hOutside

noncomputable def fixedMarginRowSetMixedEquiv
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T) :
    FixedMarginRowSetFiber M T b ≃
      FixedMarginState
        (SignedAllocationState.mixedSignedFixedMarginModel
          (FixedMarginRowSetSignedPType M T base.1)
          (FixedMarginRowSetSignedQType M T base.1)
          (fixedMarginRowSetSignedPCard M T base.1)
          (fixedMarginRowSetMixedOffset M T base.1 O)) where
  toFun := fixedMarginRowSetMixedForwardState M T b base O
  invFun := fixedMarginRowSetMixedBackwardState M T b base O
  left_inv := fixedMarginRowSetMixedBackward_forward M T b base O
  right_inv := fixedMarginRowSetMixedForward_backward M T b base O

/-- The order `O : FinsetOrder3 T` identifies the six ordered row pairs of
`Fin 3` with the six ordered row pairs contained in `T`. -/
noncomputable def finsetOrder3OrderedDistinctPairEquivInRowSet
    (T : Finset Row) (O : FinsetOrder3 T) :
    OrderedDistinctPair (Fin 3) ≃ OrderedDistinctPairInRowSet Row T where
  toFun := by
    intro p
    refine ⟨⟨(O.rowOf p.1.1, O.rowOf p.1.2), ?_⟩, ?_⟩
    · intro h
      exact p.2 (O.injective_rowOf h)
    · intro r hr
      simp [orderedPairRowSet] at hr
      rcases hr with hr | hr
      · rw [hr]
        exact O.mem_rowOf p.1.1
      · rw [hr]
        exact O.mem_rowOf p.1.2
  invFun := by
    intro p
    let i := O.indexOf p.1.1.1 (p.2 (mem_orderedPairRowSet_left p.1))
    let j := O.indexOf p.1.1.2 (p.2 (mem_orderedPairRowSet_right p.1))
    refine ⟨(i, j), ?_⟩
    intro hij
    have hi :
        O.rowOf i = p.1.1.1 := by
      simpa [i] using
        O.rowOf_indexOf p.1.1.1 (p.2 (mem_orderedPairRowSet_left p.1))
    have hj :
        O.rowOf j = p.1.1.2 := by
      simpa [j] using
        O.rowOf_indexOf p.1.1.2 (p.2 (mem_orderedPairRowSet_right p.1))
    have hij' : i = j := by
      simpa using hij
    exact p.1.2 (by
      rw [← hi, ← hj]
      exact congrArg O.rowOf hij')
  left_inv := by
    intro p
    apply Subtype.ext
    ext <;>
      simp [FinsetOrder3.indexOf_rowOf]
  right_inv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    ext <;>
      simp [FinsetOrder3.rowOf_indexOf]

theorem averageOperator_comp_equiv
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [Fintype Ω]
    [DecidableEq Ω] (e : ι ≃ κ)
    (T : κ → (Ω → Rat) → (Ω → Rat)) :
    averageOperator (fun i : ι => T (e i)) =
      averageOperator T := by
  funext f x
  unfold averageOperator
  have hsum : (∑ i : ι, T (e i) f x) = ∑ j : κ, T j f x :=
    e.sum_comp (fun j : κ => T j f x)
  have hcard : Fintype.card ι = Fintype.card κ :=
    Fintype.card_congr e
  rw [hsum, hcard]

theorem fixedMarginRowSetMixedEquiv_rowPairOutsideKey_eq_iff
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (pair : OrderedDistinctPair (Fin 3))
    (X Y : FixedMarginRowSetFiber M T b) :
    fixedMarginRowPairOutsideKey
        (M := SignedAllocationState.mixedSignedFixedMarginModel
          (FixedMarginRowSetSignedPType M T base.1)
          (FixedMarginRowSetSignedQType M T base.1)
          (fixedMarginRowSetSignedPCard M T base.1)
          (fixedMarginRowSetMixedOffset M T base.1 O))
        pair
        ((fixedMarginRowSetMixedEquiv M T b base O) Y) =
      fixedMarginRowPairOutsideKey
        (M := SignedAllocationState.mixedSignedFixedMarginModel
          (FixedMarginRowSetSignedPType M T base.1)
          (FixedMarginRowSetSignedQType M T base.1)
          (fixedMarginRowSetSignedPCard M T base.1)
          (fixedMarginRowSetMixedOffset M T base.1 O))
        pair
        ((fixedMarginRowSetMixedEquiv M T b base O) X) ↔
    fixedMarginRowPairOutsideKey
        (M := M)
        ((finsetOrder3OrderedDistinctPairEquivInRowSet T O pair).1)
        Y.1 =
      fixedMarginRowPairOutsideKey
        (M := M)
        ((finsetOrder3OrderedDistinctPairEquivInRowSet T O pair).1)
        X.1 := by
  classical
  let e := fixedMarginRowSetMixedEquiv M T b base O
  let rowPair : OrderedDistinctPair Row :=
    (finsetOrder3OrderedDistinctPairEquivInRowSet T O pair).1
  have hrowPair_left : rowPair.1.1 = O.rowOf pair.1.1 := rfl
  have hrowPair_right : rowPair.1.2 = O.rowOf pair.1.2 := rfl
  have hOutsideX :
      fixedMarginRowSetOutsideKey (M := M) T X.1 =
        fixedMarginRowSetOutsideKey (M := M) T base.1 := by
    rw [X.2, base.2]
  have hOutsideY :
      fixedMarginRowSetOutsideKey (M := M) T Y.1 =
        fixedMarginRowSetOutsideKey (M := M) T base.1 := by
    rw [Y.2, base.2]
  constructor
  · intro hSigned
    apply
      (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
        (M := M) rowPair X.1 Y.1).mpr
    intro r hr₁ hr₂ c
    by_cases hrT : r ∈ T
    · let i := O.indexOf r hrT
      have hrow : O.rowOf i = r := O.rowOf_indexOf r hrT
      have hi₁ : i ≠ pair.1.1 := by
        intro hi
        exact hr₁ (by rw [hrowPair_left, ← hrow, hi])
      have hi₂ : i ≠ pair.1.2 := by
        intro hi
        exact hr₂ (by rw [hrowPair_right, ← hrow, hi])
      have hSignedRows :=
        (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
          (M := SignedAllocationState.mixedSignedFixedMarginModel
            (FixedMarginRowSetSignedPType M T base.1)
            (FixedMarginRowSetSignedQType M T base.1)
            (fixedMarginRowSetSignedPCard M T base.1)
            (fixedMarginRowSetMixedOffset M T base.1 O))
          pair (e X) (e Y)).mp hSigned
      by_cases hP : c ∈ fixedMarginRowSetSignedPColumns base.1 T
      · have hDyn :=
          hSignedRows i hi₁ hi₂ (Sum.inl ⟨c, hP⟩)
        simpa [e, fixedMarginRowSetMixedEquiv,
          fixedMarginRowSetMixedForwardState,
          fixedMarginRowSetSignedToSignedMatrix, hrow] using hDyn
      · by_cases hQ : c ∈ fixedMarginRowSetSignedQColumns base.1 T
        · have hDyn :=
            hSignedRows i hi₁ hi₂ (Sum.inr ⟨c, hQ⟩)
          simpa [e, fixedMarginRowSetMixedEquiv,
            fixedMarginRowSetMixedForwardState,
            fixedMarginRowSetSignedToSignedMatrix, hrow] using hDyn
        · by_cases hOne : c ∈ fixedMarginRowSetForcedOneColumns base.1 T
          · have hOneX : c ∈ fixedMarginRowSetForcedOneColumns X.1.1 T := by
              have hEq :=
                fixedMarginRowSetForcedOneColumns_eq_of_outsideKey_eq
                  (M := M) T hOutsideX
              simpa [hEq] using hOne
            have hOneY : c ∈ fixedMarginRowSetForcedOneColumns Y.1.1 T := by
              have hEq :=
                fixedMarginRowSetForcedOneColumns_eq_of_outsideKey_eq
                  (M := M) T hOutsideY
              simpa [hEq] using hOne
            have hx := fixedMarginRowSetForcedOne_apply_order3 X.1.1 T O hOneX i
            have hy := fixedMarginRowSetForcedOne_apply_order3 Y.1.1 T O hOneY i
            rw [← hrow, hy, hx]
          · have hZeroBase :
                c ∈ fixedMarginRowSetForcedZeroColumns base.1.1 T := by
              have hCount :=
                rowSetColumnCount_eq_zero_of_not_mem_signed_parts_order3
                  base.1.1 T O hP hQ hOne
              simpa [fixedMarginRowSetForcedZeroColumns] using
                (mem_fixedMarginRowSetColumnsWithActiveCount_iff
                  base.1.1 T 0 c).mpr hCount
            have hZeroX : c ∈ fixedMarginRowSetForcedZeroColumns X.1.1 T := by
              have hEq :=
                fixedMarginRowSetForcedZeroColumns_eq_of_outsideKey_eq
                  (M := M) T hOutsideX
              simpa [hEq] using hZeroBase
            have hZeroY : c ∈ fixedMarginRowSetForcedZeroColumns Y.1.1 T := by
              have hEq :=
                fixedMarginRowSetForcedZeroColumns_eq_of_outsideKey_eq
                  (M := M) T hOutsideY
              simpa [hEq] using hZeroBase
            have hx := fixedMarginRowSetForcedZero_apply_order3 X.1.1 T O hZeroX i
            have hy := fixedMarginRowSetForcedZero_apply_order3 Y.1.1 T O hZeroY i
            rw [← hrow, hy, hx]
    · have hOutside :
          ∀ r : Row, r ∉ T → ∀ c : Col, Y.1.1 r c = X.1.1 r c := by
        have hYX :
            fixedMarginRowSetOutsideKey (M := M) T Y.1 =
              fixedMarginRowSetOutsideKey (M := M) T X.1 := by
          rw [hOutsideY, ← hOutsideX]
        exact
          (fixedMarginRowSetOutsideKey_eq_iff_outside_rows
            (M := M) T X.1 Y.1).mp hYX
      exact hOutside r hrT c
  · intro hOrig
    apply
      (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
        (M := SignedAllocationState.mixedSignedFixedMarginModel
          (FixedMarginRowSetSignedPType M T base.1)
          (FixedMarginRowSetSignedQType M T base.1)
          (fixedMarginRowSetSignedPCard M T base.1)
          (fixedMarginRowSetMixedOffset M T base.1 O))
        pair (e X) (e Y)).mpr
    intro i hi₁ hi₂ c
    have hOrigRows :=
      (fixedMarginRowPairOutsideKey_eq_iff_outside_rows
        (M := M) rowPair X.1 Y.1).mp hOrig
    have hrow₁ : O.rowOf i ≠ rowPair.1.1 := by
      intro h
      exact hi₁ (O.injective_rowOf (by simpa [hrowPair_left] using h))
    have hrow₂ : O.rowOf i ≠ rowPair.1.2 := by
      intro h
      exact hi₂ (O.injective_rowOf (by simpa [hrowPair_right] using h))
    cases c with
    | inl pcol =>
        have h := hOrigRows (O.rowOf i) hrow₁ hrow₂ pcol.1
        simpa [e, fixedMarginRowSetMixedEquiv,
          fixedMarginRowSetMixedForwardState,
          fixedMarginRowSetSignedToSignedMatrix] using h
    | inr qcol =>
        have h := hOrigRows (O.rowOf i) hrow₁ hrow₂ qcol.1
        simpa [e, fixedMarginRowSetMixedEquiv,
          fixedMarginRowSetMixedForwardState,
          fixedMarginRowSetSignedToSignedMatrix] using h

theorem finiteCondExp_subtype_val_eq_of_fiber_subset
    {Ω β γ : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq β] [DecidableEq γ]
    (coarse : Ω → γ) (b : γ) (key : Ω → β)
    (g : Ω → Rat) (x : {x : Ω // coarse x = b})
    (hsub : ∀ y : Ω, key y = key x.1 → coarse y = b) :
    finiteCondExp (fun z : {x : Ω // coarse x = b} => key z.1)
        (fun z : {x : Ω // coarse x = b} => g z.1) x =
      finiteCondExp key g x.1 := by
  classical
  let subΩ := {x : Ω // coarse x = b}
  let subKey : subΩ → β := fun z => key z.1
  let emb : subΩ ↪ Ω := ⟨Subtype.val, by
    intro x y h
    exact Subtype.ext h⟩
  let Ssub : Finset subΩ := fiberFinset subKey (key x.1)
  let Sfull : Finset Ω := fiberFinset key (key x.1)
  have hMap : Ssub.map emb = Sfull := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact (mem_fiberFinset (key := key) (b := key x.1) (x := z.1)).mpr
        ((mem_fiberFinset (key := subKey) (b := key x.1) (x := z)).mp hz)
    · intro hy
      have hkey : key y = key x.1 :=
        (mem_fiberFinset (key := key) (b := key x.1) (x := y)).mp hy
      refine Finset.mem_map.mpr ?_
      refine ⟨⟨y, hsub y hkey⟩, ?_, rfl⟩
      exact
        (mem_fiberFinset
          (key := subKey) (b := key x.1) (x := ⟨y, hsub y hkey⟩)).mpr hkey
  have hSum :
      (∑ z ∈ Ssub, g z.1) = ∑ y ∈ Sfull, g y := by
    rw [← hMap]
    simp [emb]
  have hCard : Ssub.card = Sfull.card := by
    rw [← hMap, Finset.card_map]
  unfold finiteCondExp finsetAverage
  change (∑ z ∈ Ssub, g z.1) / (Ssub.card : Rat) =
    (∑ y ∈ Sfull, g y) / (Sfull.card : Rat)
  rw [hSum, hCard]

theorem fixedMarginRowSetMixed_transport_rowPairHeatBathOperator_apply
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (pair : OrderedDistinctPair (Fin 3))
    (g : FixedMarginState M → Rat) (X : FixedMarginRowSetFiber M T b) :
    transportOperator
        (fixedMarginRowSetMixedEquiv M T b base O).symm
        (fixedMarginRowPairHeatBathOperator
          (M := SignedAllocationState.mixedSignedFixedMarginModel
            (FixedMarginRowSetSignedPType M T base.1)
            (FixedMarginRowSetSignedQType M T base.1)
            (fixedMarginRowSetSignedPCard M T base.1)
            (fixedMarginRowSetMixedOffset M T base.1 O))
          pair)
        (fun X : FixedMarginRowSetFiber M T b => g X.1) X =
      fixedMarginRowPairHeatBathOperator
        (M := M)
        ((finsetOrder3OrderedDistinctPairEquivInRowSet T O pair).1)
        g X.1 := by
  classical
  let e := fixedMarginRowSetMixedEquiv M T b base O
  let Mloc :=
    SignedAllocationState.mixedSignedFixedMarginModel
      (FixedMarginRowSetSignedPType M T base.1)
      (FixedMarginRowSetSignedQType M T base.1)
      (fixedMarginRowSetSignedPCard M T base.1)
      (fixedMarginRowSetMixedOffset M T base.1 O)
  let signedKey : FixedMarginState Mloc → Fin 3 → (FixedMarginRowSetSignedPType M T base.1 ⊕
      FixedMarginRowSetSignedQType M T base.1) → Option Bool :=
    fixedMarginRowPairOutsideKey (M := Mloc) pair
  let rowPair : OrderedDistinctPair Row :=
    (finsetOrder3OrderedDistinctPairEquivInRowSet T O pair).1
  let origKey : FixedMarginState M → Row → Col → Option Bool :=
    fixedMarginRowPairOutsideKey (M := M) rowPair
  let fiberKey : FixedMarginRowSetFiber M T b → Row → Col → Option Bool :=
    fun Z => origKey Z.1
  have hSame :
      finiteCondExp (fun Z : FixedMarginRowSetFiber M T b => signedKey (e Z))
          (fun X : FixedMarginRowSetFiber M T b => g X.1) =
        finiteCondExp fiberKey
          (fun X : FixedMarginRowSetFiber M T b => g X.1) := by
    exact
      finiteCondExp_eq_of_same_fibers
        (fun Z : FixedMarginRowSetFiber M T b => signedKey (e Z))
        fiberKey
        (by
          intro Z W
          simpa [signedKey, origKey, fiberKey, e, rowPair] using
            fixedMarginRowSetMixedEquiv_rowPairOutsideKey_eq_iff
              (M := M) T b base O pair Z W)
        (fun X : FixedMarginRowSetFiber M T b => g X.1)
  have hSubtype :
      finiteCondExp fiberKey
          (fun X : FixedMarginRowSetFiber M T b => g X.1) X =
        finiteCondExp origKey g X.1 := by
    exact
      finiteCondExp_subtype_val_eq_of_fiber_subset
        (coarse := fixedMarginRowSetOutsideKey (M := M) T)
        (b := b)
        (key := origKey)
        (g := g)
        (x := X)
        (by
          intro Y hY
          have hRowSet :
              fixedMarginRowSetOutsideKey (M := M) T Y =
                fixedMarginRowSetOutsideKey (M := M) T X.1 :=
            fixedMarginRowSetOutsideKey_eq_of_rowPairOutsideKey_eq
              (M := M)
              ((finsetOrder3OrderedDistinctPairEquivInRowSet T O pair).2)
              hY
          rw [hRowSet, X.2])
  calc
    transportOperator e.symm
        (fixedMarginRowPairHeatBathOperator (M := Mloc) pair)
        (fun X : FixedMarginRowSetFiber M T b => g X.1) X =
        finiteCondExp (fun Z : FixedMarginRowSetFiber M T b => signedKey (e Z))
          (fun X : FixedMarginRowSetFiber M T b => g X.1) X := by
          simp [fixedMarginRowPairHeatBathOperator, signedKey, e, Mloc,
            transportOperator_finiteCondExp]
    _ =
        finiteCondExp fiberKey
          (fun X : FixedMarginRowSetFiber M T b => g X.1) X := by
          exact congrFun hSame X
    _ = finiteCondExp origKey g X.1 := hSubtype
    _ =
        fixedMarginRowPairHeatBathOperator
          (M := M)
          ((finsetOrder3OrderedDistinctPairEquivInRowSet T O pair).1)
          g X.1 := by
          rfl

theorem fixedMarginRowSetMixed_transport_distinctRowPairHeatBathOperator_apply
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (g : FixedMarginState M → Rat) (X : FixedMarginRowSetFiber M T b) :
    transportOperator
        (fixedMarginRowSetMixedEquiv M T b base O).symm
        (fixedMarginDistinctRowPairHeatBathOperator
          (SignedAllocationState.mixedSignedFixedMarginModel
            (FixedMarginRowSetSignedPType M T base.1)
            (FixedMarginRowSetSignedQType M T base.1)
            (fixedMarginRowSetSignedPCard M T base.1)
            (fixedMarginRowSetMixedOffset M T base.1 O)))
        (fun X : FixedMarginRowSetFiber M T b => g X.1) X =
      fixedMarginRowPairHeatBathAverageOnRowSet M T g X.1 := by
  classical
  let e := fixedMarginRowSetMixedEquiv M T b base O
  let Mloc :=
    SignedAllocationState.mixedSignedFixedMarginModel
      (FixedMarginRowSetSignedPType M T base.1)
      (FixedMarginRowSetSignedQType M T base.1)
      (fixedMarginRowSetSignedPCard M T base.1)
      (fixedMarginRowSetMixedOffset M T base.1 O)
  let pairEquiv := finsetOrder3OrderedDistinctPairEquivInRowSet T O
  have hAvg :
      averageOperator
          (fun pair : OrderedDistinctPair (Fin 3) =>
            fixedMarginRowPairHeatBathOperator
              (M := M) ((pairEquiv pair).1)) =
        averageOperator
          (fun pair : OrderedDistinctPairInRowSet Row T =>
            fixedMarginRowPairHeatBathOperator (M := M) pair.1) := by
    exact
      averageOperator_comp_equiv
        (Ω := FixedMarginState M)
        pairEquiv
        (fun pair : OrderedDistinctPairInRowSet Row T =>
          fixedMarginRowPairHeatBathOperator (M := M) pair.1)
  calc
    transportOperator e.symm
        (fixedMarginDistinctRowPairHeatBathOperator Mloc)
        (fun X : FixedMarginRowSetFiber M T b => g X.1) X =
        averageOperator
          (fun pair : OrderedDistinctPair (Fin 3) =>
            transportOperator e.symm
              (fixedMarginRowPairHeatBathOperator (M := Mloc) pair))
          (fun X : FixedMarginRowSetFiber M T b => g X.1) X := by
          simp [fixedMarginDistinctRowPairHeatBathOperator,
            averageProjectionOperator, fixedMarginRowPairHeatBathOperator,
            Mloc, e, transportOperator_averageOperator]
    _ =
        averageOperator
          (fun pair : OrderedDistinctPair (Fin 3) =>
            fixedMarginRowPairHeatBathOperator
              (M := M) ((pairEquiv pair).1))
          g X.1 := by
          unfold averageOperator
          apply congrArg (fun z => z / (Fintype.card (OrderedDistinctPair (Fin 3)) : Rat))
          apply Finset.sum_congr rfl
          intro pair _
          exact
            fixedMarginRowSetMixed_transport_rowPairHeatBathOperator_apply
              (M := M) T b base O pair g X
    _ =
        averageOperator
          (fun pair : OrderedDistinctPairInRowSet Row T =>
            fixedMarginRowPairHeatBathOperator (M := M) pair.1)
          g X.1 := by
          exact congrFun (congrFun hAvg g) X.1
    _ = fixedMarginRowPairHeatBathAverageOnRowSet M T g X.1 := by
          rfl

noncomputable def finsetOrder3OfMemUnivPowersetCard
    {Row : Type*} [Fintype Row] [DecidableEq Row]
    {T : Finset Row}
    (hT : T ∈ (Finset.univ : Finset Row).powersetCard 3) :
    FinsetOrder3 T := by
  classical
  have hCardT : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
  have hCardSubtype : Fintype.card {r : Row // r ∈ T} = 3 := by
    rw [Fintype.card_coe T, hCardT]
  let e : {r : Row // r ∈ T} ≃ Fin 3 :=
    Fintype.equivFinOfCardEq hCardSubtype
  refine
    { rowOf := fun i => (e.symm i).1
      mem_rowOf := fun i => (e.symm i).2
      injective_rowOf := ?_
      exists_rowOf_eq := ?_ }
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro r hr
    refine ⟨e ⟨r, hr⟩, ?_⟩
    simp [e]

def defaultMixedNext : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0

theorem defaultMixedNext_mem_remainingRows :
    ∀ i : Fin 3, defaultMixedNext i ∈ SectorParams.remainingRows i := by
  intro i
  fin_cases i <;> simp [defaultMixedNext, SectorParams.remainingRows]

/-- Final Dirichlet-transport bridge for a mixed signed row-set outside fiber.

After pointwise identification of the transported local operator with the
concrete row-set heat-bath average, the Dirichlet form is just the subtype sum
over the outside fiber. -/
theorem fixedMarginRowSetFiber_mixed_dirichlet_eq_of_pointwise_operator
    {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool)
    (p : Nat) (δ : Fin 3 → Int)
    (e :
      FixedMarginRowSetFiber M T b ≃
        FixedMarginState
          (SignedAllocationState.mixedSignedFixedMarginModel P Q p δ))
    (hOp :
      ∀ g : FixedMarginState M → Rat,
        ∀ X : FixedMarginRowSetFiber M T b,
          transportOperator e.symm
              (fixedMarginDistinctRowPairHeatBathOperator
                (SignedAllocationState.mixedSignedFixedMarginModel P Q p δ))
              (fun X : FixedMarginRowSetFiber M T b => g X.1) X =
            fixedMarginRowPairHeatBathAverageOnRowSet M T g X.1) :
    ∀ g : FixedMarginState M → Rat,
      finiteOperatorDirichlet
          (transportOperator e.symm
            (fixedMarginDistinctRowPairHeatBathOperator
              (SignedAllocationState.mixedSignedFixedMarginModel P Q p δ)))
          (fun X : FixedMarginRowSetFiber M T b => g X.1) =
        ∑ X ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
          (g X * g X -
            g X * fixedMarginRowPairHeatBathAverageOnRowSet M T g X) := by
  classical
  intro g
  let key : FixedMarginState M → Row → Col → Option Bool :=
    fixedMarginRowSetOutsideKey (M := M) T
  let L :
      (FixedMarginRowSetFiber M T b → Rat) →
        (FixedMarginRowSetFiber M T b → Rat) :=
    transportOperator e.symm
      (fixedMarginDistinctRowPairHeatBathOperator
        (SignedAllocationState.mixedSignedFixedMarginModel P Q p δ))
  let f : FixedMarginRowSetFiber M T b → Rat := fun X => g X.1
  calc
    finiteOperatorDirichlet L f =
        ∑ X : FixedMarginRowSetFiber M T b,
          (g X.1 * g X.1 - g X.1 * L f X) := by
          unfold finiteOperatorDirichlet finiteInner
          simp [f, Finset.sum_sub_distrib]
    _ =
        ∑ X : FixedMarginRowSetFiber M T b,
          (g X.1 * g X.1 -
            g X.1 * fixedMarginRowPairHeatBathAverageOnRowSet M T g X.1) := by
          apply Finset.sum_congr rfl
          intro X _
          simp [L, f, hOp g X]
    _ =
        ∑ X ∈ fiberFinset key b,
          (g X * g X -
            g X * fixedMarginRowPairHeatBathAverageOnRowSet M T g X) := by
          exact
            (sum_fiberFinset_eq_subtype key b
              (fun X : FixedMarginState M =>
                g X * g X -
                  g X * fixedMarginRowPairHeatBathAverageOnRowSet M T g X)).symm

/-- A mixed-offset row-set fiber certificate.  The fields isolate the genuinely
fiber-specific work: identify the concrete outside fiber with a mixed signed
three-row fixed-margin model and prove the transported operator agrees with the
row-set heat-bath average on that fiber. -/
structure FixedMarginRowSetFiberMixedHarmonicSectorsCertificate
    {Row : Type uRowStd} {Col : Type uColStd}
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool) where
  P : Type uPStd
  Q : Type uPStd
  [fintypeP : Fintype P]
  [decidableEqP : DecidableEq P]
  [fintypeQ : Fintype Q]
  [decidableEqQ : DecidableEq Q]
  pCount : Nat
  qCount : Nat
  delta : Fin 3 → Int
  next : Fin 3 → Fin 3
  hp : (pCount : Int) = (qCount : Int) + SectorParams.fin3IntTotal delta
  hCardP : Fintype.card P = pCount
  hCardQ : Fintype.card Q = qCount
  hnext : ∀ i : Fin 3, next i ∈ SectorParams.remainingRows i
  hRowTarget : ∀ i : Fin 3, 0 ≤ (pCount : Int) - delta i
  equiv :
    FixedMarginRowSetFiber M T b ≃
      FixedMarginState
        (SignedAllocationState.mixedSignedFixedMarginModel P Q pCount delta)
  dirichlet_eq :
    ∀ g : FixedMarginState M → Rat,
      finiteOperatorDirichlet
          (transportOperator equiv.symm
            (fixedMarginDistinctRowPairHeatBathOperator
              (SignedAllocationState.mixedSignedFixedMarginModel
                P Q pCount delta)))
          (fun X : FixedMarginRowSetFiber M T b => g X.1) =
        ∑ X ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
          (g X * g X -
            g X * fixedMarginRowPairHeatBathAverageOnRowSet M T g X)

noncomputable def FixedMarginRowSetFiberMixedHarmonicSectorsCertificate.of_canonicalMixedEquiv
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    {M : FixedMarginModel Row Col} {T : Finset Row}
    {b : Row → Col → Option Bool}
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ SectorParams.remainingRows i)
    (hOp :
      ∀ g : FixedMarginState M → Rat,
        ∀ X : FixedMarginRowSetFiber M T b,
          transportOperator
              (fixedMarginRowSetMixedEquiv M T b base O).symm
              (fixedMarginDistinctRowPairHeatBathOperator
                (SignedAllocationState.mixedSignedFixedMarginModel
                  (FixedMarginRowSetSignedPType M T base.1)
                  (FixedMarginRowSetSignedQType M T base.1)
                  (fixedMarginRowSetSignedPCard M T base.1)
                  (fixedMarginRowSetMixedOffset M T base.1 O)))
              (fun X : FixedMarginRowSetFiber M T b => g X.1) X =
            fixedMarginRowPairHeatBathAverageOnRowSet M T g X.1) :
    FixedMarginRowSetFiberMixedHarmonicSectorsCertificate M T b where
  P := FixedMarginRowSetSignedPType M T base.1
  Q := FixedMarginRowSetSignedQType M T base.1
  fintypeP := inferInstance
  decidableEqP := inferInstance
  fintypeQ := inferInstance
  decidableEqQ := inferInstance
  pCount := fixedMarginRowSetSignedPCard M T base.1
  qCount := fixedMarginRowSetSignedQCard M T base.1
  delta := fixedMarginRowSetMixedOffset M T base.1 O
  next := next
  hp := fixedMarginRowSetSigned_mixed_hp (M := M) T base.1 O
  hCardP := by
    simp [fixedMarginRowSetSignedPCard]
  hCardQ := by
    simp [fixedMarginRowSetSignedQCard]
  hnext := hnext
  hRowTarget := fixedMarginRowSetSigned_mixed_rowTarget_nonneg (M := M) T base.1 O
  equiv := fixedMarginRowSetMixedEquiv M T b base O
  dirichlet_eq :=
    fixedMarginRowSetFiber_mixed_dirichlet_eq_of_pointwise_operator
      (M := M) T b
      (fixedMarginRowSetSignedPCard M T base.1)
      (fixedMarginRowSetMixedOffset M T base.1 O)
      (fixedMarginRowSetMixedEquiv M T b base O)
      hOp

noncomputable def FixedMarginRowSetFiberMixedHarmonicSectorsCertificate.of_canonicalMixedEquiv_auto
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    {M : FixedMarginModel Row Col} {T : Finset Row}
    {b : Row → Col → Option Bool}
    (base : FixedMarginRowSetFiber M T b) (O : FinsetOrder3 T)
    (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ SectorParams.remainingRows i) :
    FixedMarginRowSetFiberMixedHarmonicSectorsCertificate M T b :=
  FixedMarginRowSetFiberMixedHarmonicSectorsCertificate.of_canonicalMixedEquiv
    (M := M) (T := T) (b := b) base O next hnext
    (by
      intro g X
      exact
        fixedMarginRowSetMixed_transport_distinctRowPairHeatBathOperator_apply
          (M := M) T b base O g X)

noncomputable def FixedMarginRowSetFiberMixedHarmonicSectorsCertificate.of_nonempty_auto
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    {M : FixedMarginModel Row Col} {T : Finset Row}
    (hT : T ∈ (Finset.univ : Finset Row).powersetCard 3)
    {b : Row → Col → Option Bool}
    (hb : (fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b).Nonempty) :
    FixedMarginRowSetFiberMixedHarmonicSectorsCertificate M T b := by
  classical
  let X0 : FixedMarginState M := Classical.choose hb
  have hX0mem :
      X0 ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b :=
    Classical.choose_spec hb
  let base : FixedMarginRowSetFiber M T b :=
    ⟨X0, (mem_fiberFinset
      (key := fixedMarginRowSetOutsideKey (M := M) T)
      (b := b) (x := X0)).mp hX0mem⟩
  exact
    FixedMarginRowSetFiberMixedHarmonicSectorsCertificate.of_canonicalMixedEquiv_auto
      (M := M) (T := T) (b := b)
      base
      (finsetOrder3OfMemUnivPowersetCard (Row := Row) hT)
      defaultMixedNext
      defaultMixedNext_mem_remainingRows

noncomputable def FixedMarginRowSetFiberMixedHarmonicSectorsCertificate.toOperatorGapCertificate
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    {M : FixedMarginModel Row Col} {T : Finset Row}
    {b : Row → Col → Option Bool}
    (C : FixedMarginRowSetFiberMixedHarmonicSectorsCertificate M T b) :
    FixedMarginRowSetFiberOperatorGapCertificate M T b := by
  classical
  letI : Fintype C.P := C.fintypeP
  letI : DecidableEq C.P := C.decidableEqP
  letI : Fintype C.Q := C.fintypeQ
  letI : DecidableEq C.Q := C.decidableEqQ
  let Mloc :=
    SignedAllocationState.mixedSignedFixedMarginModel
      C.P C.Q C.pCount C.delta
  let signedOp := fixedMarginDistinctRowPairHeatBathOperator Mloc
  refine
    { localOperator := transportOperator C.equiv.symm signedOp
      gap := ?_
      dirichlet_eq := ?_ }
  · have hCompat :
        OperatorSpectralGapAtLeast
          (Ω := SignedAllocationState.CompatibleSignedAllocationState C.P C.Q
            (SectorParams.mixedThreeRowParams
              C.pCount C.qCount C.delta C.next))
          (fun f =>
            SignedAllocationState.compatibleSignedThreeProjectionAverageLinear
              (P := C.P) (Q := C.Q)
              (SectorParams.mixedThreeRowParams
                C.pCount C.qCount C.delta C.next) f)
          ((1 : Rat) / 3) := by
      exact
        SignedAllocationState.harmonicSectorsClosed_mixedThreeRowParams_compatibleSignedThreeProjection_operatorGap
          (P := C.P) (Q := C.Q)
          C.pCount C.qCount C.delta C.next
          C.hp C.hCardP C.hCardQ C.hnext
    let eCompat :=
      SignedAllocationState.mixedCompatibleSignedAllocationFixedMarginEquiv
        (P := C.P) (Q := C.Q)
        C.pCount C.qCount C.delta C.next
        C.hCardP C.hCardQ C.hRowTarget
    have hTransport :
        OperatorSpectralGapAtLeast
          (Ω := FixedMarginState Mloc)
          (transportOperator eCompat
            (fun f =>
              SignedAllocationState.compatibleSignedThreeProjectionAverageLinear
                (P := C.P) (Q := C.Q)
                (SectorParams.mixedThreeRowParams
                  C.pCount C.qCount C.delta C.next) f))
          ((1 : Rat) / 3) :=
      operatorSpectralGapAtLeast_transport eCompat hCompat
    have hOpEq :
        signedOp =
          transportOperator eCompat
            (fun f =>
              SignedAllocationState.compatibleSignedThreeProjectionAverageLinear
                (P := C.P) (Q := C.Q)
                (SectorParams.mixedThreeRowParams
                  C.pCount C.qCount C.delta C.next) f) := by
      dsimp [signedOp, Mloc, eCompat]
      exact
        SignedAllocationState.fixedMarginDistinctRowPairHeatBathOperator_eq_transport_mixedCompatibleSignedThreeProjectionAverageLinear
          (P := C.P) (Q := C.Q)
          C.pCount C.qCount C.delta C.next
          C.hCardP C.hCardQ C.hRowTarget
    have hSigned :
        OperatorSpectralGapAtLeast
          (Ω := FixedMarginState Mloc) signedOp ((1 : Rat) / 3) := by
      rw [hOpEq]
      exact hTransport
    exact
      operatorSpectralGapAtLeast_transport
        (Ω := FixedMarginState Mloc)
        (Ω' := FixedMarginRowSetFiber M T b)
        C.equiv.symm hSigned
  · intro g
    simpa [Mloc, signedOp] using C.dirichlet_eq g

end CanonicalFiberSigned

end KTV.Johnson
