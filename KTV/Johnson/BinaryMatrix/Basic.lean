import KTV.Johnson.Basic

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

/-!
## Finite binary matrix and swap-chain state spaces
-/

section BinaryMatrixModel

variable {Row Col : Type*} [Fintype Row] [DecidableEq Row]
  [Fintype Col] [DecidableEq Col]

abbrev BinaryMatrix (Row Col : Type*) := Row → Col → Bool

def rowSum (X : BinaryMatrix Row Col) (r : Row) : Nat :=
  (Finset.univ.filter fun c : Col => X r c = true).card

def colSum (X : BinaryMatrix Row Col) (c : Col) : Nat :=
  (Finset.univ.filter fun r : Row => X r c = true).card

structure FixedMarginModel (Row Col : Type*) [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col] where
  rowTarget : Row → Nat
  colTarget : Col → Nat

def FixedMarginModel.IsState (M : FixedMarginModel Row Col)
    (X : BinaryMatrix Row Col) : Prop :=
  (∀ r, rowSum X r = M.rowTarget r) ∧
    ∀ c, colSum X c = M.colTarget c

abbrev FixedMarginState (M : FixedMarginModel Row Col) :=
  {X : BinaryMatrix Row Col // M.IsState X}

noncomputable instance instFintypeFixedMarginState
    (M : FixedMarginModel Row Col) : Fintype (FixedMarginState M) := by
  classical
  unfold FixedMarginState
  infer_instance

def boolFlip (b : Bool) : Bool := !b

def switchableRowsCols (X : BinaryMatrix Row Col)
    (r₁ r₂ : Row) (c₁ c₂ : Col) : Prop :=
  r₁ ≠ r₂ ∧ c₁ ≠ c₂ ∧
    ((X r₁ c₁ = true ∧ X r₁ c₂ = false ∧
        X r₂ c₁ = false ∧ X r₂ c₂ = true) ∨
      (X r₁ c₁ = false ∧ X r₁ c₂ = true ∧
        X r₂ c₁ = true ∧ X r₂ c₂ = false))

def swapToggle (X : BinaryMatrix Row Col)
    (r₁ r₂ : Row) (c₁ c₂ : Col) : BinaryMatrix Row Col :=
  fun r c =>
    if (r = r₁ ∧ c = c₁) ∨ (r = r₁ ∧ c = c₂) ∨
        (r = r₂ ∧ c = c₁) ∨ (r = r₂ ∧ c = c₂) then
      boolFlip (X r c)
    else
      X r c

noncomputable def swapStep (X : BinaryMatrix Row Col)
    (r₁ r₂ : Row) (c₁ c₂ : Col) : BinaryMatrix Row Col :=
  by
    classical
    exact if switchableRowsCols X r₁ r₂ c₁ c₂ then
      swapToggle X r₁ r₂ c₁ c₂
    else
      X

omit [Fintype Row] [Fintype Col] in
theorem swapStep_eq_self_of_not_switchable
    (X : BinaryMatrix Row Col) {r₁ r₂ : Row} {c₁ c₂ : Col}
    (h : ¬ switchableRowsCols X r₁ r₂ c₁ c₂) :
    swapStep X r₁ r₂ c₁ c₂ = X := by
  unfold swapStep
  simp [h]

omit [Fintype Row] [Fintype Col] in
theorem swapStep_eq_toggle_of_switchable
    (X : BinaryMatrix Row Col) {r₁ r₂ : Row} {c₁ c₂ : Col}
    (h : switchableRowsCols X r₁ r₂ c₁ c₂) :
    swapStep X r₁ r₂ c₁ c₂ = swapToggle X r₁ r₂ c₁ c₂ := by
  unfold swapStep
  simp [h]

omit [Fintype Row] [Fintype Col] in
theorem swapStep_apply_of_row_ne
    (X : BinaryMatrix Row Col) {r r₁ r₂ : Row} {c c₁ c₂ : Col}
    (hr₁ : r ≠ r₁) (hr₂ : r ≠ r₂) :
    swapStep X r₁ r₂ c₁ c₂ r c = X r c := by
  unfold swapStep
  by_cases h : switchableRowsCols X r₁ r₂ c₁ c₂
  · simp [h, swapToggle, hr₁, hr₂]
  · simp [h]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem rowSum_eq_sum_ite (X : BinaryMatrix Row Col) (r : Row) :
    rowSum X r = ∑ c : Col, if X r c = true then 1 else 0 := by
  unfold rowSum
  exact Finset.card_filter (fun c : Col => X r c = true) Finset.univ

omit [DecidableEq Row] [Fintype Col] [DecidableEq Col] in
theorem colSum_eq_sum_ite (X : BinaryMatrix Row Col) (c : Col) :
    colSum X c = ∑ r : Row, if X r c = true then 1 else 0 := by
  unfold colSum
  exact Finset.card_filter (fun r : Row => X r c = true) Finset.univ

def rowPairColumnCount
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) : Nat :=
  (if X p.1.1 c = true then 1 else 0) +
    (if X p.1.2 c = true then 1 else 0)

noncomputable def rowPairOutsideColumnCount
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) : Nat :=
  ∑ r ∈ ((Finset.univ : Finset Row).erase p.1.1).erase p.1.2,
    if X r c = true then 1 else 0

noncomputable def fixedMarginRowPairActiveColumns
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) : Finset Col :=
  Finset.univ.filter fun c : Col => rowPairColumnCount X p c = 1

noncomputable def fixedMarginRowPairTopActiveColumns
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) : Finset Col :=
  (fixedMarginRowPairActiveColumns X p).filter fun c : Col => X p.1.1 c = true

noncomputable def fixedMarginRowPairFullColumns
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) : Finset Col :=
  Finset.univ.filter fun c : Col => rowPairColumnCount X p c = 2

noncomputable def rowSetColumnCount
    (X : BinaryMatrix Row Col) (T : Finset Row) (c : Col) : Nat :=
  ∑ r ∈ T, if X r c = true then 1 else 0

noncomputable def rowSetOutsideColumnCount
    (X : BinaryMatrix Row Col) (T : Finset Row) (c : Col) : Nat :=
  ∑ r ∈ (Finset.univ : Finset Row).filter (fun r => r ∉ T),
    if X r c = true then 1 else 0

noncomputable def fixedMarginRowSetColumnsWithActiveCount
    (X : BinaryMatrix Row Col) (T : Finset Row) (k : Nat) : Finset Col :=
  Finset.univ.filter fun c : Col => rowSetColumnCount X T c = k

noncomputable def fixedMarginRowSetForcedZeroColumns
    (X : BinaryMatrix Row Col) (T : Finset Row) : Finset Col :=
  fixedMarginRowSetColumnsWithActiveCount X T 0

noncomputable def fixedMarginRowSetSignedQColumns
    (X : BinaryMatrix Row Col) (T : Finset Row) : Finset Col :=
  fixedMarginRowSetColumnsWithActiveCount X T 1

noncomputable def fixedMarginRowSetSignedPColumns
    (X : BinaryMatrix Row Col) (T : Finset Row) : Finset Col :=
  fixedMarginRowSetColumnsWithActiveCount X T 2

noncomputable def fixedMarginRowSetForcedOneColumns
    (X : BinaryMatrix Row Col) (T : Finset Row) : Finset Col :=
  fixedMarginRowSetColumnsWithActiveCount X T 3

omit [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col] in
theorem rowPairColumnCount_eq_one_iff
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) :
    rowPairColumnCount X p c = 1 ↔
      (X p.1.1 c = true ∧ X p.1.2 c = false) ∨
        (X p.1.1 c = false ∧ X p.1.2 c = true) := by
  cases h₁ : X p.1.1 c <;> cases h₂ : X p.1.2 c <;>
    simp [rowPairColumnCount, h₁, h₂]

omit [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col] in
theorem rowPairColumnCount_eq_zero_iff
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) :
    rowPairColumnCount X p c = 0 ↔
      X p.1.1 c = false ∧ X p.1.2 c = false := by
  cases h₁ : X p.1.1 c <;> cases h₂ : X p.1.2 c <;>
    simp [rowPairColumnCount, h₁, h₂]

omit [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col] in
theorem rowPairColumnCount_eq_two_iff
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) :
    rowPairColumnCount X p c = 2 ↔
      X p.1.1 c = true ∧ X p.1.2 c = true := by
  cases h₁ : X p.1.1 c <;> cases h₂ : X p.1.2 c <;>
    simp [rowPairColumnCount, h₁, h₂]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem mem_fixedMarginRowPairActiveColumns_iff
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) :
    c ∈ fixedMarginRowPairActiveColumns X p ↔
      rowPairColumnCount X p c = 1 := by
  simp [fixedMarginRowPairActiveColumns]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem mem_fixedMarginRowPairTopActiveColumns_iff
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) :
    c ∈ fixedMarginRowPairTopActiveColumns X p ↔
      c ∈ fixedMarginRowPairActiveColumns X p ∧ X p.1.1 c = true := by
  simp [fixedMarginRowPairTopActiveColumns]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem mem_fixedMarginRowPairFullColumns_iff
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) :
    c ∈ fixedMarginRowPairFullColumns X p ↔
      rowPairColumnCount X p c = 2 := by
  simp [fixedMarginRowPairFullColumns]

/-- A concrete ordering of a three-element finset.  The row-set reductions below
use it to turn row-set sums into `Fin 3` sums without choosing a global order. -/
structure FinsetOrder3 {α : Type*} [DecidableEq α] (T : Finset α) where
  rowOf : Fin 3 → α
  mem_rowOf : ∀ i : Fin 3, rowOf i ∈ T
  injective_rowOf : Function.Injective rowOf
  exists_rowOf_eq : ∀ r : α, r ∈ T → ∃ i : Fin 3, rowOf i = r

namespace FinsetOrder3

theorem image_univ_eq {α : Type*} [DecidableEq α] {T : Finset α}
    (O : FinsetOrder3 T) :
    (Finset.univ : Finset (Fin 3)).image O.rowOf = T := by
  ext r
  constructor
  · intro hr
    rcases Finset.mem_image.mp hr with ⟨i, _hi, rfl⟩
    exact O.mem_rowOf i
  · intro hr
    rcases O.exists_rowOf_eq r hr with ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩

theorem card_eq_three {α : Type*} [DecidableEq α] {T : Finset α}
    (O : FinsetOrder3 T) :
    T.card = 3 := by
  rw [← O.image_univ_eq]
  rw [Finset.card_image_of_injective]
  · simp
  · exact O.injective_rowOf

noncomputable def indexOf {α : Type*} [DecidableEq α] {T : Finset α}
    (O : FinsetOrder3 T) (r : α) (hr : r ∈ T) : Fin 3 :=
  Classical.choose (O.exists_rowOf_eq r hr)

theorem rowOf_indexOf {α : Type*} [DecidableEq α] {T : Finset α}
    (O : FinsetOrder3 T) (r : α) (hr : r ∈ T) :
    O.rowOf (O.indexOf r hr) = r :=
  Classical.choose_spec (O.exists_rowOf_eq r hr)

theorem indexOf_rowOf {α : Type*} [DecidableEq α] {T : Finset α}
    (O : FinsetOrder3 T) (i : Fin 3) :
    O.indexOf (O.rowOf i) (O.mem_rowOf i) = i :=
  O.injective_rowOf (O.rowOf_indexOf (O.rowOf i) (O.mem_rowOf i))

end FinsetOrder3

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem mem_fixedMarginRowSetColumnsWithActiveCount_iff
    (X : BinaryMatrix Row Col) (T : Finset Row) (k : Nat) (c : Col) :
    c ∈ fixedMarginRowSetColumnsWithActiveCount X T k ↔
      rowSetColumnCount X T c = k := by
  simp [fixedMarginRowSetColumnsWithActiveCount]

omit [Fintype Row] [Fintype Col] [DecidableEq Col] in
theorem rowSetColumnCount_eq_sum_order3
    (X : BinaryMatrix Row Col) (T : Finset Row)
    (O : FinsetOrder3 T) (c : Col) :
    rowSetColumnCount X T c =
      ∑ i : Fin 3, if X (O.rowOf i) c = true then 1 else 0 := by
  classical
  unfold rowSetColumnCount
  calc
    (Finset.sum T fun r => if X r c = true then 1 else 0) =
        Finset.sum (Finset.univ.image O.rowOf)
          (fun r => if X r c = true then 1 else 0) := by
          rw [O.image_univ_eq]
    _ = ∑ i : Fin 3, if X (O.rowOf i) c = true then 1 else 0 := by
          rw [Finset.sum_image]
          intro i _ j _ hij
          exact O.injective_rowOf hij

omit [Fintype Row] [DecidableEq Col] in
theorem fixedMarginRowSetForcedZero_apply_order3
    (X : BinaryMatrix Row Col) (T : Finset Row)
    (O : FinsetOrder3 T) {c : Col}
    (hc : c ∈ fixedMarginRowSetForcedZeroColumns X T) :
    ∀ i : Fin 3, X (O.rowOf i) c = false := by
  classical
  have hCount : rowSetColumnCount X T c = 0 := by
    simpa [fixedMarginRowSetForcedZeroColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 0 c).mp hc
  have hSum :
      (∑ i : Fin 3, if X (O.rowOf i) c = true then 1 else 0) = 0 := by
    simpa [rowSetColumnCount_eq_sum_order3 X T O c] using hCount
  intro i
  rw [Fin.sum_univ_three] at hSum
  fin_cases i <;>
    cases h0 : X (O.rowOf 0) c <;>
    cases h1 : X (O.rowOf 1) c <;>
    cases h2 : X (O.rowOf 2) c <;>
    simp [h0, h1, h2] at hSum ⊢

omit [Fintype Row] [DecidableEq Col] in
theorem fixedMarginRowSetForcedOne_apply_order3
    (X : BinaryMatrix Row Col) (T : Finset Row)
    (O : FinsetOrder3 T) {c : Col}
    (hc : c ∈ fixedMarginRowSetForcedOneColumns X T) :
    ∀ i : Fin 3, X (O.rowOf i) c = true := by
  classical
  have hCount : rowSetColumnCount X T c = 3 := by
    simpa [fixedMarginRowSetForcedOneColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 3 c).mp hc
  have hSum :
      (∑ i : Fin 3, if X (O.rowOf i) c = true then 1 else 0) = 3 := by
    simpa [rowSetColumnCount_eq_sum_order3 X T O c] using hCount
  intro i
  rw [Fin.sum_univ_three] at hSum
  fin_cases i <;>
    cases h0 : X (O.rowOf 0) c <;>
    cases h1 : X (O.rowOf 1) c <;>
    cases h2 : X (O.rowOf 2) c <;>
    simp [h0, h1, h2] at hSum ⊢

omit [Fintype Row] [DecidableEq Col] in
theorem fixedMarginRowSetSignedQ_colSum_order3
    (X : BinaryMatrix Row Col) (T : Finset Row)
    (O : FinsetOrder3 T) {c : Col}
    (hc : c ∈ fixedMarginRowSetSignedQColumns X T) :
    (∑ i : Fin 3, if X (O.rowOf i) c = true then 1 else 0) = 1 := by
  have hCount : rowSetColumnCount X T c = 1 := by
    simpa [fixedMarginRowSetSignedQColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 1 c).mp hc
  simpa [rowSetColumnCount_eq_sum_order3 X T O c] using hCount

omit [Fintype Row] [DecidableEq Col] in
theorem fixedMarginRowSetSignedP_colSum_order3
    (X : BinaryMatrix Row Col) (T : Finset Row)
    (O : FinsetOrder3 T) {c : Col}
    (hc : c ∈ fixedMarginRowSetSignedPColumns X T) :
    (∑ i : Fin 3, if X (O.rowOf i) c = true then 1 else 0) = 2 := by
  have hCount : rowSetColumnCount X T c = 2 := by
    simpa [fixedMarginRowSetSignedPColumns] using
      (mem_fixedMarginRowSetColumnsWithActiveCount_iff X T 2 c).mp hc
  simpa [rowSetColumnCount_eq_sum_order3 X T O c] using hCount

omit [Fintype Col] [DecidableEq Col] in
theorem col_indicator_sum_eq_rowSetColumnCount_add_outside
    (X : BinaryMatrix Row Col) (T : Finset Row) (c : Col) :
    (∑ r : Row, if X r c = true then 1 else 0) =
      rowSetColumnCount X T c + rowSetOutsideColumnCount X T c := by
  classical
  let F : Row → Nat := fun r => if X r c = true then 1 else 0
  have hSplit :=
    Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset Row))
      (p := fun r : Row => r ∈ T)
      (f := F)
  have hFilterT :
      (Finset.univ : Finset Row).filter (fun r : Row => r ∈ T) = T := by
    ext r
    simp
  calc
    (∑ r : Row, if X r c = true then 1 else 0) =
        ∑ r ∈ (Finset.univ : Finset Row), F r := by
          simp [F]
    _ =
        (∑ r ∈ (Finset.univ : Finset Row).filter
            (fun r : Row => r ∈ T), F r) +
          ∑ r ∈ (Finset.univ : Finset Row).filter
            (fun r : Row => ¬ r ∈ T), F r := by
          simpa using hSplit.symm
    _ = rowSetColumnCount X T c + rowSetOutsideColumnCount X T c := by
          simp [rowSetColumnCount, rowSetOutsideColumnCount, F, hFilterT]

omit [Fintype Col] [DecidableEq Col] in
theorem colSum_eq_rowSetColumnCount_add_outside
    (X : BinaryMatrix Row Col) (T : Finset Row) (c : Col) :
    colSum X c =
      rowSetColumnCount X T c + rowSetOutsideColumnCount X T c := by
  rw [colSum_eq_sum_ite]
  exact col_indicator_sum_eq_rowSetColumnCount_add_outside X T c

omit [Fintype Row] [DecidableEq Row] in
theorem fixedMarginRowPairTopActiveColumns_union_fullColumns
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) :
    fixedMarginRowPairTopActiveColumns X p ∪
        fixedMarginRowPairFullColumns X p =
      Finset.univ.filter fun c : Col => X p.1.1 c = true := by
  ext c
  cases h₁ : X p.1.1 c <;> cases h₂ : X p.1.2 c <;>
    simp [fixedMarginRowPairTopActiveColumns,
      fixedMarginRowPairActiveColumns, fixedMarginRowPairFullColumns,
      rowPairColumnCount, h₁, h₂]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem fixedMarginRowPairTopActiveColumns_disjoint_fullColumns
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) :
    Disjoint
      (fixedMarginRowPairTopActiveColumns X p)
      (fixedMarginRowPairFullColumns X p) := by
  rw [Finset.disjoint_left]
  intro c hTop hFull
  cases h₁ : X p.1.1 c <;> cases h₂ : X p.1.2 c <;>
    simp [fixedMarginRowPairTopActiveColumns,
      fixedMarginRowPairActiveColumns, fixedMarginRowPairFullColumns,
      rowPairColumnCount, h₁, h₂] at hTop hFull

omit [Fintype Row] [DecidableEq Row] in
theorem fixedMarginRowPairTopActiveColumns_card_add_fullColumns_card_eq_rowSum
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) :
    (fixedMarginRowPairTopActiveColumns X p).card +
        (fixedMarginRowPairFullColumns X p).card =
      rowSum X p.1.1 := by
  unfold rowSum
  rw [← fixedMarginRowPairTopActiveColumns_union_fullColumns X p]
  rw [Finset.card_union_of_disjoint
    (fixedMarginRowPairTopActiveColumns_disjoint_fullColumns X p)]

noncomputable def rowPairSetTopActive
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    (S : Finset Col) : BinaryMatrix Row Col :=
  fun r c =>
    if r = p.1.1 then
      if c ∈ fixedMarginRowPairActiveColumns X p then
        if c ∈ S then true else false
      else
        X r c
    else if r = p.1.2 then
      if c ∈ fixedMarginRowPairActiveColumns X p then
        if c ∈ S then false else true
      else
        X r c
    else
      X r c

omit [Fintype Row] in
theorem rowPairSetTopActive_apply_of_row_ne
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    (S : Finset Col) {r : Row} (hr₁ : r ≠ p.1.1) (hr₂ : r ≠ p.1.2)
    (c : Col) :
    rowPairSetTopActive X p S r c = X r c := by
  simp [rowPairSetTopActive, hr₁, hr₂]

omit [Fintype Row] in
theorem rowPairSetTopActive_apply_left_self
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    (S : Finset Col) (c : Col) :
    rowPairSetTopActive X p S p.1.1 c =
      if c ∈ fixedMarginRowPairActiveColumns X p then
        decide (c ∈ S)
      else
        X p.1.1 c := by
  simp [rowPairSetTopActive]

omit [Fintype Row] in
theorem rowPairSetTopActive_apply_right_self
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    (S : Finset Col) (c : Col) :
    rowPairSetTopActive X p S p.1.2 c =
      if c ∈ fixedMarginRowPairActiveColumns X p then
        !decide (c ∈ S)
      else
        X p.1.2 c := by
  have hp_ne : p.1.2 ≠ p.1.1 := fun h => p.2 h.symm
  simp [rowPairSetTopActive, hp_ne]

omit [Fintype Row] in
theorem rowPairColumnCount_rowPairSetTopActive
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    {S : Finset Col}
    (hS : S ⊆ fixedMarginRowPairActiveColumns X p) (c : Col) :
    rowPairColumnCount (rowPairSetTopActive X p S) p c =
      rowPairColumnCount X p c := by
  by_cases hActive : c ∈ fixedMarginRowPairActiveColumns X p
  · by_cases hTop : c ∈ S
    · have hCount : rowPairColumnCount X p c = 1 := by
        simpa [fixedMarginRowPairActiveColumns] using hActive
      have hp_ne : p.1.2 ≠ p.1.1 := fun h => p.2 h.symm
      calc
        rowPairColumnCount (rowPairSetTopActive X p S) p c = 1 := by
          simp [rowPairSetTopActive, rowPairColumnCount, hActive, hTop,
            hp_ne]
        _ = rowPairColumnCount X p c := hCount.symm
    · have hCount : rowPairColumnCount X p c = 1 := by
        simpa [fixedMarginRowPairActiveColumns] using hActive
      have hp_ne : p.1.2 ≠ p.1.1 := fun h => p.2 h.symm
      calc
        rowPairColumnCount (rowPairSetTopActive X p S) p c = 1 := by
          simp [rowPairSetTopActive, rowPairColumnCount, hActive, hTop,
            hp_ne]
        _ = rowPairColumnCount X p c := hCount.symm
  · have hNotTop : c ∉ S := fun hc => hActive (hS hc)
    simp [rowPairSetTopActive, rowPairColumnCount, hActive]

omit [Fintype Row] in
theorem fixedMarginRowPairActiveColumns_rowPairSetTopActive
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    {S : Finset Col}
    (hS : S ⊆ fixedMarginRowPairActiveColumns X p) :
    fixedMarginRowPairActiveColumns (rowPairSetTopActive X p S) p =
      fixedMarginRowPairActiveColumns X p := by
  ext c
  simp [fixedMarginRowPairActiveColumns,
    rowPairColumnCount_rowPairSetTopActive X p hS c]

omit [Fintype Row] in
theorem fixedMarginRowPairFullColumns_rowPairSetTopActive
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    {S : Finset Col}
    (hS : S ⊆ fixedMarginRowPairActiveColumns X p) :
    fixedMarginRowPairFullColumns (rowPairSetTopActive X p S) p =
      fixedMarginRowPairFullColumns X p := by
  ext c
  simp [fixedMarginRowPairFullColumns,
    rowPairColumnCount_rowPairSetTopActive X p hS c]

omit [Fintype Row] in
theorem fixedMarginRowPairTopActiveColumns_rowPairSetTopActive
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    {S : Finset Col}
    (hS : S ⊆ fixedMarginRowPairActiveColumns X p) :
    fixedMarginRowPairTopActiveColumns (rowPairSetTopActive X p S) p = S := by
  ext c
  by_cases hActive : c ∈ fixedMarginRowPairActiveColumns X p
  · by_cases hTop : c ∈ S
    · simp [fixedMarginRowPairTopActiveColumns,
        fixedMarginRowPairActiveColumns_rowPairSetTopActive X p hS,
        rowPairSetTopActive, hActive, hTop]
    · simp [fixedMarginRowPairTopActiveColumns,
        fixedMarginRowPairActiveColumns_rowPairSetTopActive X p hS,
        rowPairSetTopActive, hActive, hTop]
  · have hNotTop : c ∉ S := fun hc => hActive (hS hc)
    simp [fixedMarginRowPairTopActiveColumns,
      fixedMarginRowPairActiveColumns_rowPairSetTopActive X p hS,
      rowPairSetTopActive, hActive, hNotTop]

omit [Fintype Col] [DecidableEq Col] in
theorem col_indicator_sum_eq_rowPairColumnCount_add_outside
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) :
    (∑ r : Row, if X r c = true then 1 else 0) =
      rowPairColumnCount X p c + rowPairOutsideColumnCount X p c := by
  classical
  let F : Row → Nat := fun r => if X r c = true then 1 else 0
  have hp₁ : p.1.1 ∈ (Finset.univ : Finset Row) := by simp
  have hp₂ : p.1.2 ∈ ((Finset.univ : Finset Row).erase p.1.1) := by
    have hne : p.1.2 ≠ p.1.1 := fun h => p.2 h.symm
    simp [hne]
  calc
    (∑ r : Row, if X r c = true then 1 else 0) =
        F p.1.1 + ∑ r ∈ (Finset.univ : Finset Row).erase p.1.1, F r := by
          simpa [F] using
            (Finset.add_sum_erase (Finset.univ : Finset Row) F hp₁).symm
    _ =
        F p.1.1 +
          (F p.1.2 +
            ∑ r ∈ ((Finset.univ : Finset Row).erase p.1.1).erase p.1.2,
              F r) := by
          rw [(Finset.add_sum_erase
            ((Finset.univ : Finset Row).erase p.1.1) F hp₂).symm]
    _ = rowPairColumnCount X p c + rowPairOutsideColumnCount X p c := by
          dsimp [F, rowPairColumnCount, rowPairOutsideColumnCount]
          omega

omit [Fintype Col] [DecidableEq Col] in
theorem colSum_eq_rowPairColumnCount_add_outside
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) (c : Col) :
    colSum X c =
      rowPairColumnCount X p c + rowPairOutsideColumnCount X p c := by
  rw [colSum_eq_sum_ite]
  exact col_indicator_sum_eq_rowPairColumnCount_add_outside X p c

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem rowSum_eq_of_row_pointwise
    {X Y : BinaryMatrix Row Col} {r : Row}
    (h : ∀ c : Col, Y r c = X r c) :
    rowSum Y r = rowSum X r := by
  rw [rowSum_eq_sum_ite Y r, rowSum_eq_sum_ite X r]
  apply Finset.sum_congr rfl
  intro c _
  rw [h c]

omit [DecidableEq Row] [Fintype Col] [DecidableEq Col] in
theorem colSum_eq_of_col_pointwise
    {X Y : BinaryMatrix Row Col} {c : Col}
    (h : ∀ r : Row, Y r c = X r c) :
    colSum Y c = colSum X c := by
  rw [colSum_eq_sum_ite Y c, colSum_eq_sum_ite X c]
  apply Finset.sum_congr rfl
  intro r _
  rw [h r]

omit [Fintype Row] in
theorem rowSum_rowPairSetTopActive_left
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    {S : Finset Col}
    (hS : S ⊆ fixedMarginRowPairActiveColumns X p)
    (hCard : S.card = (fixedMarginRowPairTopActiveColumns X p).card) :
    rowSum (rowPairSetTopActive X p S) p.1.1 = rowSum X p.1.1 := by
  have hNew :=
    fixedMarginRowPairTopActiveColumns_card_add_fullColumns_card_eq_rowSum
      (rowPairSetTopActive X p S) p
  have hOld :=
    fixedMarginRowPairTopActiveColumns_card_add_fullColumns_card_eq_rowSum
      X p
  rw [fixedMarginRowPairTopActiveColumns_rowPairSetTopActive X p hS,
    fixedMarginRowPairFullColumns_rowPairSetTopActive X p hS] at hNew
  omega

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem rowPairColumnCount_sum_eq_rowSum_add_rowSum
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2}) :
    (∑ c : Col, rowPairColumnCount X p c) =
      rowSum X p.1.1 + rowSum X p.1.2 := by
  rw [rowSum_eq_sum_ite X p.1.1, rowSum_eq_sum_ite X p.1.2]
  unfold rowPairColumnCount
  rw [Finset.sum_add_distrib]

omit [Fintype Row] in
theorem rowSum_rowPairSetTopActive_right
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    {S : Finset Col}
    (hS : S ⊆ fixedMarginRowPairActiveColumns X p)
    (hCard : S.card = (fixedMarginRowPairTopActiveColumns X p).card) :
    rowSum (rowPairSetTopActive X p S) p.1.2 = rowSum X p.1.2 := by
  have hCountSum :
      (∑ c : Col,
          rowPairColumnCount (rowPairSetTopActive X p S) p c) =
        ∑ c : Col, rowPairColumnCount X p c := by
    apply Finset.sum_congr rfl
    intro c _
    exact rowPairColumnCount_rowPairSetTopActive X p hS c
  have hNew :=
    rowPairColumnCount_sum_eq_rowSum_add_rowSum
      (rowPairSetTopActive X p S) p
  have hOld := rowPairColumnCount_sum_eq_rowSum_add_rowSum X p
  have hLeft := rowSum_rowPairSetTopActive_left X p hS hCard
  omega

omit [Fintype Row] in
theorem rowSum_rowPairSetTopActive_of_row_ne
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    (S : Finset Col) {r : Row} (hr₁ : r ≠ p.1.1) (hr₂ : r ≠ p.1.2) :
    rowSum (rowPairSetTopActive X p S) r = rowSum X r :=
  rowSum_eq_of_row_pointwise
    (X := X) (Y := rowPairSetTopActive X p S) (r := r)
    (fun c => rowPairSetTopActive_apply_of_row_ne X p S hr₁ hr₂ c)

theorem rowPairOutsideColumnCount_rowPairSetTopActive
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    (S : Finset Col) (c : Col) :
    rowPairOutsideColumnCount (rowPairSetTopActive X p S) p c =
      rowPairOutsideColumnCount X p c := by
  unfold rowPairOutsideColumnCount
  apply Finset.sum_congr rfl
  intro r hr
  have hr₂ : r ≠ p.1.2 := (Finset.mem_erase.mp hr).1
  have hrMem : r ∈ ((Finset.univ : Finset Row).erase p.1.1) :=
    (Finset.mem_erase.mp hr).2
  have hr₁ : r ≠ p.1.1 := (Finset.mem_erase.mp hrMem).1
  rw [rowPairSetTopActive_apply_of_row_ne X p S hr₁ hr₂ c]

theorem colSum_rowPairSetTopActive
    (X : BinaryMatrix Row Col) (p : {p : Row × Row // p.1 ≠ p.2})
    {S : Finset Col}
    (hS : S ⊆ fixedMarginRowPairActiveColumns X p) (c : Col) :
    colSum (rowPairSetTopActive X p S) c = colSum X c := by
  rw [colSum_eq_rowPairColumnCount_add_outside
      (rowPairSetTopActive X p S) p c,
    colSum_eq_rowPairColumnCount_add_outside X p c,
    rowPairColumnCount_rowPairSetTopActive X p hS c,
    rowPairOutsideColumnCount_rowPairSetTopActive X p S c]

omit [Fintype Row] [DecidableEq Row] [DecidableEq Col] in
theorem rowSum_eq_of_row_comp_equiv
    {X Y : BinaryMatrix Row Col} {r : Row}
    (e : Col ≃ Col)
    (h : ∀ c : Col, Y r c = X r (e c)) :
    rowSum Y r = rowSum X r := by
  rw [rowSum_eq_sum_ite Y r, rowSum_eq_sum_ite X r]
  calc
    (∑ c : Col, if Y r c = true then 1 else 0) =
        ∑ c : Col, if X r (e c) = true then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [h c]
    _ = ∑ c : Col, if X r c = true then 1 else 0 := by
        exact Equiv.sum_comp e (fun c : Col =>
          if X r c = true then (1 : Nat) else 0)

omit [DecidableEq Row] [Fintype Col] [DecidableEq Col] in
theorem colSum_eq_of_col_comp_equiv
    {X Y : BinaryMatrix Row Col} {c : Col}
    (e : Row ≃ Row)
    (h : ∀ r : Row, Y r c = X (e r) c) :
    colSum Y c = colSum X c := by
  rw [colSum_eq_sum_ite Y c, colSum_eq_sum_ite X c]
  calc
    (∑ r : Row, if Y r c = true then 1 else 0) =
        ∑ r : Row, if X (e r) c = true then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [h r]
    _ = ∑ r : Row, if X r c = true then 1 else 0 := by
        exact Equiv.sum_comp e (fun r : Row =>
          if X r c = true then (1 : Nat) else 0)

omit [Fintype Row] [Fintype Col] in
theorem swapToggle_apply_of_row_ne
    (X : BinaryMatrix Row Col) {r r₁ r₂ : Row} {c c₁ c₂ : Col}
    (hr₁ : r ≠ r₁) (hr₂ : r ≠ r₂) :
    swapToggle X r₁ r₂ c₁ c₂ r c = X r c := by
  unfold swapToggle
  simp [hr₁, hr₂]

omit [Fintype Row] [Fintype Col] in
theorem swapToggle_apply_of_col_ne
    (X : BinaryMatrix Row Col) {r r₁ r₂ : Row} {c c₁ c₂ : Col}
    (hc₁ : c ≠ c₁) (hc₂ : c ≠ c₂) :
    swapToggle X r₁ r₂ c₁ c₂ r c = X r c := by
  unfold swapToggle
  simp [hc₁, hc₂]

omit [Fintype Row] [Fintype Col] in
theorem swapToggle_apply_row_left_of_switchable
    (X : BinaryMatrix Row Col) {r₁ r₂ : Row} {c₁ c₂ c : Col}
    (h : switchableRowsCols X r₁ r₂ c₁ c₂) :
    swapToggle X r₁ r₂ c₁ c₂ r₁ c =
      X r₁ ((Equiv.swap c₁ c₂) c) := by
  rcases h with ⟨hr, hc, hpat⟩
  rcases hpat with hpat | hpat
  · rcases hpat with ⟨h11, h12, _h21, _h22⟩
    by_cases hc1 : c = c₁
    · subst c
      simp [swapToggle, boolFlip, h11, h12, Equiv.swap_apply_left]
    · by_cases hc2 : c = c₂
      · subst c
        simp [swapToggle, boolFlip, h11, h12, hr, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hc1 hc2]
        simp [swapToggle, hc1, hc2, hr]
  · rcases hpat with ⟨h11, h12, _h21, _h22⟩
    by_cases hc1 : c = c₁
    · subst c
      simp [swapToggle, boolFlip, h11, h12, Equiv.swap_apply_left]
    · by_cases hc2 : c = c₂
      · subst c
        simp [swapToggle, boolFlip, h11, h12, hr, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hc1 hc2]
        simp [swapToggle, hc1, hc2, hr]

omit [Fintype Row] [Fintype Col] in
theorem swapToggle_apply_row_right_of_switchable
    (X : BinaryMatrix Row Col) {r₁ r₂ : Row} {c₁ c₂ c : Col}
    (h : switchableRowsCols X r₁ r₂ c₁ c₂) :
    swapToggle X r₁ r₂ c₁ c₂ r₂ c =
      X r₂ ((Equiv.swap c₁ c₂) c) := by
  rcases h with ⟨hr, hc, hpat⟩
  rcases hpat with hpat | hpat
  · rcases hpat with ⟨_h11, _h12, h21, h22⟩
    by_cases hc1 : c = c₁
    · subst c
      simp [swapToggle, boolFlip, h21, h22, hc, Equiv.swap_apply_left]
    · by_cases hc2 : c = c₂
      · subst c
        simp [swapToggle, boolFlip, h21, h22, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hc1 hc2]
        simp [swapToggle, hc1, hc2]
  · rcases hpat with ⟨_h11, _h12, h21, h22⟩
    by_cases hc1 : c = c₁
    · subst c
      simp [swapToggle, boolFlip, h21, h22, hc, Equiv.swap_apply_left]
    · by_cases hc2 : c = c₂
      · subst c
        simp [swapToggle, boolFlip, h21, h22, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hc1 hc2]
        simp [swapToggle, hc1, hc2]

omit [Fintype Row] [Fintype Col] in
theorem swapToggle_apply_col_left_of_switchable
    (X : BinaryMatrix Row Col) {r₁ r₂ : Row} {c₁ c₂ : Col} {r : Row}
    (h : switchableRowsCols X r₁ r₂ c₁ c₂) :
    swapToggle X r₁ r₂ c₁ c₂ r c₁ =
      X ((Equiv.swap r₁ r₂) r) c₁ := by
  rcases h with ⟨hr, hc, hpat⟩
  rcases hpat with hpat | hpat
  · rcases hpat with ⟨h11, _h12, h21, _h22⟩
    by_cases hr1 : r = r₁
    · subst r
      simp [swapToggle, boolFlip, h11, h21, hr, hc, Equiv.swap_apply_left]
    · by_cases hr2 : r = r₂
      · subst r
        simp [swapToggle, boolFlip, h11, h21, hc, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
        simp [swapToggle, hr1, hr2, hc]
  · rcases hpat with ⟨h11, _h12, h21, _h22⟩
    by_cases hr1 : r = r₁
    · subst r
      simp [swapToggle, boolFlip, h11, h21, hr, hc, Equiv.swap_apply_left]
    · by_cases hr2 : r = r₂
      · subst r
        simp [swapToggle, boolFlip, h11, h21, hc, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
        simp [swapToggle, hr1, hr2, hc]

omit [Fintype Row] [Fintype Col] in
theorem swapToggle_apply_col_right_of_switchable
    (X : BinaryMatrix Row Col) {r₁ r₂ : Row} {c₁ c₂ : Col} {r : Row}
    (h : switchableRowsCols X r₁ r₂ c₁ c₂) :
    swapToggle X r₁ r₂ c₁ c₂ r c₂ =
      X ((Equiv.swap r₁ r₂) r) c₂ := by
  rcases h with ⟨hr, hc, hpat⟩
  rcases hpat with hpat | hpat
  · rcases hpat with ⟨_h11, h12, _h21, h22⟩
    by_cases hr1 : r = r₁
    · subst r
      simp [swapToggle, boolFlip, h12, h22, hr, Equiv.swap_apply_left]
    · by_cases hr2 : r = r₂
      · subst r
        simp [swapToggle, boolFlip, h12, h22, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
        simp [swapToggle, hr1, hr2]
  · rcases hpat with ⟨_h11, h12, _h21, h22⟩
    by_cases hr1 : r = r₁
    · subst r
      simp [swapToggle, boolFlip, h12, h22, hr, Equiv.swap_apply_left]
    · by_cases hr2 : r = r₂
      · subst r
        simp [swapToggle, boolFlip, h12, h22, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
        simp [swapToggle, hr1, hr2]

omit [Fintype Row] in
theorem rowSum_swapToggle_of_switchable
    (X : BinaryMatrix Row Col) {r₁ r₂ : Row} {c₁ c₂ : Col}
    (h : switchableRowsCols X r₁ r₂ c₁ c₂) (r : Row) :
    rowSum (swapToggle X r₁ r₂ c₁ c₂) r = rowSum X r := by
  by_cases hr1 : r = r₁
  · subst r
    exact rowSum_eq_of_row_comp_equiv
      (X := X) (Y := swapToggle X r₁ r₂ c₁ c₂) (r := r₁)
      (Equiv.swap c₁ c₂)
      (fun c => swapToggle_apply_row_left_of_switchable X h)
  · by_cases hr2 : r = r₂
    · subst r
      exact rowSum_eq_of_row_comp_equiv
        (X := X) (Y := swapToggle X r₁ r₂ c₁ c₂) (r := r₂)
        (Equiv.swap c₁ c₂)
        (fun c => swapToggle_apply_row_right_of_switchable X h)
    · exact rowSum_eq_of_row_pointwise
        (X := X) (Y := swapToggle X r₁ r₂ c₁ c₂) (r := r)
        (fun c => swapToggle_apply_of_row_ne X hr1 hr2)

omit [Fintype Col] in
theorem colSum_swapToggle_of_switchable
    (X : BinaryMatrix Row Col) {r₁ r₂ : Row} {c₁ c₂ : Col}
    (h : switchableRowsCols X r₁ r₂ c₁ c₂) (c : Col) :
    colSum (swapToggle X r₁ r₂ c₁ c₂) c = colSum X c := by
  by_cases hc1 : c = c₁
  · subst c
    exact colSum_eq_of_col_comp_equiv
      (X := X) (Y := swapToggle X r₁ r₂ c₁ c₂) (c := c₁)
      (Equiv.swap r₁ r₂)
      (fun r => swapToggle_apply_col_left_of_switchable X h)
  · by_cases hc2 : c = c₂
    · subst c
      exact colSum_eq_of_col_comp_equiv
        (X := X) (Y := swapToggle X r₁ r₂ c₁ c₂) (c := c₂)
        (Equiv.swap r₁ r₂)
        (fun r => swapToggle_apply_col_right_of_switchable X h)
    · exact colSum_eq_of_col_pointwise
        (X := X) (Y := swapToggle X r₁ r₂ c₁ c₂) (c := c)
        (fun r => swapToggle_apply_of_col_ne X hc1 hc2)

omit [Fintype Row] [Fintype Col] in
theorem swapToggle_involutive
    (X : BinaryMatrix Row Col) (r₁ r₂ : Row) (c₁ c₂ : Col) :
    swapToggle (swapToggle X r₁ r₂ c₁ c₂) r₁ r₂ c₁ c₂ = X := by
  funext r c
  unfold swapToggle boolFlip
  by_cases hcell :
      (r = r₁ ∧ c = c₁) ∨ (r = r₁ ∧ c = c₂) ∨
        (r = r₂ ∧ c = c₁) ∨ (r = r₂ ∧ c = c₂)
  · simp [hcell]
  · simp [hcell]

omit [Fintype Row] [Fintype Col] in
theorem switchableRowsCols_swapToggle_of_switchable
    (X : BinaryMatrix Row Col) {r₁ r₂ : Row} {c₁ c₂ : Col}
    (h : switchableRowsCols X r₁ r₂ c₁ c₂) :
    switchableRowsCols (swapToggle X r₁ r₂ c₁ c₂) r₁ r₂ c₁ c₂ := by
  rcases h with ⟨hr, hc, hpat⟩
  constructor
  · exact hr
  constructor
  · exact hc
  rcases hpat with hpat | hpat
  · right
    rcases hpat with ⟨h11, h12, h21, h22⟩
    simp [swapToggle, boolFlip, h11, h12, h21, h22, hr, hc]
  · left
    rcases hpat with ⟨h11, h12, h21, h22⟩
    simp [swapToggle, boolFlip, h11, h12, h21, h22, hr, hc]

omit [Fintype Row] [Fintype Col] in
theorem swapStep_involutive
    (X : BinaryMatrix Row Col) (r₁ r₂ : Row) (c₁ c₂ : Col) :
    swapStep (swapStep X r₁ r₂ c₁ c₂) r₁ r₂ c₁ c₂ = X := by
  by_cases hSwitch : switchableRowsCols X r₁ r₂ c₁ c₂
  · rw [swapStep_eq_toggle_of_switchable X hSwitch]
    have hSwitch' :
        switchableRowsCols (swapToggle X r₁ r₂ c₁ c₂) r₁ r₂ c₁ c₂ :=
      switchableRowsCols_swapToggle_of_switchable X hSwitch
    rw [swapStep_eq_toggle_of_switchable
      (swapToggle X r₁ r₂ c₁ c₂) hSwitch']
    exact swapToggle_involutive X r₁ r₂ c₁ c₂
  · rw [swapStep_eq_self_of_not_switchable X hSwitch]
    rw [swapStep_eq_self_of_not_switchable X hSwitch]

theorem swapToggle_preserves_fixedMargins
    (M : FixedMarginModel Row Col) (X : BinaryMatrix Row Col)
    {r₁ r₂ : Row} {c₁ c₂ : Col}
    (hState : M.IsState X)
    (hSwitch : switchableRowsCols X r₁ r₂ c₁ c₂) :
    M.IsState (swapToggle X r₁ r₂ c₁ c₂) := by
  constructor
  · intro r
    rw [rowSum_swapToggle_of_switchable X hSwitch r]
    exact hState.1 r
  · intro c
    rw [colSum_swapToggle_of_switchable X hSwitch c]
    exact hState.2 c

theorem swapStep_preserves_fixedMargins
    (M : FixedMarginModel Row Col) (X : BinaryMatrix Row Col)
    (r₁ r₂ : Row) (c₁ c₂ : Col)
    (hState : M.IsState X) :
    M.IsState (swapStep X r₁ r₂ c₁ c₂) := by
  by_cases hSwitch : switchableRowsCols X r₁ r₂ c₁ c₂
  · rw [swapStep_eq_toggle_of_switchable X hSwitch]
    exact swapToggle_preserves_fixedMargins M X hState hSwitch
  · rw [swapStep_eq_self_of_not_switchable X hSwitch]
    exact hState


end BinaryMatrixModel

end KTV.Johnson
