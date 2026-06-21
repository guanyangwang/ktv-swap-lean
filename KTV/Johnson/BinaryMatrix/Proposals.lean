import KTV.Johnson.BinaryMatrix.Basic

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

section BinaryMatrixModel

variable {Row Col : Type*} [Fintype Row] [DecidableEq Row]
  [Fintype Col] [DecidableEq Col]

/-- A concrete finite proposal scheme for the fixed-margin swap chain.  The
proposal index may be ordered or unordered; the fields say which rectangle is
tested, and the preservation field records that the proposed `swapStep` remains
inside the fixed-margin state space. -/
structure FixedMarginSwapProposalData
    (M : FixedMarginModel Row Col) (ι : Type*) [Fintype ι] where
  r1 : ι → Row
  r2 : ι → Row
  c1 : ι → Col
  c2 : ι → Col
  preserves :
    ∀ X : BinaryMatrix Row Col, ∀ i : ι,
      M.IsState X →
        M.IsState (swapStep X (r1 i) (r2 i) (c1 i) (c2 i))

def FixedMarginSwapProposalData.ofRectangles
    {M : FixedMarginModel Row Col} {ι : Type*} [Fintype ι]
    (r1 r2 : ι → Row) (c1 c2 : ι → Col) :
    FixedMarginSwapProposalData (Row := Row) (Col := Col) M ι where
  r1 := r1
  r2 := r2
  c1 := c1
  c2 := c2
  preserves := by
    intro X i hState
    exact swapStep_preserves_fixedMargins M X (r1 i) (r2 i) (c1 i) (c2 i) hState

abbrev OrderedRectangleIndex (Row Col : Type*) := (Row × Row) × (Col × Col)

abbrev OrderedDistinctPair (α : Type*) := {p : α × α // p.1 ≠ p.2}

def orderedPairRowSet {α : Type*} [DecidableEq α]
    (p : OrderedDistinctPair α) : Finset α :=
  {p.1.1, p.1.2}

@[simp]
theorem mem_orderedPairRowSet_left {α : Type*} [DecidableEq α]
    (p : OrderedDistinctPair α) :
    p.1.1 ∈ orderedPairRowSet p := by
  simp [orderedPairRowSet]

@[simp]
theorem mem_orderedPairRowSet_right {α : Type*} [DecidableEq α]
    (p : OrderedDistinctPair α) :
    p.1.2 ∈ orderedPairRowSet p := by
  simp [orderedPairRowSet]

@[simp]
theorem orderedPairRowSet_card {α : Type*} [DecidableEq α]
    (p : OrderedDistinctPair α) :
    (orderedPairRowSet p).card = 2 := by
  simp [orderedPairRowSet, p.2]

/-- Ordered triples of pairwise distinct elements.  This is the row-indexing
object for the arbitrary-row three-row conditional generators in Section 4. -/
abbrev OrderedDistinctTriple (α : Type*) :=
  {t : Fin 3 → α //
    t (0 : Fin 3) ≠ t (1 : Fin 3) ∧
      t (0 : Fin 3) ≠ t (2 : Fin 3) ∧
        t (1 : Fin 3) ≠ t (2 : Fin 3)}

namespace OrderedDistinctTriple

def rowSet {α : Type*} [DecidableEq α] (t : OrderedDistinctTriple α) :
    Finset α :=
  Finset.univ.image t.1

@[simp]
theorem mem_rowSet_apply {α : Type*} [DecidableEq α]
    (t : OrderedDistinctTriple α) (i : Fin 3) :
    t.1 i ∈ rowSet t := by
  unfold rowSet
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

@[simp]
theorem rowSet_card {α : Type*} [DecidableEq α]
    (t : OrderedDistinctTriple α) :
    (rowSet t).card = 3 := by
  unfold rowSet
  have hinj : Function.Injective t.1 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (t.2.1 hij).elim
    · exact (t.2.2.1 hij).elim
    · exact (t.2.1 hij.symm).elim
    · rfl
    · exact (t.2.2.2 hij).elim
    · exact (t.2.2.1 hij.symm).elim
    · exact (t.2.2.2 hij.symm).elim
    · rfl
  rw [Finset.card_image_of_injective]
  · simp
  · exact hinj

end OrderedDistinctTriple

/-- A concrete ordering of a three-element finite row set by `Fin 3`.  This is
the row-coordinate input needed to identify an arbitrary active three-row fiber
with the standard signed three-row model. -/
def orderedPairInTriple {α : Type*} [DecidableEq α]
    (p : OrderedDistinctPair α) (t : OrderedDistinctTriple α) : Prop :=
  orderedPairRowSet p ⊆ OrderedDistinctTriple.rowSet t

def sameUnorderedPair {α : Type*} [DecidableEq α]
    (p q : OrderedDistinctPair α) : Prop :=
  orderedPairRowSet p = orderedPairRowSet q

def properIntersectingPairs {α : Type*} [DecidableEq α]
    (p q : OrderedDistinctPair α) : Prop :=
  orderedPairRowSet p ≠ orderedPairRowSet q ∧
    ¬ Disjoint (orderedPairRowSet p) (orderedPairRowSet q)

theorem orderedPairRowSet_disjoint_iff {α : Type*} [DecidableEq α]
    (p q : OrderedDistinctPair α) :
    Disjoint (orderedPairRowSet p) (orderedPairRowSet q) ↔
      p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧
        p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2 := by
  simp [orderedPairRowSet, Finset.disjoint_left, and_assoc]

theorem rowPairSetTopActive_apply_left_of_disjoint_rowSet
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    (X : BinaryMatrix Row Col) (p q : OrderedDistinctPair Row)
    (S : Finset Col)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
    (c : Col) :
    rowPairSetTopActive X p S q.1.1 c = X q.1.1 c := by
  have h := (orderedPairRowSet_disjoint_iff p q).mp hpq
  exact
    rowPairSetTopActive_apply_of_row_ne X p S
      (fun hq => h.1 hq.symm)
      (fun hq => h.2.2.1 hq.symm) c

theorem rowPairSetTopActive_apply_right_of_disjoint_rowSet
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    (X : BinaryMatrix Row Col) (p q : OrderedDistinctPair Row)
    (S : Finset Col)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
    (c : Col) :
    rowPairSetTopActive X p S q.1.2 c = X q.1.2 c := by
  have h := (orderedPairRowSet_disjoint_iff p q).mp hpq
  exact
    rowPairSetTopActive_apply_of_row_ne X p S
      (fun hq => h.2.1 hq.symm)
      (fun hq => h.2.2.2 hq.symm) c

theorem rowPairColumnCount_rowPairSetTopActive_of_disjoint_rowSet
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    (X : BinaryMatrix Row Col) (p q : OrderedDistinctPair Row)
    (S : Finset Col)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
    (c : Col) :
    rowPairColumnCount (rowPairSetTopActive X p S) q c =
      rowPairColumnCount X q c := by
  unfold rowPairColumnCount
  rw [rowPairSetTopActive_apply_left_of_disjoint_rowSet X p q S hpq c,
    rowPairSetTopActive_apply_right_of_disjoint_rowSet X p q S hpq c]

theorem fixedMarginRowPairActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    (X : BinaryMatrix Row Col) (p q : OrderedDistinctPair Row)
    (S : Finset Col)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q)) :
    fixedMarginRowPairActiveColumns (rowPairSetTopActive X p S) q =
      fixedMarginRowPairActiveColumns X q := by
  ext c
  simp [fixedMarginRowPairActiveColumns,
    rowPairColumnCount_rowPairSetTopActive_of_disjoint_rowSet X p q S hpq c]

theorem fixedMarginRowPairTopActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    (X : BinaryMatrix Row Col) (p q : OrderedDistinctPair Row)
    (S : Finset Col)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q)) :
    fixedMarginRowPairTopActiveColumns (rowPairSetTopActive X p S) q =
      fixedMarginRowPairTopActiveColumns X q := by
  ext c
  simp [fixedMarginRowPairTopActiveColumns,
    fixedMarginRowPairActiveColumns_rowPairSetTopActive_of_disjoint_rowSet X p q S hpq,
    rowPairSetTopActive_apply_left_of_disjoint_rowSet X p q S hpq c]

theorem fixedMarginRowPairFullColumns_rowPairSetTopActive_of_disjoint_rowSet
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    (X : BinaryMatrix Row Col) (p q : OrderedDistinctPair Row)
    (S : Finset Col)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q)) :
    fixedMarginRowPairFullColumns (rowPairSetTopActive X p S) q =
      fixedMarginRowPairFullColumns X q := by
  ext c
  simp [fixedMarginRowPairFullColumns,
    rowPairColumnCount_rowPairSetTopActive_of_disjoint_rowSet X p q S hpq c]

theorem rowPairSetTopActive_commute_of_disjoint_rowSet
    {Row Col : Type*} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [DecidableEq Col]
    (X : BinaryMatrix Row Col) (p q : OrderedDistinctPair Row)
    (S T : Finset Col)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q)) :
    rowPairSetTopActive (rowPairSetTopActive X p S) q T =
      rowPairSetTopActive (rowPairSetTopActive X q T) p S := by
  funext r c
  have hqp : Disjoint (orderedPairRowSet q) (orderedPairRowSet p) :=
    disjoint_comm.mp hpq
  by_cases hpL : r = p.1.1
  · subst r
    rw [rowPairSetTopActive_apply_left_of_disjoint_rowSet
      (rowPairSetTopActive X p S) q p T hqp c]
    rw [rowPairSetTopActive_apply_left_self X p S c,
      rowPairSetTopActive_apply_left_self (rowPairSetTopActive X q T) p S c,
      fixedMarginRowPairActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
        X q p T hqp,
      rowPairSetTopActive_apply_left_of_disjoint_rowSet X q p T hqp c]
  · by_cases hpR : r = p.1.2
    · subst r
      rw [rowPairSetTopActive_apply_right_of_disjoint_rowSet
        (rowPairSetTopActive X p S) q p T hqp c]
      rw [rowPairSetTopActive_apply_right_self X p S c,
        rowPairSetTopActive_apply_right_self (rowPairSetTopActive X q T) p S c,
        fixedMarginRowPairActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
          X q p T hqp,
        rowPairSetTopActive_apply_right_of_disjoint_rowSet X q p T hqp c]
    · by_cases hqL : r = q.1.1
      · subst r
        rw [rowPairSetTopActive_apply_left_of_disjoint_rowSet
          (rowPairSetTopActive X q T) p q S hpq c]
        rw [rowPairSetTopActive_apply_left_self (rowPairSetTopActive X p S) q T c,
          rowPairSetTopActive_apply_left_self X q T c,
          fixedMarginRowPairActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
            X p q S hpq,
          rowPairSetTopActive_apply_left_of_disjoint_rowSet X p q S hpq c]
      · by_cases hqR : r = q.1.2
        · subst r
          rw [rowPairSetTopActive_apply_right_of_disjoint_rowSet
            (rowPairSetTopActive X q T) p q S hpq c]
          rw [rowPairSetTopActive_apply_right_self (rowPairSetTopActive X p S) q T c,
            rowPairSetTopActive_apply_right_self X q T c,
            fixedMarginRowPairActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
              X p q S hpq,
            rowPairSetTopActive_apply_right_of_disjoint_rowSet X p q S hpq c]
        · rw [rowPairSetTopActive_apply_of_row_ne
              (rowPairSetTopActive X p S) q T hqL hqR c,
            rowPairSetTopActive_apply_of_row_ne
              (rowPairSetTopActive X q T) p S hpL hpR c,
            rowPairSetTopActive_apply_of_row_ne X p S hpL hpR c,
            rowPairSetTopActive_apply_of_row_ne X q T hqL hqR c]

theorem orderedDistinctPair_card
    (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (OrderedDistinctPair α) =
      Fintype.card α * (Fintype.card α - 1) := by
  classical
  let diagEquiv : {p : α × α // p.1 = p.2} ≃ α :=
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, x), rfl⟩
      left_inv := by
        intro p
        apply Subtype.ext
        ext <;> simp [p.2]
      right_inv := by
        intro x
        rfl }
  have hDiag :
      Fintype.card {p : α × α // p.1 = p.2} = Fintype.card α :=
    Fintype.card_congr diagEquiv
  change Fintype.card {p : α × α // ¬ p.1 = p.2} =
    Fintype.card α * (Fintype.card α - 1)
  rw [Fintype.card_subtype_compl (fun p : α × α => p.1 = p.2)]
  rw [Fintype.card_prod, hDiag]
  let n := Fintype.card α
  change n * n - n = n * (n - 1)
  calc
    n * n - n = n * n - n * 1 := by rw [Nat.mul_one]
    _ = n * (n - 1) := by rw [← Nat.mul_sub_left_distrib]

theorem orderedDistinctPair_card_eq_two_mul_choose
    (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (OrderedDistinctPair α) =
      2 * (Fintype.card α).choose 2 := by
  rw [orderedDistinctPair_card, Nat.choose_two_right]
  let n := Fintype.card α
  have hdiv : 2 ∣ n * (n - 1) := Nat.two_dvd_mul_sub_one n
  calc
    n * (n - 1) = (n * (n - 1) / 2) * 2 := by
      exact (Nat.div_mul_cancel hdiv).symm
    _ = 2 * (n * (n - 1) / 2) := by rw [Nat.mul_comm]

theorem orderedDistinctPair_card_rat_eq_two_mul_choose
    (α : Type*) [Fintype α] [DecidableEq α] :
    (Fintype.card (OrderedDistinctPair α) : Rat) =
      (2 : Rat) * ((Fintype.card α).choose 2 : Rat) := by
  exact_mod_cast orderedDistinctPair_card_eq_two_mul_choose α

theorem orderedDistinctPair_card_rat_div_choose_eq_two
    (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty (OrderedDistinctPair α)] :
    (Fintype.card (OrderedDistinctPair α) : Rat) /
        ((Fintype.card α).choose 2 : Rat) =
      (2 : Rat) := by
  have hCardPosNat : 0 < Fintype.card (OrderedDistinctPair α) :=
    Fintype.card_pos_iff.mpr inferInstance
  have hCardPosRat : 0 < (Fintype.card (OrderedDistinctPair α) : Rat) := by
    exact_mod_cast hCardPosNat
  have hChooseNonneg : 0 ≤ ((Fintype.card α).choose 2 : Rat) := by
    exact_mod_cast Nat.zero_le ((Fintype.card α).choose 2)
  have hChoosePos : 0 < ((Fintype.card α).choose 2 : Rat) := by
    by_contra hnot
    have hChooseLe : ((Fintype.card α).choose 2 : Rat) ≤ 0 :=
      le_of_not_gt hnot
    have hChooseZero : ((Fintype.card α).choose 2 : Rat) = 0 :=
      le_antisymm hChooseLe hChooseNonneg
    have hCardZero :
        (Fintype.card (OrderedDistinctPair α) : Rat) = 0 := by
      rw [orderedDistinctPair_card_rat_eq_two_mul_choose, hChooseZero]
      ring
    rw [hCardZero] at hCardPosRat
    exact (lt_irrefl (0 : Rat)) hCardPosRat
  have hChooseNe : ((Fintype.card α).choose 2 : Rat) ≠ 0 :=
    ne_of_gt hChoosePos
  calc
    (Fintype.card (OrderedDistinctPair α) : Rat) /
        ((Fintype.card α).choose 2 : Rat) =
        ((2 : Rat) * ((Fintype.card α).choose 2 : Rat)) /
          ((Fintype.card α).choose 2 : Rat) := by
          rw [orderedDistinctPair_card_rat_eq_two_mul_choose]
    _ = (2 : Rat) := by
          field_simp [hChooseNe]

theorem orderedPairRowSet_mem_powersetCard_two
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : OrderedDistinctPair α) :
    orderedPairRowSet p ∈ (Finset.univ : Finset α).powersetCard 2 := by
  simp [orderedPairRowSet_card]

theorem card_orderedPairs_with_rowSet
    {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α}
    (hS : S ∈ (Finset.univ : Finset α).powersetCard 2) :
    ((Finset.univ : Finset (OrderedDistinctPair α)).filter
      (fun p => orderedPairRowSet p = S)).card = 2 := by
  classical
  have hSCard : S.card = 2 := by
    exact (Finset.mem_powersetCard.mp hS).2
  obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hSCard
  let pxy : OrderedDistinctPair α := ⟨(x, y), hxy⟩
  let pyx : OrderedDistinctPair α := ⟨(y, x), hxy.symm⟩
  have hFilter :
      ((Finset.univ : Finset (OrderedDistinctPair α)).filter
        (fun p => orderedPairRowSet p = S)) = {pxy, pyx} := by
    ext p
    constructor
    · intro hp
      have hpSet : orderedPairRowSet p = {x, y} := by
        simpa [hSxy] using (Finset.mem_filter.mp hp).2
      have hxmem : p.1.1 ∈ ({x, y} : Finset α) := by
        rw [← hpSet]
        exact mem_orderedPairRowSet_left p
      have hymem : p.1.2 ∈ ({x, y} : Finset α) := by
        rw [← hpSet]
        exact mem_orderedPairRowSet_right p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem hymem ⊢
      rcases hxmem with hx | hx <;> rcases hymem with hy | hy
      · exfalso
        exact p.2 (hx.trans hy.symm)
      · left
        apply Subtype.ext
        exact Prod.ext hx hy
      · right
        apply Subtype.ext
        exact Prod.ext hx hy
      · exfalso
        exact p.2 (hx.trans hy.symm)
    · intro hp
      have hpEq : p = pxy ∨ p = pyx := by
        simpa [pxy, pyx] using hp
      rcases hpEq with rfl | rfl
      · simp [pxy, orderedPairRowSet, hSxy]
      · simp [pyx, orderedPairRowSet, hSxy, Finset.pair_comm]
  have hne : pxy ≠ pyx := by
    intro h
    have hxy' : x = y := by
      have hcoord := congrArg (fun p : OrderedDistinctPair α => p.1.1) h
      simpa [pxy, pyx] using hcoord
    exact hxy hxy'
  rw [hFilter]
  simp [hne]

theorem sum_orderedPairRowSet_eq_two_mul_sum_powersetCard_two
    {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α → Rat) :
    (∑ p : OrderedDistinctPair α, F (orderedPairRowSet p)) =
      (2 : Rat) *
        (((Finset.univ : Finset α).powersetCard 2).sum F) := by
  classical
  let U : Finset (OrderedDistinctPair α) := Finset.univ
  let P : Finset (Finset α) := (Finset.univ : Finset α).powersetCard 2
  have hMaps : ∀ p ∈ U, orderedPairRowSet p ∈ P := by
    intro p _hp
    exact orderedPairRowSet_mem_powersetCard_two p
  have hFiber :=
    Finset.sum_fiberwise_of_maps_to'
      (s := U) (t := P) (g := fun p : OrderedDistinctPair α => orderedPairRowSet p)
      hMaps F
  calc
    (∑ p : OrderedDistinctPair α, F (orderedPairRowSet p)) =
        U.sum (fun p => F (orderedPairRowSet p)) := by
          simp [U]
    _ = P.sum (fun S =>
          (U.filter (fun p => orderedPairRowSet p = S)).sum (fun _p => F S)) := by
          simpa using hFiber.symm
    _ = P.sum (fun S => (2 : Rat) * F S) := by
          apply Finset.sum_congr rfl
          intro S hS
          have hCardNat :
              (U.filter (fun p => orderedPairRowSet p = S)).card = 2 := by
            simpa [U, P] using
              card_orderedPairs_with_rowSet (α := α) (S := S) hS
          have hCardRat :
              ((U.filter (fun p => orderedPairRowSet p = S)).card : Rat) = 2 := by
            exact_mod_cast hCardNat
          simp [Finset.sum_const, hCardRat]
    _ = (2 : Rat) * P.sum F := by
          rw [Finset.mul_sum]
    _ = (2 : Rat) *
        (((Finset.univ : Finset α).powersetCard 2).sum F) := by
          simp [P]

theorem card_unorderedTriples_containing_orderedPair
    (α : Type*) [Fintype α] [DecidableEq α]
    (p : OrderedDistinctPair α) :
    (((Finset.univ : Finset α).powersetCard 3).filter
      (fun T => orderedPairRowSet p ⊆ T)).card =
      Fintype.card α - 2 := by
  have hSubset : orderedPairRowSet p ⊆ (Finset.univ : Finset α) := by
    intro x _hx
    exact Finset.mem_univ x
  have hCard :
      ((orderedPairRowSet p).card : Nat) ≤ 3 := by
    simp
  have h :=
    Finset.card_filter_powersetCard_subset
      (orderedPairRowSet p) (Finset.univ : Finset α) 3 hSubset hCard
  simpa [orderedPairRowSet_card, Finset.card_univ] using h

theorem orderedPairRowSet_inter_card_of_properIntersectingPairs
    {α : Type*} [DecidableEq α] {p q : OrderedDistinctPair α}
    (h : properIntersectingPairs p q) :
    (orderedPairRowSet p ∩ orderedPairRowSet q).card = 1 := by
  let s : Finset α := orderedPairRowSet p
  let t : Finset α := orderedPairRowSet q
  have hs : s.card = 2 := by simp [s]
  have ht : t.card = 2 := by simp [t]
  have hne : s ≠ t := by
    simpa [s, t] using h.1
  have hNonempty : (s ∩ t).Nonempty := by
    exact Finset.not_disjoint_iff_nonempty_inter.mp (by
      simpa [s, t] using h.2)
  have hpos : 0 < (s ∩ t).card :=
    Finset.card_pos.mpr hNonempty
  have hnotTwoLe : ¬ 2 ≤ (s ∩ t).card := by
    intro htwo
    have hLeft : s ∩ t = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by simpa [hs] using htwo)
    have hRight : s ∩ t = t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by simpa [ht] using htwo)
    exact hne (hLeft.symm.trans hRight)
  have hltTwo : (s ∩ t).card < 2 := Nat.lt_of_not_ge hnotTwoLe
  change (s ∩ t).card = 1
  omega

theorem orderedPairRowSet_union_card_of_properIntersectingPairs
    {α : Type*} [DecidableEq α] {p q : OrderedDistinctPair α}
    (h : properIntersectingPairs p q) :
    (orderedPairRowSet p ∪ orderedPairRowSet q).card = 3 := by
  let s : Finset α := orderedPairRowSet p
  let t : Finset α := orderedPairRowSet q
  have hs : s.card = 2 := by simp [s]
  have ht : t.card = 2 := by simp [t]
  have hInter : (s ∩ t).card = 1 := by
    simpa [s, t] using
      orderedPairRowSet_inter_card_of_properIntersectingPairs h
  have hCard :
      (s ∪ t).card + (s ∩ t).card = s.card + t.card :=
    Finset.card_union_add_card_inter s t
  change (s ∪ t).card = 3
  omega

theorem card_unorderedTriples_containing_properIntersectingPairs
    (α : Type*) [Fintype α] [DecidableEq α]
    {p q : OrderedDistinctPair α}
    (h : properIntersectingPairs p q) :
    (((Finset.univ : Finset α).powersetCard 3).filter
      (fun T => orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T)).card =
      1 := by
  let s : Finset α := orderedPairRowSet p ∪ orderedPairRowSet q
  have hsCard : s.card = 3 := by
    simpa [s] using
      orderedPairRowSet_union_card_of_properIntersectingPairs h
  have hFilter :
      (((Finset.univ : Finset α).powersetCard 3).filter
        (fun T => orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T)) =
        (((Finset.univ : Finset α).powersetCard 3).filter
          (fun T => s ⊆ T)) := by
    apply Finset.filter_congr
    intro T _hT
    constructor
    · intro hTsub
      exact Finset.union_subset hTsub.1 hTsub.2
    · intro hTsub
      exact
        ⟨(Finset.subset_union_left (s₁ := orderedPairRowSet p)
            (s₂ := orderedPairRowSet q)).trans hTsub,
          (Finset.subset_union_right (s₁ := orderedPairRowSet p)
            (s₂ := orderedPairRowSet q)).trans hTsub⟩
  have hSubset : s ⊆ (Finset.univ : Finset α) := by
    intro x _hx
    exact Finset.mem_univ x
  have hCardLe : s.card ≤ 3 := by
    rw [hsCard]
  have hCount :=
    Finset.card_filter_powersetCard_subset
      s (Finset.univ : Finset α) 3 hSubset hCardLe
  rw [hFilter]
  simpa [hsCard, Finset.card_univ] using hCount

theorem orderedPairRowSet_union_card_of_disjoint
    {α : Type*} [DecidableEq α] {p q : OrderedDistinctPair α}
    (h : Disjoint (orderedPairRowSet p) (orderedPairRowSet q)) :
    (orderedPairRowSet p ∪ orderedPairRowSet q).card = 4 := by
  rw [Finset.card_union_of_disjoint h]
  simp [orderedPairRowSet_card]

theorem card_unorderedTriples_containing_sameUnorderedPairs
    (α : Type*) [Fintype α] [DecidableEq α]
    {p q : OrderedDistinctPair α}
    (h : sameUnorderedPair p q) :
    (((Finset.univ : Finset α).powersetCard 3).filter
      (fun T => orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T)).card =
      Fintype.card α - 2 := by
  have hFilter :
      (((Finset.univ : Finset α).powersetCard 3).filter
        (fun T => orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T)) =
        (((Finset.univ : Finset α).powersetCard 3).filter
          (fun T => orderedPairRowSet p ⊆ T)) := by
    apply Finset.filter_congr
    intro T _hT
    constructor
    · intro hTsub
      exact hTsub.1
    · intro hTsub
      exact ⟨hTsub, by simpa [sameUnorderedPair] using h ▸ hTsub⟩
  rw [hFilter]
  exact card_unorderedTriples_containing_orderedPair α p

theorem card_unorderedTriples_containing_disjoint_orderedPairs
    (α : Type*) [Fintype α] [DecidableEq α]
    {p q : OrderedDistinctPair α}
    (h : Disjoint (orderedPairRowSet p) (orderedPairRowSet q)) :
    (((Finset.univ : Finset α).powersetCard 3).filter
      (fun T => orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T)).card =
      0 := by
  classical
  apply Finset.card_eq_zero.mpr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro T hT
  have hT' := Finset.mem_filter.mp hT
  have hTCard : T.card = 3 := (Finset.mem_powersetCard.mp hT'.1).2
  have hUnionSub :
      orderedPairRowSet p ∪ orderedPairRowSet q ⊆ T :=
    Finset.union_subset hT'.2.1 hT'.2.2
  have hUnionCard :
      (orderedPairRowSet p ∪ orderedPairRowSet q).card = 4 :=
    orderedPairRowSet_union_card_of_disjoint h
  have hCardLe :
      (orderedPairRowSet p ∪ orderedPairRowSet q).card ≤ T.card :=
    Finset.card_le_card hUnionSub
  omega

noncomputable instance properIntersectingPairs_decidablePred
    {α : Type*} [DecidableEq α] (p : OrderedDistinctPair α) :
    DecidablePred (fun q : OrderedDistinctPair α =>
      properIntersectingPairs p q) := by
  classical
  intro q
  infer_instance

noncomputable instance sameUnorderedPair_decidablePred
    {α : Type*} [DecidableEq α] (p : OrderedDistinctPair α) :
    DecidablePred (fun q : OrderedDistinctPair α =>
      sameUnorderedPair p q) := by
  classical
  intro q
  infer_instance

theorem sum_unorderedTriples_orderedPair_subset_eq_card_sub_two_mul_sum
    {α : Type*} [Fintype α] [DecidableEq α]
    (F : OrderedDistinctPair α → Rat) :
    (∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
        ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
          (fun p => orderedPairRowSet p ⊆ T)), F p) =
      (((Fintype.card α - 2 : Nat) : Rat) *
        ∑ p : OrderedDistinctPair α, F p) := by
  classical
  let U3 : Finset (Finset α) :=
    (Finset.univ : Finset α).powersetCard 3
  let P : Finset (OrderedDistinctPair α) := Finset.univ
  calc
    (∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
        ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
          (fun p => orderedPairRowSet p ⊆ T)), F p) =
        ∑ T ∈ U3, ∑ p ∈ P,
          if orderedPairRowSet p ⊆ T then F p else 0 := by
          apply Finset.sum_congr
          · simp [U3]
          · intro T hT
            rw [← Finset.sum_filter]
    _ = ∑ p ∈ P, ∑ T ∈ U3,
          if orderedPairRowSet p ⊆ T then F p else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ p ∈ P,
          (((Fintype.card α - 2 : Nat) : Rat) * F p) := by
          apply Finset.sum_congr rfl
          intro p _hp
          have hCountNat :
              ((U3.filter (fun T => orderedPairRowSet p ⊆ T)).card) =
                Fintype.card α - 2 := by
            simpa [U3] using
              card_unorderedTriples_containing_orderedPair α p
          have hCountRat :
              (((U3.filter (fun T => orderedPairRowSet p ⊆ T)).card : Nat) : Rat) =
                ((Fintype.card α - 2 : Nat) : Rat) := by
            exact_mod_cast hCountNat
          calc
            (∑ T ∈ U3,
                if orderedPairRowSet p ⊆ T then F p else 0) =
                ∑ T ∈ U3.filter
                  (fun T => orderedPairRowSet p ⊆ T), F p := by
                  rw [← Finset.sum_filter]
            _ = (((U3.filter
                  (fun T => orderedPairRowSet p ⊆ T)).card : Nat) : Rat) *
                  F p := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = (((Fintype.card α - 2 : Nat) : Rat) * F p) := by
                  rw [hCountRat]
    _ = (((Fintype.card α - 2 : Nat) : Rat) *
        ∑ p : OrderedDistinctPair α, F p) := by
          rw [← Finset.mul_sum]

theorem sameUnorderedPair_double_sum_eq_two_mul_diag
    {α : Type*} [Fintype α] [DecidableEq α]
    (C : OrderedDistinctPair α → OrderedDistinctPair α → Rat)
    (hSameEq :
      ∀ p q : OrderedDistinctPair α,
        sameUnorderedPair p q → C p q = C p p) :
    (∑ p : OrderedDistinctPair α,
        ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
          (fun q => sameUnorderedPair p q)), C p q) =
      (2 : Rat) * ∑ p : OrderedDistinctPair α, C p p := by
  classical
  let U : Finset (OrderedDistinctPair α) := Finset.univ
  calc
    (∑ p : OrderedDistinctPair α,
        ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
          (fun q => sameUnorderedPair p q)), C p q) =
        ∑ p : OrderedDistinctPair α,
          ∑ q ∈ U.filter (fun q => sameUnorderedPair p q), C p q := by
          simp [U]
    _ = ∑ p : OrderedDistinctPair α, (2 : Rat) * C p p := by
          apply Finset.sum_congr rfl
          intro p _hp
          have hCardNat :
              (U.filter (fun q => sameUnorderedPair p q)).card = 2 := by
            have hFilter :
                U.filter (fun q => sameUnorderedPair p q) =
                  U.filter (fun q => orderedPairRowSet q =
                    orderedPairRowSet p) := by
              apply Finset.filter_congr
              intro q _hq
              simp [sameUnorderedPair, eq_comm]
            rw [hFilter]
            simpa [U] using
              card_orderedPairs_with_rowSet
                (α := α) (S := orderedPairRowSet p)
                (orderedPairRowSet_mem_powersetCard_two p)
          have hCardRat :
              (((U.filter (fun q => sameUnorderedPair p q)).card : Nat) :
                Rat) = 2 := by
            exact_mod_cast hCardNat
          calc
            (∑ q ∈ U.filter (fun q => sameUnorderedPair p q), C p q) =
                ∑ q ∈ U.filter (fun q => sameUnorderedPair p q), C p p := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  exact hSameEq p q (Finset.mem_filter.mp hq).2
            _ = (((U.filter (fun q => sameUnorderedPair p q)).card : Nat) :
                  Rat) * C p p := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = (2 : Rat) * C p p := by
                  rw [hCardRat]
    _ = (2 : Rat) * ∑ p : OrderedDistinctPair α, C p p := by
          rw [← Finset.mul_sum]

theorem sum_unorderedTriples_orderedPair_pair_subset_eq_card_sub_two_mul_same_add_proper
    {α : Type*} [Fintype α] [DecidableEq α]
    (C : OrderedDistinctPair α → OrderedDistinctPair α → Rat) :
    (∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
        ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
          (fun p => orderedPairRowSet p ⊆ T)),
          ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
            (fun q => orderedPairRowSet q ⊆ T)), C p q) =
      (((Fintype.card α - 2 : Nat) : Rat) *
        (∑ p : OrderedDistinctPair α,
          ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
            (fun q => sameUnorderedPair p q)), C p q)) +
        ∑ p : OrderedDistinctPair α,
          ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
            (fun q => properIntersectingPairs p q)), C p q := by
  classical
  let U3 : Finset (Finset α) :=
    (Finset.univ : Finset α).powersetCard 3
  let P : Finset (OrderedDistinctPair α) := Finset.univ
  let N : Rat := ((Fintype.card α - 2 : Nat) : Rat)
  have hCount :
      ∀ p q : OrderedDistinctPair α,
        (((U3.filter
          (fun T => orderedPairRowSet p ⊆ T ∧
            orderedPairRowSet q ⊆ T)).card : Nat) : Rat) =
          if sameUnorderedPair p q then N
          else if properIntersectingPairs p q then (1 : Rat) else 0 := by
    intro p q
    by_cases hSame : sameUnorderedPair p q
    · have hNat :
          ((U3.filter
            (fun T => orderedPairRowSet p ⊆ T ∧
              orderedPairRowSet q ⊆ T)).card) =
            Fintype.card α - 2 := by
          simpa [U3] using
            card_unorderedTriples_containing_sameUnorderedPairs
              α (p := p) (q := q) hSame
      have hRat :
          (((U3.filter
            (fun T => orderedPairRowSet p ⊆ T ∧
              orderedPairRowSet q ⊆ T)).card : Nat) : Rat) = N := by
        dsimp [N]
        exact_mod_cast hNat
      simp [hSame, hRat]
    · by_cases hProper : properIntersectingPairs p q
      · have hNat :
            ((U3.filter
              (fun T => orderedPairRowSet p ⊆ T ∧
                orderedPairRowSet q ⊆ T)).card) = 1 := by
            simpa [U3] using
              card_unorderedTriples_containing_properIntersectingPairs
                α (p := p) (q := q) hProper
        have hRat :
            (((U3.filter
              (fun T => orderedPairRowSet p ⊆ T ∧
                orderedPairRowSet q ⊆ T)).card : Nat) : Rat) = 1 := by
          exact_mod_cast hNat
        simp [hSame, hProper, hRat]
      · have hRowNe : orderedPairRowSet p ≠ orderedPairRowSet q := by
          simpa [sameUnorderedPair] using hSame
        have hDisjoint :
            Disjoint (orderedPairRowSet p) (orderedPairRowSet q) := by
          by_contra hNotDisjoint
          exact hProper ⟨hRowNe, hNotDisjoint⟩
        have hNat :
            ((U3.filter
              (fun T => orderedPairRowSet p ⊆ T ∧
                orderedPairRowSet q ⊆ T)).card) = 0 := by
            simpa [U3] using
              card_unorderedTriples_containing_disjoint_orderedPairs
                α (p := p) (q := q) hDisjoint
        have hRat :
            (((U3.filter
              (fun T => orderedPairRowSet p ⊆ T ∧
                orderedPairRowSet q ⊆ T)).card : Nat) : Rat) = 0 := by
          exact_mod_cast hNat
        simp [hSame, hProper, hRat]
  have hInner :
      ∀ T : Finset α,
        (∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T),
          ∑ q ∈ P.filter (fun q => orderedPairRowSet q ⊆ T), C p q) =
        ∑ p ∈ P, ∑ q ∈ P,
          if orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T
          then C p q else 0 := by
    intro T
    calc
      (∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T),
          ∑ q ∈ P.filter (fun q => orderedPairRowSet q ⊆ T), C p q) =
          ∑ p ∈ P,
            if orderedPairRowSet p ⊆ T then
              (∑ q ∈ P.filter (fun q => orderedPairRowSet q ⊆ T), C p q)
            else 0 := by
            rw [← Finset.sum_filter]
      _ = ∑ p ∈ P, ∑ q ∈ P,
          if orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T
          then C p q else 0 := by
            apply Finset.sum_congr rfl
            intro p _hp
            by_cases hpT : orderedPairRowSet p ⊆ T
            · rw [if_pos hpT]
              rw [← Finset.sum_filter]
              have hFilter :
                  P.filter (fun q => orderedPairRowSet q ⊆ T) =
                    P.filter (fun q =>
                      orderedPairRowSet p ⊆ T ∧
                        orderedPairRowSet q ⊆ T) := by
                apply Finset.filter_congr
                intro q _hq
                simp [hpT]
              rw [hFilter]
            · rw [if_neg hpT]
              simp [hpT]
  have hAsWeighted :
      (∑ T ∈ U3,
        ∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T),
          ∑ q ∈ P.filter (fun q => orderedPairRowSet q ⊆ T), C p q) =
        ∑ p ∈ P, ∑ q ∈ P,
          (((U3.filter
            (fun T => orderedPairRowSet p ⊆ T ∧
              orderedPairRowSet q ⊆ T)).card : Nat) : Rat) * C p q := by
    calc
      (∑ T ∈ U3,
        ∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T),
          ∑ q ∈ P.filter (fun q => orderedPairRowSet q ⊆ T), C p q) =
          ∑ T ∈ U3, ∑ p ∈ P, ∑ q ∈ P,
            if orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T
            then C p q else 0 := by
            apply Finset.sum_congr rfl
            intro T _hT
            exact hInner T
      _ = ∑ p ∈ P, ∑ q ∈ P, ∑ T ∈ U3,
            if orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T
            then C p q else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro p _hp
            rw [Finset.sum_comm]
      _ = ∑ p ∈ P, ∑ q ∈ P,
          (((U3.filter
            (fun T => orderedPairRowSet p ⊆ T ∧
              orderedPairRowSet q ⊆ T)).card : Nat) : Rat) * C p q := by
            apply Finset.sum_congr rfl
            intro p _hp
            apply Finset.sum_congr rfl
            intro q _hq
            calc
              (∑ T ∈ U3,
                if orderedPairRowSet p ⊆ T ∧ orderedPairRowSet q ⊆ T
                then C p q else 0) =
                  ∑ T ∈ U3.filter
                    (fun T => orderedPairRowSet p ⊆ T ∧
                      orderedPairRowSet q ⊆ T), C p q := by
                    rw [← Finset.sum_filter]
              _ = (((U3.filter
                    (fun T => orderedPairRowSet p ⊆ T ∧
                      orderedPairRowSet q ⊆ T)).card : Nat) : Rat) *
                    C p q := by
                    rw [Finset.sum_const, nsmul_eq_mul]
  have hBucketInner :
      ∀ p : OrderedDistinctPair α,
        (∑ q ∈ P,
          (if sameUnorderedPair p q then N
            else if properIntersectingPairs p q then (1 : Rat) else 0) *
            C p q) =
          N * (∑ q ∈ P.filter (fun q => sameUnorderedPair p q), C p q) +
            ∑ q ∈ P.filter (fun q => properIntersectingPairs p q), C p q := by
    intro p
    have hProperFilter :
        (P.filter (fun q => ¬ sameUnorderedPair p q)).filter
            (fun q => properIntersectingPairs p q) =
          P.filter (fun q => properIntersectingPairs p q) := by
      ext q
      constructor
      · intro hq
        have hq' := Finset.mem_filter.mp hq
        have hbase := Finset.mem_filter.mp hq'.1
        exact Finset.mem_filter.mpr ⟨hbase.1, hq'.2⟩
      · intro hq
        have hq' := Finset.mem_filter.mp hq
        have hNotSame : ¬ sameUnorderedPair p q := by
          intro hSame
          exact hq'.2.1 (by simpa [sameUnorderedPair] using hSame)
        exact
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hq'.1, hNotSame⟩, hq'.2⟩
    calc
      (∑ q ∈ P,
          (if sameUnorderedPair p q then N
            else if properIntersectingPairs p q then (1 : Rat) else 0) *
            C p q) =
          ∑ q ∈ P,
            if sameUnorderedPair p q then N * C p q
            else if properIntersectingPairs p q then C p q else 0 := by
            apply Finset.sum_congr rfl
            intro q _hq
            by_cases hSame : sameUnorderedPair p q
            · simp [hSame]
            · by_cases hProper : properIntersectingPairs p q
              · simp [hSame, hProper]
              · simp [hSame, hProper]
      _ = (∑ q ∈ P.filter (fun q => sameUnorderedPair p q),
              N * C p q) +
            ∑ q ∈ (P.filter (fun q => ¬ sameUnorderedPair p q)).filter
              (fun q => properIntersectingPairs p q), C p q := by
            rw [Finset.sum_ite]
            congr 1
            rw [Finset.sum_ite]
            simp
      _ = N * (∑ q ∈ P.filter (fun q => sameUnorderedPair p q), C p q) +
            ∑ q ∈ P.filter (fun q => properIntersectingPairs p q), C p q := by
            rw [hProperFilter]
            rw [Finset.mul_sum]
  have hByBuckets :
      (∑ p ∈ P, ∑ q ∈ P,
          (((U3.filter
            (fun T => orderedPairRowSet p ⊆ T ∧
              orderedPairRowSet q ⊆ T)).card : Nat) : Rat) * C p q) =
        N * (∑ p : OrderedDistinctPair α,
          ∑ q ∈ P.filter (fun q => sameUnorderedPair p q), C p q) +
          ∑ p : OrderedDistinctPair α,
            ∑ q ∈ P.filter (fun q => properIntersectingPairs p q), C p q := by
    calc
      (∑ p ∈ P, ∑ q ∈ P,
          (((U3.filter
            (fun T => orderedPairRowSet p ⊆ T ∧
              orderedPairRowSet q ⊆ T)).card : Nat) : Rat) * C p q) =
          ∑ p ∈ P, ∑ q ∈ P,
            (if sameUnorderedPair p q then N
              else if properIntersectingPairs p q then (1 : Rat) else 0) *
              C p q := by
            apply Finset.sum_congr rfl
            intro p _hp
            apply Finset.sum_congr rfl
            intro q _hq
            rw [hCount p q]
      _ = ∑ p ∈ P,
            (N * (∑ q ∈ P.filter (fun q => sameUnorderedPair p q), C p q) +
              ∑ q ∈ P.filter (fun q => properIntersectingPairs p q), C p q) := by
            apply Finset.sum_congr rfl
            intro p _hp
            exact hBucketInner p
      _ = N * (∑ p ∈ P,
            ∑ q ∈ P.filter (fun q => sameUnorderedPair p q), C p q) +
            ∑ p ∈ P,
              ∑ q ∈ P.filter (fun q => properIntersectingPairs p q), C p q := by
            rw [Finset.sum_add_distrib]
            rw [Finset.mul_sum]
      _ = N * (∑ p : OrderedDistinctPair α,
            ∑ q ∈ P.filter (fun q => sameUnorderedPair p q), C p q) +
            ∑ p : OrderedDistinctPair α,
              ∑ q ∈ P.filter (fun q => properIntersectingPairs p q), C p q := by
            simp [P]
  calc
    (∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
        ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
          (fun p => orderedPairRowSet p ⊆ T)),
          ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
            (fun q => orderedPairRowSet q ⊆ T)), C p q) =
        ∑ T ∈ U3,
          ∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T),
            ∑ q ∈ P.filter (fun q => orderedPairRowSet q ⊆ T), C p q := by
          simp [U3, P]
    _ = ∑ p ∈ P, ∑ q ∈ P,
          (((U3.filter
            (fun T => orderedPairRowSet p ⊆ T ∧
              orderedPairRowSet q ⊆ T)).card : Nat) : Rat) * C p q := hAsWeighted
    _ = N * (∑ p : OrderedDistinctPair α,
          ∑ q ∈ P.filter (fun q => sameUnorderedPair p q), C p q) +
          ∑ p : OrderedDistinctPair α,
            ∑ q ∈ P.filter (fun q => properIntersectingPairs p q), C p q := hByBuckets
    _ = (((Fintype.card α - 2 : Nat) : Rat) *
        (∑ p : OrderedDistinctPair α,
          ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
            (fun q => sameUnorderedPair p q)), C p q)) +
        ∑ p : OrderedDistinctPair α,
          ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
            (fun q => properIntersectingPairs p q)), C p q := by
          simp [N, P]

theorem properIntersecting_sum_nonneg_of_triple_local_orderedPair_double_lower
    {α : Type*} [Fintype α] [DecidableEq α]
    (C : OrderedDistinctPair α → OrderedDistinctPair α → Rat)
    (hSameEq :
      ∀ p q : OrderedDistinctPair α,
        sameUnorderedPair p q → C p q = C p p)
    (hLocal :
      ∀ T ∈ (Finset.univ : Finset α).powersetCard 3,
        (2 : Rat) *
          (∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
            (fun p => orderedPairRowSet p ⊆ T)), C p p) ≤
          ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
            (fun p => orderedPairRowSet p ⊆ T)),
            ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
              (fun q => orderedPairRowSet q ⊆ T)), C p q) :
    0 ≤ ∑ p : OrderedDistinctPair α,
      ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
        (fun q => properIntersectingPairs p q)), C p q := by
  classical
  let U3 : Finset (Finset α) :=
    (Finset.univ : Finset α).powersetCard 3
  let P : Finset (OrderedDistinctPair α) := Finset.univ
  let N : Rat := ((Fintype.card α - 2 : Nat) : Rat)
  let diag : Rat := ∑ p : OrderedDistinctPair α, C p p
  let sameSum : Rat :=
    ∑ p : OrderedDistinctPair α,
      ∑ q ∈ P.filter (fun q => sameUnorderedPair p q), C p q
  let properSum : Rat :=
    ∑ p : OrderedDistinctPair α,
      ∑ q ∈ P.filter (fun q => properIntersectingPairs p q), C p q
  have hSummed :
      (∑ T ∈ U3,
        (2 : Rat) *
          (∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T), C p p)) ≤
        ∑ T ∈ U3,
          ∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T),
            ∑ q ∈ P.filter (fun q => orderedPairRowSet q ⊆ T), C p q := by
    apply Finset.sum_le_sum
    intro T hT
    simpa [U3, P] using hLocal T (by simpa [U3] using hT)
  have hLeft :
      (∑ T ∈ U3,
        (2 : Rat) *
          (∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T), C p p)) =
        (2 : Rat) * (N * diag) := by
    calc
      (∑ T ∈ U3,
        (2 : Rat) *
          (∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T), C p p)) =
          (2 : Rat) *
            (∑ T ∈ U3,
              ∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T), C p p) := by
            rw [Finset.mul_sum]
      _ = (2 : Rat) * (N * diag) := by
            have hDiag :=
              sum_unorderedTriples_orderedPair_subset_eq_card_sub_two_mul_sum
                (α := α) (fun p : OrderedDistinctPair α => C p p)
            simpa [U3, P, N, diag] using congrArg (fun x => (2 : Rat) * x) hDiag
  have hRight :
      (∑ T ∈ U3,
          ∑ p ∈ P.filter (fun p => orderedPairRowSet p ⊆ T),
            ∑ q ∈ P.filter (fun q => orderedPairRowSet q ⊆ T), C p q) =
        N * sameSum + properSum := by
    have hDouble :=
      sum_unorderedTriples_orderedPair_pair_subset_eq_card_sub_two_mul_same_add_proper
        (α := α) C
    simpa [U3, P, N, sameSum, properSum] using hDouble
  have hSame : sameSum = (2 : Rat) * diag := by
    simpa [P, sameSum, diag] using
      sameUnorderedPair_double_sum_eq_two_mul_diag (α := α) C hSameEq
  have hIneq :
      (2 : Rat) * (N * diag) ≤ N * sameSum + properSum := by
    simpa [hLeft, hRight] using hSummed
  have hIneq' :
      N * ((2 : Rat) * diag) ≤ N * ((2 : Rat) * diag) + properSum := by
    have hRewrite :
        (2 : Rat) * (N * diag) = N * ((2 : Rat) * diag) := by
      ring
    simpa [hSame, hRewrite] using hIneq
  have hProper : 0 ≤ properSum := by
    linarith
  simpa [P, properSum] using hProper

theorem orderedPairDoubleCrossSum_ge_diagonal_of_properIntersecting_sum_nonneg
    {α : Type*} [Fintype α] [DecidableEq α]
    (C : OrderedDistinctPair α → OrderedDistinctPair α → Rat)
    (hSame :
      ∀ p q : OrderedDistinctPair α,
        q ≠ p → sameUnorderedPair p q → 0 ≤ C p q)
    (hDisjoint :
      ∀ p q : OrderedDistinctPair α,
        Disjoint (orderedPairRowSet p) (orderedPairRowSet q) →
          0 ≤ C p q)
    (hProper :
      0 ≤ ∑ p : OrderedDistinctPair α,
        ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
          (fun q => properIntersectingPairs p q)), C p q) :
    (∑ p : OrderedDistinctPair α,
        ∑ q : OrderedDistinctPair α, C p q) ≥
      ∑ p : OrderedDistinctPair α, C p p := by
  classical
  let U : Finset (OrderedDistinctPair α) := Finset.univ
  let sameOff :
      OrderedDistinctPair α → OrderedDistinctPair α → Prop :=
    fun p q => q ≠ p ∧ sameUnorderedPair p q
  let disjointOff :
      OrderedDistinctPair α → OrderedDistinctPair α → Prop :=
    fun p q =>
      q ≠ p ∧ ¬ sameUnorderedPair p q ∧
        Disjoint (orderedPairRowSet p) (orderedPairRowSet q)
  have hProperFilter :
      ∀ p : OrderedDistinctPair α,
        ((U.filter (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q)).filter
            (fun q => ¬ Disjoint (orderedPairRowSet p) (orderedPairRowSet q))) =
          U.filter (fun q => properIntersectingPairs p q) := by
    intro p
    ext q
    constructor
    · intro hq
      have hq' := Finset.mem_filter.mp hq
      have hbase := Finset.mem_filter.mp hq'.1
      have hnotSame : ¬ sameUnorderedPair p q := hbase.2.2
      have hrowNe : orderedPairRowSet p ≠ orderedPairRowSet q := by
        simpa [sameUnorderedPair] using hnotSame
      exact Finset.mem_filter.mpr ⟨hbase.1, ⟨hrowNe, hq'.2⟩⟩
    · intro hq
      have hq' := Finset.mem_filter.mp hq
      rcases hq'.2 with ⟨hrowNe, hnotDisjoint⟩
      have hqne : q ≠ p := by
        intro hqp
        apply hrowNe
        subst q
        rfl
      have hnotSame : ¬ sameUnorderedPair p q := by
        simpa [sameUnorderedPair] using hrowNe
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨hq'.1, ⟨hqne, hnotSame⟩⟩, hnotDisjoint⟩
  have hInner :
      ∀ p : OrderedDistinctPair α,
        (∑ q : OrderedDistinctPair α, C p q) =
          C p p +
            (∑ q ∈ U.filter (sameOff p), C p q) +
            (∑ q ∈ U.filter (disjointOff p), C p q) +
            (∑ q ∈ U.filter (fun q => properIntersectingPairs p q),
              C p q) := by
    intro p
    have hDiagSet :
        U.filter (fun q : OrderedDistinctPair α => q = p) = {p} := by
      ext q
      simp [U]
    have hDiagSplit :
        (∑ q : OrderedDistinctPair α, C p q) =
          C p p +
            ∑ q ∈ U.filter (fun q => q ≠ p), C p q := by
      have h :=
        Finset.sum_filter_add_sum_filter_not
          (s := U) (p := fun q : OrderedDistinctPair α => q = p)
          (f := fun q => C p q)
      calc
        (∑ q : OrderedDistinctPair α, C p q) =
            ∑ q ∈ U, C p q := by
              simp [U]
        _ = (∑ q ∈ U.filter (fun q => q = p), C p q) +
            ∑ q ∈ U.filter (fun q => ¬ q = p), C p q := by
              simpa using h.symm
        _ = C p p +
            ∑ q ∈ U.filter (fun q => q ≠ p), C p q := by
              rw [hDiagSet]
              simp
    have hOffSplit :
        (∑ q ∈ U.filter (fun q => q ≠ p), C p q) =
          (∑ q ∈ U.filter (sameOff p), C p q) +
            ∑ q ∈ U.filter
              (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q), C p q := by
      have hSameFilter :
          (U.filter (fun q : OrderedDistinctPair α => q ≠ p)).filter
              (fun q => sameUnorderedPair p q) =
            U.filter (sameOff p) := by
        ext q
        dsimp [sameOff]
        simp only [Finset.mem_filter]
        constructor
        · intro hq
          exact ⟨hq.1.1, hq.1.2, hq.2⟩
        · intro hq
          exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
      have hNotSameFilter :
          (U.filter (fun q : OrderedDistinctPair α => q ≠ p)).filter
              (fun q => ¬ sameUnorderedPair p q) =
            U.filter (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q) := by
        ext q
        simp only [Finset.mem_filter]
        constructor
        · intro hq
          exact ⟨hq.1.1, hq.1.2, hq.2⟩
        · intro hq
          exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
      have h :=
        Finset.sum_filter_add_sum_filter_not
          (s := U.filter (fun q => q ≠ p))
          (p := fun q : OrderedDistinctPair α => sameUnorderedPair p q)
          (f := fun q => C p q)
      calc
        (∑ q ∈ U.filter (fun q => q ≠ p), C p q) =
            (∑ q ∈
              (U.filter (fun q : OrderedDistinctPair α => q ≠ p)).filter
                (fun q => sameUnorderedPair p q), C p q) +
              ∑ q ∈
                (U.filter (fun q : OrderedDistinctPair α => q ≠ p)).filter
                  (fun q => ¬ sameUnorderedPair p q), C p q := by
                simpa using h.symm
        _ = (∑ q ∈ U.filter (sameOff p), C p q) +
            ∑ q ∈ U.filter
              (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q), C p q := by
              rw [hSameFilter, hNotSameFilter]
    have hRestSplit :
        (∑ q ∈ U.filter
            (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q), C p q) =
          (∑ q ∈ U.filter (disjointOff p), C p q) +
            ∑ q ∈ U.filter
              (fun q => properIntersectingPairs p q), C p q := by
      have hDisjointFilter :
          (U.filter
              (fun q : OrderedDistinctPair α =>
                q ≠ p ∧ ¬ sameUnorderedPair p q)).filter
              (fun q =>
                Disjoint (orderedPairRowSet p) (orderedPairRowSet q)) =
            U.filter (disjointOff p) := by
        ext q
        dsimp [disjointOff]
        simp only [Finset.mem_filter]
        constructor
        · intro hq
          exact ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2⟩
        · intro hq
          exact ⟨⟨hq.1, hq.2.1, hq.2.2.1⟩, hq.2.2.2⟩
      have h :=
        Finset.sum_filter_add_sum_filter_not
          (s := U.filter
            (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q))
          (p := fun q : OrderedDistinctPair α =>
            Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
          (f := fun q => C p q)
      calc
        (∑ q ∈ U.filter
            (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q), C p q) =
            (∑ q ∈ U.filter (disjointOff p), C p q) +
              ∑ q ∈
                ((U.filter
                  (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q)).filter
                    (fun q =>
                      ¬ Disjoint
                        (orderedPairRowSet p) (orderedPairRowSet q))),
                C p q := by
              rw [← hDisjointFilter]
              simpa using h.symm
        _ = (∑ q ∈ U.filter (disjointOff p), C p q) +
              ∑ q ∈ U.filter
                (fun q => properIntersectingPairs p q), C p q := by
              rw [hProperFilter p]
    rw [hDiagSplit, hOffSplit, hRestSplit]
    ring
  let sameSum : Rat :=
    ∑ p : OrderedDistinctPair α,
      ∑ q ∈ U.filter (sameOff p), C p q
  let disjointSum : Rat :=
    ∑ p : OrderedDistinctPair α,
      ∑ q ∈ U.filter (disjointOff p), C p q
  let properSum : Rat :=
    ∑ p : OrderedDistinctPair α,
      ∑ q ∈ U.filter (fun q => properIntersectingPairs p q), C p q
  have hTotal :
      (∑ p : OrderedDistinctPair α,
          ∑ q : OrderedDistinctPair α, C p q) =
        (∑ p : OrderedDistinctPair α, C p p) +
          sameSum + disjointSum + properSum := by
    calc
      (∑ p : OrderedDistinctPair α,
          ∑ q : OrderedDistinctPair α, C p q) =
          ∑ p : OrderedDistinctPair α,
            (C p p +
              (∑ q ∈ U.filter (sameOff p), C p q) +
              (∑ q ∈ U.filter (disjointOff p), C p q) +
              ∑ q ∈ U.filter
                (fun q => properIntersectingPairs p q), C p q) := by
            apply Finset.sum_congr rfl
            intro p _hp
            exact hInner p
      _ = (∑ p : OrderedDistinctPair α, C p p) +
          sameSum + disjointSum + properSum := by
            dsimp [sameSum, disjointSum, properSum]
            rw [Finset.sum_add_distrib]
            rw [Finset.sum_add_distrib]
            rw [Finset.sum_add_distrib]
  have hSameNonneg : 0 ≤ sameSum := by
    dsimp [sameSum]
    apply Finset.sum_nonneg
    intro p _hp
    apply Finset.sum_nonneg
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    exact hSame p q hq'.1 hq'.2
  have hDisjointNonneg : 0 ≤ disjointSum := by
    dsimp [disjointSum]
    apply Finset.sum_nonneg
    intro p _hp
    apply Finset.sum_nonneg
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    exact hDisjoint p q hq'.2.2
  have hProperNonneg : 0 ≤ properSum := by
    simpa [properSum, U] using hProper
  rw [hTotal]
  linarith

/-- Strong ordered-pair version of the three-row counting conclusion.  Because
each unordered pair appears twice in `OrderedDistinctPair`, the same-unordered
bucket contributes exactly `2 * diagonal`.  Thus the local ordered inequality
with the leading factor `2` gives the quadratic bound needed for the
`1 / choose(|Row|, 2)` heat-bath gap. -/
theorem orderedPairDoubleCrossSum_ge_two_mul_diagonal_of_properIntersecting_sum_nonneg
    {α : Type*} [Fintype α] [DecidableEq α]
    (C : OrderedDistinctPair α → OrderedDistinctPair α → Rat)
    (hSameEq :
      ∀ p q : OrderedDistinctPair α,
        sameUnorderedPair p q → C p q = C p p)
    (hDisjoint :
      ∀ p q : OrderedDistinctPair α,
        Disjoint (orderedPairRowSet p) (orderedPairRowSet q) →
          0 ≤ C p q)
    (hProper :
      0 ≤ ∑ p : OrderedDistinctPair α,
        ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair α)).filter
          (fun q => properIntersectingPairs p q)), C p q) :
    (∑ p : OrderedDistinctPair α,
        ∑ q : OrderedDistinctPair α, C p q) ≥
      (2 : Rat) * ∑ p : OrderedDistinctPair α, C p p := by
  classical
  let U : Finset (OrderedDistinctPair α) := Finset.univ
  let sameOff :
      OrderedDistinctPair α → OrderedDistinctPair α → Prop :=
    fun p q => q ≠ p ∧ sameUnorderedPair p q
  let disjointOff :
      OrderedDistinctPair α → OrderedDistinctPair α → Prop :=
    fun p q =>
      q ≠ p ∧ ¬ sameUnorderedPair p q ∧
        Disjoint (orderedPairRowSet p) (orderedPairRowSet q)
  have hProperFilter :
      ∀ p : OrderedDistinctPair α,
        ((U.filter (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q)).filter
            (fun q => ¬ Disjoint (orderedPairRowSet p) (orderedPairRowSet q))) =
          U.filter (fun q => properIntersectingPairs p q) := by
    intro p
    ext q
    constructor
    · intro hq
      have hq' := Finset.mem_filter.mp hq
      have hbase := Finset.mem_filter.mp hq'.1
      have hnotSame : ¬ sameUnorderedPair p q := hbase.2.2
      have hrowNe : orderedPairRowSet p ≠ orderedPairRowSet q := by
        simpa [sameUnorderedPair] using hnotSame
      exact Finset.mem_filter.mpr ⟨hbase.1, ⟨hrowNe, hq'.2⟩⟩
    · intro hq
      have hq' := Finset.mem_filter.mp hq
      rcases hq'.2 with ⟨hrowNe, hnotDisjoint⟩
      have hqne : q ≠ p := by
        intro hqp
        apply hrowNe
        subst q
        rfl
      have hnotSame : ¬ sameUnorderedPair p q := by
        simpa [sameUnorderedPair] using hrowNe
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
            ⟨hq'.1, ⟨hqne, hnotSame⟩⟩, hnotDisjoint⟩
  have hInner :
      ∀ p : OrderedDistinctPair α,
        (∑ q : OrderedDistinctPair α, C p q) =
          C p p +
            (∑ q ∈ U.filter (sameOff p), C p q) +
            (∑ q ∈ U.filter (disjointOff p), C p q) +
            (∑ q ∈ U.filter (fun q => properIntersectingPairs p q),
              C p q) := by
    intro p
    have hDiagSet :
        U.filter (fun q : OrderedDistinctPair α => q = p) = {p} := by
      ext q
      simp [U]
    have hDiagSplit :
        (∑ q : OrderedDistinctPair α, C p q) =
          C p p +
            ∑ q ∈ U.filter (fun q => q ≠ p), C p q := by
      have h :=
        Finset.sum_filter_add_sum_filter_not
          (s := U) (p := fun q : OrderedDistinctPair α => q = p)
          (f := fun q => C p q)
      calc
        (∑ q : OrderedDistinctPair α, C p q) =
            ∑ q ∈ U, C p q := by
              simp [U]
        _ = (∑ q ∈ U.filter (fun q => q = p), C p q) +
            ∑ q ∈ U.filter (fun q => ¬ q = p), C p q := by
              simpa using h.symm
        _ = C p p +
            ∑ q ∈ U.filter (fun q => q ≠ p), C p q := by
              rw [hDiagSet]
              simp
    have hOffSplit :
        (∑ q ∈ U.filter (fun q => q ≠ p), C p q) =
          (∑ q ∈ U.filter (sameOff p), C p q) +
            ∑ q ∈ U.filter
              (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q), C p q := by
      have hSameFilter :
          (U.filter (fun q : OrderedDistinctPair α => q ≠ p)).filter
              (fun q => sameUnorderedPair p q) =
            U.filter (sameOff p) := by
        ext q
        dsimp [sameOff]
        simp only [Finset.mem_filter]
        constructor
        · intro hq
          exact ⟨hq.1.1, hq.1.2, hq.2⟩
        · intro hq
          exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
      have hNotSameFilter :
          (U.filter (fun q : OrderedDistinctPair α => q ≠ p)).filter
              (fun q => ¬ sameUnorderedPair p q) =
            U.filter (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q) := by
        ext q
        simp only [Finset.mem_filter]
        constructor
        · intro hq
          exact ⟨hq.1.1, hq.1.2, hq.2⟩
        · intro hq
          exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩
      have h :=
        Finset.sum_filter_add_sum_filter_not
          (s := U.filter (fun q => q ≠ p))
          (p := fun q : OrderedDistinctPair α => sameUnorderedPair p q)
          (f := fun q => C p q)
      calc
        (∑ q ∈ U.filter (fun q => q ≠ p), C p q) =
            (∑ q ∈
              (U.filter (fun q : OrderedDistinctPair α => q ≠ p)).filter
                (fun q => sameUnorderedPair p q), C p q) +
              ∑ q ∈
                (U.filter (fun q : OrderedDistinctPair α => q ≠ p)).filter
                  (fun q => ¬ sameUnorderedPair p q), C p q := by
                simpa using h.symm
        _ = (∑ q ∈ U.filter (sameOff p), C p q) +
            ∑ q ∈ U.filter
              (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q), C p q := by
              rw [hSameFilter, hNotSameFilter]
    have hRestSplit :
        (∑ q ∈ U.filter
            (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q), C p q) =
          (∑ q ∈ U.filter (disjointOff p), C p q) +
            ∑ q ∈ U.filter
              (fun q => properIntersectingPairs p q), C p q := by
      have hDisjointFilter :
          (U.filter
              (fun q : OrderedDistinctPair α =>
                q ≠ p ∧ ¬ sameUnorderedPair p q)).filter
              (fun q =>
                Disjoint (orderedPairRowSet p) (orderedPairRowSet q)) =
            U.filter (disjointOff p) := by
        ext q
        dsimp [disjointOff]
        simp only [Finset.mem_filter]
        constructor
        · intro hq
          exact ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2⟩
        · intro hq
          exact ⟨⟨hq.1, hq.2.1, hq.2.2.1⟩, hq.2.2.2⟩
      have h :=
        Finset.sum_filter_add_sum_filter_not
          (s := U.filter
            (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q))
          (p := fun q : OrderedDistinctPair α =>
            Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
          (f := fun q => C p q)
      calc
        (∑ q ∈ U.filter
            (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q), C p q) =
            (∑ q ∈ U.filter (disjointOff p), C p q) +
              ∑ q ∈
                ((U.filter
                  (fun q => q ≠ p ∧ ¬ sameUnorderedPair p q)).filter
                    (fun q =>
                      ¬ Disjoint
                        (orderedPairRowSet p) (orderedPairRowSet q))),
                C p q := by
              rw [← hDisjointFilter]
              simpa using h.symm
        _ = (∑ q ∈ U.filter (disjointOff p), C p q) +
              ∑ q ∈ U.filter
                (fun q => properIntersectingPairs p q), C p q := by
              rw [hProperFilter p]
    rw [hDiagSplit, hOffSplit, hRestSplit]
    ring
  let diag : Rat := ∑ p : OrderedDistinctPair α, C p p
  let sameSum : Rat :=
    ∑ p : OrderedDistinctPair α,
      ∑ q ∈ U.filter (sameOff p), C p q
  let disjointSum : Rat :=
    ∑ p : OrderedDistinctPair α,
      ∑ q ∈ U.filter (disjointOff p), C p q
  let properSum : Rat :=
    ∑ p : OrderedDistinctPair α,
      ∑ q ∈ U.filter (fun q => properIntersectingPairs p q), C p q
  have hTotal :
      (∑ p : OrderedDistinctPair α,
          ∑ q : OrderedDistinctPair α, C p q) =
        diag + sameSum + disjointSum + properSum := by
    calc
      (∑ p : OrderedDistinctPair α,
          ∑ q : OrderedDistinctPair α, C p q) =
          ∑ p : OrderedDistinctPair α,
            (C p p +
              (∑ q ∈ U.filter (sameOff p), C p q) +
              (∑ q ∈ U.filter (disjointOff p), C p q) +
              ∑ q ∈ U.filter
                (fun q => properIntersectingPairs p q), C p q) := by
            apply Finset.sum_congr rfl
            intro p _hp
            exact hInner p
      _ = diag + sameSum + disjointSum + properSum := by
            dsimp [diag, sameSum, disjointSum, properSum]
            rw [Finset.sum_add_distrib]
            rw [Finset.sum_add_distrib]
            rw [Finset.sum_add_distrib]
  have hSameAllSplit :
      (∑ p : OrderedDistinctPair α,
          ∑ q ∈ U.filter (fun q => sameUnorderedPair p q), C p q) =
        diag + sameSum := by
    calc
      (∑ p : OrderedDistinctPair α,
          ∑ q ∈ U.filter (fun q => sameUnorderedPair p q), C p q) =
          ∑ p : OrderedDistinctPair α,
            (C p p + ∑ q ∈ U.filter (sameOff p), C p q) := by
            apply Finset.sum_congr rfl
            intro p _hp
            have hDiagSet :
                (U.filter (fun q : OrderedDistinctPair α =>
                    sameUnorderedPair p q)).filter (fun q => q = p) = {p} := by
              ext q
              by_cases hqp : q = p
              · subst q
                simp [U, sameUnorderedPair]
              · simp [U, hqp]
            have hOffSet :
                (U.filter (fun q : OrderedDistinctPair α =>
                    sameUnorderedPair p q)).filter (fun q => ¬ q = p) =
                  U.filter (sameOff p) := by
              ext q
              dsimp [sameOff]
              simp only [Finset.mem_filter]
              constructor
              · intro hq
                exact ⟨hq.1.1, hq.2, hq.1.2⟩
              · intro hq
                exact ⟨⟨hq.1, hq.2.2⟩, hq.2.1⟩
            have h :=
              Finset.sum_filter_add_sum_filter_not
                (s := U.filter (fun q => sameUnorderedPair p q))
                (p := fun q : OrderedDistinctPair α => q = p)
                (f := fun q => C p q)
            calc
              (∑ q ∈ U.filter (fun q => sameUnorderedPair p q), C p q) =
                  (∑ q ∈
                    (U.filter (fun q : OrderedDistinctPair α =>
                      sameUnorderedPair p q)).filter (fun q => q = p), C p q) +
                    ∑ q ∈
                      (U.filter (fun q : OrderedDistinctPair α =>
                        sameUnorderedPair p q)).filter (fun q => ¬ q = p),
                      C p q := by
                    simpa using h.symm
              _ = C p p + ∑ q ∈ U.filter (sameOff p), C p q := by
                    rw [hDiagSet, hOffSet]
                    simp
      _ = diag + sameSum := by
            dsimp [diag, sameSum]
            rw [Finset.sum_add_distrib]
  have hSameAll :
      (∑ p : OrderedDistinctPair α,
          ∑ q ∈ U.filter (fun q => sameUnorderedPair p q), C p q) =
        (2 : Rat) * diag := by
    simpa [U, diag] using
      sameUnorderedPair_double_sum_eq_two_mul_diag (α := α) C hSameEq
  have hDiagSame : diag + sameSum = (2 : Rat) * diag := by
    linarith
  have hDisjointNonneg : 0 ≤ disjointSum := by
    dsimp [disjointSum]
    apply Finset.sum_nonneg
    intro p _hp
    apply Finset.sum_nonneg
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    exact hDisjoint p q hq'.2.2
  have hProperNonneg : 0 ≤ properSum := by
    simpa [properSum, U] using hProper
  rw [hTotal]
  linarith

def finsetPairCrosses {α : Type*} [DecidableEq α]
    (S : Finset α) (p : α × α) : Prop :=
  (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)

instance finsetPairCrosses_decidablePred {α : Type*} [DecidableEq α]
    (S : Finset α) : DecidablePred (finsetPairCrosses S) := by
  intro p
  unfold finsetPairCrosses
  infer_instance

theorem finsetPairCrosses_filter_card
    (α : Type*) [Fintype α] [DecidableEq α] (S : Finset α) :
    ((Finset.univ : Finset (α × α)).filter (finsetPairCrosses S)).card =
      2 * S.card * (Fintype.card α - S.card) := by
  classical
  let leftPred : α × α → Prop := fun p => p.1 ∈ S ∧ p.2 ∉ S
  let rightPred : α × α → Prop := fun p => p.1 ∉ S ∧ p.2 ∈ S
  letI : Fintype {p : α × α // leftPred p} := Fintype.ofFinite _
  letI : Fintype {p : α × α // rightPred p} := Fintype.ofFinite _
  letI : Fintype {p : α × α // leftPred p ∨ rightPred p} := Fintype.ofFinite _
  have hIn : Fintype.card {x : α // x ∈ S} = S.card :=
    Fintype.card_of_subtype S (by intro x; rfl)
  have hOut : Fintype.card {x : α // x ∉ S} =
      Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl (fun x : α => x ∈ S), hIn]
  have hLeft :
      Fintype.card {p : α × α // leftPred p} =
        S.card * (Fintype.card α - S.card) := by
    calc
      Fintype.card {p : α × α // leftPred p} =
          Fintype.card ({x : α // x ∈ S} × {x : α // x ∉ S}) := by
            exact Fintype.card_congr
              (Equiv.subtypeProdEquivProd
                (p := fun x : α => x ∈ S)
                (q := fun x : α => x ∉ S))
      _ = Fintype.card {x : α // x ∈ S} *
            Fintype.card {x : α // x ∉ S} := by
            rw [Fintype.card_prod]
      _ = S.card * (Fintype.card α - S.card) := by rw [hIn, hOut]
  have hRight :
      Fintype.card {p : α × α // rightPred p} =
        (Fintype.card α - S.card) * S.card := by
    calc
      Fintype.card {p : α × α // rightPred p} =
          Fintype.card ({x : α // x ∉ S} × {x : α // x ∈ S}) := by
            exact Fintype.card_congr
              (Equiv.subtypeProdEquivProd
                (p := fun x : α => x ∉ S)
                (q := fun x : α => x ∈ S))
      _ = Fintype.card {x : α // x ∉ S} *
            Fintype.card {x : α // x ∈ S} := by
            rw [Fintype.card_prod]
      _ = (Fintype.card α - S.card) * S.card := by rw [hIn, hOut]
  have hDis : Disjoint leftPred rightPred := by
    rw [disjoint_iff]
    funext p
    apply propext
    constructor
    · intro hp
      exact hp.2.1 hp.1.1
    · intro h
      exact False.elim h
  have hSplit :
      Fintype.card {p : α × α // leftPred p ∨ rightPred p} =
        2 * S.card * (Fintype.card α - S.card) := by
    rw [Fintype.card_subtype_or_disjoint leftPred rightPred hDis]
    rw [hLeft, hRight]
    ring
  have hFilter :
      ((Finset.univ : Finset (α × α)).filter
          (fun p => leftPred p ∨ rightPred p)).card =
        2 * S.card * (Fintype.card α - S.card) := by
    rw [← Fintype.card_subtype
      (fun p : α × α => leftPred p ∨ rightPred p)]
    exact hSplit
  simpa [finsetPairCrosses, leftPred, rightPred] using hFilter

theorem card_ge_two_of_nonempty_orderedDistinctPair
    (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty (OrderedDistinctPair α)] :
    2 ≤ Fintype.card α := by
  rcases (inferInstance : Nonempty (OrderedDistinctPair α)) with ⟨p⟩
  have hsubset : ({p.1.1, p.1.2} : Finset α) ⊆ Finset.univ := by
    intro x _hx
    simp
  have hcard : ({p.1.1, p.1.2} : Finset α).card = 2 := by
    simp [p.2]
  have hle := Finset.card_le_card hsubset
  simpa [hcard] using hle

theorem choose_two_pos_of_nonempty_orderedDistinctPair
    (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty (OrderedDistinctPair α)] :
    0 < ((Fintype.card α).choose 2 : Rat) := by
  have hle : 2 ≤ Fintype.card α :=
    card_ge_two_of_nonempty_orderedDistinctPair α
  have hposNat : 0 < (Fintype.card α).choose 2 :=
    Nat.choose_pos hle
  exact_mod_cast hposNat

instance instNonemptyOrderedDistinctPairFin3 :
    Nonempty (OrderedDistinctPair (Fin 3)) := by
  exact ⟨⟨(0, 1), by decide⟩⟩

abbrev OrderedDistinctRectangleIndex (Row Col : Type*) :=
  OrderedDistinctPair Row × OrderedDistinctPair Col

def FixedMarginSwapProposalData.allOrderedRectangles
    (M : FixedMarginModel Row Col) :
    FixedMarginSwapProposalData
      (Row := Row) (Col := Col) M (OrderedRectangleIndex Row Col) :=
  FixedMarginSwapProposalData.ofRectangles
    (M := M)
    (fun i => i.1.1) (fun i => i.1.2) (fun i => i.2.1) (fun i => i.2.2)

def FixedMarginSwapProposalData.allOrderedDistinctRectangles
    (M : FixedMarginModel Row Col) :
    FixedMarginSwapProposalData
      (Row := Row) (Col := Col) M
      (OrderedDistinctRectangleIndex Row Col) :=
  FixedMarginSwapProposalData.ofRectangles
    (M := M)
    (fun i => i.1.1.1) (fun i => i.1.1.2)
    (fun i => i.2.1.1) (fun i => i.2.1.2)

namespace FixedMarginSwapProposalData

variable {ι : Type*} [Fintype ι]
variable {M : FixedMarginModel Row Col}

noncomputable def stepOnState
    (D : FixedMarginSwapProposalData (Row := Row) (Col := Col) M ι)
    (i : ι) (X : FixedMarginState M) : FixedMarginState M :=
  ⟨swapStep X.1 (D.r1 i) (D.r2 i) (D.c1 i) (D.c2 i),
    D.preserves X.1 i X.2⟩

theorem stepOnState_involutive
    (D : FixedMarginSwapProposalData (Row := Row) (Col := Col) M ι)
    (i : ι) (X : FixedMarginState M) :
    D.stepOnState i (D.stepOnState i X) = X := by
  apply Subtype.ext
  change
    swapStep (swapStep X.1 (D.r1 i) (D.r2 i) (D.c1 i) (D.c2 i))
        (D.r1 i) (D.r2 i) (D.c1 i) (D.c2 i) =
      X.1
  exact swapStep_involutive X.1 (D.r1 i) (D.r2 i) (D.c1 i) (D.c2 i)

noncomputable def kernel [Nonempty ι]
    (D : FixedMarginSwapProposalData (Row := Row) (Col := Col) M ι) :
    FiniteMarkovKernel (FixedMarginState M) := by
  classical
  exact deterministicProposalKernel (D.stepOnState)

theorem kernel_apply_eq_averageOperator [Nonempty ι]
    (D : FixedMarginSwapProposalData (Row := Row) (Col := Col) M ι)
    (f : FixedMarginState M → Rat) :
    D.kernel.apply f =
      averageOperator
        (fun i (g : FixedMarginState M → Rat) x => g (D.stepOnState i x)) f := by
  classical
  unfold kernel
  exact deterministicProposalKernel_apply_eq_averageOperator
    (Ω := FixedMarginState M) D.stepOnState f

theorem lazy_kernel_apply_eq_operatorConvexCombination_averageOperator [Nonempty ι]
    (D : FixedMarginSwapProposalData (Row := Row) (Col := Col) M ι)
    (scale : Rat) (hScaleNonneg : 0 ≤ scale) (hScaleLeOne : scale ≤ 1)
    (f : FixedMarginState M → Rat) :
    ((D.kernel).lazyFromActive scale hScaleNonneg hScaleLeOne).apply f =
      operatorConvexCombination
        (Ω := FixedMarginState M) scale
        (averageOperator
          (fun i (g : FixedMarginState M → Rat) x => g (D.stepOnState i x))) f := by
  classical
  unfold kernel
  exact
    deterministicProposalKernel_lazy_apply_eq_operatorConvexCombination_averageOperator
      (Ω := FixedMarginState M) D.stepOnState scale hScaleNonneg hScaleLeOne f

end FixedMarginSwapProposalData

theorem fixedMarginAllOrderedRectangles_stepOnState_val
    {M : FixedMarginModel Row Col}
    (i : OrderedRectangleIndex Row Col) (X : FixedMarginState M) :
    ((FixedMarginSwapProposalData.allOrderedRectangles M).stepOnState i X).1 =
      swapStep X.1 i.1.1 i.1.2 i.2.1 i.2.2 := rfl

theorem fixedMarginAllOrderedDistinctRectangles_stepOnState_val
    {M : FixedMarginModel Row Col}
    (i : OrderedDistinctRectangleIndex Row Col) (X : FixedMarginState M) :
    ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X).1 =
      swapStep X.1 i.1.1.1 i.1.1.2 i.2.1.1 i.2.1.2 := rfl

/-- The concrete fixed-margin swap kernel obtained by uniformly choosing an
ordered pair of rows and an ordered pair of columns, then applying `swapStep`.
Degenerate proposals simply stay put because `swapStep` is the identity when
the rectangle is not switchable. -/
noncomputable def fixedMarginOrderedRectangleSwapKernel
    [Nonempty Row] [Nonempty Col] (M : FixedMarginModel Row Col) :
    FiniteMarkovKernel (FixedMarginState M) :=
  (FixedMarginSwapProposalData.allOrderedRectangles M).kernel

noncomputable def fixedMarginOrderedRectangleSwapOperator
    [Nonempty Row] [Nonempty Col] (M : FixedMarginModel Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  (fixedMarginOrderedRectangleSwapKernel M).apply

/-- The fixed-margin swap kernel obtained by uniformly choosing ordered
distinct row and column pairs.  This is the proposal normalization matching
the binomial row/column-pair constants in the paper statement. -/
noncomputable def fixedMarginOrderedDistinctRectangleSwapKernel
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    FiniteMarkovKernel (FixedMarginState M) :=
  (FixedMarginSwapProposalData.allOrderedDistinctRectangles M).kernel

noncomputable def fixedMarginOrderedDistinctRectangleSwapOperator
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  (fixedMarginOrderedDistinctRectangleSwapKernel M).apply

theorem fixedMarginOrderedRectangleSwapKernel_apply_eq_averageOperator
    [Nonempty Row] [Nonempty Col] (M : FixedMarginModel Row Col)
    (f : FixedMarginState M → Rat) :
    (fixedMarginOrderedRectangleSwapKernel M).apply f =
      averageOperator
        (fun i (g : FixedMarginState M → Rat) x =>
          g ((FixedMarginSwapProposalData.allOrderedRectangles M).stepOnState i x)) f := by
  unfold fixedMarginOrderedRectangleSwapKernel
  exact
    FixedMarginSwapProposalData.kernel_apply_eq_averageOperator
      (FixedMarginSwapProposalData.allOrderedRectangles M) f

theorem fixedMarginOrderedDistinctRectangleSwapKernel_apply_eq_averageOperator
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col)
    (f : FixedMarginState M → Rat) :
    (fixedMarginOrderedDistinctRectangleSwapKernel M).apply f =
      averageOperator
        (fun i (g : FixedMarginState M → Rat) x =>
          g ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i x)) f := by
  unfold fixedMarginOrderedDistinctRectangleSwapKernel
  exact
    FixedMarginSwapProposalData.kernel_apply_eq_averageOperator
      (FixedMarginSwapProposalData.allOrderedDistinctRectangles M) f

noncomputable def fixedMarginOrderedRectangleStepOperator
    {M : FixedMarginModel Row Col}
    (i : OrderedRectangleIndex Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  fun f X => f ((FixedMarginSwapProposalData.allOrderedRectangles M).stepOnState i X)

noncomputable def fixedMarginOrderedDistinctRectangleStepOperator
    {M : FixedMarginModel Row Col}
    (i : OrderedDistinctRectangleIndex Row Col) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  fun f X =>
    f ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X)


end BinaryMatrixModel

end KTV.Johnson
