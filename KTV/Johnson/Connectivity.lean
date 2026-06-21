import KTV.Johnson.BinaryMatrix

open scoped BigOperators

namespace KTV.Johnson

section BinaryMatrixConnectivity

variable {Row Col : Type*} [Fintype Row] [DecidableEq Row]
  [Fintype Col] [DecidableEq Col]

section FixedCard

omit [Fintype Col] in
theorem exists_mem_left_not_right_of_fixedCard_ne
    {A : Finset Col} {k : Nat}
    {S T : {S : Finset Col // S ⊆ A ∧ S.card = k}}
    (hST : S ≠ T) :
    ∃ a : Col, a ∈ S.1 ∧ a ∉ T.1 := by
  classical
  by_contra h
  have hSub : S.1 ⊆ T.1 := by
    intro a haS
    by_contra haT
    exact h ⟨a, haS, haT⟩
  have hCard : S.1.card = T.1.card := by
    rw [S.2.2, T.2.2]
  have hVal : S.1 = T.1 :=
    Finset.eq_of_subset_of_card_le hSub (by omega)
  exact hST (Subtype.ext hVal)

omit [Fintype Col] in
theorem exists_mem_right_not_left_of_fixedCard_ne
    {A : Finset Col} {k : Nat}
    {S T : {S : Finset Col // S ⊆ A ∧ S.card = k}}
    (hST : S ≠ T) :
    ∃ b : Col, b ∈ T.1 ∧ b ∉ S.1 := by
  classical
  rcases exists_mem_left_not_right_of_fixedCard_ne
    (A := A) (k := k) (S := T) (T := S) (by
      intro hTS
      exact hST hTS.symm) with ⟨b, hbT, hbS⟩
  exact ⟨b, hbT, hbS⟩

end FixedCard

section GlobalHeight

noncomputable def fixedMarginHammingHeight
    {M : FixedMarginModel Row Col}
    (X Y : FixedMarginState M) : Nat :=
  ((Finset.univ : Finset (Row × Col)).filter fun rc =>
    X.1 rc.1 rc.2 ≠ Y.1 rc.1 rc.2).card

theorem fixedMarginHammingHeight_self
    {M : FixedMarginModel Row Col} (X : FixedMarginState M) :
    fixedMarginHammingHeight (M := M) X X = 0 := by
  classical
  simp [fixedMarginHammingHeight]

theorem fixedMarginHammingHeight_eq_zero_iff
    {M : FixedMarginModel Row Col} (X Y : FixedMarginState M) :
    fixedMarginHammingHeight (M := M) X Y = 0 ↔ X = Y := by
  classical
  constructor
  · intro h
    rw [fixedMarginHammingHeight] at h
    apply Subtype.ext
    funext r c
    have hnot :
        ¬ X.1 r c ≠ Y.1 r c := by
      have hmem :
          (r, c) ∉
            (Finset.univ : Finset (Row × Col)).filter fun rc =>
              X.1 rc.1 rc.2 ≠ Y.1 rc.1 rc.2 := by
        intro hmem
        have hpos :
            0 <
              ((Finset.univ : Finset (Row × Col)).filter fun rc =>
                X.1 rc.1 rc.2 ≠ Y.1 rc.1 rc.2).card :=
          Finset.card_pos.mpr ⟨(r, c), hmem⟩
        omega
      simpa using hmem
    exact Classical.not_not.mp hnot
  · intro h
    subst Y
    exact fixedMarginHammingHeight_self (M := M) X

theorem fixedMarginHammingHeight_pos_of_ne
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    0 < fixedMarginHammingHeight (M := M) X Y := by
  classical
  have hne :
      fixedMarginHammingHeight (M := M) X Y ≠ 0 := by
    intro hzero
    exact hXY ((fixedMarginHammingHeight_eq_zero_iff (M := M) X Y).mp hzero)
  omega

theorem fixedMarginHammingHeight_decreases_cons_of_nonincrease
    {M : FixedMarginModel Row Col} {X Y Z : FixedMarginState M}
    (i : OrderedDistinctRectangleIndex Row Col)
    (hZ :
      Z = (FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState
        i X)
    (hle :
      fixedMarginHammingHeight (M := M) Z Y ≤
        fixedMarginHammingHeight (M := M) X Y)
    (hTail :
      ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
        fixedMarginHammingHeight (M := M)
            (fixedMarginOrderedDistinctRectangleStepList (M := M) steps Z) Y <
          fixedMarginHammingHeight (M := M) Z Y) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  rcases hTail with ⟨tail, hlt⟩
  refine ⟨i :: tail, ?_⟩
  subst Z
  change
    fixedMarginHammingHeight (M := M)
        (fixedMarginOrderedDistinctRectangleStepList (M := M) tail
          ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X)) Y <
      fixedMarginHammingHeight (M := M) X Y
  exact lt_of_lt_of_le hlt hle

theorem fixedMarginAllOrderedDistinctRectangles_stepOnState_apply_of_row_ne
    {M : FixedMarginModel Row Col}
    (i : OrderedDistinctRectangleIndex Row Col) (X : FixedMarginState M)
    {r : Row} {c : Col}
    (hr₁ : r ≠ i.1.1.1) (hr₂ : r ≠ i.1.1.2) :
    ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X).1 r c =
      X.1 r c := by
  simpa [fixedMarginAllOrderedDistinctRectangles_stepOnState_val]
    using
      swapStep_apply_of_row_ne X.1 (r₁ := i.1.1.1) (r₂ := i.1.1.2)
        (c₁ := i.2.1.1) (c₂ := i.2.1.2) (c := c) hr₁ hr₂

theorem fixedMarginAllOrderedDistinctRectangles_stepOnState_apply_of_col_ne
    {M : FixedMarginModel Row Col}
    (i : OrderedDistinctRectangleIndex Row Col) (X : FixedMarginState M)
    {r : Row} {c : Col}
    (hc₁ : c ≠ i.2.1.1) (hc₂ : c ≠ i.2.1.2) :
    ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X).1 r c =
      X.1 r c := by
  classical
  by_cases hSwitch :
      switchableRowsCols X.1 i.1.1.1 i.1.1.2 i.2.1.1 i.2.1.2
  · simp [fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch,
      swapToggle_apply_of_col_ne X.1 hc₁ hc₂]
  · simp [fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_self_of_not_switchable X.1 hSwitch]

theorem exists_entry_ne_of_fixedMarginState_ne
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    ∃ r : Row, ∃ c : Col, X.1 r c ≠ Y.1 r c := by
  classical
  by_contra h
  apply hXY
  apply Subtype.ext
  funext r c
  by_contra hne
  exact h ⟨r, c, hne⟩

theorem exists_row_pos_neg_disagreement_of_entry_ne
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    {r : Row} {c : Col}
    (h : X.1 r c ≠ Y.1 r c) :
    ∃ cpos cneg : Col,
      X.1 r cpos = true ∧ Y.1 r cpos = false ∧
        X.1 r cneg = false ∧ Y.1 r cneg = true := by
  classical
  let SX : Finset Col :=
    (Finset.univ : Finset Col).filter fun d => X.1 r d = true
  let SY : Finset Col :=
    (Finset.univ : Finset Col).filter fun d => Y.1 r d = true
  have hCard : SX.card = SY.card := by
    change rowSum X.1 r = rowSum Y.1 r
    rw [X.2.1 r, Y.2.1 r]
  let S : {S : Finset Col // S ⊆ (Finset.univ : Finset Col) ∧ S.card = SX.card} :=
    ⟨SX, by
      constructor
      · intro d hd
        simp
      · rfl⟩
  let T : {S : Finset Col // S ⊆ (Finset.univ : Finset Col) ∧ S.card = SX.card} :=
    ⟨SY, by
      constructor
      · intro d hd
        simp
      · exact hCard.symm⟩
  cases hXc : X.1 r c <;> cases hYc : Y.1 r c
  · simp [hXc, hYc] at h
  · have hcS : c ∉ S.1 := by
      simp [S, SX, hXc]
    have hcT : c ∈ T.1 := by
      simp [T, SY, hYc]
    have hST : S ≠ T := by
      intro hEq
      exact hcS (by
        have hVal : S.1 = T.1 := congrArg Subtype.val hEq
        simpa [hVal] using hcT)
    rcases exists_mem_left_not_right_of_fixedCard_ne
        (A := (Finset.univ : Finset Col)) (k := SX.card)
        (S := S) (T := T) hST with
      ⟨cpos, hcposS, hcposT⟩
    refine ⟨cpos, c, ?_, ?_, ?_, ?_⟩
    · simpa [S, SX] using hcposS
    · by_cases hy : Y.1 r cpos
      · exact False.elim (hcposT (by simp [T, SY, hy]))
      · simp [hy]
    · exact hXc
    · exact hYc
  · have hcS : c ∈ S.1 := by
      simp [S, SX, hXc]
    have hcT : c ∉ T.1 := by
      simp [T, SY, hYc]
    have hST : S ≠ T := by
      intro hEq
      exact hcT (by
        have hVal : S.1 = T.1 := congrArg Subtype.val hEq
        simpa [← hVal] using hcS)
    rcases exists_mem_right_not_left_of_fixedCard_ne
        (A := (Finset.univ : Finset Col)) (k := SX.card)
        (S := S) (T := T) hST with
      ⟨cneg, hcnegT, hcnegS⟩
    refine ⟨c, cneg, ?_, ?_, ?_, ?_⟩
    · exact hXc
    · exact hYc
    · by_cases hx : X.1 r cneg
      · exact False.elim (hcnegS (by simp [S, SX, hx]))
      · simp [hx]
    · simpa [T, SY] using hcnegT
  · simp [hXc, hYc] at h

theorem exists_col_pos_neg_disagreement_of_entry_ne
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    {r : Row} {c : Col}
    (h : X.1 r c ≠ Y.1 r c) :
    ∃ rpos rneg : Row,
      X.1 rpos c = true ∧ Y.1 rpos c = false ∧
        X.1 rneg c = false ∧ Y.1 rneg c = true := by
  classical
  let SX : Finset Row :=
    (Finset.univ : Finset Row).filter fun s => X.1 s c = true
  let SY : Finset Row :=
    (Finset.univ : Finset Row).filter fun s => Y.1 s c = true
  have hCard : SX.card = SY.card := by
    change colSum X.1 c = colSum Y.1 c
    rw [X.2.2 c, Y.2.2 c]
  let S : {S : Finset Row // S ⊆ (Finset.univ : Finset Row) ∧ S.card = SX.card} :=
    ⟨SX, by
      constructor
      · intro s hs
        simp
      · rfl⟩
  let T : {S : Finset Row // S ⊆ (Finset.univ : Finset Row) ∧ S.card = SX.card} :=
    ⟨SY, by
      constructor
      · intro s hs
        simp
      · exact hCard.symm⟩
  cases hXr : X.1 r c <;> cases hYr : Y.1 r c
  · simp [hXr, hYr] at h
  · have hrS : r ∉ S.1 := by
      simp [S, SX, hXr]
    have hrT : r ∈ T.1 := by
      simp [T, SY, hYr]
    have hST : S ≠ T := by
      intro hEq
      exact hrS (by
        have hVal : S.1 = T.1 := congrArg Subtype.val hEq
        simpa [hVal] using hrT)
    rcases exists_mem_left_not_right_of_fixedCard_ne
        (A := (Finset.univ : Finset Row)) (k := SX.card)
        (S := S) (T := T) hST with
      ⟨rpos, hrposS, hrposT⟩
    refine ⟨rpos, r, ?_, ?_, ?_, ?_⟩
    · simpa [S, SX] using hrposS
    · by_cases hy : Y.1 rpos c
      · exact False.elim (hrposT (by simp [T, SY, hy]))
      · simp [hy]
    · exact hXr
    · exact hYr
  · have hrS : r ∈ S.1 := by
      simp [S, SX, hXr]
    have hrT : r ∉ T.1 := by
      simp [T, SY, hYr]
    have hST : S ≠ T := by
      intro hEq
      exact hrT (by
        have hVal : S.1 = T.1 := congrArg Subtype.val hEq
        simpa [← hVal] using hrS)
    rcases exists_mem_right_not_left_of_fixedCard_ne
        (A := (Finset.univ : Finset Row)) (k := SX.card)
        (S := S) (T := T) hST with
      ⟨rneg, hrnegT, hrnegS⟩
    refine ⟨r, rneg, ?_, ?_, ?_, ?_⟩
    · exact hXr
    · exact hYr
    · by_cases hx : X.1 rneg c
      · exact False.elim (hrnegS (by simp [S, SX, hx]))
      · simp [hx]
    · simpa [T, SY] using hrnegT
  · simp [hXr, hYr] at h

theorem exists_row_neg_disagreement_of_pos
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    {r : Row} {cpos : Col}
    (hXpos : X.1 r cpos = true) (hYpos : Y.1 r cpos = false) :
    ∃ cneg : Col, X.1 r cneg = false ∧ Y.1 r cneg = true := by
  have hne : X.1 r cpos ≠ Y.1 r cpos := by
    simp [hXpos, hYpos]
  rcases exists_row_pos_neg_disagreement_of_entry_ne
      (M := M) (X := X) (Y := Y) (r := r) (c := cpos) hne with
    ⟨_cpos', cneg, _hXpos', _hYpos', hXneg, hYneg⟩
  exact ⟨cneg, hXneg, hYneg⟩

theorem exists_col_pos_disagreement_of_neg
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    {rneg : Row} {c : Col}
    (hXneg : X.1 rneg c = false) (hYneg : Y.1 rneg c = true) :
    ∃ rpos : Row, X.1 rpos c = true ∧ Y.1 rpos c = false := by
  have hne : X.1 rneg c ≠ Y.1 rneg c := by
    simp [hXneg, hYneg]
  rcases exists_col_pos_neg_disagreement_of_entry_ne
      (M := M) (X := X) (Y := Y) (r := rneg) (c := c) hne with
    ⟨rpos, _rneg', hXpos, hYpos, _hXneg', _hYneg'⟩
  exact ⟨rpos, hXpos, hYpos⟩

theorem exists_alternating_two_step_of_fixedMarginState_ne
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    ∃ p : OrderedDistinctPair Row, ∃ cpos cneg : Col,
      cpos ≠ cneg ∧
        X.1 p.1.1 cpos = true ∧ Y.1 p.1.1 cpos = false ∧
        X.1 p.1.1 cneg = false ∧ Y.1 p.1.1 cneg = true ∧
        X.1 p.1.2 cneg = true ∧ Y.1 p.1.2 cneg = false := by
  classical
  rcases exists_entry_ne_of_fixedMarginState_ne (M := M) hXY with
    ⟨r, c, hrc⟩
  rcases exists_row_pos_neg_disagreement_of_entry_ne
      (M := M) (X := X) (Y := Y) (r := r) (c := c) hrc with
    ⟨cpos, cneg, hXpos, hYpos, hXneg, hYneg⟩
  have hcol : X.1 r cneg ≠ Y.1 r cneg := by
    simp [hXneg, hYneg]
  rcases exists_col_pos_neg_disagreement_of_entry_ne
      (M := M) (X := X) (Y := Y) (r := r) (c := cneg) hcol with
    ⟨rpos, _rneg, hXrpos, hYrpos, _hXrneg, _hYrneg⟩
  have hr_ne : r ≠ rpos := by
    intro hEq
    subst rpos
    simp [hXneg] at hXrpos
  have hc_ne : cpos ≠ cneg := by
    intro hEq
    subst cneg
    simp [hXpos] at hXneg
  refine ⟨⟨(r, rpos), hr_ne⟩, cpos, cneg, hc_ne, ?_⟩
  exact ⟨hXpos, hYpos, hXneg, hYneg, hXrpos, hYrpos⟩

def fixedMarginPositiveDisagreement
    {M : FixedMarginModel Row Col}
    (X Y : FixedMarginState M) : Type _ :=
  {rc : Row × Col // X.1 rc.1 rc.2 = true ∧ Y.1 rc.1 rc.2 = false}

noncomputable instance fixedMarginPositiveDisagreement_fintype
    {M : FixedMarginModel Row Col}
    (X Y : FixedMarginState M) :
    Fintype (fixedMarginPositiveDisagreement (M := M) X Y) := by
  classical
  unfold fixedMarginPositiveDisagreement
  infer_instance

noncomputable def fixedMarginPositiveDisagreement_nextNegCol
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y) : Col :=
  Classical.choose
    (exists_row_neg_disagreement_of_pos
      (M := M) (X := X) (Y := Y) (r := a.1.1) (cpos := a.1.2)
      a.2.1 a.2.2)

theorem fixedMarginPositiveDisagreement_nextNegCol_spec
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y) :
    X.1 a.1.1 (fixedMarginPositiveDisagreement_nextNegCol (M := M) a) = false ∧
      Y.1 a.1.1 (fixedMarginPositiveDisagreement_nextNegCol (M := M) a) = true :=
  Classical.choose_spec
    (exists_row_neg_disagreement_of_pos
      (M := M) (X := X) (Y := Y) (r := a.1.1) (cpos := a.1.2)
      a.2.1 a.2.2)

noncomputable def fixedMarginPositiveDisagreement_nextRow
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y) : Row :=
  Classical.choose
    (exists_col_pos_disagreement_of_neg
      (M := M) (X := X) (Y := Y) (rneg := a.1.1)
      (c := fixedMarginPositiveDisagreement_nextNegCol (M := M) a)
      (fixedMarginPositiveDisagreement_nextNegCol_spec (M := M) a).1
      (fixedMarginPositiveDisagreement_nextNegCol_spec (M := M) a).2)

theorem fixedMarginPositiveDisagreement_nextRow_spec
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y) :
    X.1 (fixedMarginPositiveDisagreement_nextRow (M := M) a)
        (fixedMarginPositiveDisagreement_nextNegCol (M := M) a) = true ∧
      Y.1 (fixedMarginPositiveDisagreement_nextRow (M := M) a)
        (fixedMarginPositiveDisagreement_nextNegCol (M := M) a) = false :=
  Classical.choose_spec
    (exists_col_pos_disagreement_of_neg
      (M := M) (X := X) (Y := Y) (rneg := a.1.1)
      (c := fixedMarginPositiveDisagreement_nextNegCol (M := M) a)
      (fixedMarginPositiveDisagreement_nextNegCol_spec (M := M) a).1
      (fixedMarginPositiveDisagreement_nextNegCol_spec (M := M) a).2)

noncomputable def fixedMarginPositiveDisagreement_next
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y) :
    fixedMarginPositiveDisagreement (M := M) X Y :=
  ⟨(fixedMarginPositiveDisagreement_nextRow (M := M) a,
      fixedMarginPositiveDisagreement_nextNegCol (M := M) a),
    fixedMarginPositiveDisagreement_nextRow_spec (M := M) a⟩

theorem fixedMarginPositiveDisagreement_next_edge
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y) :
    X.1 a.1.1 (fixedMarginPositiveDisagreement_next (M := M) a).1.2 = false ∧
      Y.1 a.1.1 (fixedMarginPositiveDisagreement_next (M := M) a).1.2 = true ∧
      X.1 (fixedMarginPositiveDisagreement_next (M := M) a).1.1
          (fixedMarginPositiveDisagreement_next (M := M) a).1.2 = true ∧
      Y.1 (fixedMarginPositiveDisagreement_next (M := M) a).1.1
          (fixedMarginPositiveDisagreement_next (M := M) a).1.2 = false := by
  exact
    ⟨(fixedMarginPositiveDisagreement_nextNegCol_spec (M := M) a).1,
      (fixedMarginPositiveDisagreement_nextNegCol_spec (M := M) a).2,
      (fixedMarginPositiveDisagreement_nextRow_spec (M := M) a).1,
      (fixedMarginPositiveDisagreement_nextRow_spec (M := M) a).2⟩

theorem fixedMarginPositiveDisagreement_next_ne
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y) :
    fixedMarginPositiveDisagreement_next (M := M) a ≠ a := by
  intro h
  have hXneg : X.1 a.1.1 (fixedMarginPositiveDisagreement_next (M := M) a).1.2 = false :=
    (fixedMarginPositiveDisagreement_next_edge (M := M) a).1
  have hXpos : X.1 a.1.1 (fixedMarginPositiveDisagreement_next (M := M) a).1.2 = true := by
    rw [h]
    exact a.2.1
  simp [hXpos] at hXneg

theorem fixedMarginPositiveDisagreement_iterate_edge
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y) (n : Nat) :
    X.1 ((fixedMarginPositiveDisagreement_next (M := M))^[n] a).1.1
        ((fixedMarginPositiveDisagreement_next (M := M))^[n + 1] a).1.2 = false ∧
      Y.1 ((fixedMarginPositiveDisagreement_next (M := M))^[n] a).1.1
        ((fixedMarginPositiveDisagreement_next (M := M))^[n + 1] a).1.2 = true ∧
      X.1 ((fixedMarginPositiveDisagreement_next (M := M))^[n + 1] a).1.1
          ((fixedMarginPositiveDisagreement_next (M := M))^[n + 1] a).1.2 = true ∧
      Y.1 ((fixedMarginPositiveDisagreement_next (M := M))^[n + 1] a).1.1
          ((fixedMarginPositiveDisagreement_next (M := M))^[n + 1] a).1.2 = false := by
  simpa [Nat.add_comm, Function.iterate_succ_apply']
    using
      fixedMarginPositiveDisagreement_next_edge
        (M := M) ((fixedMarginPositiveDisagreement_next (M := M))^[n] a)

theorem exists_fixedMarginPositiveDisagreement_iterate_repeat
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    ∃ start : fixedMarginPositiveDisagreement (M := M) X Y,
      ∃ i j : Fin (Fintype.card (fixedMarginPositiveDisagreement (M := M) X Y) + 1),
        i ≠ j ∧
          (fixedMarginPositiveDisagreement_next (M := M))^[i.1] start =
            (fixedMarginPositiveDisagreement_next (M := M))^[j.1] start := by
  classical
  rcases exists_alternating_two_step_of_fixedMarginState_ne
      (M := M) (X := X) (Y := Y) hXY with
    ⟨p, cpos, _cneg, _hc_ne, hXpos, hYpos, _hXneg, _hYneg,
      _hXrpos, _hYrpos⟩
  let start : fixedMarginPositiveDisagreement (M := M) X Y :=
    ⟨(p.1.1, cpos), hXpos, hYpos⟩
  let f :
      Fin (Fintype.card (fixedMarginPositiveDisagreement (M := M) X Y) + 1) →
        fixedMarginPositiveDisagreement (M := M) X Y :=
    fun i => (fixedMarginPositiveDisagreement_next (M := M))^[i.1] start
  have hcard :
      Fintype.card (fixedMarginPositiveDisagreement (M := M) X Y) <
        Fintype.card
          (Fin (Fintype.card (fixedMarginPositiveDisagreement (M := M) X Y) + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with
    ⟨i, j, hij, heq⟩
  exact ⟨start, i, j, hij, heq⟩

theorem exists_fixedMarginPositiveDisagreement_iterate_repeat_nat
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    ∃ start : fixedMarginPositiveDisagreement (M := M) X Y,
      ∃ m n : Nat,
        m < n ∧
          n ≤ Fintype.card (fixedMarginPositiveDisagreement (M := M) X Y) ∧
          (fixedMarginPositiveDisagreement_next (M := M))^[m] start =
            (fixedMarginPositiveDisagreement_next (M := M))^[n] start := by
  classical
  rcases exists_fixedMarginPositiveDisagreement_iterate_repeat
      (M := M) (X := X) (Y := Y) hXY with
    ⟨start, i, j, hij, heq⟩
  have hne_val : i.1 ≠ j.1 := by
    intro h
    exact hij (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · refine ⟨start, i.1, j.1, hlt, ?_, heq⟩
    omega
  · refine ⟨start, j.1, i.1, hgt, ?_, heq.symm⟩
    omega

theorem exists_fixedMarginPositiveDisagreement_alternating_cycle
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    ∃ start : fixedMarginPositiveDisagreement (M := M) X Y,
      ∃ m n : Nat,
        m < n ∧
          n ≤ Fintype.card (fixedMarginPositiveDisagreement (M := M) X Y) ∧
          (fixedMarginPositiveDisagreement_next (M := M))^[m] start =
            (fixedMarginPositiveDisagreement_next (M := M))^[n] start ∧
          ∀ t : Nat, m ≤ t → t < n →
            X.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t] start).1.1
                ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
              false ∧
            Y.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t] start).1.1
                ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
              true ∧
            X.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.1
                ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
              true ∧
            Y.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.1
                ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
              false := by
  classical
  rcases exists_fixedMarginPositiveDisagreement_iterate_repeat_nat
      (M := M) (X := X) (Y := Y) hXY with
    ⟨start, m, n, hmn, hncard, hrep⟩
  exact
    ⟨start, m, n, hmn, hncard, hrep, fun t _htm _htn =>
      fixedMarginPositiveDisagreement_iterate_edge
        (M := M) (X := X) (Y := Y) start t⟩

theorem exists_fixedMarginPositiveDisagreement_minimal_alternating_cycle
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    ∃ start : fixedMarginPositiveDisagreement (M := M) X Y,
      ∃ m n : Nat,
        m < n ∧
          n ≤ Fintype.card (fixedMarginPositiveDisagreement (M := M) X Y) ∧
          (fixedMarginPositiveDisagreement_next (M := M))^[m] start =
            (fixedMarginPositiveDisagreement_next (M := M))^[n] start ∧
          (∀ i j : Nat, m ≤ i → i < j → j < n →
            (fixedMarginPositiveDisagreement_next (M := M))^[i] start ≠
              (fixedMarginPositiveDisagreement_next (M := M))^[j] start) ∧
          ∀ t : Nat, m ≤ t → t < n →
            X.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t] start).1.1
                ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
              false ∧
            Y.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t] start).1.1
                ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
              true ∧
            X.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.1
                ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
              true ∧
            Y.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.1
                ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
              false := by
  classical
  let f :=
    fixedMarginPositiveDisagreement_next (M := M) (X := X) (Y := Y)
  let P : Nat → Prop := fun span =>
    ∃ start : fixedMarginPositiveDisagreement (M := M) X Y,
      ∃ m n : Nat,
        m < n ∧
          n ≤ Fintype.card (fixedMarginPositiveDisagreement (M := M) X Y) ∧
          n - m = span ∧
          f^[m] start = f^[n] start
  have hExistsSpan : ∃ span : Nat, P span := by
    rcases exists_fixedMarginPositiveDisagreement_iterate_repeat_nat
        (M := M) (X := X) (Y := Y) hXY with
      ⟨start, m, n, hmn, hncard, hrep⟩
    exact ⟨n - m, start, m, n, hmn, hncard, rfl, by simpa [f] using hrep⟩
  let span : Nat := Nat.find hExistsSpan
  have hSpanSpec : P span := Nat.find_spec hExistsSpan
  rcases hSpanSpec with
    ⟨start, m, n, hmn, hncard, hspan, hrep⟩
  have hNoRepeat :
      ∀ i j : Nat, m ≤ i → i < j → j < n →
        f^[i] start ≠ f^[j] start := by
    intro i j hmi hij hjn heq
    have hShortSpan : j - i < span := by
      rw [← hspan]
      omega
    have hShort : P (j - i) :=
      ⟨start, i, j, hij, by omega, rfl, heq⟩
    exact Nat.find_min hExistsSpan hShortSpan hShort
  refine ⟨start, m, n, hmn, hncard, by simpa [f] using hrep, ?_, ?_⟩
  · intro i j hmi hij hjn
    simpa [f] using hNoRepeat i j hmi hij hjn
  · intro t _htm _htn
    exact fixedMarginPositiveDisagreement_iterate_edge
      (M := M) (X := X) (Y := Y) start t

theorem finset_card_lt_of_subset_insert_erase_three
    {α : Type*} [DecidableEq α]
    {A B : Finset α} {a b c e : α}
    (hsub : B ⊆ insert e (((A.erase a).erase b).erase c))
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    B.card < A.card := by
  classical
  let R := (((A.erase a).erase b).erase c)
  have hbAerase : b ∈ A.erase a := by
    simp [hb, hab.symm]
  have hcAerase : c ∈ (A.erase a).erase b := by
    simp [hc, hac.symm, hbc.symm]
  have hRcard : R.card + 3 = A.card := by
    have h1 : R.card + 1 = ((A.erase a).erase b).card := by
      simpa [R] using Finset.card_erase_add_one hcAerase
    have h2 : ((A.erase a).erase b).card + 1 = (A.erase a).card :=
      Finset.card_erase_add_one hbAerase
    have h3 : (A.erase a).card + 1 = A.card :=
      Finset.card_erase_add_one ha
    omega
  have hBcard :
      B.card ≤ (insert e R).card := by
    exact Finset.card_le_card (by simpa [R] using hsub)
  have hInsert : (insert e R).card ≤ R.card + 1 :=
    Finset.card_insert_le e R
  omega

theorem finset_card_le_of_subset_insert_insert_erase_two
    {α : Type*} [DecidableEq α]
    {A B : Finset α} {a b e₁ e₂ : α}
    (hsub : B ⊆ insert e₁ (insert e₂ ((A.erase a).erase b)))
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    B.card ≤ A.card := by
  classical
  let R := (A.erase a).erase b
  have hbAerase : b ∈ A.erase a := by
    simp [hb, hab.symm]
  have hRcard : R.card + 2 = A.card := by
    have h1 : R.card + 1 = (A.erase a).card := by
      simpa [R] using Finset.card_erase_add_one hbAerase
    have h2 : (A.erase a).card + 1 = A.card :=
      Finset.card_erase_add_one ha
    omega
  have hBcard :
      B.card ≤ (insert e₁ (insert e₂ R)).card := by
    exact Finset.card_le_card (by simpa [R] using hsub)
  have hInsert : (insert e₁ (insert e₂ R)).card ≤ R.card + 2 := by
    have h1 := Finset.card_insert_le e₁ (insert e₂ R)
    have h2 := Finset.card_insert_le e₂ R
    omega
  omega

theorem fixedMarginHammingHeight_decreases_of_switchable_three_corner
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (c : OrderedDistinctPair Col)
    (X Y : FixedMarginState M)
    (hX11 : X.1 p.1.1 c.1.1 = true)
    (hY11 : Y.1 p.1.1 c.1.1 = false)
    (hX12 : X.1 p.1.1 c.1.2 = false)
    (hY12 : Y.1 p.1.1 c.1.2 = true)
    (hX21 : X.1 p.1.2 c.1.1 = false)
    (hX22 : X.1 p.1.2 c.1.2 = true)
    (hY22 : Y.1 p.1.2 c.1.2 = false) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  classical
  let i : OrderedDistinctRectangleIndex Row Col := (p, c)
  let Z : FixedMarginState M :=
    (FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X
  have hSwitch :
      switchableRowsCols X.1 p.1.1 p.1.2 c.1.1 c.1.2 :=
    ⟨p.2, c.2, Or.inl ⟨hX11, hX12, hX21, hX22⟩⟩
  let corner11 : Row × Col := (p.1.1, c.1.1)
  let corner12 : Row × Col := (p.1.1, c.1.2)
  let corner21 : Row × Col := (p.1.2, c.1.1)
  let corner22 : Row × Col := (p.1.2, c.1.2)
  have hZ11 : Z.1 p.1.1 c.1.1 = false := by
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX11]
  have hZ12 : Z.1 p.1.1 c.1.2 = true := by
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX12, p.2]
  have hZ21 : Z.1 p.1.2 c.1.1 = true := by
    have hp_ne : p.1.2 ≠ p.1.1 := fun h => p.2 h.symm
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX21, hp_ne, c.2]
  have hZ22 : Z.1 p.1.2 c.1.2 = false := by
    have hp_ne : p.1.2 ≠ p.1.1 := fun h => p.2 h.symm
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX22, hp_ne]
  have hZ_eq_X_of_not_corner :
      ∀ {r : Row} {d : Col},
        (r, d) ≠ corner11 →
        (r, d) ≠ corner12 →
        (r, d) ≠ corner21 →
        (r, d) ≠ corner22 →
        Z.1 r d = X.1 r d := by
    intro r d hne11 hne12 hne21 hne22
    have hnot :
        ¬ ((r = p.1.1 ∧ d = c.1.1) ∨
          (r = p.1.1 ∧ d = c.1.2) ∨
          (r = p.1.2 ∧ d = c.1.1) ∨
          (r = p.1.2 ∧ d = c.1.2)) := by
      intro hcase
      rcases hcase with hcase | hcase | hcase | hcase
      · exact hne11 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
      · exact hne12 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
      · exact hne21 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
      · exact hne22 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
    have hZ :
        Z.1 r d =
          swapToggle X.1 p.1.1 p.1.2 c.1.1 c.1.2 r d := by
      simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
        swapStep_eq_toggle_of_switchable X.1 hSwitch]
    simpa [swapToggle, hnot] using hZ
  let D : FixedMarginState M → Finset (Row × Col) :=
    fun W =>
      (Finset.univ : Finset (Row × Col)).filter fun rc =>
        W.1 rc.1 rc.2 ≠ Y.1 rc.1 rc.2
  have hcorner11 : corner11 ∈ D X := by
    refine Finset.mem_filter.mpr ⟨by simp [corner11], ?_⟩
    simp [corner11, hX11, hY11]
  have hcorner12 : corner12 ∈ D X := by
    refine Finset.mem_filter.mpr ⟨by simp [corner12], ?_⟩
    simp [corner12, hX12, hY12]
  have hcorner22 : corner22 ∈ D X := by
    refine Finset.mem_filter.mpr ⟨by simp [corner22], ?_⟩
    simp [corner22, hX22, hY22]
  have hsub :
      D Z ⊆
        insert corner21 ((((D X).erase corner11).erase corner12).erase corner22) := by
    intro rc hrc
    rcases rc with ⟨r, d⟩
    have hdiffZ : Z.1 r d ≠ Y.1 r d :=
      (Finset.mem_filter.mp hrc).2
    by_cases hne21 : (r, d) = corner21
    · simp [hne21]
    · have hne11 : (r, d) ≠ corner11 := by
        intro hEq
        have hr : r = p.1.1 := by
          simpa [corner11] using congrArg Prod.fst hEq
        have hd : d = c.1.1 := by
          simpa [corner11] using congrArg Prod.snd hEq
        exact hdiffZ (by rw [hr, hd, hZ11, hY11])
      have hne12 : (r, d) ≠ corner12 := by
        intro hEq
        have hr : r = p.1.1 := by
          simpa [corner12] using congrArg Prod.fst hEq
        have hd : d = c.1.2 := by
          simpa [corner12] using congrArg Prod.snd hEq
        exact hdiffZ (by rw [hr, hd, hZ12, hY12])
      have hne22 : (r, d) ≠ corner22 := by
        intro hEq
        have hr : r = p.1.2 := by
          simpa [corner22] using congrArg Prod.fst hEq
        have hd : d = c.1.2 := by
          simpa [corner22] using congrArg Prod.snd hEq
        exact hdiffZ (by rw [hr, hd, hZ22, hY22])
      have hDX : (r, d) ∈ D X := by
        refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
        have hZeq :
            Z.1 r d = X.1 r d :=
          hZ_eq_X_of_not_corner hne11 hne12 hne21 hne22
        intro hXY
        exact hdiffZ (hZeq.trans hXY)
      simpa [hne21, hne11, hne12, hne22] using hDX
  have h11_ne_12 : corner11 ≠ corner12 := by
    intro hEq
    exact c.2 (by
      simpa [corner11, corner12] using congrArg Prod.snd hEq)
  have h11_ne_22 : corner11 ≠ corner22 := by
    intro hEq
    exact p.2 (by
      simpa [corner11, corner22] using congrArg Prod.fst hEq)
  have h12_ne_22 : corner12 ≠ corner22 := by
    intro hEq
    exact p.2 (by
      simpa [corner12, corner22] using congrArg Prod.fst hEq)
  have hcard :
      (D Z).card < (D X).card :=
    finset_card_lt_of_subset_insert_erase_three
      (A := D X) (B := D Z)
      (a := corner11) (b := corner12) (c := corner22) (e := corner21)
      hsub hcorner11 hcorner12 hcorner22
      h11_ne_12 h11_ne_22 h12_ne_22
  refine ⟨[i], ?_⟩
  simpa [fixedMarginOrderedDistinctRectangleStepList, fixedMarginHammingHeight,
    D, Z, i] using hcard

theorem fixedMarginHammingHeight_nonincreases_of_switchable_two_fixed_corners
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (c : OrderedDistinctPair Col)
    (X Y : FixedMarginState M)
    (hX11 : X.1 p.1.1 c.1.1 = true)
    (hX12 : X.1 p.1.1 c.1.2 = false)
    (hY12 : Y.1 p.1.1 c.1.2 = true)
    (hX21 : X.1 p.1.2 c.1.1 = false)
    (hX22 : X.1 p.1.2 c.1.2 = true)
    (hY22 : Y.1 p.1.2 c.1.2 = false) :
    fixedMarginHammingHeight (M := M)
        ((FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState
          (p, c) X) Y ≤
      fixedMarginHammingHeight (M := M) X Y := by
  classical
  let i : OrderedDistinctRectangleIndex Row Col := (p, c)
  let Z : FixedMarginState M :=
    (FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X
  have hSwitch :
      switchableRowsCols X.1 p.1.1 p.1.2 c.1.1 c.1.2 :=
    ⟨p.2, c.2, Or.inl ⟨hX11, hX12, hX21, hX22⟩⟩
  let corner11 : Row × Col := (p.1.1, c.1.1)
  let corner12 : Row × Col := (p.1.1, c.1.2)
  let corner21 : Row × Col := (p.1.2, c.1.1)
  let corner22 : Row × Col := (p.1.2, c.1.2)
  have hZ12 : Z.1 p.1.1 c.1.2 = true := by
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX12, p.2]
  have hZ22 : Z.1 p.1.2 c.1.2 = false := by
    have hp_ne : p.1.2 ≠ p.1.1 := fun h => p.2 h.symm
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX22, hp_ne]
  have hZ_eq_X_of_not_corner :
      ∀ {r : Row} {d : Col},
        (r, d) ≠ corner11 →
        (r, d) ≠ corner12 →
        (r, d) ≠ corner21 →
        (r, d) ≠ corner22 →
        Z.1 r d = X.1 r d := by
    intro r d hne11 hne12 hne21 hne22
    have hnot :
        ¬ ((r = p.1.1 ∧ d = c.1.1) ∨
          (r = p.1.1 ∧ d = c.1.2) ∨
          (r = p.1.2 ∧ d = c.1.1) ∨
          (r = p.1.2 ∧ d = c.1.2)) := by
      intro hcase
      rcases hcase with hcase | hcase | hcase | hcase
      · exact hne11 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
      · exact hne12 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
      · exact hne21 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
      · exact hne22 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
    have hZ :
        Z.1 r d =
          swapToggle X.1 p.1.1 p.1.2 c.1.1 c.1.2 r d := by
      simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
        swapStep_eq_toggle_of_switchable X.1 hSwitch]
    simpa [swapToggle, hnot] using hZ
  let D : FixedMarginState M → Finset (Row × Col) :=
    fun W =>
      (Finset.univ : Finset (Row × Col)).filter fun rc =>
        W.1 rc.1 rc.2 ≠ Y.1 rc.1 rc.2
  have hcorner12 : corner12 ∈ D X := by
    refine Finset.mem_filter.mpr ⟨by simp [corner12], ?_⟩
    simp [corner12, hX12, hY12]
  have hcorner22 : corner22 ∈ D X := by
    refine Finset.mem_filter.mpr ⟨by simp [corner22], ?_⟩
    simp [corner22, hX22, hY22]
  have hsub :
      D Z ⊆
        insert corner11 (insert corner21 (((D X).erase corner12).erase corner22)) := by
    intro rc hrc
    rcases rc with ⟨r, d⟩
    have hdiffZ : Z.1 r d ≠ Y.1 r d :=
      (Finset.mem_filter.mp hrc).2
    by_cases hne11 : (r, d) = corner11
    · simp [hne11]
    · by_cases hne21 : (r, d) = corner21
      · simp [hne21]
      · have hne12 : (r, d) ≠ corner12 := by
          intro hEq
          have hr : r = p.1.1 := by
            simpa [corner12] using congrArg Prod.fst hEq
          have hd : d = c.1.2 := by
            simpa [corner12] using congrArg Prod.snd hEq
          exact hdiffZ (by rw [hr, hd, hZ12, hY12])
        have hne22 : (r, d) ≠ corner22 := by
          intro hEq
          have hr : r = p.1.2 := by
            simpa [corner22] using congrArg Prod.fst hEq
          have hd : d = c.1.2 := by
            simpa [corner22] using congrArg Prod.snd hEq
          exact hdiffZ (by rw [hr, hd, hZ22, hY22])
        have hDX : (r, d) ∈ D X := by
          refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
          have hZeq :
              Z.1 r d = X.1 r d :=
            hZ_eq_X_of_not_corner hne11 hne12 hne21 hne22
          intro hXY
          exact hdiffZ (hZeq.trans hXY)
        simpa [hne11, hne21, hne12, hne22] using hDX
  have h12_ne_22 : corner12 ≠ corner22 := by
    intro hEq
    exact p.2 (by
      simpa [corner12, corner22] using congrArg Prod.fst hEq)
  have hcard :
      (D Z).card ≤ (D X).card :=
    finset_card_le_of_subset_insert_insert_erase_two
      (A := D X) (B := D Z)
      (a := corner12) (b := corner22)
      (e₁ := corner11) (e₂ := corner21)
      hsub hcorner12 hcorner22 h12_ne_22
  simpa [fixedMarginHammingHeight, D, Z, i] using hcard

theorem fixedMarginHammingHeight_decreases_of_switchable_three_corner'
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (c : OrderedDistinctPair Col)
    (X Y : FixedMarginState M)
    (hX11 : X.1 p.1.1 c.1.1 = true)
    (hY11 : Y.1 p.1.1 c.1.1 = false)
    (hX12 : X.1 p.1.1 c.1.2 = false)
    (hY12 : Y.1 p.1.1 c.1.2 = true)
    (hX21 : X.1 p.1.2 c.1.1 = false)
    (hY21 : Y.1 p.1.2 c.1.1 = true)
    (hX22 : X.1 p.1.2 c.1.2 = true) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  classical
  let i : OrderedDistinctRectangleIndex Row Col := (p, c)
  let Z : FixedMarginState M :=
    (FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState i X
  have hSwitch :
      switchableRowsCols X.1 p.1.1 p.1.2 c.1.1 c.1.2 :=
    ⟨p.2, c.2, Or.inl ⟨hX11, hX12, hX21, hX22⟩⟩
  let corner11 : Row × Col := (p.1.1, c.1.1)
  let corner12 : Row × Col := (p.1.1, c.1.2)
  let corner21 : Row × Col := (p.1.2, c.1.1)
  let corner22 : Row × Col := (p.1.2, c.1.2)
  have hZ11 : Z.1 p.1.1 c.1.1 = false := by
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX11]
  have hZ12 : Z.1 p.1.1 c.1.2 = true := by
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX12, p.2]
  have hZ21 : Z.1 p.1.2 c.1.1 = true := by
    have hp_ne : p.1.2 ≠ p.1.1 := fun h => p.2 h.symm
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX21, hp_ne, c.2]
  have hZ22 : Z.1 p.1.2 c.1.2 = false := by
    have hp_ne : p.1.2 ≠ p.1.1 := fun h => p.2 h.symm
    simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
      swapStep_eq_toggle_of_switchable X.1 hSwitch, swapToggle, boolFlip,
      hX22, hp_ne]
  have hZ_eq_X_of_not_corner :
      ∀ {r : Row} {d : Col},
        (r, d) ≠ corner11 →
        (r, d) ≠ corner12 →
        (r, d) ≠ corner21 →
        (r, d) ≠ corner22 →
        Z.1 r d = X.1 r d := by
    intro r d hne11 hne12 hne21 hne22
    have hnot :
        ¬ ((r = p.1.1 ∧ d = c.1.1) ∨
          (r = p.1.1 ∧ d = c.1.2) ∨
          (r = p.1.2 ∧ d = c.1.1) ∨
          (r = p.1.2 ∧ d = c.1.2)) := by
      intro hcase
      rcases hcase with hcase | hcase | hcase | hcase
      · exact hne11 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
      · exact hne12 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
      · exact hne21 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
      · exact hne22 (by
          rcases hcase with ⟨hr, hd⟩
          subst r
          subst d
          rfl)
    have hZ :
        Z.1 r d =
          swapToggle X.1 p.1.1 p.1.2 c.1.1 c.1.2 r d := by
      simp [Z, i, fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
        swapStep_eq_toggle_of_switchable X.1 hSwitch]
    simpa [swapToggle, hnot] using hZ
  let D : FixedMarginState M → Finset (Row × Col) :=
    fun W =>
      (Finset.univ : Finset (Row × Col)).filter fun rc =>
        W.1 rc.1 rc.2 ≠ Y.1 rc.1 rc.2
  have hcorner11 : corner11 ∈ D X := by
    refine Finset.mem_filter.mpr ⟨by simp [corner11], ?_⟩
    simp [corner11, hX11, hY11]
  have hcorner12 : corner12 ∈ D X := by
    refine Finset.mem_filter.mpr ⟨by simp [corner12], ?_⟩
    simp [corner12, hX12, hY12]
  have hcorner21 : corner21 ∈ D X := by
    refine Finset.mem_filter.mpr ⟨by simp [corner21], ?_⟩
    simp [corner21, hX21, hY21]
  have hsub :
      D Z ⊆
        insert corner22 ((((D X).erase corner11).erase corner12).erase corner21) := by
    intro rc hrc
    rcases rc with ⟨r, d⟩
    have hdiffZ : Z.1 r d ≠ Y.1 r d :=
      (Finset.mem_filter.mp hrc).2
    by_cases hne22 : (r, d) = corner22
    · simp [hne22]
    · have hne11 : (r, d) ≠ corner11 := by
        intro hEq
        have hr : r = p.1.1 := by
          simpa [corner11] using congrArg Prod.fst hEq
        have hd : d = c.1.1 := by
          simpa [corner11] using congrArg Prod.snd hEq
        exact hdiffZ (by rw [hr, hd, hZ11, hY11])
      have hne12 : (r, d) ≠ corner12 := by
        intro hEq
        have hr : r = p.1.1 := by
          simpa [corner12] using congrArg Prod.fst hEq
        have hd : d = c.1.2 := by
          simpa [corner12] using congrArg Prod.snd hEq
        exact hdiffZ (by rw [hr, hd, hZ12, hY12])
      have hne21 : (r, d) ≠ corner21 := by
        intro hEq
        have hr : r = p.1.2 := by
          simpa [corner21] using congrArg Prod.fst hEq
        have hd : d = c.1.1 := by
          simpa [corner21] using congrArg Prod.snd hEq
        exact hdiffZ (by rw [hr, hd, hZ21, hY21])
      have hDX : (r, d) ∈ D X := by
        refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
        have hZeq :
            Z.1 r d = X.1 r d :=
          hZ_eq_X_of_not_corner hne11 hne12 hne21 hne22
        intro hXY
        exact hdiffZ (hZeq.trans hXY)
      simpa [hne22, hne11, hne12, hne21] using hDX
  have h11_ne_12 : corner11 ≠ corner12 := by
    intro hEq
    exact c.2 (by
      simpa [corner11, corner12] using congrArg Prod.snd hEq)
  have h11_ne_21 : corner11 ≠ corner21 := by
    intro hEq
    exact p.2 (by
      simpa [corner11, corner21] using congrArg Prod.fst hEq)
  have h12_ne_21 : corner12 ≠ corner21 := by
    intro hEq
    exact p.2 (by
      simpa [corner12, corner21] using congrArg Prod.fst hEq)
  have hcard :
      (D Z).card < (D X).card :=
    finset_card_lt_of_subset_insert_erase_three
      (A := D X) (B := D Z)
      (a := corner11) (b := corner12) (c := corner21) (e := corner22)
      hsub hcorner11 hcorner12 hcorner21
      h11_ne_12 h11_ne_21 h12_ne_21
  refine ⟨[i], ?_⟩
  simpa [fixedMarginOrderedDistinctRectangleStepList, fixedMarginHammingHeight,
    D, Z, i] using hcard

theorem fixedMarginHammingHeight_decreases_of_simple_pivot_path
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (r : Nat → Row) (c : Nat → Col) {j : Nat}
    (hj : 1 ≤ j)
    (hRowDistinct :
      ∀ a b : Nat, a ≤ j → b ≤ j → a ≠ b → r a ≠ r b)
    (hColDistinct :
      ∀ a b : Nat, a ≤ j → b ≤ j → a ≠ b → c a ≠ c b)
    (hRedX : ∀ i : Nat, i ≤ j → X.1 (r i) (c i) = true)
    (hRedY : ∀ i : Nat, i ≤ j → Y.1 (r i) (c i) = false)
    (hBlueX : ∀ i : Nat, i < j → X.1 (r i) (c (i + 1)) = false)
    (hBlueY : ∀ i : Nat, i < j → Y.1 (r i) (c (i + 1)) = true)
    (hPivotTrue :
      ∀ i : Nat, 1 ≤ i → i < j → X.1 (r i) (c 0) = true)
    (hPivotFalse : X.1 (r j) (c 0) = false) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  classical
  induction j using Nat.strong_induction_on generalizing X with
  | h j ih =>
    by_cases hj_one : j = 1
    · subst j
      have hrow : r 0 ≠ r 1 :=
        hRowDistinct 0 1 (by omega) (by omega) (by omega)
      have hcol : c 0 ≠ c 1 :=
        hColDistinct 0 1 (by omega) (by omega) (by omega)
      let p : OrderedDistinctPair Row := ⟨(r 0, r 1), hrow⟩
      let cp : OrderedDistinctPair Col := ⟨(c 0, c 1), hcol⟩
      exact
        fixedMarginHammingHeight_decreases_of_switchable_three_corner
          (M := M) p cp X Y
          (by simpa [p, cp] using hRedX 0 (by omega))
          (by simpa [p, cp] using hRedY 0 (by omega))
          (by simpa [p, cp] using hBlueX 0 (by omega))
          (by simpa [p, cp] using hBlueY 0 (by omega))
          (by simpa [p, cp] using hPivotFalse)
          (by simpa [p, cp] using hRedX 1 (by omega))
          (by simpa [p, cp] using hRedY 1 (by omega))
    · have hj_ge_two : 2 ≤ j := by omega
      let jm : Nat := j - 1
      have hjm_lt : jm < j := by
        dsimp [jm]
        omega
      have hjm_pos : 1 ≤ jm := by
        dsimp [jm]
        omega
      have hjm_le : jm ≤ j := by
        dsimp [jm]
        omega
      have hjm_succ : jm + 1 = j := by
        dsimp [jm]
        omega
      have hrow_tail : r jm ≠ r j :=
        hRowDistinct jm j hjm_le (by omega) (by omega)
      have hcol_tail : c 0 ≠ c j :=
        hColDistinct 0 j (by omega) (by omega) (by omega)
      let p : OrderedDistinctPair Row := ⟨(r jm, r j), hrow_tail⟩
      let cp : OrderedDistinctPair Col := ⟨(c 0, c j), hcol_tail⟩
      let stepIdx : OrderedDistinctRectangleIndex Row Col := (p, cp)
      let W : FixedMarginState M :=
        (FixedMarginSwapProposalData.allOrderedDistinctRectangles M).stepOnState
          stepIdx X
      have hTailBlueX : X.1 (r jm) (c j) = false := by
        simpa [jm, hjm_succ] using hBlueX jm hjm_lt
      have hTailBlueY : Y.1 (r jm) (c j) = true := by
        simpa [jm, hjm_succ] using hBlueY jm hjm_lt
      have hTailPivotTrue : X.1 (r jm) (c 0) = true :=
        hPivotTrue jm hjm_pos hjm_lt
      have hTailRedX : X.1 (r j) (c j) = true :=
        hRedX j (by omega)
      have hTailRedY : Y.1 (r j) (c j) = false :=
        hRedY j (by omega)
      have hle :
          fixedMarginHammingHeight (M := M) W Y ≤
            fixedMarginHammingHeight (M := M) X Y := by
        have hGeneric :=
          fixedMarginHammingHeight_nonincreases_of_switchable_two_fixed_corners
            (M := M) p cp X Y
            (by simpa [p, cp] using hTailPivotTrue)
            (by simpa [p, cp] using hTailBlueX)
            (by simpa [p, cp] using hTailBlueY)
            (by simpa [p, cp] using hPivotFalse)
            (by simpa [p, cp] using hTailRedX)
            (by simpa [p, cp] using hTailRedY)
        simpa [W, stepIdx, p, cp] using hGeneric
      have hSwitchTail :
          switchableRowsCols X.1 (r jm) (r j) (c 0) (c j) :=
        ⟨hrow_tail, hcol_tail,
          Or.inl ⟨hTailPivotTrue, hTailBlueX, hPivotFalse, hTailRedX⟩⟩
      have hW_pivotFalse : W.1 (r jm) (c 0) = false := by
        simp [W, stepIdx, p, cp,
          fixedMarginAllOrderedDistinctRectangles_stepOnState_val,
          swapStep_eq_toggle_of_switchable X.1 hSwitchTail,
          swapToggle, boolFlip, hTailPivotTrue]
      have hRowDistinct' :
          ∀ a b : Nat, a ≤ jm → b ≤ jm → a ≠ b → r a ≠ r b := by
        intro a b ha hb hab
        exact hRowDistinct a b (by omega) (by omega) hab
      have hColDistinct' :
          ∀ a b : Nat, a ≤ jm → b ≤ jm → a ≠ b → c a ≠ c b := by
        intro a b ha hb hab
        exact hColDistinct a b (by omega) (by omega) hab
      have hRedX' : ∀ i : Nat, i ≤ jm → W.1 (r i) (c i) = true := by
        intro i hi
        by_cases hijm : i = jm
        · have hc0 : c i ≠ c 0 := by
            subst i
            exact (hColDistinct 0 jm (by omega) (by omega) (by omega)).symm
          have hcj : c i ≠ c j := by
            subst i
            exact hColDistinct jm j (by omega) (by omega) (by omega)
          have hEq :=
            fixedMarginAllOrderedDistinctRectangles_stepOnState_apply_of_col_ne
              (M := M) stepIdx X (r := r i) (c := c i) hc0 hcj
          exact hEq.trans (hRedX i (by omega))
        · have hrjm : r i ≠ r jm :=
            hRowDistinct i jm (by omega) (by omega) (by omega)
          have hrj : r i ≠ r j :=
            hRowDistinct i j (by omega) (by omega) (by omega)
          have hEq :=
            fixedMarginAllOrderedDistinctRectangles_stepOnState_apply_of_row_ne
              (M := M) stepIdx X (r := r i) (c := c i) hrjm hrj
          exact hEq.trans (hRedX i (by omega))
      have hRedY' : ∀ i : Nat, i ≤ jm → Y.1 (r i) (c i) = false := by
        intro i hi
        exact hRedY i (by omega)
      have hBlueX' : ∀ i : Nat, i < jm → W.1 (r i) (c (i + 1)) = false := by
        intro i hi
        have hrjm : r i ≠ r jm :=
          hRowDistinct i jm (by omega) (by omega) (by omega)
        have hrj : r i ≠ r j :=
          hRowDistinct i j (by omega) (by omega) (by omega)
        have hEq :=
          fixedMarginAllOrderedDistinctRectangles_stepOnState_apply_of_row_ne
            (M := M) stepIdx X (r := r i) (c := c (i + 1)) hrjm hrj
        exact hEq.trans (hBlueX i (by omega))
      have hBlueY' : ∀ i : Nat, i < jm → Y.1 (r i) (c (i + 1)) = true := by
        intro i hi
        exact hBlueY i (by omega)
      have hPivotTrue' :
          ∀ i : Nat, 1 ≤ i → i < jm → W.1 (r i) (c 0) = true := by
        intro i hione hijm_lt
        have hrjm : r i ≠ r jm :=
          hRowDistinct i jm (by omega) (by omega) (by omega)
        have hrj : r i ≠ r j :=
          hRowDistinct i j (by omega) (by omega) (by omega)
        have hEq :=
          fixedMarginAllOrderedDistinctRectangles_stepOnState_apply_of_row_ne
            (M := M) stepIdx X (r := r i) (c := c 0) hrjm hrj
        exact hEq.trans (hPivotTrue i hione (by omega))
      rcases ih jm hjm_lt (X := W) hjm_pos hRowDistinct' hColDistinct'
          hRedX' hRedY' hBlueX' hBlueY' hPivotTrue' hW_pivotFalse with
        ⟨tail, htail⟩
      exact
        fixedMarginHammingHeight_decreases_cons_of_nonincrease
          (M := M) (X := X) (Y := Y) (Z := W) stepIdx rfl hle
          ⟨tail, htail⟩

def FixedMarginAlternatingClosedWalkLength
    (M : FixedMarginModel Row Col) (X Y : FixedMarginState M) (L : Nat) : Prop :=
  ∃ r : Nat → Row, ∃ c : Nat → Col,
    2 ≤ L ∧
      (∀ i : Nat, i < L →
        X.1 (r i) (c i) = true ∧ Y.1 (r i) (c i) = false) ∧
      (∀ i : Nat, i + 1 < L →
        X.1 (r i) (c (i + 1)) = false ∧
          Y.1 (r i) (c (i + 1)) = true) ∧
      X.1 (r (L - 1)) (c 0) = false ∧
        Y.1 (r (L - 1)) (c 0) = true

theorem fixedMarginAlternatingClosedWalkLength_of_col_repeat'
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    {L a b : Nat}
    {r : Nat → Row} {c : Nat → Col}
    (_hlen : 2 ≤ L)
    (hRed : ∀ i : Nat, i < L →
      X.1 (r i) (c i) = true ∧ Y.1 (r i) (c i) = false)
    (hBlue : ∀ i : Nat, i + 1 < L →
      X.1 (r i) (c (i + 1)) = false ∧
        Y.1 (r i) (c (i + 1)) = true)
    (_hClosing :
      X.1 (r (L - 1)) (c 0) = false ∧
        Y.1 (r (L - 1)) (c 0) = true)
    (hab : a < b) (hbL : b < L) (hcol : c a = c b) :
    FixedMarginAlternatingClosedWalkLength M X Y (b - a) := by
  classical
  let L' := b - a
  let r' : Nat → Row := fun i => r (a + i)
  let c' : Nat → Col := fun i => c (a + i)
  have hnot_adj : b ≠ a + 1 := by
    intro hb
    have hred := (hRed a (by omega)).1
    have hblue := (hBlue a (by omega)).1
    have hc : c (a + 1) = c a := by
      calc
        c (a + 1) = c b := by rw [hb]
        _ = c a := hcol.symm
    rw [hc, hred] at hblue
    contradiction
  have hlen' : 2 ≤ L' := by
    change 2 ≤ b - a
    omega
  refine ⟨r', c', hlen', ?_, ?_, ?_⟩
  · intro i hi
    have hidx : a + i < L := by
      change i < b - a at hi
      omega
    simpa [r', c'] using hRed (a + i) hidx
  · intro i hi
    have hidx : a + i + 1 < L := by
      change i + 1 < b - a at hi
      omega
    have hnext : a + (i + 1) = a + i + 1 := by omega
    simpa [r', c', hnext] using hBlue (a + i) hidx
  · have hbpos : 0 < b := by omega
    have hidx : b - 1 + 1 < L := by omega
    have hpred : b - 1 + 1 = b := by omega
    have hlast : a + (L' - 1) = b - 1 := by
      dsimp [L']
      omega
    have hblue := hBlue (b - 1) hidx
    constructor
    · simpa [r', c', L', hlast, hpred, hcol] using hblue.1
    · simpa [r', c', L', hlast, hpred, hcol] using hblue.2

theorem fixedMarginAlternatingClosedWalkLength_of_row_repeat'
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    {L a b : Nat}
    {r : Nat → Row} {c : Nat → Col}
    (_hlen : 2 ≤ L)
    (hRed : ∀ i : Nat, i < L →
      X.1 (r i) (c i) = true ∧ Y.1 (r i) (c i) = false)
    (hBlue : ∀ i : Nat, i + 1 < L →
      X.1 (r i) (c (i + 1)) = false ∧
        Y.1 (r i) (c (i + 1)) = true)
    (_hClosing :
      X.1 (r (L - 1)) (c 0) = false ∧
        Y.1 (r (L - 1)) (c 0) = true)
    (hab : a < b) (hbL : b < L) (hrow : r a = r b) :
    FixedMarginAlternatingClosedWalkLength M X Y (b - a) := by
  classical
  let L' := b - a
  let r' : Nat → Row := fun i => r (a + 1 + i)
  let c' : Nat → Col := fun i => c (a + 1 + i)
  have hnot_adj : b ≠ a + 1 := by
    intro hb
    have hred := (hRed b hbL).1
    have hblue := (hBlue a (by omega)).1
    have hr : r b = r a := hrow.symm
    have hc : c b = c (a + 1) := by rw [hb]
    have hred' : X.1 (r a) (c (a + 1)) = true := by
      simpa [hr, hc] using hred
    rw [hred'] at hblue
    contradiction
  have hlen' : 2 ≤ L' := by
    change 2 ≤ b - a
    omega
  refine ⟨r', c', hlen', ?_, ?_, ?_⟩
  · intro i hi
    have hidx : a + 1 + i < L := by
      change i < b - a at hi
      omega
    simpa [r', c'] using hRed (a + 1 + i) hidx
  · intro i hi
    have hidx : a + 1 + i + 1 < L := by
      change i + 1 < b - a at hi
      omega
    have hnext : a + 1 + (i + 1) = a + 1 + i + 1 := by omega
    simpa [r', c', hnext] using hBlue (a + 1 + i) hidx
  · have hidx : a + 1 < L := by omega
    have hlast : a + 1 + (L' - 1) = b := by
      dsimp [L']
      omega
    have hblue := hBlue a hidx
    constructor
    · simpa [r', c', L', hlast, hrow] using hblue.1
    · simpa [r', c', L', hlast, hrow] using hblue.2

theorem exists_simple_fixedMarginAlternatingClosedWalk
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hExists : ∃ L : Nat, FixedMarginAlternatingClosedWalkLength M X Y L) :
    ∃ L : Nat, ∃ r : Nat → Row, ∃ c : Nat → Col,
      2 ≤ L ∧
        (∀ i : Nat, i < L →
          X.1 (r i) (c i) = true ∧ Y.1 (r i) (c i) = false) ∧
        (∀ i : Nat, i + 1 < L →
          X.1 (r i) (c (i + 1)) = false ∧
            Y.1 (r i) (c (i + 1)) = true) ∧
        (X.1 (r (L - 1)) (c 0) = false ∧
          Y.1 (r (L - 1)) (c 0) = true) ∧
        (∀ a b : Nat, a < b → b < L → r a ≠ r b) ∧
        (∀ a b : Nat, a < b → b < L → c a ≠ c b) := by
  classical
  let L : Nat := Nat.find hExists
  have hWalk : FixedMarginAlternatingClosedWalkLength M X Y L :=
    Nat.find_spec hExists
  rcases hWalk with ⟨r, c, hlen, hRed, hBlue, hClosing⟩
  have hRowDistinct : ∀ a b : Nat, a < b → b < L → r a ≠ r b := by
    intro a b hab hbL hrow
    have hShort :
        FixedMarginAlternatingClosedWalkLength M X Y (b - a) :=
      fixedMarginAlternatingClosedWalkLength_of_row_repeat'
        (M := M) (X := X) (Y := Y)
        hlen hRed hBlue hClosing hab hbL hrow
    have hlt : b - a < L := by
      omega
    exact Nat.find_min hExists hlt hShort
  have hColDistinct : ∀ a b : Nat, a < b → b < L → c a ≠ c b := by
    intro a b hab hbL hcol
    have hShort :
        FixedMarginAlternatingClosedWalkLength M X Y (b - a) :=
      fixedMarginAlternatingClosedWalkLength_of_col_repeat'
        (M := M) (X := X) (Y := Y)
        hlen hRed hBlue hClosing hab hbL hcol
    have hlt : b - a < L := by
      omega
    exact Nat.find_min hExists hlt hShort
  exact ⟨L, r, c, hlen, hRed, hBlue, hClosing, hRowDistinct, hColDistinct⟩

theorem fixedMarginHammingHeight_decreases_of_simple_alternatingClosedWalk
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    {L : Nat} {r : Nat → Row} {c : Nat → Col}
    (hlen : 2 ≤ L)
    (hRed : ∀ i : Nat, i < L →
      X.1 (r i) (c i) = true ∧ Y.1 (r i) (c i) = false)
    (hBlue : ∀ i : Nat, i + 1 < L →
      X.1 (r i) (c (i + 1)) = false ∧
        Y.1 (r i) (c (i + 1)) = true)
    (hClosing :
      X.1 (r (L - 1)) (c 0) = false ∧
        Y.1 (r (L - 1)) (c 0) = true)
    (hRowDistinct : ∀ a b : Nat, a < b → b < L → r a ≠ r b)
    (hColDistinct : ∀ a b : Nat, a < b → b < L → c a ≠ c b) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  classical
  let P : Nat → Prop := fun j =>
    1 ≤ j ∧ j < L ∧ X.1 (r j) (c 0) = false
  have hExistsP : ∃ j : Nat, P j := by
    refine ⟨L - 1, ?_⟩
    refine ⟨by omega, by omega, ?_⟩
    exact hClosing.1
  let j : Nat := Nat.find hExistsP
  have hjSpec : P j := Nat.find_spec hExistsP
  have hjpos : 1 ≤ j := hjSpec.1
  have hjL : j < L := hjSpec.2.1
  have hPivotFalse : X.1 (r j) (c 0) = false := hjSpec.2.2
  have hPivotTrue :
      ∀ i : Nat, 1 ≤ i → i < j → X.1 (r i) (c 0) = true := by
    intro i hi hij
    have hnotP : ¬ P i := Nat.find_min hExistsP hij
    cases hval : X.1 (r i) (c 0)
    · exact False.elim (hnotP ⟨hi, lt_trans hij hjL, hval⟩)
    · rfl
  have hRowDistinctPrefix :
      ∀ a b : Nat, a ≤ j → b ≤ j → a ≠ b → r a ≠ r b := by
    intro a b ha hb hab
    have haL : a < L := lt_of_le_of_lt ha hjL
    have hbL : b < L := lt_of_le_of_lt hb hjL
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact hRowDistinct a b hlt hbL
    · intro hr
      exact hRowDistinct b a hgt haL hr.symm
  have hColDistinctPrefix :
      ∀ a b : Nat, a ≤ j → b ≤ j → a ≠ b → c a ≠ c b := by
    intro a b ha hb hab
    have haL : a < L := lt_of_le_of_lt ha hjL
    have hbL : b < L := lt_of_le_of_lt hb hjL
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact hColDistinct a b hlt hbL
    · intro hc
      exact hColDistinct b a hgt haL hc.symm
  exact
    fixedMarginHammingHeight_decreases_of_simple_pivot_path
      (M := M) (X := X) (Y := Y) r c hjpos
      hRowDistinctPrefix hColDistinctPrefix
      (fun i hi => (hRed i (lt_of_le_of_lt hi hjL)).1)
      (fun i hi => (hRed i (lt_of_le_of_lt hi hjL)).2)
      (fun i hi => (hBlue i (by omega)).1)
      (fun i hi => (hBlue i (by omega)).2)
      hPivotTrue hPivotFalse

theorem fixedMarginHammingHeight_decreases_of_alternatingClosedWalk
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hExists : ∃ L : Nat, FixedMarginAlternatingClosedWalkLength M X Y L) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  rcases exists_simple_fixedMarginAlternatingClosedWalk
      (M := M) (X := X) (Y := Y) hExists with
    ⟨L, r, c, hlen, hRed, hBlue, hClosing, hRowDistinct, hColDistinct⟩
  exact
    fixedMarginHammingHeight_decreases_of_simple_alternatingClosedWalk
      (M := M) (X := X) (Y := Y)
      hlen hRed hBlue hClosing hRowDistinct hColDistinct

theorem fixedMarginAlternatingClosedWalkLength_of_positiveDisagreement_cycle
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (start : fixedMarginPositiveDisagreement (M := M) X Y)
    {m n : Nat}
    (hmn : m < n)
    (hlen : 2 ≤ n - m)
    (hcycle :
      (fixedMarginPositiveDisagreement_next (M := M))^[m] start =
        (fixedMarginPositiveDisagreement_next (M := M))^[n] start) :
    FixedMarginAlternatingClosedWalkLength M X Y (n - m) := by
  classical
  let f := fixedMarginPositiveDisagreement_next (M := M) (X := X) (Y := Y)
  let r : Nat → Row := fun i => (f^[m + i] start).1.1
  let c : Nat → Col := fun i => (f^[m + i] start).1.2
  refine ⟨r, c, hlen, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨(f^[m + i] start).2.1, (f^[m + i] start).2.2⟩
  · intro i hi
    have hEdge :=
      fixedMarginPositiveDisagreement_iterate_edge
        (M := M) (X := X) (Y := Y) start (m + i)
    have hidx : m + i + 1 = m + (i + 1) := by omega
    constructor
    · simpa [r, c, f, hidx] using hEdge.1
    · simpa [r, c, f, hidx] using hEdge.2.1
  · have hClosing :=
      fixedMarginPositiveDisagreement_iterate_edge
        (M := M) (X := X) (Y := Y) start (n - 1)
    have hn_pred : n - 1 + 1 = n := by omega
    have hlast : m + (n - m - 1) = n - 1 := by omega
    constructor
    · simpa [r, c, f, hlast, hn_pred, hcycle.symm] using hClosing.1
    · simpa [r, c, f, hlast, hn_pred, hcycle.symm] using hClosing.2.1

theorem fixedMarginHammingHeight_decreases_of_positiveDisagreement_two_cycle
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y)
    (hcycle :
      fixedMarginPositiveDisagreement_next (M := M)
          (fixedMarginPositiveDisagreement_next (M := M) a) = a) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  let b : fixedMarginPositiveDisagreement (M := M) X Y :=
    fixedMarginPositiveDisagreement_next (M := M) a
  have hab_row : a.1.1 ≠ b.1.1 := by
    intro hrow
    have hXneg : X.1 a.1.1 b.1.2 = false :=
      (fixedMarginPositiveDisagreement_next_edge (M := M) a).1
    have hXpos : X.1 a.1.1 b.1.2 = true := by
      simpa [b, hrow] using b.2.1
    simp [hXpos] at hXneg
  have hab_col : a.1.2 ≠ b.1.2 := by
    intro hcol
    have hXneg : X.1 a.1.1 b.1.2 = false :=
      (fixedMarginPositiveDisagreement_next_edge (M := M) a).1
    have hXpos : X.1 a.1.1 b.1.2 = true := by
      simpa [hcol] using a.2.1
    simp [hXpos] at hXneg
  let p : OrderedDistinctPair Row := ⟨(a.1.1, b.1.1), hab_row⟩
  let c : OrderedDistinctPair Col := ⟨(a.1.2, b.1.2), hab_col⟩
  have hEdgeA := fixedMarginPositiveDisagreement_next_edge (M := M) a
  have hEdgeB := fixedMarginPositiveDisagreement_next_edge (M := M) b
  have hX21 : X.1 b.1.1 a.1.2 = false := by
    simpa [b, hcycle] using hEdgeB.1
  exact
    fixedMarginHammingHeight_decreases_of_switchable_three_corner
      (M := M) p c X Y
      a.2.1 a.2.2 hEdgeA.1 hEdgeA.2.1
      hX21 b.2.1 b.2.2

theorem fixedMarginHammingHeight_decreases_of_positiveDisagreement_three_cycle
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (a : fixedMarginPositiveDisagreement (M := M) X Y)
    (hcycle :
      fixedMarginPositiveDisagreement_next (M := M)
        (fixedMarginPositiveDisagreement_next (M := M)
          (fixedMarginPositiveDisagreement_next (M := M) a)) = a) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  let b : fixedMarginPositiveDisagreement (M := M) X Y :=
    fixedMarginPositiveDisagreement_next (M := M) a
  let d : fixedMarginPositiveDisagreement (M := M) X Y :=
    fixedMarginPositiveDisagreement_next (M := M) b
  have hcycle' :
      fixedMarginPositiveDisagreement_next (M := M) d = a := by
    simpa [b, d] using hcycle
  have hEdgeA := fixedMarginPositiveDisagreement_next_edge (M := M) a
  have hEdgeB := fixedMarginPositiveDisagreement_next_edge (M := M) b
  have hEdgeD := fixedMarginPositiveDisagreement_next_edge (M := M) d
  by_cases ha_d : X.1 a.1.1 d.1.2 = false
  · have hda_row : d.1.1 ≠ a.1.1 := by
      intro hrow
      have hXneg : X.1 d.1.1 a.1.2 = false := by
        simpa [hcycle'] using hEdgeD.1
      have hXpos : X.1 d.1.1 a.1.2 = true := by
        simpa [hrow] using a.2.1
      simp [hXpos] at hXneg
    have hda_col : d.1.2 ≠ a.1.2 := by
      intro hcol
      have hXneg : X.1 d.1.1 a.1.2 = false := by
        simpa [hcycle'] using hEdgeD.1
      have hXpos : X.1 d.1.1 a.1.2 = true := by
        simpa [hcol] using d.2.1
      simp [hXpos] at hXneg
    let p : OrderedDistinctPair Row := ⟨(d.1.1, a.1.1), hda_row⟩
    let c : OrderedDistinctPair Col := ⟨(d.1.2, a.1.2), hda_col⟩
    have hXdA : X.1 d.1.1 a.1.2 = false := by
      simpa [hcycle'] using hEdgeD.1
    have hYdA : Y.1 d.1.1 a.1.2 = true := by
      simpa [hcycle'] using hEdgeD.2.1
    exact
      fixedMarginHammingHeight_decreases_of_switchable_three_corner
        (M := M) p c X Y
        d.2.1 d.2.2 hXdA hYdA ha_d a.2.1 a.2.2
  · have ha_d_true : X.1 a.1.1 d.1.2 = true := by
      cases hval : X.1 a.1.1 d.1.2
      · exact False.elim (ha_d hval)
      · rfl
    have hba_row : b.1.1 ≠ a.1.1 := by
      intro hrow
      have hXneg : X.1 a.1.1 b.1.2 = false := hEdgeA.1
      have hXpos : X.1 a.1.1 b.1.2 = true := by
        simpa [b, hrow] using b.2.1
      simp [hXpos] at hXneg
    have hbd_col : b.1.2 ≠ d.1.2 := by
      intro hcol
      have hXneg : X.1 b.1.1 d.1.2 = false := hEdgeB.1
      have hXpos : X.1 b.1.1 d.1.2 = true := by
        simpa [hcol] using b.2.1
      simp [hXpos] at hXneg
    let p : OrderedDistinctPair Row := ⟨(b.1.1, a.1.1), hba_row⟩
    let c : OrderedDistinctPair Col := ⟨(b.1.2, d.1.2), hbd_col⟩
    exact
      fixedMarginHammingHeight_decreases_of_switchable_three_corner'
        (M := M) p c X Y
        b.2.1 b.2.2 hEdgeB.1 hEdgeB.2.1
        hEdgeA.1 hEdgeA.2.1 ha_d_true

theorem fixedMarginHammingHeight_decreases_of_positiveDisagreement_cycle_span_le_three
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (start : fixedMarginPositiveDisagreement (M := M) X Y)
    {m n : Nat}
    (hmn : m < n)
    (hspan : n ≤ m + 3)
    (hcycle :
      (fixedMarginPositiveDisagreement_next (M := M))^[m] start =
        (fixedMarginPositiveDisagreement_next (M := M))^[n] start) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  let f :=
    fixedMarginPositiveDisagreement_next (M := M) (X := X) (Y := Y)
  let a : fixedMarginPositiveDisagreement (M := M) X Y := f^[m] start
  have hcases : n = m + 1 ∨ n = m + 2 ∨ n = m + 3 := by
    omega
  rcases hcases with hn | hn | hn
  · subst n
    have hstep : f a = a := by
      have hiter : f^[m + 1] start = f a := by
        rw [Nat.add_comm m 1]
        simpa [a, f] using Function.iterate_add_apply f 1 m start
      exact hiter.symm.trans hcycle.symm
    exact False.elim
      (fixedMarginPositiveDisagreement_next_ne
        (M := M) (X := X) (Y := Y) a (by simpa [f] using hstep))
  · subst n
    have hstep : f (f a) = a := by
      have hiter : f^[m + 2] start = f^[2] a := by
        rw [Nat.add_comm m 2]
        simpa [a, f] using Function.iterate_add_apply f 2 m start
      have hpow : f^[2] a = a :=
        hiter.symm.trans hcycle.symm
      simpa [f] using hpow
    exact
      fixedMarginHammingHeight_decreases_of_positiveDisagreement_two_cycle
        (M := M) (X := X) (Y := Y) a (by simpa [f] using hstep)
  · subst n
    have hstep : f (f (f a)) = a := by
      have hiter : f^[m + 3] start = f^[3] a := by
        rw [Nat.add_comm m 3]
        simpa [a, f] using Function.iterate_add_apply f 3 m start
      have hpow : f^[3] a = a :=
        hiter.symm.trans hcycle.symm
      simpa [f] using hpow
    exact
      fixedMarginHammingHeight_decreases_of_positiveDisagreement_three_cycle
        (M := M) (X := X) (Y := Y) a (by simpa [f] using hstep)

theorem fixedMarginHammingHeight_decreases_or_minimalPositiveDisagreement_cycle_span_ge_four
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    (∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y) ∨
      ∃ start : fixedMarginPositiveDisagreement (M := M) X Y,
        ∃ m n : Nat,
          m < n ∧
            n ≤ Fintype.card (fixedMarginPositiveDisagreement (M := M) X Y) ∧
            m + 4 ≤ n ∧
            (fixedMarginPositiveDisagreement_next (M := M))^[m] start =
              (fixedMarginPositiveDisagreement_next (M := M))^[n] start ∧
            (∀ i j : Nat, m ≤ i → i < j → j < n →
              (fixedMarginPositiveDisagreement_next (M := M))^[i] start ≠
                (fixedMarginPositiveDisagreement_next (M := M))^[j] start) ∧
            ∀ t : Nat, m ≤ t → t < n →
              X.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t] start).1.1
                  ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
                false ∧
              Y.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t] start).1.1
                  ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
                true ∧
              X.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.1
                  ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
                true ∧
              Y.1 ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.1
                  ((fixedMarginPositiveDisagreement_next (M := M))^[t + 1] start).1.2 =
                false := by
  classical
  rcases exists_fixedMarginPositiveDisagreement_minimal_alternating_cycle
      (M := M) (X := X) (Y := Y) hXY with
    ⟨start, m, n, hmn, hncard, hcycle, hNoRepeat, hedge⟩
  by_cases hspan : n ≤ m + 3
  · exact Or.inl
      (fixedMarginHammingHeight_decreases_of_positiveDisagreement_cycle_span_le_three
        (M := M) (X := X) (Y := Y) start hmn hspan hcycle)
  · have hge : m + 4 ≤ n := by
      omega
    exact Or.inr
      ⟨start, m, n, hmn, hncard, hge, hcycle, hNoRepeat, hedge⟩

theorem fixedMarginHammingHeight_decreases_or_exists_alternatingClosedWalk
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    (∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y) ∨
      ∃ L : Nat, 4 ≤ L ∧ FixedMarginAlternatingClosedWalkLength M X Y L := by
  classical
  rcases fixedMarginHammingHeight_decreases_or_minimalPositiveDisagreement_cycle_span_ge_four
      (M := M) (X := X) (Y := Y) hXY with
    hdec | hcycle
  · exact Or.inl hdec
  · rcases hcycle with
      ⟨start, m, n, hmn, _hncard, hge, hrep, _hNoRepeat, _hedge⟩
    let L := n - m
    have hLge4 : 4 ≤ L := by
      dsimp [L]
      omega
    have hWalk :
        FixedMarginAlternatingClosedWalkLength M X Y L := by
      dsimp [L]
      exact
        fixedMarginAlternatingClosedWalkLength_of_positiveDisagreement_cycle
          (M := M) (X := X) (Y := Y) start hmn (by omega) hrep
    exact Or.inr ⟨L, hLge4, hWalk⟩

theorem fixedMarginOrderedDistinctRectangleStepConnected_of_hamming_decreasingPath
    {M : FixedMarginModel Row Col}
    (hDecrease :
      ∀ X Y : FixedMarginState M, X ≠ Y →
        ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
          fixedMarginHammingHeight (M := M)
              (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
            fixedMarginHammingHeight (M := M) X Y) :
    FixedMarginOrderedDistinctRectangleStepConnected M :=
  fixedMarginOrderedDistinctRectangleStepConnected_of_decreasingMeasure
    (M := M) (height := fixedMarginHammingHeight (M := M)) hDecrease

theorem fixedMarginHammingHeight_decreases_of_ne
    {M : FixedMarginModel Row Col} {X Y : FixedMarginState M}
    (hXY : X ≠ Y) :
    ∃ steps : List (OrderedDistinctRectangleIndex Row Col),
      fixedMarginHammingHeight (M := M)
          (fixedMarginOrderedDistinctRectangleStepList (M := M) steps X) Y <
        fixedMarginHammingHeight (M := M) X Y := by
  rcases fixedMarginHammingHeight_decreases_or_exists_alternatingClosedWalk
      (M := M) (X := X) (Y := Y) hXY with
    hdec | hwalk
  · exact hdec
  · rcases hwalk with ⟨L, _hL, hWalk⟩
    exact
      fixedMarginHammingHeight_decreases_of_alternatingClosedWalk
        (M := M) (X := X) (Y := Y) ⟨L, hWalk⟩

theorem fixedMarginOrderedDistinctRectangleStepConnected_canonical
    (M : FixedMarginModel Row Col) :
    FixedMarginOrderedDistinctRectangleStepConnected M := by
  exact
    fixedMarginOrderedDistinctRectangleStepConnected_of_hamming_decreasingPath
      (M := M) (fun X Y hXY =>
        fixedMarginHammingHeight_decreases_of_ne (M := M) (X := X) (Y := Y) hXY)

end GlobalHeight

end BinaryMatrixConnectivity

end KTV.Johnson
