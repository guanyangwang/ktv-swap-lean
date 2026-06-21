import KTV.Johnson.SignedAllocation.Compatible.Core

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

def fillTwoRowsState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) (i left right : Fin 3)
    (A : Finset P) (B : Finset Q) : SignedAllocationState P Q where
  plusOwner p :=
    if p ∈ x.rowA i then i else if p ∈ A then left else right
  minusOwner q :=
    if q ∈ x.rowB i then i else if q ∈ B then left else right

theorem fillTwoRowsState_rowA_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) {i left right : Fin 3}
    (A : Finset P) (B : Finset Q)
    (hleft : left ≠ i) (hright : right ≠ i) :
    (fillTwoRowsState x i left right A B).rowA i = x.rowA i := by
  ext p
  by_cases hp : x.plusOwner p = i
  · simp [rowA, fillTwoRowsState, hp]
  · by_cases hA : p ∈ A
    · simp [rowA, fillTwoRowsState, hp, hA, hleft]
    · simp [rowA, fillTwoRowsState, hp, hA, hright]

theorem fillTwoRowsState_rowB_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) {i left right : Fin 3}
    (A : Finset P) (B : Finset Q)
    (hleft : left ≠ i) (hright : right ≠ i) :
    (fillTwoRowsState x i left right A B).rowB i = x.rowB i := by
  ext q
  by_cases hq : x.minusOwner q = i
  · simp [rowB, fillTwoRowsState, hq]
  · by_cases hB : q ∈ B
    · simp [rowB, fillTwoRowsState, hq, hB, hleft]
    · simp [rowB, fillTwoRowsState, hq, hB, hright]

theorem fillTwoRowsState_rowA_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) {i left right : Fin 3}
    (A : Finset P) (B : Finset Q)
    (hleft : left ≠ i) (hright : right ≠ left)
    (hA : A ⊆ (x.rowA i)ᶜ) :
    (fillTwoRowsState x i left right A B).rowA left = A := by
  ext p
  by_cases hp : x.plusOwner p = i
  · have hpRow : p ∈ x.rowA i := by simp [rowA, hp]
    have hpA : p ∉ A := by
      intro hpin
      have hcomp := hA hpin
      simp [hpRow] at hcomp
    have hiLeft : i ≠ left := Ne.symm hleft
    simp [rowA, fillTwoRowsState, hp, hpA, hiLeft]
  · by_cases hpA : p ∈ A
    · simp [rowA, fillTwoRowsState, hp, hpA]
    · simp [rowA, fillTwoRowsState, hp, hpA, hright]

theorem fillTwoRowsState_rowB_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) {i left right : Fin 3}
    (A : Finset P) (B : Finset Q)
    (hleft : left ≠ i) (hright : right ≠ left)
    (hB : B ⊆ (x.rowB i)ᶜ) :
    (fillTwoRowsState x i left right A B).rowB left = B := by
  ext q
  by_cases hq : x.minusOwner q = i
  · have hqRow : q ∈ x.rowB i := by simp [rowB, hq]
    have hqB : q ∉ B := by
      intro hqin
      have hcomp := hB hqin
      simp [hqRow] at hcomp
    have hiLeft : i ≠ left := Ne.symm hleft
    simp [rowB, fillTwoRowsState, hq, hqB, hiLeft]
  · by_cases hqB : q ∈ B
    · simp [rowB, fillTwoRowsState, hq, hqB]
    · simp [rowB, fillTwoRowsState, hq, hqB, hright]

theorem fillTwoRowsState_rowA_right
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) {i left right : Fin 3}
    (A : Finset P) (B : Finset Q)
    (hright : right ≠ i) (hleft : left ≠ right) :
    (fillTwoRowsState x i left right A B).rowA right = (x.rowA i)ᶜ \ A := by
  ext p
  by_cases hp : x.plusOwner p = i
  · have hiRight : i ≠ right := Ne.symm hright
    simp [rowA, fillTwoRowsState, hp, hiRight]
  · by_cases hpA : p ∈ A
    · simp [rowA, fillTwoRowsState, hp, hpA, hleft]
    · simp [rowA, fillTwoRowsState, hp, hpA]

theorem fillTwoRowsState_rowB_right
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) {i left right : Fin 3}
    (A : Finset P) (B : Finset Q)
    (hright : right ≠ i) (hleft : left ≠ right) :
    (fillTwoRowsState x i left right A B).rowB right = (x.rowB i)ᶜ \ B := by
  ext q
  by_cases hq : x.minusOwner q = i
  · have hiRight : i ≠ right := Ne.symm hright
    simp [rowB, fillTwoRowsState, hq, hiRight]
  · by_cases hqB : q ∈ B
    · simp [rowB, fillTwoRowsState, hq, hqB, hleft]
    · simp [rowB, fillTwoRowsState, hq, hqB]

theorem fillTwoRowsState_rowBCount_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) {i left right : Fin 3}
    (A : Finset P) (B : Finset Q)
    (hleft : left ≠ i) (hright : right ≠ i) :
    (fillTwoRowsState x i left right A B).rowBCount i = x.rowBCount i := by
  unfold rowBCount
  rw [fillTwoRowsState_rowB_frozen
    (P := P) (Q := Q) x (i := i) (left := left) (right := right)
    A B hleft hright]

theorem fillTwoRowsState_rowBCount_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) {i left right : Fin 3}
    (A : Finset P) (B : Finset Q)
    (hleft : left ≠ i) (hright : right ≠ left)
    (hB : B ⊆ (x.rowB i)ᶜ) :
    (fillTwoRowsState x i left right A B).rowBCount left = B.card := by
  unfold rowBCount
  rw [fillTwoRowsState_rowB_left
    (P := P) (Q := Q) x (i := i) (left := left) (right := right)
    A B hleft hright hB]

theorem fillTwoRowsState_rowBCount_right
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x : SignedAllocationState P Q) {i left right : Fin 3}
    (A : Finset P) (B : Finset Q)
    (hright : right ≠ i) (hleft : left ≠ right) :
    (fillTwoRowsState x i left right A B).rowBCount right =
      ((x.rowB i)ᶜ \ B).card := by
  unfold rowBCount
  rw [fillTwoRowsState_rowB_right
    (P := P) (Q := Q) x (i := i) (left := left) (right := right)
    A B hright hleft]

theorem eq_frozen_or_left_or_right_of_remainingRows
    {i left right r : Fin 3}
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right) :
    r = i ∨ r = left ∨ r = right := by
  fin_cases i <;> fin_cases left <;> fin_cases right <;> fin_cases r <;>
    simp [remainingRows] at hleft hright hlr ⊢

noncomputable def rowSeedState
    [DecidableEq P] [DecidableEq Q]
    (i left : Fin 3) (A : Finset P) (B : Finset Q) :
    SignedAllocationState P Q where
  plusOwner p := if p ∈ A then i else left
  minusOwner q := if q ∈ B then i else left

theorem rowSeedState_rowA_frozen
    [Fintype P] [DecidableEq P] [DecidableEq Q]
    {i left : Fin 3} {A : Finset P} {B : Finset Q}
    (hleft : left ≠ i) :
    (rowSeedState (P := P) (Q := Q) i left A B).rowA i = A := by
  ext p
  by_cases hp : p ∈ A
  · simp [rowSeedState, rowA, hp]
  · simp [rowSeedState, rowA, hp, hleft]

theorem rowSeedState_rowB_frozen
    [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {i left : Fin 3} {A : Finset P} {B : Finset Q}
    (hleft : left ≠ i) :
    (rowSeedState (P := P) (Q := Q) i left A B).rowB i = B := by
  ext q
  by_cases hq : q ∈ B
  · simp [rowSeedState, rowB, hq]
  · simp [rowSeedState, rowB, hq, hleft]

theorem rowSeedState_rowBCount_frozen
    [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {i left : Fin 3} {A : Finset P} {B : Finset Q}
    (hleft : left ≠ i) :
    (rowSeedState (P := P) (Q := Q) i left A B).rowBCount i = B.card := by
  unfold rowBCount
  rw [rowSeedState_rowB_frozen (P := P) (Q := Q)
    (i := i) (left := left) (A := A) (B := B) hleft]

theorem fillTwoRowsState_compatibleWith_linearThreeRowParams_of_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : SignedAllocationState P Q)
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : (x.rowA i).card = linearA d i (x.rowBCount i))
    (hA : A ⊆ (x.rowA i)ᶜ) (hB : B ⊆ (x.rowB i)ᶜ)
    (hAcard : A.card = linearA d left B.card) :
    (fillTwoRowsState x i left right A B).CompatibleWith
      (linearThreeRowParams p q d next) := by
  intro r
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hright_ne_i : right ≠ i := ne_of_mem_remainingRows hright
  have hright_ne_left : right ≠ left := fun h => hlr h.symm
  have hleft_ne_right : left ≠ right := hlr
  rcases eq_frozen_or_left_or_right_of_remainingRows
    (i := i) (left := left) (right := right) (r := r) hleft hright hlr with
    hr | hr | hr
  · subst r
    unfold rowCompatible
    rw [fillTwoRowsState_rowA_frozen
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_i]
    rw [fillTwoRowsState_rowBCount_frozen
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_i]
    simpa [linearThreeRowParams] using hFrozen
  · subst r
    unfold rowCompatible
    rw [fillTwoRowsState_rowA_left
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_left hA]
    rw [fillTwoRowsState_rowBCount_left
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_left hB]
    simpa [linearThreeRowParams] using hAcard
  · subst r
    unfold rowCompatible
    rw [fillTwoRowsState_rowA_right
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hright_ne_i hleft_ne_right]
    rw [fillTwoRowsState_rowBCount_right
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hright_ne_i hleft_ne_right]
    have htotal :
        fin3Total d = d i + d left + d right :=
      fin3Total_eq_frozen_add_remaining d hleft hright hlr
    have hp' : p = q + (d i + d left + d right) := by
      rw [hp, htotal]
    have hAi :
        (x.rowA i).card = x.rowBCount i + d i := by
      simpa [linearA] using hFrozen
    have hAcompl :
        ((x.rowA i)ᶜ).card = p - (x.rowBCount i + d i) := by
      rw [Finset.card_compl, hCardP, hAi]
    have hBcompl :
        ((x.rowB i)ᶜ).card = q - x.rowBCount i := by
      rw [Finset.card_compl, hCardQ]
      rfl
    have hs_le_q : x.rowBCount i ≤ q := by
      unfold rowBCount
      rw [← hCardQ]
      exact Finset.card_le_univ (x.rowB i)
    have hB_le : B.card ≤ q - x.rowBCount i := by
      rw [← hBcompl]
      exact Finset.card_mono hB
    have hRightA :
        ((x.rowA i)ᶜ \ A).card =
          p - (x.rowBCount i + d i) - (B.card + d left) := by
      rw [Finset.card_sdiff_of_subset hA, hAcompl, hAcard]
      simp [linearA]
    have hRightB :
        ((x.rowB i)ᶜ \ B).card =
          q - x.rowBCount i - B.card := by
      rw [Finset.card_sdiff_of_subset hB, hBcompl]
    rw [hRightA, hRightB]
    simp [linearThreeRowParams, linearA]
    omega

noncomputable def compatibleFillTwoRowsStateOfRowKey
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q) (A : Finset P) (B : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (hA : A ⊆ A0ᶜ) (hB : B ⊆ B0ᶜ)
    (hAcard : A.card = linearA d left B.card) :
    CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) := by
  classical
  let seed := rowSeedState (P := P) (Q := Q) i left A0 B0
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hFrozenSeed : (seed.rowA i).card = linearA d i (seed.rowBCount i) := by
    rw [rowSeedState_rowA_frozen (P := P) (Q := Q)
      (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i]
    rw [rowSeedState_rowBCount_frozen (P := P) (Q := Q)
      (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i]
    exact hFrozen
  have hASeed : A ⊆ (seed.rowA i)ᶜ := by
    simpa [seed, rowSeedState_rowA_frozen (P := P) (Q := Q)
      (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i] using hA
  have hBSeed : B ⊆ (seed.rowB i)ᶜ := by
    simpa [seed, rowSeedState_rowB_frozen (P := P) (Q := Q)
      (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i] using hB
  exact
    ⟨fillTwoRowsState seed i left right A B,
      fillTwoRowsState_compatibleWith_linearThreeRowParams_of_frozen
        (P := P) (Q := Q) p q d next seed
        (i := i) (left := left) (right := right)
        A B hp hCardP hCardQ hleft hright hlr
        hFrozenSeed hASeed hBSeed hAcard⟩

theorem compatibleFillTwoRowsStateOfRowKey_rowSigmaKey_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q) (A : Finset P) (B : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (hA : A ⊆ A0ᶜ) (hB : B ⊆ B0ᶜ)
    (hAcard : A.card = linearA d left B.card) :
    compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i
        (compatibleFillTwoRowsStateOfRowKey
          (P := P) (Q := Q) p q d next
          (i := i) (left := left) (right := right)
          A0 B0 A B hp hCardP hCardQ hleft hright hlr
          hFrozen hA hB hAcard) =
      (A0, B0) := by
  classical
  let seed := rowSeedState (P := P) (Q := Q) i left A0 B0
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hright_ne_i : right ≠ i := ne_of_mem_remainingRows hright
  change
    rowSigmaKey (P := P) (Q := Q) i
        (fillTwoRowsState seed i left right A B) =
      (A0, B0)
  unfold rowSigmaKey
  rw [fillTwoRowsState_rowA_frozen
    (P := P) (Q := Q) seed (i := i) (left := left) (right := right)
    A B hleft_ne_i hright_ne_i]
  rw [fillTwoRowsState_rowB_frozen
    (P := P) (Q := Q) seed (i := i) (left := left) (right := right)
    A B hleft_ne_i hright_ne_i]
  rw [rowSeedState_rowA_frozen (P := P) (Q := Q)
    (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i]
  rw [rowSeedState_rowB_frozen (P := P) (Q := Q)
    (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i]

noncomputable def linearRowKeyCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (_p q : Nat) (d : Fin 3 → Nat)
    (_i left : Fin 3) (A0 : Finset P) (B0 : Finset Q) :
    Finset (Σ _ : Nat, Finset P × Finset Q) :=
  (Finset.range (q - B0.card + 1)).sigma fun s =>
    (A0ᶜ.powersetCard (linearA d left s)).product
      (B0ᶜ.powersetCard s)

theorem mem_linearRowKeyCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat)
    (i left : Fin 3) (A0 : Finset P) (B0 : Finset Q)
    (c : Σ _ : Nat, Finset P × Finset Q) :
    c ∈ linearRowKeyCompletionChoices
        (P := P) (Q := Q) p q d i left A0 B0 ↔
      c.1 ∈ Finset.range (q - B0.card + 1) ∧
        c.2.1 ∈ A0ᶜ.powersetCard (linearA d left c.1) ∧
          c.2.2 ∈ B0ᶜ.powersetCard c.1 := by
  simp [linearRowKeyCompletionChoices]

noncomputable def linearRowKeyChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (c : {c // c ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0}) :
    CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ A0ᶜ.powersetCard (linearA d left s) := hc'.2.1
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hA : A ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d left s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d left B.card := by
    rw [hAcard_s, hBcard]
  exact compatibleFillTwoRowsStateOfRowKey
    (P := P) (Q := Q) p q d next
    (i := i) (left := left) (right := right)
    A0 B0 A B hp hCardP hCardQ hleft hright hlr
    hFrozen hA hB hAcard

theorem linearRowKeyChoiceState_mem_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (c : {c // c ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0}) :
    linearRowKeyChoiceState
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c ∈
      fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (A0, B0) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ A0ᶜ.powersetCard (linearA d left s) := hc'.2.1
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hA : A ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d left s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d left B.card := by
    rw [hAcard_s, hBcard]
  rw [mem_fiberFinset]
  change
    compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i
        (compatibleFillTwoRowsStateOfRowKey
          (P := P) (Q := Q) p q d next
          (i := i) (left := left) (right := right)
          A0 B0 A B hp hCardP hCardQ hleft hright hlr
          hFrozen hA hB hAcard) =
      (A0, B0)
  exact compatibleFillTwoRowsStateOfRowKey_rowSigmaKey_frozen
    (P := P) (Q := Q) p q d next
    (i := i) (left := left) (right := right)
    A0 B0 A B hp hCardP hCardQ hleft hright hlr
    hFrozen hA hB hAcard

theorem linearRowKeyChoiceState_rowA_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (c : {c // c ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0}) :
    (linearRowKeyChoiceState
      (P := P) (Q := Q) p q d next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c).1.rowA left =
      c.1.2.1 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ A0ᶜ.powersetCard (linearA d left s) := hc'.2.1
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hA : A ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d left s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d left B.card := by
    rw [hAcard_s, hBcard]
  let seed := rowSeedState (P := P) (Q := Q) i left A0 B0
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hright_ne_left : right ≠ left := fun h => hlr h.symm
  have hASeed : A ⊆ (seed.rowA i)ᶜ := by
    simpa [seed, rowSeedState_rowA_frozen (P := P) (Q := Q)
      (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i] using hA
  change (fillTwoRowsState seed i left right A B).rowA left = A
  exact fillTwoRowsState_rowA_left
    (P := P) (Q := Q) seed (i := i) (left := left) (right := right)
    A B hleft_ne_i hright_ne_left hASeed

theorem linearRowKeyChoiceState_rowB_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (c : {c // c ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0}) :
    (linearRowKeyChoiceState
      (P := P) (Q := Q) p q d next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c).1.rowB left =
      c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ A0ᶜ.powersetCard (linearA d left s) := hc'.2.1
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hA : A ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d left s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d left B.card := by
    rw [hAcard_s, hBcard]
  let seed := rowSeedState (P := P) (Q := Q) i left A0 B0
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hright_ne_left : right ≠ left := fun h => hlr h.symm
  have hBSeed : B ⊆ (seed.rowB i)ᶜ := by
    simpa [seed, rowSeedState_rowB_frozen (P := P) (Q := Q)
      (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i] using hB
  change (fillTwoRowsState seed i left right A B).rowB left = B
  exact fillTwoRowsState_rowB_left
    (P := P) (Q := Q) seed (i := i) (left := left) (right := right)
    A B hleft_ne_i hright_ne_left hBSeed

noncomputable def compatibleBlockGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (s : Nat) :
    CompatibleSignedAllocationState P Q θ → Rat :=
  fun x => blockGenerator h g i s x.1

theorem compatibleBlockGenerator_linearRowKeyChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (c : {c // c ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0}) :
    compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        left c.1.1
        (linearRowKeyChoiceState
          (P := P) (Q := Q) p q d next
          (i := i) (left := left) (right := right)
          A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c) =
      h.lift c.1.2.1 * g.lift c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  rw [compatibleBlockGenerator, blockGenerator_eq_of_rowB_card]
  · rw [linearRowKeyChoiceState_rowA_left
      (P := P) (Q := Q) p q d next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨⟨s, (A, B)⟩, hc⟩]
    rw [linearRowKeyChoiceState_rowB_left
      (P := P) (Q := Q) p q d next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨⟨s, (A, B)⟩, hc⟩]
  · rw [linearRowKeyChoiceState_rowB_left
      (P := P) (Q := Q) p q d next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨⟨s, (A, B)⟩, hc⟩]
    exact hBcard

theorem compatibleBlockGenerator_linearRowKeyChoiceState_target
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (c : {c // c ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0})
    (t : Nat) :
    compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        left t
        (linearRowKeyChoiceState
          (P := P) (Q := Q) p q d next
          (i := i) (left := left) (right := right)
          A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c) =
      if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
  classical
  by_cases hst : c.1.1 = t
  · subst t
    simp [compatibleBlockGenerator_linearRowKeyChoiceState
      (P := P) (Q := Q) p q d next h g
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c]
  · have hRowB :=
      linearRowKeyChoiceState_rowB_left
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c
    have hc :=
      (mem_linearRowKeyCompletionChoices
        (P := P) (Q := Q) p q d i left A0 B0 c.1).mp c.2
    have hBcard : c.1.2.2.card = c.1.1 :=
      (Finset.mem_powersetCard.mp hc.2.2).2
    have hCardNe :
        ((linearRowKeyChoiceState
          (P := P) (Q := Q) p q d next
          (i := i) (left := left) (right := right)
          A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c).1.rowB left).card ≠
          t := by
      rw [hRowB, hBcard]
      exact hst
    simp [compatibleBlockGenerator, blockGenerator, hCardNe, hst]

theorem fillTwoRowsState_reconstruct_of_rowSigmaKey
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x y : SignedAllocationState P Q) {i left right : Fin 3}
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hkey : rowSigmaKey (P := P) (Q := Q) i y =
      rowSigmaKey (P := P) (Q := Q) i x) :
    fillTwoRowsState x i left right (y.rowA left) (y.rowB left) = y := by
  have hAi : y.rowA i = x.rowA i := congrArg Prod.fst hkey
  have hBi : y.rowB i = x.rowB i := congrArg Prod.snd hkey
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hright_ne_i : right ≠ i := ne_of_mem_remainingRows hright
  have hright_ne_left : right ≠ left := fun h => hlr h.symm
  apply (signedAllocationStateEquivProd (P := P) (Q := Q)).injective
  apply Prod.ext
  · funext p
    change (fillTwoRowsState x i left right (y.rowA left) (y.rowB left)).plusOwner p =
      y.plusOwner p
    by_cases hxi : x.plusOwner p = i
    · have hxm : p ∈ x.rowA i := by simp [rowA, hxi]
      have hym : p ∈ y.rowA i := by
        rw [hAi]
        exact hxm
      have hyi : y.plusOwner p = i := by simpa [rowA] using hym
      simp [fillTwoRowsState, rowA, hxi, hyi]
    · have hxnot : p ∉ x.rowA i := by simp [rowA, hxi]
      have hynoti : y.plusOwner p ≠ i := by
        intro hyi
        have hym : p ∈ y.rowA i := by simp [rowA, hyi]
        have hxm : p ∈ x.rowA i := by
          rw [← hAi]
          exact hym
        exact hxnot hxm
      by_cases hyleft : y.plusOwner p = left
      · have hyleftmem : p ∈ y.rowA left := by simp [rowA, hyleft]
        simp [fillTwoRowsState, rowA, hxi, hyleft]
      · have hyright : y.plusOwner p = right := by
          rcases eq_frozen_or_left_or_right_of_remainingRows
            (i := i) (left := left) (right := right) (r := y.plusOwner p)
            hleft hright hlr with h | h | h
          · exact (hynoti h).elim
          · exact (hyleft h).elim
          · exact h
        have hynotleftmem : p ∉ y.rowA left := by
          simp [rowA, hyleft]
        simp [fillTwoRowsState, rowA, hxi, hyright, hright_ne_left]
  · funext q
    change (fillTwoRowsState x i left right (y.rowA left) (y.rowB left)).minusOwner q =
      y.minusOwner q
    by_cases hxq : x.minusOwner q = i
    · have hxm : q ∈ x.rowB i := by simp [rowB, hxq]
      have hym : q ∈ y.rowB i := by
        rw [hBi]
        exact hxm
      have hyi : y.minusOwner q = i := by simpa [rowB] using hym
      simp [fillTwoRowsState, rowB, hxq, hyi]
    · have hxnot : q ∉ x.rowB i := by simp [rowB, hxq]
      have hynoti : y.minusOwner q ≠ i := by
        intro hyi
        have hym : q ∈ y.rowB i := by simp [rowB, hyi]
        have hxm : q ∈ x.rowB i := by
          rw [← hBi]
          exact hym
        exact hxnot hxm
      by_cases hyleft : y.minusOwner q = left
      · have hyleftmem : q ∈ y.rowB left := by simp [rowB, hyleft]
        simp [fillTwoRowsState, rowB, hxq, hyleft]
      · have hyright : y.minusOwner q = right := by
          rcases eq_frozen_or_left_or_right_of_remainingRows
            (i := i) (left := left) (right := right) (r := y.minusOwner q)
            hleft hright hlr with h | h | h
          · exact (hynoti h).elim
          · exact (hyleft h).elim
          · exact h
        have hynotleftmem : q ∉ y.rowB left := by
          simp [rowB, hyleft]
        simp [fillTwoRowsState, rowB, hxq, hyright, hright_ne_left]

noncomputable def linearRowKeyFiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left : Fin 3} (A0 : Finset P) (B0 : Finset Q)
    (_hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (A0, B0)}) :
    {c // c ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0} := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i y =
        (A0, B0) :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (b := (A0, B0))
      (x := y)).mp hy
  have hAi : y.1.rowA i = A0 := congrArg Prod.fst hkey
  have hBi : y.1.rowB i = B0 := congrArg Prod.snd hkey
  let s := y.1.rowBCount left
  let A := y.1.rowA left
  let B := y.1.rowB left
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hAsubY : A ⊆ (y.1.rowA i)ᶜ := by
    exact rowA_subset_compl_of_ne
      (P := P) (Q := Q) y.1 (i := i) (j := left) hleft_ne_i
  have hBsubY : B ⊆ (y.1.rowB i)ᶜ := by
    exact rowB_subset_compl_of_ne
      (P := P) (Q := Q) y.1 (i := i) (j := left) hleft_ne_i
  have hAsub : A ⊆ A0ᶜ := by
    simpa [A, hAi] using hAsubY
  have hBsub : B ⊆ B0ᶜ := by
    simpa [B, hBi] using hBsubY
  have hAcard : A.card = linearA d left s := by
    simpa [A, s, rowCompatible, linearThreeRowParams]
      using y.2 left
  have hBcard : B.card = s := by
    simp [B, s, rowBCount]
  have hA_mem : A ∈ A0ᶜ.powersetCard (linearA d left s) :=
    Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩
  have hB_mem : B ∈ B0ᶜ.powersetCard s :=
    Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩
  have hBcompl :
      (B0ᶜ).card = q - B0.card := by
    rw [Finset.card_compl, hCardQ]
  have hs_le : s ≤ q - B0.card := by
    rw [← hBcompl]
    calc
      s = B.card := hBcard.symm
      _ ≤ (B0ᶜ).card := Finset.card_mono hBsub
  have hs_range : s ∈ Finset.range (q - B0.card + 1) := by
    rw [Finset.mem_range]
    omega
  refine ⟨⟨s, (A, B)⟩, ?_⟩
  rw [mem_linearRowKeyCompletionChoices
    (P := P) (Q := Q) p q d i left A0 B0 ⟨s, (A, B)⟩]
  exact ⟨hs_range, hA_mem, hB_mem⟩

theorem linearRowKeyChoiceState_fiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (A0, B0)}) :
    linearRowKeyChoiceState
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen
        (linearRowKeyFiberStateChoice
          (P := P) (Q := Q) p q d next
          (i := i) (left := left) A0 B0 hCardP hCardQ hleft y) =
      y.1 := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i y =
        (A0, B0) :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (b := (A0, B0))
      (x := y)).mp hy
  let seed := rowSeedState (P := P) (Q := Q) i left A0 B0
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hSeedKey :
      rowSigmaKey (P := P) (Q := Q) i seed = (A0, B0) := by
    unfold rowSigmaKey
    rw [rowSeedState_rowA_frozen (P := P) (Q := Q)
      (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i]
    rw [rowSeedState_rowB_frozen (P := P) (Q := Q)
      (i := i) (left := left) (A := A0) (B := B0) hleft_ne_i]
  have hkeyRaw :
      rowSigmaKey (P := P) (Q := Q) i y.1 =
        rowSigmaKey (P := P) (Q := Q) i seed := by
    simpa [compatibleRowSigmaKey, hSeedKey] using hkey
  apply Subtype.ext
  change
    (fillTwoRowsState seed i left right
        (y.1.rowA left) (y.1.rowB left)) = y.1
  exact fillTwoRowsState_reconstruct_of_rowSigmaKey
    (P := P) (Q := Q) seed y.1
    (i := i) (left := left) (right := right)
    hleft hright hlr hkeyRaw

theorem linearRowKeyFiberStateChoice_choiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card)
    (c : {c // c ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0}) :
    linearRowKeyFiberStateChoice
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) A0 B0 hCardP hCardQ hleft
        ⟨linearRowKeyChoiceState
            (P := P) (Q := Q) p q d next
            (i := i) (left := left) (right := right)
            A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c,
          linearRowKeyChoiceState_mem_fiber
            (P := P) (Q := Q) p q d next
            (i := i) (left := left) (right := right)
            A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c⟩ =
      c := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  let c0 : {c // c ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d i left A0 B0} := ⟨⟨s, (A, B)⟩, hc⟩
  have hRowA :
      (linearRowKeyChoiceState
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0).1.rowA left =
        A := by
    simpa [c0] using
      linearRowKeyChoiceState_rowA_left
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0
  have hRowB :
      (linearRowKeyChoiceState
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0).1.rowB left =
        B := by
    simpa [c0] using
      linearRowKeyChoiceState_rowB_left
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0
  have hCount :
      (linearRowKeyChoiceState
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0).1.rowBCount left =
        s := by
    unfold rowBCount
    rw [hRowB, hBcard]
  apply Subtype.ext
  rw [Sigma.ext_iff]
  refine ⟨hCount, ?_⟩
  exact heq_of_eq (Prod.ext hRowA hRowB)

theorem linearRowKeyCompletionChoices_card_eq_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = linearA d i B0.card) :
    (linearRowKeyCompletionChoices
        (P := P) (Q := Q) p q d i left A0 B0).card =
      (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (A0, B0)).card := by
  classical
  let choices := linearRowKeyCompletionChoices
    (P := P) (Q := Q) p q d i left A0 B0
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
    (A0, B0)
  refine Finset.card_bij'
    (s := choices) (t := fiber)
    (i := fun c hc =>
      linearRowKeyChoiceState
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨c, hc⟩)
    (j := fun y hy =>
      (linearRowKeyFiberStateChoice
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) A0 B0 hCardP hCardQ hleft
        ⟨y, hy⟩).1)
    ?_ ?_ ?_ ?_
  · intro c hc
    exact linearRowKeyChoiceState_mem_fiber
      (P := P) (Q := Q) p q d next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨c, hc⟩
  · intro y hy
    exact (linearRowKeyFiberStateChoice
      (P := P) (Q := Q) p q d next
      (i := i) (left := left) A0 B0 hCardP hCardQ hleft
      ⟨y, hy⟩).2
  · intro c hc
    exact congrArg Subtype.val
      (linearRowKeyFiberStateChoice_choiceState
        (P := P) (Q := Q) p q d next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨c, hc⟩)
  · intro y hy
    exact linearRowKeyChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q d next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨y, hy⟩

theorem linearRowKeyCompletionChoices_card
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat)
    (i left : Fin 3) (A0 : Finset P) (B0 : Finset Q) :
    (linearRowKeyCompletionChoices
        (P := P) (Q := Q) p q d i left A0 B0).card =
      ∑ s ∈ Finset.range (q - B0.card + 1),
        Nat.choose (A0ᶜ.card) (linearA d left s) *
          Nat.choose (B0ᶜ.card) s := by
  simp [linearRowKeyCompletionChoices, Finset.card_powersetCard]

theorem linearRowKeyCompletionChoices_card_eq_normalizer_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (i : Fin 3) (A0 : Finset P) (B0 : Finset Q)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hFrozen : A0.card = linearA d i B0.card) :
    ((linearRowKeyCompletionChoices
        (P := P) (Q := Q) p q d i (next i) A0 B0).card : Rat) =
      (linearThreeRowParams p q d next).normalizer i B0.card := by
  have hAcompl :
      (A0ᶜ).card = p - linearA d i B0.card := by
    rw [Finset.card_compl, hCardP, hFrozen]
  have hBcompl :
      (B0ᶜ).card = q - B0.card := by
    rw [Finset.card_compl, hCardQ]
  rw [linearRowKeyCompletionChoices_card]
  unfold linearThreeRowParams linearCompletionNormalizer
  simp [hAcompl, hBcompl]

theorem linearRowKeyFiber_card_eq_normalizer_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (i : Fin 3) (A0 : Finset P) (B0 : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (hFrozen : A0.card = linearA d i B0.card) :
    (((fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (A0, B0)).card : Nat) : Rat) =
      (linearThreeRowParams p q d next).normalizer i B0.card := by
  have hCard :=
    linearRowKeyCompletionChoices_card_eq_fiber
      (P := P) (Q := Q) p q d next
      (i := i) (left := next i) (right := otherRemainingRow i (next i))
      A0 B0 hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
      ((otherRemainingRow_ne_left hnext).symm) hFrozen
  rw [← hCard]
  exact linearRowKeyCompletionChoices_card_eq_normalizer_next
    (P := P) (Q := Q) p q d next i A0 B0
    hCardP hCardQ hFrozen

theorem compatibleBlockGenerator_eq_of_rowKey
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    {i : Fin 3} {t : Nat}
    {A0 : Finset P} {B0 : Finset Q}
    {y : CompatibleSignedAllocationState P Q θ}
    (hkey :
      compatibleRowSigmaKey (P := P) (Q := Q) θ i y = (A0, B0)) :
    compatibleBlockGenerator θ h g i t y =
      if B0.card = t then h.lift A0 * g.lift B0 else 0 := by
  classical
  have hA : y.1.rowA i = A0 := congrArg Prod.fst hkey
  have hB : y.1.rowB i = B0 := congrArg Prod.snd hkey
  unfold compatibleBlockGenerator
  by_cases hBt : B0.card = t
  · rw [blockGenerator_eq_of_rowB_card (h := h) (g := g)]
    · simp [hA, hB, hBt]
    · rw [hB]
      exact hBt
  · rw [blockGenerator_eq_zero_of_rowB_card_ne (h := h) (g := g)]
    · simp [hBt]
    · rw [hB]
      exact hBt

theorem linearRowKeyFiber_sum_self_blockGenerator_eq_normalizer_mul
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (A0 : Finset P) (B0 : Finset Q) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (hFrozen : A0.card = linearA d i B0.card) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (A0, B0),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g i t y) =
      (linearThreeRowParams p q d next).normalizer i B0.card *
        (if B0.card = t then h.lift A0 * g.lift B0 else 0) := by
  classical
  let θ := linearThreeRowParams p q d next
  let fiber := fiberFinset
    (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
    (A0, B0)
  let value : Rat :=
    if B0.card = t then h.lift A0 * g.lift B0 else 0
  have hConst :
      ∀ y ∈ fiber,
        compatibleBlockGenerator θ h g i t y = value := by
    intro y hy
    have hkey :
        compatibleRowSigmaKey (P := P) (Q := Q) θ i y = (A0, B0) :=
      (mem_fiberFinset
        (key := compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (b := (A0, B0)) (x := y)).mp hy
    exact compatibleBlockGenerator_eq_of_rowKey
      (P := P) (Q := Q) θ h g hkey
  have hCard :
      ((fiber.card : Nat) : Rat) = θ.normalizer i B0.card := by
    simpa [θ, fiber] using
      linearRowKeyFiber_card_eq_normalizer_next
        (P := P) (Q := Q) p q d next i A0 B0
        hp hCardP hCardQ hnext hFrozen
  calc
    (∑ y ∈ fiber,
      compatibleBlockGenerator θ h g i t y)
        = ∑ _y ∈ fiber, value := by
          apply Finset.sum_congr rfl
          intro y hy
          exact hConst y hy
    _ = ((fiber.card : Nat) : Rat) * value := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = θ.normalizer i B0.card * value := by
          rw [hCard]

theorem linearRowKeyFiber_eq_empty_of_card_ne
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (i : Fin 3) (A0 : Finset P) (B0 : Finset Q)
    (hNot : A0.card ≠ linearA d i B0.card) :
    fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (A0, B0) =
      ∅ := by
  classical
  ext y
  constructor
  · intro hy
    have hkey :
        compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) i y =
          (A0, B0) :=
      (mem_fiberFinset
        (key := compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (b := (A0, B0)) (x := y)).mp hy
    have hA : y.1.rowA i = A0 := congrArg Prod.fst hkey
    have hB : y.1.rowB i = B0 := congrArg Prod.snd hkey
    have hCompat :
        (y.1.rowA i).card = linearA d i (y.1.rowBCount i) := by
      simpa [rowCompatible, linearThreeRowParams] using y.2 i
    have hFrozen : A0.card = linearA d i B0.card := by
      rw [← hA]
      rw [hCompat]
      unfold rowBCount
      rw [hB]
    exact (hNot hFrozen).elim
  · intro hFalse
    have hFalse' : False := by
      simp at hFalse
    exact False.elim hFalse'

theorem linearRowKeyFiber_sum_self_blockGenerator_eq_indicator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (A0 : Finset P) (B0 : Finset Q) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (A0, B0),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g i t y) =
      if _hFrozen : A0.card = linearA d i B0.card then
        (linearThreeRowParams p q d next).normalizer i B0.card *
          (if B0.card = t then h.lift A0 * g.lift B0 else 0)
      else 0 := by
  classical
  by_cases hFrozen : A0.card = linearA d i B0.card
  · have hSum :=
      linearRowKeyFiber_sum_self_blockGenerator_eq_normalizer_mul
      (P := P) (Q := Q) p q d next h g i A0 B0 t
      hp hCardP hCardQ hnext hFrozen
    by_cases hBt : B0.card = t
    · simpa [hFrozen, hBt] using hSum
    · simpa [hFrozen, hBt] using hSum
  · have hEmpty :=
      linearRowKeyFiber_eq_empty_of_card_ne
        (P := P) (Q := Q) p q d next i A0 B0 hFrozen
    rw [hEmpty]
    simp [hFrozen]

omit [Fintype E] [DecidableEq E] in
theorem sum_univ_finset_card_indicator_eq_powersetCard
    [Fintype E] [DecidableEq E] (a : Nat) (F : Finset E → Rat) :
    (∑ A : Finset E, if A.card = a then F A else 0) =
      ∑ A ∈ (Finset.univ : Finset E).powersetCard a, F A := by
  classical
  calc
    (∑ A : Finset E, if A.card = a then F A else 0)
        =
      ∑ A ∈ (Finset.univ.filter fun A : Finset E => A.card = a), F A := by
        rw [← Finset.sum_filter]
    _ = ∑ A ∈ (Finset.univ : Finset E).powersetCard a, F A := by
        apply Finset.sum_congr
        · ext A
          simp [Finset.mem_powersetCard]
        · intro A _
          rfl

theorem sum_univ_finset_pair_card_indicator_eq_product_powersetCard
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (a b : Nat) (F : Finset P → Finset Q → Rat) :
    (∑ X : Finset P × Finset Q,
      if X.1.card = a ∧ X.2.card = b then F X.1 X.2 else 0) =
      ∑ A ∈ (Finset.univ : Finset P).powersetCard a,
        ∑ B ∈ (Finset.univ : Finset Q).powersetCard b, F A B := by
  classical
  rw [Fintype.sum_prod_type]
  have hSplit :
      (∑ A : Finset P, ∑ B : Finset Q,
          if A.card = a ∧ B.card = b then F A B else 0) =
        ∑ A : Finset P,
          if A.card = a then
            ∑ B : Finset Q, if B.card = b then F A B else 0
          else 0 := by
    apply Finset.sum_congr rfl
    intro A _
    by_cases hA : A.card = a
    · simp [hA]
    · have hNo : ∀ B : Finset Q, ¬(A.card = a ∧ B.card = b) := by
        intro B h
        exact hA h.1
      simp [hA]
  rw [hSplit]
  rw [sum_univ_finset_card_indicator_eq_powersetCard
    (E := P) a
    (fun A => ∑ B : Finset Q, if B.card = b then F A B else 0)]
  apply Finset.sum_congr rfl
  intro A _
  exact sum_univ_finset_card_indicator_eq_powersetCard
    (E := Q) b (fun B => F A B)

theorem sum_finset_pair_card_indicator_eq_sum_sliceProduct
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (a b : Nat) (T : Slice P a × Slice Q b → Rat) :
    (∑ X : Finset P × Finset Q,
      if h : X.1.card = a ∧ X.2.card = b then
        T (⟨X.1, h.1⟩, ⟨X.2, h.2⟩)
      else 0) =
      ∑ z : Slice P a × Slice Q b, T z := by
  classical
  let S : Finset (Finset P) := (Finset.univ : Finset P).powersetCard a
  let U : Finset (Finset Q) := (Finset.univ : Finset Q).powersetCard b
  let Fpair : Finset P → Finset Q → Rat := fun A B =>
    if hA : A.card = a then
      if hB : B.card = b then T (⟨A, hA⟩, ⟨B, hB⟩) else 0
    else 0
  have hLeft :
      (∑ X : Finset P × Finset Q,
        if h : X.1.card = a ∧ X.2.card = b then
          T (⟨X.1, h.1⟩, ⟨X.2, h.2⟩)
        else 0) =
      (∑ X : Finset P × Finset Q,
        if h : X.1.card = a ∧ X.2.card = b then Fpair X.1 X.2 else 0) := by
    apply Finset.sum_congr rfl
    intro X _
    by_cases h : X.1.card = a ∧ X.2.card = b
    · rcases h with ⟨hA, hB⟩
      simp [Fpair, hA, hB]
    · simp [h]
  have hIndicator :=
    sum_univ_finset_pair_card_indicator_eq_product_powersetCard
      (P := P) (Q := Q) a b Fpair
  calc
    (∑ X : Finset P × Finset Q,
      if h : X.1.card = a ∧ X.2.card = b then
        T (⟨X.1, h.1⟩, ⟨X.2, h.2⟩)
      else 0)
        =
      ∑ A ∈ S, ∑ B ∈ U, Fpair A B := by
        simpa [S, U] using hLeft.trans hIndicator
    _ =
      ∑ A : {A : Finset P // A ∈ S},
        ∑ B : {B : Finset Q // B ∈ U}, Fpair A.1 B.1 := by
        rw [Finset.sum_subtype
          (s := S) (h := fun A => Iff.rfl)
          (f := fun A => ∑ B ∈ U, Fpair A B)]
        apply Fintype.sum_congr
        intro A
        rw [Finset.sum_subtype
          (s := U) (h := fun B => Iff.rfl)
          (f := fun B => Fpair A.1 B)]
    _ =
      ∑ A : {A : Finset P // A ∈ S},
        ∑ B : {B : Finset Q // B ∈ U},
          T
            (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
              ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩) := by
        apply Fintype.sum_congr
        intro A
        apply Fintype.sum_congr
        intro B
        have hA : A.1.card = a :=
          (Finset.mem_powersetCard.mp A.2).2
        have hB : B.1.card = b :=
          (Finset.mem_powersetCard.mp B.2).2
        simp [Fpair, hA, hB]
    _ = ∑ z : Slice P a × Slice Q b, T z := by
        simpa [S, U] using
          (sum_sliceProduct_eq_sum_powersetCardSubtype
            (P := P) (Q := Q) a b T).symm

theorem linearRowKey_indicator_sum_eq_normalizer_mul_product_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat) :
    (∑ key : Finset P × Finset Q,
      if _hFrozen : key.1.card = linearA d i key.2.card then
        (linearThreeRowParams p q d next).normalizer i key.2.card *
          (if key.2.card = t then h.lift key.1 * g.lift key.2 else 0)
      else 0) =
      (linearThreeRowParams p q d next).normalizer i t *
        (∑ A ∈ (Finset.univ : Finset P).powersetCard (linearA d i t),
          ∑ B ∈ (Finset.univ : Finset Q).powersetCard t,
            h.lift A * g.lift B) := by
  classical
  let c : Rat := (linearThreeRowParams p q d next).normalizer i t
  have hIndicator :
      (∑ key : Finset P × Finset Q,
        if hFrozen : key.1.card = linearA d i key.2.card then
          (linearThreeRowParams p q d next).normalizer i key.2.card *
            (if key.2.card = t then h.lift key.1 * g.lift key.2 else 0)
        else 0) =
        ∑ key : Finset P × Finset Q,
          if key.1.card = linearA d i t ∧ key.2.card = t then
            c * (h.lift key.1 * g.lift key.2)
          else 0 := by
    apply Finset.sum_congr rfl
    intro key _
    by_cases hB : key.2.card = t
    · have hLin :
          linearA d i key.2.card = linearA d i t := by rw [hB]
      by_cases hA : key.1.card = linearA d i t
      · have hFrozen : key.1.card = linearA d i key.2.card := by
          rw [hLin]
          exact hA
        simp [hB, hA, c]
      · have hFrozenFalse : ¬ key.1.card = linearA d i key.2.card := by
          intro hf
          exact hA (by simpa [hLin] using hf)
        simp [hB, hA]
    · have hPairFalse :
          ¬(key.1.card = linearA d i t ∧ key.2.card = t) := by
        intro hpair
        exact hB hpair.2
      by_cases hFrozen : key.1.card = linearA d i key.2.card
      · simp [hB, hFrozen]
      · simp [hB, hFrozen]
  calc
    (∑ key : Finset P × Finset Q,
      if hFrozen : key.1.card = linearA d i key.2.card then
        (linearThreeRowParams p q d next).normalizer i key.2.card *
          (if key.2.card = t then h.lift key.1 * g.lift key.2 else 0)
      else 0)
        =
      ∑ key : Finset P × Finset Q,
        if key.1.card = linearA d i t ∧ key.2.card = t then
          c * (h.lift key.1 * g.lift key.2)
        else 0 := hIndicator
    _ =
      ∑ A ∈ (Finset.univ : Finset P).powersetCard (linearA d i t),
        ∑ B ∈ (Finset.univ : Finset Q).powersetCard t,
          c * (h.lift A * g.lift B) := by
        exact sum_univ_finset_pair_card_indicator_eq_product_powersetCard
          (P := P) (Q := Q) (linearA d i t) t
          (fun A B => c * (h.lift A * g.lift B))
    _ =
      c *
        (∑ A ∈ (Finset.univ : Finset P).powersetCard (linearA d i t),
          ∑ B ∈ (Finset.univ : Finset Q).powersetCard t,
            h.lift A * g.lift B) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.mul_sum]
    _ =
      (linearThreeRowParams p q d next).normalizer i t *
        (∑ A ∈ (Finset.univ : Finset P).powersetCard (linearA d i t),
          ∑ B ∈ (Finset.univ : Finset Q).powersetCard t,
            h.lift A * g.lift B) := rfl

theorem linearThreeRowParams_sum_compatibleBlockGenerator_eq_normalizer_mul_product_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (∑ y : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g i t y) =
      (linearThreeRowParams p q d next).normalizer i t *
        (∑ A ∈ (Finset.univ : Finset P).powersetCard (linearA d i t),
          ∑ B ∈ (Finset.univ : Finset Q).powersetCard t,
            h.lift A * g.lift B) := by
  classical
  let θ := linearThreeRowParams p q d next
  let key :=
    compatibleRowSigmaKey
      (P := P) (Q := Q) (θ := θ) i
  let F : CompatibleSignedAllocationState P Q θ → Rat :=
    compatibleBlockGenerator θ h g i t
  have hPartition :=
    sum_fiberFinset_eq_sum_univ
      (Ω := CompatibleSignedAllocationState P Q θ)
      (β := Finset P × Finset Q)
      key F
  calc
    (∑ y : CompatibleSignedAllocationState P Q θ, F y)
        =
      ∑ b : Finset P × Finset Q, ∑ y ∈ fiberFinset key b, F y := by
        exact hPartition.symm
    _ =
      ∑ b : Finset P × Finset Q,
        if hFrozen : b.1.card = linearA d i b.2.card then
          θ.normalizer i b.2.card *
            (if b.2.card = t then h.lift b.1 * g.lift b.2 else 0)
        else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        rcases b with ⟨A0, B0⟩
        simpa [θ, key, F] using
          linearRowKeyFiber_sum_self_blockGenerator_eq_indicator
            (P := P) (Q := Q) p q d next h g i A0 B0 t
            hp hCardP hCardQ hnext
    _ =
      θ.normalizer i t *
        (∑ A ∈ (Finset.univ : Finset P).powersetCard (linearA d i t),
          ∑ B ∈ (Finset.univ : Finset Q).powersetCard t,
            h.lift A * g.lift B) := by
        simpa [θ] using
          linearRowKey_indicator_sum_eq_normalizer_mul_product_sum
            (P := P) (Q := Q) p q d next h g i t

theorem linearThreeRowParams_compatibleBlockGenerator_finiteMeanZero_of_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0) :
    finiteMeanZero
      (compatibleBlockGenerator
        (linearThreeRowParams p q d next) h g i t) := by
  classical
  unfold finiteMeanZero
  rw [linearThreeRowParams_sum_compatibleBlockGenerator_eq_normalizer_mul_product_sum
    (P := P) (Q := Q) p q d next h g i t
    hp hCardP hCardQ hnext]
  rw [Harmonic.sum_product_lift_over_univ_powersetCard_eq_zero_of_nonScalar
    (P := P) (Q := Q) (ell := ell) (m := m)
    (a := linearA d i t) (b := t) hNonScalar h g]
  ring

theorem fillTwoRowsState_compatibleWith_linearThreeRowParams
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = linearA d left B.card) :
    (fillTwoRowsState x.1 i left right A B).CompatibleWith
      (linearThreeRowParams p q d next) := by
  intro r
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hright_ne_i : right ≠ i := ne_of_mem_remainingRows hright
  have hright_ne_left : right ≠ left := fun h => hlr h.symm
  have hleft_ne_right : left ≠ right := hlr
  rcases eq_frozen_or_left_or_right_of_remainingRows
    (i := i) (left := left) (right := right) (r := r) hleft hright hlr with
    hr | hr | hr
  · subst r
    unfold rowCompatible
    rw [fillTwoRowsState_rowA_frozen
      (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_i]
    rw [fillTwoRowsState_rowBCount_frozen
      (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_i]
    exact x.2 i
  · subst r
    unfold rowCompatible
    rw [fillTwoRowsState_rowA_left
      (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_left hA]
    rw [fillTwoRowsState_rowBCount_left
      (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_left hB]
    simpa [linearThreeRowParams] using hAcard
  · subst r
    unfold rowCompatible
    rw [fillTwoRowsState_rowA_right
      (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
      A B hright_ne_i hleft_ne_right]
    rw [fillTwoRowsState_rowBCount_right
      (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
      A B hright_ne_i hleft_ne_right]
    have htotal :
        fin3Total d = d i + d left + d right :=
      fin3Total_eq_frozen_add_remaining d hleft hright hlr
    have hp' : p = q + (d i + d left + d right) := by
      rw [hp, htotal]
    have hiCompat := x.2 i
    have hAi :
        (x.1.rowA i).card = x.1.rowBCount i + d i := by
      simpa [rowCompatible, linearThreeRowParams, linearA] using hiCompat
    have hAcompl :
        ((x.1.rowA i)ᶜ).card = p - (x.1.rowBCount i + d i) := by
      rw [Finset.card_compl, hCardP, hAi]
    have hBcompl :
        ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
      rw [Finset.card_compl, hCardQ]
      rfl
    have hs_le_q : x.1.rowBCount i ≤ q := by
      unfold rowBCount
      rw [← hCardQ]
      exact Finset.card_le_univ (x.1.rowB i)
    have hB_le : B.card ≤ q - x.1.rowBCount i := by
      rw [← hBcompl]
      exact Finset.card_mono hB
    have hRightA :
        ((x.1.rowA i)ᶜ \ A).card =
          p - (x.1.rowBCount i + d i) - (B.card + d left) := by
      rw [Finset.card_sdiff_of_subset hA, hAcompl, hAcard]
      simp [linearA]
    have hRightB :
        ((x.1.rowB i)ᶜ \ B).card =
          q - x.1.rowBCount i - B.card := by
      rw [Finset.card_sdiff_of_subset hB, hBcompl]
    rw [hRightA, hRightB]
    simp [linearThreeRowParams, linearA]
    omega

noncomputable def compatibleFillTwoRowsState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = linearA d left B.card) :
    CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) :=
  ⟨fillTwoRowsState x.1 i left right A B,
    fillTwoRowsState_compatibleWith_linearThreeRowParams
      (P := P) (Q := Q) p q d next x A B hp hCardP hCardQ
      hleft hright hlr hA hB hAcard⟩

theorem compatibleFillTwoRowsState_rowSigmaKey_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = linearA d left B.card) :
    compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i
        (compatibleFillTwoRowsState
          (P := P) (Q := Q) p q d next x (i := i) (left := left)
          (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard) =
      compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x := by
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hright_ne_i : right ≠ i := ne_of_mem_remainingRows hright
  simp [compatibleRowSigmaKey, rowSigmaKey, compatibleFillTwoRowsState,
    fillTwoRowsState_rowA_frozen (P := P) (Q := Q) x.1
      (i := i) (left := left) (right := right) A B hleft_ne_i hright_ne_i,
    fillTwoRowsState_rowB_frozen (P := P) (Q := Q) x.1
      (i := i) (left := left) (right := right) A B hleft_ne_i hright_ne_i]

theorem compatibleFillTwoRowsState_rowA_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = linearA d left B.card) :
    ((compatibleFillTwoRowsState
      (P := P) (Q := Q) p q d next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard).1.rowA left) =
      A := by
  exact fillTwoRowsState_rowA_left
    (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
    A B (ne_of_mem_remainingRows hleft) (fun h => hlr h.symm) hA

theorem compatibleFillTwoRowsState_rowB_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = linearA d left B.card) :
    ((compatibleFillTwoRowsState
      (P := P) (Q := Q) p q d next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard).1.rowB left) =
      B := by
  exact fillTwoRowsState_rowB_left
    (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
    A B (ne_of_mem_remainingRows hleft) (fun h => hlr h.symm) hB

theorem compatibleBlockGenerator_compatibleFillTwoRowsState_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    {i left right : Fin 3} {t : Nat} (A : Finset P) (B : Finset Q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = linearA d left B.card)
    (hBcard : B.card = t) :
    compatibleBlockGenerator (linearThreeRowParams p q d next) h g left t
        (compatibleFillTwoRowsState
          (P := P) (Q := Q) p q d next x (i := i) (left := left)
          (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard) =
      h.lift A * g.lift B := by
  unfold compatibleBlockGenerator
  rw [blockGenerator_eq_of_rowB_card (h := h) (g := g)]
  · rw [compatibleFillTwoRowsState_rowA_left
      (P := P) (Q := Q) p q d next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard]
    rw [compatibleFillTwoRowsState_rowB_left
      (P := P) (Q := Q) p q d next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard]
  · rw [compatibleFillTwoRowsState_rowB_left
      (P := P) (Q := Q) p q d next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard]
    exact hBcard

theorem compatibleBlockGenerator_eq_of_compatibleRowSigmaKey_eq
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    {i : Fin 3} {t : Nat}
    {x y : CompatibleSignedAllocationState P Q θ}
    (hkey :
      compatibleRowSigmaKey (P := P) (Q := Q) θ i y =
        compatibleRowSigmaKey (P := P) (Q := Q) θ i x) :
    compatibleBlockGenerator θ h g i t y =
      compatibleBlockGenerator θ h g i t x := by
  unfold compatibleBlockGenerator
  exact blockGenerator_congr_row (P := P) (Q := Q) h g
    (i := i) (s := t) (x := y.1) (y := x.1)
    (congrArg Prod.fst hkey) (congrArg Prod.snd hkey)

theorem fillTwoRowsState_reconstruct_of_rowSigmaKey_late
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (x y : SignedAllocationState P Q) {i left right : Fin 3}
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hkey : rowSigmaKey (P := P) (Q := Q) i y =
      rowSigmaKey (P := P) (Q := Q) i x) :
    fillTwoRowsState x i left right (y.rowA left) (y.rowB left) = y := by
  have hAi : y.rowA i = x.rowA i := congrArg Prod.fst hkey
  have hBi : y.rowB i = x.rowB i := congrArg Prod.snd hkey
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hright_ne_i : right ≠ i := ne_of_mem_remainingRows hright
  have hright_ne_left : right ≠ left := fun h => hlr h.symm
  apply (signedAllocationStateEquivProd (P := P) (Q := Q)).injective
  apply Prod.ext
  · funext p
    change (fillTwoRowsState x i left right (y.rowA left) (y.rowB left)).plusOwner p =
      y.plusOwner p
    by_cases hxi : x.plusOwner p = i
    · have hxm : p ∈ x.rowA i := by simp [rowA, hxi]
      have hym : p ∈ y.rowA i := by
        rw [hAi]
        exact hxm
      have hyi : y.plusOwner p = i := by simpa [rowA] using hym
      simp [fillTwoRowsState, rowA, hxi, hyi]
    · have hxnot : p ∉ x.rowA i := by simp [rowA, hxi]
      have hynoti : y.plusOwner p ≠ i := by
        intro hyi
        have hym : p ∈ y.rowA i := by simp [rowA, hyi]
        have hxm : p ∈ x.rowA i := by
          rw [← hAi]
          exact hym
        exact hxnot hxm
      by_cases hyleft : y.plusOwner p = left
      · have hyleftmem : p ∈ y.rowA left := by simp [rowA, hyleft]
        simp [fillTwoRowsState, rowA, hxi, hyleft]
      · have hyright : y.plusOwner p = right := by
          rcases eq_frozen_or_left_or_right_of_remainingRows
            (i := i) (left := left) (right := right) (r := y.plusOwner p)
            hleft hright hlr with h | h | h
          · exact (hynoti h).elim
          · exact (hyleft h).elim
          · exact h
        have hynotleftmem : p ∉ y.rowA left := by
          simp [rowA, hyleft]
        simp [fillTwoRowsState, rowA, hxi, hyright, hright_ne_left]
  · funext q
    change (fillTwoRowsState x i left right (y.rowA left) (y.rowB left)).minusOwner q =
      y.minusOwner q
    by_cases hxq : x.minusOwner q = i
    · have hxm : q ∈ x.rowB i := by simp [rowB, hxq]
      have hym : q ∈ y.rowB i := by
        rw [hBi]
        exact hxm
      have hyi : y.minusOwner q = i := by simpa [rowB] using hym
      simp [fillTwoRowsState, rowB, hxq, hyi]
    · have hxnot : q ∉ x.rowB i := by simp [rowB, hxq]
      have hynoti : y.minusOwner q ≠ i := by
        intro hyi
        have hym : q ∈ y.rowB i := by simp [rowB, hyi]
        have hxm : q ∈ x.rowB i := by
          rw [← hBi]
          exact hym
        exact hxnot hxm
      by_cases hyleft : y.minusOwner q = left
      · have hyleftmem : q ∈ y.rowB left := by simp [rowB, hyleft]
        simp [fillTwoRowsState, rowB, hxq, hyleft]
      · have hyright : y.minusOwner q = right := by
          rcases eq_frozen_or_left_or_right_of_remainingRows
            (i := i) (left := left) (right := right) (r := y.minusOwner q)
            hleft hright hlr with h | h | h
          · exact (hynoti h).elim
          · exact (hyleft h).elim
          · exact h
        have hynotleftmem : q ∉ y.rowB left := by
          simp [rowB, hyleft]
        simp [fillTwoRowsState, rowB, hxq, hyright, hright_ne_left]


end SignedAllocationState

end KTV.Johnson
