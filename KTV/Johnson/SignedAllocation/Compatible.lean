import KTV.Johnson.SignedAllocation.Compatible.RowKey

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- Concrete completion choices for the `linearThreeRowParams` model after row
`i` has been frozen: choose the minus count `s` for the designated next row,
then choose the plus/minus subsets of the two complements. -/
noncomputable def linearNextCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3) :
    Finset (Σ _ : Nat, Finset P × Finset Q) :=
  (Finset.range (q - x.1.rowBCount i + 1)).sigma fun s =>
    ((x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s)).product
      ((x.1.rowB i)ᶜ.powersetCard s)

theorem mem_linearNextCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3) (c : Σ _ : Nat, Finset P × Finset Q) :
    c ∈ linearNextCompletionChoices (P := P) (Q := Q) p q d next x i ↔
      c.1 ∈ Finset.range (q - x.1.rowBCount i + 1) ∧
        c.2.1 ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) c.1) ∧
          c.2.2 ∈ (x.1.rowB i)ᶜ.powersetCard c.1 := by
  simp [linearNextCompletionChoices]

theorem linearNextCompletionChoices_card
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3) :
    (linearNextCompletionChoices (P := P) (Q := Q) p q d next x i).card =
      ∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
        Nat.choose ((x.1.rowA i)ᶜ.card) (linearA d (next i) s) *
          Nat.choose ((x.1.rowB i)ᶜ.card) s := by
  simp [linearNextCompletionChoices, Finset.card_powersetCard]

theorem linearNextCompletionChoices_sum_by_count
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3) (H : Nat → Rat) :
    (∑ c ∈ linearNextCompletionChoices (P := P) (Q := Q) p q d next x i,
      H c.1) =
      ∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
        ((Nat.choose ((x.1.rowA i)ᶜ.card) (linearA d (next i) s) *
          Nat.choose ((x.1.rowB i)ᶜ.card) s : Nat) : Rat) * H s := by
  classical
  let R := Finset.range (q - x.1.rowBCount i + 1)
  let PA : Nat → Finset (Finset P) := fun s =>
    (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s)
  let PB : Nat → Finset (Finset Q) := fun s =>
    (x.1.rowB i)ᶜ.powersetCard s
  calc
    (∑ c ∈ linearNextCompletionChoices (P := P) (Q := Q) p q d next x i,
      H c.1)
        =
      ∑ s ∈ R, ∑ AB ∈ (PA s).product (PB s), H s := by
        change
          (∑ c ∈ R.sigma (fun s => (PA s).product (PB s)), H c.1) =
            ∑ s ∈ R, ∑ AB ∈ (PA s).product (PB s), H s
        rw [Finset.sum_sigma]
    _ =
      ∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
        ((Nat.choose ((x.1.rowA i)ᶜ.card) (linearA d (next i) s) *
          Nat.choose ((x.1.rowB i)ᶜ.card) s : Nat) : Rat) * H s := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [PA, PB, Finset.card_product, Finset.card_powersetCard,
          Nat.cast_mul]

theorem linearNextCompletionChoices_card_eq_normalizer
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    ((linearNextCompletionChoices (P := P) (Q := Q) p q d next x i).card : Rat) =
      (linearThreeRowParams p q d next).normalizer i (x.1.rowBCount i) := by
  have hAi :
      (x.1.rowA i).card = linearA d i (x.1.rowBCount i) := by
    simpa [rowCompatible, linearThreeRowParams] using x.2 i
  have hAcompl :
      ((x.1.rowA i)ᶜ).card = p - linearA d i (x.1.rowBCount i) := by
    rw [Finset.card_compl, hCardP, hAi]
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  rw [linearNextCompletionChoices_card]
  unfold linearThreeRowParams linearCompletionNormalizer
  simp [hAcompl, hBcompl]

/-- The actual compatible state obtained from one concrete next-row completion
choice.  The other remaining row is forced to take the complementary subsets. -/
noncomputable def linearNextChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d (next i) B.card := by
    rw [hAcard_s, hBcard]
  exact compatibleFillTwoRowsState
    (P := P) (Q := Q) p q d next x
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard

theorem linearNextChoiceState_mem_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c ∈
      fiberFinset (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d (next i) B.card := by
    rw [hAcard_s, hBcard]
  rw [mem_fiberFinset]
  change
    compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i
        (compatibleFillTwoRowsState
          (P := P) (Q := Q) p q d next x
          (i := i) (left := next i) (right := otherRemainingRow i (next i))
          A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
          ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard) =
      compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x
  exact compatibleFillTwoRowsState_rowSigmaKey_frozen
    (P := P) (Q := Q) p q d next x
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard

theorem compatibleBlockGenerator_linearNextChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        (next i) c.1.1
        (linearNextChoiceState
          (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c) =
      h.lift c.1.2.1 * g.lift c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d (next i) B.card := by
    rw [hAcard_s, hBcard]
  change
    compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        (next i) s
        (compatibleFillTwoRowsState
          (P := P) (Q := Q) p q d next x
          (i := i) (left := next i) (right := otherRemainingRow i (next i))
          A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
          ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard) =
      h.lift A * g.lift B
  exact compatibleBlockGenerator_compatibleFillTwoRowsState_left
    (P := P) (Q := Q) p q d next x h g
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    (t := s) A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard hBcard

theorem linearNextChoiceState_rowA_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    (linearNextChoiceState
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1.rowA
        (next i) = c.1.2.1 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d (next i) B.card := by
    rw [hAcard_s, hBcard]
  change
    (compatibleFillTwoRowsState
      (P := P) (Q := Q) p q d next x
      (i := i) (left := next i) (right := otherRemainingRow i (next i))
      A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
      ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard).1.rowA
        (next i) = A
  exact compatibleFillTwoRowsState_rowA_left
    (P := P) (Q := Q) p q d next x
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard

theorem linearNextChoiceState_rowB_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    (linearNextChoiceState
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1.rowB
        (next i) = c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d (next i) B.card := by
    rw [hAcard_s, hBcard]
  change
    (compatibleFillTwoRowsState
      (P := P) (Q := Q) p q d next x
      (i := i) (left := next i) (right := otherRemainingRow i (next i))
      A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
      ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard).1.rowB
        (next i) = B
  exact compatibleFillTwoRowsState_rowB_left
    (P := P) (Q := Q) p q d next x
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard

theorem linearNextChoiceState_rowBCount_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    (linearNextChoiceState
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1.rowBCount i =
      x.1.rowBCount i := by
  classical
  have hmem :=
    linearNextChoiceState_mem_fiber
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i
          (linearNextChoiceState
            (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c) =
        compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (b := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
      (x := linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c)).mp hmem
  have hRowB :
      (linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1.rowB i =
        x.1.rowB i := by
    simpa [compatibleRowSigmaKey, rowSigmaKey] using congrArg Prod.snd hkey
  unfold rowBCount
  rw [hRowB]

theorem linearNextChoiceState_rowBCount_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    (linearNextChoiceState
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1.rowBCount
        (next i) = c.1.1 := by
  classical
  have hRowB :=
    linearNextChoiceState_rowB_next
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c
  have hc :=
    (mem_linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i c.1).mp c.2
  have hBcard : c.1.2.2.card = c.1.1 :=
    (Finset.mem_powersetCard.mp hc.2.2).2
  unfold rowBCount
  rw [hRowB, hBcard]

theorem linearNextChoiceState_rowBCount_other
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    (linearNextChoiceState
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1.rowBCount
        (otherRemainingRow i (next i)) =
      q - x.1.rowBCount i - c.1.1 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d (next i) B.card := by
    rw [hAcard_s, hBcard]
  change
    (fillTwoRowsState x.1 i (next i) (otherRemainingRow i (next i)) A B).rowBCount
        (otherRemainingRow i (next i)) =
      q - x.1.rowBCount i - s
  rw [fillTwoRowsState_rowBCount_right
    (P := P) (Q := Q) x.1
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    A B
    (ne_of_mem_remainingRows (otherRemainingRow_mem hnext))
    ((otherRemainingRow_ne_left hnext).symm)]
  rw [Finset.card_sdiff_of_subset hB, Finset.card_compl, hCardQ, hBcard]
  rfl

theorem signedCountSimplexOfCard_linearNextChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    signedCountSimplexOfCard
        (P := P) (Q := Q) q hCardQ
        (linearNextChoiceState
          (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1 =
      countSimplex3WithFrozenTarget
        (N := q) i (next i)
        (countCoord i (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
        c.1.1
        (countCoord_le_total i
          (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
        hnext
        (by
          have hc :=
            (mem_linearNextCompletionChoices
              (P := P) (Q := Q) p q d next x i c.1).mp c.2
          have hle : c.1.1 ≤ q - x.1.rowBCount i :=
            Nat.le_of_lt_succ (Finset.mem_range.mp hc.1)
          simpa [countCoord_signedCountSimplexOfCard] using hle) := by
  classical
  apply Subtype.ext
  funext r
  apply Fin.ext
  rcases eq_frozen_or_left_or_right_of_remainingRows
      (i := i) (left := next i) (right := otherRemainingRow i (next i)) (r := r)
      hnext (otherRemainingRow_mem hnext) ((otherRemainingRow_ne_left hnext).symm) with
    hr | hr | hr
  · subst r
    change
      countCoord i
          (signedCountSimplexOfCard
            (P := P) (Q := Q) q hCardQ
            (linearNextChoiceState
              (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1) =
        countCoord i
          (countSimplex3WithFrozenTarget
            (N := q) i (next i)
            (countCoord i (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            c.1.1
            (countCoord_le_total i
              (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            hnext _)
    simp [linearNextChoiceState_rowBCount_frozen
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c,
      countCoord_signedCountSimplexOfCard]
  · subst r
    change
      countCoord (next i)
          (signedCountSimplexOfCard
            (P := P) (Q := Q) q hCardQ
            (linearNextChoiceState
              (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1) =
        countCoord (next i)
          (countSimplex3WithFrozenTarget
            (N := q) i (next i)
            (countCoord i (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            c.1.1
            (countCoord_le_total i
              (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            hnext _)
    simp [linearNextChoiceState_rowBCount_next
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c,
      countCoord_signedCountSimplexOfCard]
  · subst r
    change
      countCoord (otherRemainingRow i (next i))
          (signedCountSimplexOfCard
            (P := P) (Q := Q) q hCardQ
            (linearNextChoiceState
              (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1) =
        countCoord (otherRemainingRow i (next i))
          (countSimplex3WithFrozenTarget
            (N := q) i (next i)
            (countCoord i (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            c.1.1
            (countCoord_le_total i
              (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            hnext _)
    simp [linearNextChoiceState_rowBCount_other
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c,
      countCoord_signedCountSimplexOfCard]

theorem compatibleBlockGenerator_linearNextChoiceState_target
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i})
    (t : Nat) :
    compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        (next i) t
        (linearNextChoiceState
          (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c) =
      if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
  classical
  by_cases hst : c.1.1 = t
  · subst t
    simp [compatibleBlockGenerator_linearNextChoiceState
      (P := P) (Q := Q) p q d next x h g i hp hCardP hCardQ hnext c]
  · have hRowB :=
      linearNextChoiceState_rowB_next
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c
    have hc :=
      (mem_linearNextCompletionChoices
        (P := P) (Q := Q) p q d next x i c.1).mp c.2
    have hBcard : c.1.2.2.card = c.1.1 :=
      (Finset.mem_powersetCard.mp hc.2.2).2
    have hCardNe :
        ((linearNextChoiceState
          (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c).1.rowB
            (next i)).card ≠ t := by
      rw [hRowB, hBcard]
      exact hst
    simp [compatibleBlockGenerator, blockGenerator, hCardNe, hst]

/-- The inverse choice read off from a compatible state in the frozen-row
fiber: use the designated next row's count and row subsets. -/
noncomputable def linearNextFiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (_hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)}) :
    {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i} := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i y =
        compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (b := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
      (x := y)).mp hy
  have hAi : y.1.rowA i = x.1.rowA i := congrArg Prod.fst hkey
  have hBi : y.1.rowB i = x.1.rowB i := congrArg Prod.snd hkey
  let s := y.1.rowBCount (next i)
  let A := y.1.rowA (next i)
  let B := y.1.rowB (next i)
  have hnext_ne_i : next i ≠ i := ne_of_mem_remainingRows hnext
  have hAsubY : A ⊆ (y.1.rowA i)ᶜ := by
    exact rowA_subset_compl_of_ne
      (P := P) (Q := Q) y.1 (i := i) (j := next i) hnext_ne_i
  have hBsubY : B ⊆ (y.1.rowB i)ᶜ := by
    exact rowB_subset_compl_of_ne
      (P := P) (Q := Q) y.1 (i := i) (j := next i) hnext_ne_i
  have hAsub : A ⊆ (x.1.rowA i)ᶜ := by
    simpa [A, hAi]
      using hAsubY
  have hBsub : B ⊆ (x.1.rowB i)ᶜ := by
    simpa [B, hBi]
      using hBsubY
  have hAcard : A.card = linearA d (next i) s := by
    simpa [A, s, rowCompatible, linearThreeRowParams]
      using y.2 (next i)
  have hBcard : B.card = s := by
    simp [B, s, rowBCount]
  have hA_mem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s) :=
    Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩
  have hB_mem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  have hs_le : s ≤ q - x.1.rowBCount i := by
    rw [← hBcompl]
    calc
      s = B.card := hBcard.symm
      _ ≤ ((x.1.rowB i)ᶜ).card := Finset.card_mono hBsub
  have hs_range : s ∈ Finset.range (q - x.1.rowBCount i + 1) := by
    rw [Finset.mem_range]
    omega
  refine ⟨⟨s, (A, B)⟩, ?_⟩
  rw [mem_linearNextCompletionChoices
    (P := P) (Q := Q) p q d next x i ⟨s, (A, B)⟩]
  exact ⟨hs_range, hA_mem, hB_mem⟩

theorem linearNextChoiceState_fiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)}) :
    linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext
        (linearNextFiberStateChoice
          (P := P) (Q := Q) p q d next x i hCardP hCardQ hnext y) =
      y.1 := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i y =
        compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (b := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
      (x := y)).mp hy
  have hkeyRaw :
      rowSigmaKey (P := P) (Q := Q) i y.1 =
        rowSigmaKey (P := P) (Q := Q) i x.1 := by
    simpa [compatibleRowSigmaKey] using hkey
  apply Subtype.ext
  change
    (fillTwoRowsState x.1 i (next i) (otherRemainingRow i (next i))
        (y.1.rowA (next i)) (y.1.rowB (next i))) = y.1
  exact fillTwoRowsState_reconstruct_of_rowSigmaKey
    (P := P) (Q := Q) x.1 y.1
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hkeyRaw

theorem linearNextFiberStateChoice_choiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i}) :
    linearNextFiberStateChoice
        (P := P) (Q := Q) p q d next x i hCardP hCardQ hnext
        ⟨linearNextChoiceState
            (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c,
          linearNextChoiceState_mem_fiber
            (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c⟩ =
      c := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i ⟨s, (A, B)⟩).mp hc
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s := hc'.2.2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  let c0 : {c // c ∈ linearNextCompletionChoices
      (P := P) (Q := Q) p q d next x i} := ⟨⟨s, (A, B)⟩, hc⟩
  have hRowA :
      (linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c0).1.rowA
          (next i) = A := by
    simpa [c0] using
      linearNextChoiceState_rowA_next
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c0
  have hRowB :
      (linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c0).1.rowB
          (next i) = B := by
    simpa [c0] using
      linearNextChoiceState_rowB_next
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c0
  have hCount :
      (linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c0).1.rowBCount
          (next i) = s := by
    unfold rowBCount
    rw [hRowB, hBcard]
  apply Subtype.ext
  rw [Sigma.ext_iff]
  refine ⟨hCount, ?_⟩
  exact heq_of_eq (Prod.ext hRowA hRowB)

theorem linearNextCompletionChoices_card_eq_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (linearNextCompletionChoices (P := P) (Q := Q) p q d next x i).card =
      (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)).card := by
  classical
  let choices := linearNextCompletionChoices (P := P) (Q := Q) p q d next x i
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
  refine Finset.card_bij'
    (s := choices) (t := fiber)
    (i := fun c hc =>
      linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext ⟨c, hc⟩)
    (j := fun y hy =>
      (linearNextFiberStateChoice
        (P := P) (Q := Q) p q d next x i hCardP hCardQ hnext
        ⟨y, hy⟩).1)
    ?_ ?_ ?_ ?_
  · intro c hc
    exact linearNextChoiceState_mem_fiber
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext ⟨c, hc⟩
  · intro y hy
    exact (linearNextFiberStateChoice
      (P := P) (Q := Q) p q d next x i hCardP hCardQ hnext
      ⟨y, hy⟩).2
  · intro c hc
    exact congrArg Subtype.val
      (linearNextFiberStateChoice_choiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext ⟨c, hc⟩)
  · intro y hy
    exact linearNextChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext ⟨y, hy⟩

theorem linearNextFiber_card_eq_normalizer
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (((fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)).card : Nat) : Rat) =
      (linearThreeRowParams p q d next).normalizer i (x.1.rowBCount i) := by
  have hCard :=
    linearNextCompletionChoices_card_eq_fiber
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext
  rw [← hCard]
  exact linearNextCompletionChoices_card_eq_normalizer
    (P := P) (Q := Q) p q d next x i hCardP hCardQ

theorem linearSelfFiber_sum_blockGenerator_eq_normalizer_mul
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g i t y) =
      (linearThreeRowParams p q d next).normalizer i (x.1.rowBCount i) *
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g i t x := by
  classical
  let θ := linearThreeRowParams p q d next
  let fiber := fiberFinset
    (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
    (compatibleRowSigmaKey (P := P) (Q := Q) θ i x)
  have hConst :
      ∀ y ∈ fiber,
        compatibleBlockGenerator θ h g i t y =
          compatibleBlockGenerator θ h g i t x := by
    intro y hy
    exact compatibleBlockGenerator_eq_of_compatibleRowSigmaKey_eq
      (P := P) (Q := Q) θ h g
      ((mem_fiberFinset
        (key := compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (b := compatibleRowSigmaKey (P := P) (Q := Q) θ i x)
        (x := y)).mp hy)
  have hCard :
      ((fiber.card : Nat) : Rat) = θ.normalizer i (x.1.rowBCount i) := by
    simpa [θ, fiber] using
      linearNextFiber_card_eq_normalizer
        (P := P) (Q := Q) p q d next x i
        hp hCardP hCardQ hnext
  calc
    (∑ y ∈ fiber, compatibleBlockGenerator θ h g i t y)
        = ∑ _y ∈ fiber, compatibleBlockGenerator θ h g i t x := by
          apply Finset.sum_congr rfl
          intro y hy
          exact hConst y hy
    _ = ((fiber.card : Nat) : Rat) *
          compatibleBlockGenerator θ h g i t x := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = θ.normalizer i (x.1.rowBCount i) *
          compatibleBlockGenerator θ h g i t x := by
          rw [hCard]

theorem linearNextChoices_attach_sum_eq_fiber_attach_sum_function
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (F : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat) :
    (∑ c ∈ (linearNextCompletionChoices
        (P := P) (Q := Q) p q d next x i).attach,
      F (linearNextChoiceState
          (P := P) (Q := Q) p q d next x i
          hp hCardP hCardQ hnext c)) =
      ∑ y ∈ (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)).attach,
        F y.1 := by
  classical
  let choices := linearNextCompletionChoices (P := P) (Q := Q) p q d next x i
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
  refine Finset.sum_bij'
    (s := choices.attach) (t := fiber.attach)
    (i := fun c _ =>
      ⟨linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c,
        linearNextChoiceState_mem_fiber
          (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c⟩)
    (j := fun y _ =>
      linearNextFiberStateChoice
        (P := P) (Q := Q) p q d next x i hCardP hCardQ hnext y)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp [fiber]
  · intro y hy
    simp [choices]
  · intro c hc
    exact linearNextFiberStateChoice_choiceState
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c
  · intro y hy
    apply Subtype.ext
    exact linearNextChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext y
  · intro c hc
    rfl

theorem finiteCondExp_compatibleRowSigmaKey_countSimplexDependent_eq_linearCountConditionalProjection
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (G : CountSimplex3 q → Rat)
    (i : Fin 3)
    (x : CompatibleSignedAllocationState P Q
      (linearThreeRowParams p q d next)) :
    finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (fun y : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) =>
          G (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1)) x =
      linearCountConditionalProjection p q d next hnext i G
        (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1) := by
  classical
  let θ := linearThreeRowParams p q d next
  let fiber := fiberFinset
    (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
    (compatibleRowSigmaKey (P := P) (Q := Q) θ i x)
  let choices :=
    linearNextCompletionChoices (P := P) (Q := Q) p q d next x i
  let F : CompatibleSignedAllocationState P Q θ → Rat := fun y =>
    G (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1)
  have hSourceLe : x.1.rowBCount i ≤ q := by
    simpa [hCardQ] using
      rowBCount_le_card (P := P) (Q := Q) x.1 i
  let H : Nat → Rat := fun t =>
    if ht : t ≤ q - x.1.rowBCount i then
      G (countSimplex3WithFrozenTarget
        (N := q) i (next i) (x.1.rowBCount i) t
        hSourceLe (hnext i) ht)
    else 0
  have hFiberToChoices :
      (∑ y ∈ fiber, F y) =
        ∑ c ∈ choices.attach,
          F (linearNextChoiceState
            (P := P) (Q := Q) p q d next x i
            hp hCardP hCardQ (hnext i) c) := by
    calc
      (∑ y ∈ fiber, F y)
          = ∑ y ∈ fiber.attach, F y.1 := by
            exact (Finset.sum_attach fiber F).symm
      _ =
        ∑ c ∈ choices.attach,
          F (linearNextChoiceState
            (P := P) (Q := Q) p q d next x i
            hp hCardP hCardQ (hnext i) c) := by
          simpa [θ, fiber, choices, F] using
            (linearNextChoices_attach_sum_eq_fiber_attach_sum_function
              (P := P) (Q := Q) p q d next x i
              hp hCardP hCardQ (hnext i) F).symm
  have hChoicesToValue :
      (∑ c ∈ choices.attach,
          F (linearNextChoiceState
            (P := P) (Q := Q) p q d next x i
            hp hCardP hCardQ (hnext i) c)) =
        ∑ c ∈ choices, H c.1 := by
    calc
      (∑ c ∈ choices.attach,
          F (linearNextChoiceState
            (P := P) (Q := Q) p q d next x i
            hp hCardP hCardQ (hnext i) c))
          = ∑ c ∈ choices.attach, H c.1.1 := by
            apply Finset.sum_congr rfl
            intro c _hc
            have hc :=
              (mem_linearNextCompletionChoices
                (P := P) (Q := Q) p q d next x i c.1).mp c.2
            have hle : c.1.1 ≤ q - x.1.rowBCount i :=
              Nat.le_of_lt_succ (Finset.mem_range.mp hc.1)
            unfold F H
            rw [signedCountSimplexOfCard_linearNextChoiceState
              (P := P) (Q := Q) p q d next x i
              hp hCardP hCardQ (hnext i) c]
            rw [dif_pos hle]
            apply congrArg G
            apply Subtype.ext
            funext r
            apply Fin.ext
            rcases eq_frozen_or_left_or_right_of_remainingRows
                (i := i) (left := next i)
                (right := otherRemainingRow i (next i)) (r := r)
                (hnext i) (otherRemainingRow_mem (hnext i))
                ((otherRemainingRow_ne_left (hnext i)).symm) with
              hr | hr | hr
            · subst r
              simp [countCoord_signedCountSimplexOfCard]
            · subst r
              simp [countCoord_signedCountSimplexOfCard]
            · subst r
              simp [countCoord_signedCountSimplexOfCard]
      _ = ∑ c ∈ choices, H c.1 := by
          exact Finset.sum_attach choices (fun c => H c.1)
  have hChoiceGrouped :
      (∑ c ∈ choices, H c.1) =
        ∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
          ((Nat.choose ((x.1.rowA i)ᶜ.card) (linearA d (next i) s) *
            Nat.choose ((x.1.rowB i)ᶜ.card) s : Nat) : Rat) * H s := by
    simpa [choices] using
      linearNextCompletionChoices_sum_by_count
        (P := P) (Q := Q) p q d next x i H
  have hFiberCard :
      ((fiber.card : Nat) : Rat) =
        (linearThreeRowParams p q d next).normalizer i (x.1.rowBCount i) := by
    simpa [θ, fiber] using
      linearNextFiber_card_eq_normalizer
        (P := P) (Q := Q) p q d next x i
        hp hCardP hCardQ (hnext i)
  have hAi :
      (x.1.rowA i).card = linearA d i (x.1.rowBCount i) := by
    simpa [rowCompatible, linearThreeRowParams] using x.2 i
  have hAcompl :
      ((x.1.rowA i)ᶜ).card =
        p - linearA d i (x.1.rowBCount i) := by
    rw [Finset.card_compl, hCardP, hAi]
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  unfold finiteCondExp finsetAverage
  change
    (∑ y ∈ fiber, F y) / (fiber.card : Rat) =
      linearCountConditionalProjection p q d next hnext i G
        (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1)
  rw [hFiberToChoices, hChoicesToValue, hChoiceGrouped, hFiberCard]
  have hWeighted :
      (∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
          ((Nat.choose ((x.1.rowA i)ᶜ.card) (linearA d (next i) s) *
            Nat.choose ((x.1.rowB i)ᶜ.card) s : Nat) : Rat) * H s) /
          (linearThreeRowParams p q d next).normalizer i (x.1.rowBCount i) =
        ∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
          linearCompletionWeight p q d next i (x.1.rowBCount i) s * H s := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    simp [linearCompletionWeight, linearThreeRowParams, hAcompl, hBcompl,
      Nat.cast_mul]
    ring
  rw [hWeighted]
  unfold linearCountConditionalProjection
  simp only [countCoord_signedCountSimplexOfCard]
  rw [← Fin.sum_univ_eq_sum_range (fun s =>
    linearCompletionWeight p q d next i (x.1.rowBCount i) s * H s)]
  apply Finset.sum_congr rfl
  intro s hs
  have hle : s.1 ≤ q - x.1.rowBCount i :=
    Nat.le_of_lt_succ s.2
  unfold H
  rw [dif_pos hle]

theorem linearNextChoices_attach_sum_eq_fiber_attach_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (∑ c ∈ (linearNextCompletionChoices
        (P := P) (Q := Q) p q d next x i).attach,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        (next i) t
        (linearNextChoiceState
          (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c)) =
      ∑ y ∈ (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)).attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          (next i) t y.1 := by
  classical
  let choices := linearNextCompletionChoices (P := P) (Q := Q) p q d next x i
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
  refine Finset.sum_bij'
    (s := choices.attach) (t := fiber.attach)
    (i := fun c _ =>
      ⟨linearNextChoiceState
        (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c,
        linearNextChoiceState_mem_fiber
          (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c⟩)
    (j := fun y _ =>
      linearNextFiberStateChoice
        (P := P) (Q := Q) p q d next x i hCardP hCardQ hnext y)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp [fiber]
  · intro y hy
    simp [choices]
  · intro c hc
    exact linearNextFiberStateChoice_choiceState
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c
  · intro y hy
    apply Subtype.ext
    exact linearNextChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext y
  · intro c hc
    rfl

theorem linearNextChoices_attach_sum_blockGenerator_eq_product_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1)) :
    (∑ c ∈ (linearNextCompletionChoices
        (P := P) (Q := Q) p q d next x i).attach,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        (next i) t
        (linearNextChoiceState
          (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c)) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  let choices := linearNextCompletionChoices (P := P) (Q := Q) p q d next x i
  let R := Finset.range (q - x.1.rowBCount i + 1)
  let PA : Nat → Finset (Finset P) := fun s =>
    (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) s)
  let PB : Nat → Finset (Finset Q) := fun s =>
    (x.1.rowB i)ᶜ.powersetCard s
  have hToIf :
      (∑ c ∈ choices.attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          (next i) t
          (linearNextChoiceState
            (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c)) =
        ∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
    apply Finset.sum_congr rfl
    intro c hc
    exact compatibleBlockGenerator_linearNextChoiceState_target
      (P := P) (Q := Q) p q d next x h g i hp hCardP hCardQ hnext c t
  have hAttach :
      (∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0) =
        ∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0 := by
    exact Finset.sum_attach choices
      (fun c : Σ s : Nat, Finset P × Finset Q =>
        if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0)
  have htLe : t ≤ q - x.1.rowBCount i := by
    rw [Finset.mem_range] at htRange
    omega
  have hChoiceProduct :
      (∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0) =
        ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := by
    calc
      (∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0)
          =
        ∑ s ∈ R, ∑ AB ∈ (PA s).product (PB s),
          if s = t then h.lift AB.1 * g.lift AB.2 else 0 := by
          change
            (∑ c ∈ R.sigma (fun s => (PA s).product (PB s)),
                if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0) =
              ∑ s ∈ R, ∑ AB ∈ (PA s).product (PB s),
                if s = t then h.lift AB.1 * g.lift AB.2 else 0
          rw [Finset.sum_sigma]
      _ =
        ∑ AB ∈ (PA t).product (PB t),
          if t = t then h.lift AB.1 * g.lift AB.2 else 0 := by
          apply Finset.sum_eq_single t
          · intro s hs hst
            simp [hst]
          · intro htNot
            exact (htNot htRange).elim
      _ =
        ∑ AB ∈ (PA t).product (PB t), h.lift AB.1 * g.lift AB.2 := by
          simp
      _ =
        ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := by
          simp [PA, PB, Finset.sum_product]
  calc
    (∑ c ∈ choices.attach,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        (next i) t
        (linearNextChoiceState
          (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c))
        = ∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := hToIf
    _ = ∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0 := hAttach
    _ = ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := hChoiceProduct

theorem linearNextFiber_sum_blockGenerator_eq_product_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1)) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        (next i) t y) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
  calc
    (∑ y ∈ fiber,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        (next i) t y)
        =
      ∑ y ∈ fiber.attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          (next i) t y.1 := by
        exact (Finset.sum_attach fiber
          (fun y =>
            compatibleBlockGenerator (linearThreeRowParams p q d next) h g
              (next i) t y)).symm
    _ =
      ∑ c ∈ (linearNextCompletionChoices
          (P := P) (Q := Q) p q d next x i).attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          (next i) t
          (linearNextChoiceState
            (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext c) := by
        exact (linearNextChoices_attach_sum_eq_fiber_attach_sum
          (P := P) (Q := Q) p q d next x h g i t
          hp hCardP hCardQ hnext).symm
    _ =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d (next i) t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
        exact linearNextChoices_attach_sum_blockGenerator_eq_product_sum
          (P := P) (Q := Q) p q d next x h g i t
          hp hCardP hCardQ hnext htRange

theorem linearNextFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (hTrans :
      (linearThreeRowParams p q d next).canTransition
        i (x.1.rowBCount i) (next i) t) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        (next i) t y) =
      ((linearThreeRowParams p q d next).completionWeight
        i (x.1.rowBCount i) (next i) t : Rat) *
        productPowersetCardAverage
          (P := P) (Q := Q) (linearA d (next i) t) t
          (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
          (fun A' B' => h.lift A' * g.lift B') := by
  have htLe : t ≤ q - x.1.rowBCount i := by
    simpa [linearThreeRowParams] using hTrans.2
  have htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1) := by
    rw [Finset.mem_range]
    omega
  have hCardPθ :
      Fintype.card P = (linearThreeRowParams p q d next).pCard := by
    simpa [linearThreeRowParams] using hCardP
  have hCardQθ :
      Fintype.card Q = (linearThreeRowParams p q d next).qCard := by
    simpa [linearThreeRowParams] using hCardQ
  have hAcardθ :
      (x.1.rowA i).card =
        (linearThreeRowParams p q d next).aSize i (x.1.rowBCount i) := by
    simpa [rowCompatible] using x.2 i
  have hBcard : (x.1.rowB i).card = x.1.rowBCount i := rfl
  have hAvail :=
    SectorParams.canTransition_availability
      (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next)
      (i := i) (j := next i) (s := x.1.rowBCount i) (t := t)
      (A := x.1.rowA i) (B := x.1.rowB i)
      hCardPθ hCardQθ hAcardθ hBcard hTrans
  have hAvailA :
      linearA d (next i) t ≤ ((x.1.rowA i)ᶜ).card := by
    simpa [linearThreeRowParams] using hAvail.1
  have hAvailB : t ≤ ((x.1.rowB i)ᶜ).card := hAvail.2
  have hAi :
      (x.1.rowA i).card = linearA d i (x.1.rowBCount i) := by
    simpa [rowCompatible, linearThreeRowParams] using x.2 i
  have hAcompl :
      ((x.1.rowA i)ᶜ).card = p - linearA d i (x.1.rowBCount i) := by
    rw [Finset.card_compl, hCardP, hAi]
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  rw [linearNextFiber_sum_blockGenerator_eq_product_sum
    (P := P) (Q := Q) p q d next x h g i t
    hp hCardP hCardQ hnext htRange]
  rw [← completionWeight_mul_productPowersetCardAverage_eq_sum
    (P := P) (Q := Q)
    (a := linearA d (next i) t) (b := t)
    (UP := (x.1.rowA i)ᶜ) (UQ := (x.1.rowB i)ᶜ)
    hAvailA hAvailB
    (fun A' B' => h.lift A' * g.lift B')]
  simp [SectorParams.completionWeight, linearThreeRowParams, hAcompl, hBcompl,
    Nat.cast_mul]

theorem linearNext_offDiagonalFiberCounting_nextTarget
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (hTrans :
      (linearThreeRowParams p q d next).canTransition
        i (x.1.rowBCount i) (next i) t) :
      let fiber :=
        fiberFinset
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
      ((fiber.card : Nat) : Rat) =
          (linearThreeRowParams p q d next).normalizer i (x.1.rowBCount i) ∧
        (∑ y ∈ fiber,
          compatibleBlockGenerator (linearThreeRowParams p q d next) h g
            (next i) t y) =
          ((linearThreeRowParams p q d next).completionWeight
            i (x.1.rowBCount i) (next i) t : Rat) *
            productPowersetCardAverage
              (P := P) (Q := Q) (linearA d (next i) t) t
              (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
              (fun A' B' => h.lift A' * g.lift B') := by
  dsimp
  constructor
  · exact linearNextFiber_card_eq_normalizer
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ hnext
  · exact linearNextFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage
      (P := P) (Q := Q) p q d next x h g i t
      hp hCardP hCardQ hnext hTrans

/-- Concrete completion choices for an arbitrary target row after row `i` has
been frozen.  This is the target-row version used to count the second
off-diagonal row, not only the designated `next i` row. -/
noncomputable def linearTargetCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i target : Fin 3) :
    Finset (Σ _ : Nat, Finset P × Finset Q) :=
  (Finset.range (q - x.1.rowBCount i + 1)).sigma fun s =>
    ((x.1.rowA i)ᶜ.powersetCard (linearA d target s)).product
      ((x.1.rowB i)ᶜ.powersetCard s)

theorem mem_linearTargetCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i target : Fin 3) (c : Σ _ : Nat, Finset P × Finset Q) :
    c ∈ linearTargetCompletionChoices (P := P) (Q := Q) p q d next x i target ↔
      c.1 ∈ Finset.range (q - x.1.rowBCount i + 1) ∧
        c.2.1 ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target c.1) ∧
          c.2.2 ∈ (x.1.rowB i)ᶜ.powersetCard c.1 := by
  simp [linearTargetCompletionChoices]

noncomputable def linearTargetChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i target : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target}) :
    CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d target B.card := by
    rw [hAcard_s, hBcard]
  exact compatibleFillTwoRowsState
    (P := P) (Q := Q) p q d next x
    (i := i) (left := target) (right := otherRemainingRow i target)
    A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard

theorem linearTargetChoiceState_mem_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i target : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target}) :
    linearTargetChoiceState
        (P := P) (Q := Q) p q d next x i target
        hp hCardP hCardQ htarget c ∈
      fiberFinset (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d target B.card := by
    rw [hAcard_s, hBcard]
  rw [mem_fiberFinset]
  change
    compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i
        (compatibleFillTwoRowsState
          (P := P) (Q := Q) p q d next x
          (i := i) (left := target) (right := otherRemainingRow i target)
          A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
          ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard) =
      compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x
  exact compatibleFillTwoRowsState_rowSigmaKey_frozen
    (P := P) (Q := Q) p q d next x
    (i := i) (left := target) (right := otherRemainingRow i target)
    A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard

theorem compatibleBlockGenerator_linearTargetChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target}) :
    compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target c.1.1
        (linearTargetChoiceState
          (P := P) (Q := Q) p q d next x i target
          hp hCardP hCardQ htarget c) =
      h.lift c.1.2.1 * g.lift c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d target B.card := by
    rw [hAcard_s, hBcard]
  change
    compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target s
        (compatibleFillTwoRowsState
          (P := P) (Q := Q) p q d next x
          (i := i) (left := target) (right := otherRemainingRow i target)
          A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
          ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard) =
      h.lift A * g.lift B
  exact compatibleBlockGenerator_compatibleFillTwoRowsState_left
    (P := P) (Q := Q) p q d next x h g
    (i := i) (left := target) (right := otherRemainingRow i target)
    (t := s) A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard hBcard

theorem linearTargetChoiceState_rowA_target
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i target : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target}) :
    (linearTargetChoiceState
      (P := P) (Q := Q) p q d next x i target
      hp hCardP hCardQ htarget c).1.rowA target = c.1.2.1 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d target B.card := by
    rw [hAcard_s, hBcard]
  change
    (compatibleFillTwoRowsState
      (P := P) (Q := Q) p q d next x
      (i := i) (left := target) (right := otherRemainingRow i target)
      A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
      ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard).1.rowA target = A
  exact compatibleFillTwoRowsState_rowA_left
    (P := P) (Q := Q) p q d next x
    (i := i) (left := target) (right := otherRemainingRow i target)
    A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard

theorem linearTargetChoiceState_rowB_target
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i target : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target}) :
    (linearTargetChoiceState
      (P := P) (Q := Q) p q d next x i target
      hp hCardP hCardQ htarget c).1.rowB target = c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = linearA d target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = linearA d target B.card := by
    rw [hAcard_s, hBcard]
  change
    (compatibleFillTwoRowsState
      (P := P) (Q := Q) p q d next x
      (i := i) (left := target) (right := otherRemainingRow i target)
      A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
      ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard).1.rowB target = B
  exact compatibleFillTwoRowsState_rowB_left
    (P := P) (Q := Q) p q d next x
    (i := i) (left := target) (right := otherRemainingRow i target)
    A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard

theorem compatibleBlockGenerator_linearTargetChoiceState_target
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target})
    (t : Nat) :
    compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t
        (linearTargetChoiceState
          (P := P) (Q := Q) p q d next x i target
          hp hCardP hCardQ htarget c) =
      if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
  classical
  by_cases hst : c.1.1 = t
  · subst t
    simp [compatibleBlockGenerator_linearTargetChoiceState
      (P := P) (Q := Q) p q d next x h g i target
      hp hCardP hCardQ htarget c]
  · have hRowB :=
      linearTargetChoiceState_rowB_target
        (P := P) (Q := Q) p q d next x i target
        hp hCardP hCardQ htarget c
    have hc :=
      (mem_linearTargetCompletionChoices
        (P := P) (Q := Q) p q d next x i target c.1).mp c.2
    have hBcard : c.1.2.2.card = c.1.1 :=
      (Finset.mem_powersetCard.mp hc.2.2).2
    have hCardNe :
        ((linearTargetChoiceState
          (P := P) (Q := Q) p q d next x i target
          hp hCardP hCardQ htarget c).1.rowB target).card ≠ t := by
      rw [hRowB, hBcard]
      exact hst
    simp [compatibleBlockGenerator, blockGenerator, hCardNe, hst]

noncomputable def linearTargetFiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i target : Fin 3)
    (_hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)}) :
    {c // c ∈ linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target} := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i y =
        compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (b := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
      (x := y)).mp hy
  have hAi : y.1.rowA i = x.1.rowA i := congrArg Prod.fst hkey
  have hBi : y.1.rowB i = x.1.rowB i := congrArg Prod.snd hkey
  let s := y.1.rowBCount target
  let A := y.1.rowA target
  let B := y.1.rowB target
  have htarget_ne_i : target ≠ i := ne_of_mem_remainingRows htarget
  have hAsubY : A ⊆ (y.1.rowA i)ᶜ := by
    exact rowA_subset_compl_of_ne
      (P := P) (Q := Q) y.1 (i := i) (j := target) htarget_ne_i
  have hBsubY : B ⊆ (y.1.rowB i)ᶜ := by
    exact rowB_subset_compl_of_ne
      (P := P) (Q := Q) y.1 (i := i) (j := target) htarget_ne_i
  have hAsub : A ⊆ (x.1.rowA i)ᶜ := by
    simpa [A, hAi] using hAsubY
  have hBsub : B ⊆ (x.1.rowB i)ᶜ := by
    simpa [B, hBi] using hBsubY
  have hAcard : A.card = linearA d target s := by
    simpa [A, s, rowCompatible, linearThreeRowParams]
      using y.2 target
  have hBcard : B.card = s := by
    simp [B, s, rowBCount]
  have hA_mem : A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target s) :=
    Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩
  have hB_mem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  have hs_le : s ≤ q - x.1.rowBCount i := by
    rw [← hBcompl]
    calc
      s = B.card := hBcard.symm
      _ ≤ ((x.1.rowB i)ᶜ).card := Finset.card_mono hBsub
  have hs_range : s ∈ Finset.range (q - x.1.rowBCount i + 1) := by
    rw [Finset.mem_range]
    omega
  refine ⟨⟨s, (A, B)⟩, ?_⟩
  rw [mem_linearTargetCompletionChoices
    (P := P) (Q := Q) p q d next x i target ⟨s, (A, B)⟩]
  exact ⟨hs_range, hA_mem, hB_mem⟩

theorem linearTargetChoiceState_fiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i target : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)}) :
    linearTargetChoiceState
        (P := P) (Q := Q) p q d next x i target
        hp hCardP hCardQ htarget
        (linearTargetFiberStateChoice
          (P := P) (Q := Q) p q d next x i target
          hCardP hCardQ htarget y) =
      y.1 := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i y =
        compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
      (b := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
      (x := y)).mp hy
  have hkeyRaw :
      rowSigmaKey (P := P) (Q := Q) i y.1 =
        rowSigmaKey (P := P) (Q := Q) i x.1 := by
    simpa [compatibleRowSigmaKey] using hkey
  apply Subtype.ext
  change
    (fillTwoRowsState x.1 i target (otherRemainingRow i target)
        (y.1.rowA target) (y.1.rowB target)) = y.1
  exact fillTwoRowsState_reconstruct_of_rowSigmaKey
    (P := P) (Q := Q) x.1 y.1
    (i := i) (left := target) (right := otherRemainingRow i target)
    htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hkeyRaw

theorem linearTargetFiberStateChoice_choiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i target : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target}) :
    linearTargetFiberStateChoice
        (P := P) (Q := Q) p q d next x i target hCardP hCardQ htarget
        ⟨linearTargetChoiceState
            (P := P) (Q := Q) p q d next x i target
            hp hCardP hCardQ htarget c,
          linearTargetChoiceState_mem_fiber
            (P := P) (Q := Q) p q d next x i target
            hp hCardP hCardQ htarget c⟩ =
      c := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target ⟨s, (A, B)⟩).mp hc
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s := hc'.2.2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  let c0 : {c // c ∈ linearTargetCompletionChoices
      (P := P) (Q := Q) p q d next x i target} := ⟨⟨s, (A, B)⟩, hc⟩
  have hRowA :
      (linearTargetChoiceState
        (P := P) (Q := Q) p q d next x i target
        hp hCardP hCardQ htarget c0).1.rowA target = A := by
    simpa [c0] using
      linearTargetChoiceState_rowA_target
        (P := P) (Q := Q) p q d next x i target
        hp hCardP hCardQ htarget c0
  have hRowB :
      (linearTargetChoiceState
        (P := P) (Q := Q) p q d next x i target
        hp hCardP hCardQ htarget c0).1.rowB target = B := by
    simpa [c0] using
      linearTargetChoiceState_rowB_target
        (P := P) (Q := Q) p q d next x i target
        hp hCardP hCardQ htarget c0
  have hCount :
      (linearTargetChoiceState
        (P := P) (Q := Q) p q d next x i target
        hp hCardP hCardQ htarget c0).1.rowBCount target = s := by
    unfold rowBCount
    rw [hRowB, hBcard]
  apply Subtype.ext
  rw [Sigma.ext_iff]
  refine ⟨hCount, ?_⟩
  exact heq_of_eq (Prod.ext hRowA hRowB)

theorem linearTargetChoices_attach_sum_eq_fiber_attach_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i) :
    (∑ c ∈ (linearTargetCompletionChoices
        (P := P) (Q := Q) p q d next x i target).attach,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t
        (linearTargetChoiceState
          (P := P) (Q := Q) p q d next x i target
          hp hCardP hCardQ htarget c)) =
      ∑ y ∈ (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)).attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          target t y.1 := by
  classical
  let choices := linearTargetCompletionChoices (P := P) (Q := Q) p q d next x i target
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
  refine Finset.sum_bij'
    (s := choices.attach) (t := fiber.attach)
    (i := fun c _ =>
      ⟨linearTargetChoiceState
        (P := P) (Q := Q) p q d next x i target
        hp hCardP hCardQ htarget c,
        linearTargetChoiceState_mem_fiber
          (P := P) (Q := Q) p q d next x i target
          hp hCardP hCardQ htarget c⟩)
    (j := fun y _ =>
      linearTargetFiberStateChoice
        (P := P) (Q := Q) p q d next x i target
        hCardP hCardQ htarget y)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp [fiber]
  · intro y hy
    simp [choices]
  · intro c hc
    exact linearTargetFiberStateChoice_choiceState
      (P := P) (Q := Q) p q d next x i target
      hp hCardP hCardQ htarget c
  · intro y hy
    apply Subtype.ext
    exact linearTargetChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q d next x i target
      hp hCardP hCardQ htarget y
  · intro c hc
    rfl

theorem linearTargetChoices_attach_sum_blockGenerator_eq_product_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1)) :
    (∑ c ∈ (linearTargetCompletionChoices
        (P := P) (Q := Q) p q d next x i target).attach,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t
        (linearTargetChoiceState
          (P := P) (Q := Q) p q d next x i target
          hp hCardP hCardQ htarget c)) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  let choices := linearTargetCompletionChoices (P := P) (Q := Q) p q d next x i target
  let R := Finset.range (q - x.1.rowBCount i + 1)
  let PA : Nat → Finset (Finset P) := fun s =>
    (x.1.rowA i)ᶜ.powersetCard (linearA d target s)
  let PB : Nat → Finset (Finset Q) := fun s =>
    (x.1.rowB i)ᶜ.powersetCard s
  have hToIf :
      (∑ c ∈ choices.attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          target t
          (linearTargetChoiceState
            (P := P) (Q := Q) p q d next x i target
            hp hCardP hCardQ htarget c)) =
        ∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
    apply Finset.sum_congr rfl
    intro c hc
    exact compatibleBlockGenerator_linearTargetChoiceState_target
      (P := P) (Q := Q) p q d next x h g i target
      hp hCardP hCardQ htarget c t
  have hAttach :
      (∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0) =
        ∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0 := by
    exact Finset.sum_attach choices
      (fun c : Σ s : Nat, Finset P × Finset Q =>
        if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0)
  have hChoiceProduct :
      (∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0) =
        ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := by
    calc
      (∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0)
          =
        ∑ s ∈ R, ∑ AB ∈ (PA s).product (PB s),
          if s = t then h.lift AB.1 * g.lift AB.2 else 0 := by
          change
            (∑ c ∈ R.sigma (fun s => (PA s).product (PB s)),
                if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0) =
              ∑ s ∈ R, ∑ AB ∈ (PA s).product (PB s),
                if s = t then h.lift AB.1 * g.lift AB.2 else 0
          rw [Finset.sum_sigma]
      _ =
        ∑ AB ∈ (PA t).product (PB t),
          if t = t then h.lift AB.1 * g.lift AB.2 else 0 := by
          apply Finset.sum_eq_single t
          · intro s hs hst
            simp [hst]
          · intro htNot
            exact (htNot htRange).elim
      _ =
        ∑ AB ∈ (PA t).product (PB t), h.lift AB.1 * g.lift AB.2 := by
          simp
      _ =
        ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := by
          simp [PA, PB, Finset.sum_product]
  calc
    (∑ c ∈ choices.attach,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t
        (linearTargetChoiceState
          (P := P) (Q := Q) p q d next x i target
          hp hCardP hCardQ htarget c))
        = ∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := hToIf
    _ = ∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0 := hAttach
    _ = ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := hChoiceProduct

theorem linearTargetChoices_attach_sum_blockGenerator_eq_product_sum_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i) :
    (∑ c ∈ (linearTargetCompletionChoices
        (P := P) (Q := Q) p q d next x i target).attach,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t
        (linearTargetChoiceState
          (P := P) (Q := Q) p q d next x i target
          hp hCardP hCardQ htarget c)) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  by_cases htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1)
  · exact linearTargetChoices_attach_sum_blockGenerator_eq_product_sum
      (P := P) (Q := Q) p q d next x h g i target t
      hp hCardP hCardQ htarget htRange
  · let choices := linearTargetCompletionChoices (P := P) (Q := Q) p q d next x i target
    let R := Finset.range (q - x.1.rowBCount i + 1)
    let PA : Nat → Finset (Finset P) := fun s =>
      (x.1.rowA i)ᶜ.powersetCard (linearA d target s)
    let PB : Nat → Finset (Finset Q) := fun s =>
      (x.1.rowB i)ᶜ.powersetCard s
    have hToIf :
        (∑ c ∈ choices.attach,
          compatibleBlockGenerator (linearThreeRowParams p q d next) h g
            target t
            (linearTargetChoiceState
              (P := P) (Q := Q) p q d next x i target
              hp hCardP hCardQ htarget c)) =
          ∑ c ∈ choices.attach,
            if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      exact compatibleBlockGenerator_linearTargetChoiceState_target
        (P := P) (Q := Q) p q d next x h g i target
        hp hCardP hCardQ htarget c t
    have hAttach :
        (∑ c ∈ choices.attach,
            if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0) =
          ∑ c ∈ choices,
            if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0 := by
      exact Finset.sum_attach choices
        (fun c : Σ s : Nat, Finset P × Finset Q =>
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0)
    have hChoiceZero :
        (∑ c ∈ choices,
            if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0) = 0 := by
      calc
        (∑ c ∈ choices,
            if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0)
            =
          ∑ s ∈ R, ∑ AB ∈ (PA s).product (PB s),
            if s = t then h.lift AB.1 * g.lift AB.2 else 0 := by
            change
              (∑ c ∈ R.sigma (fun s => (PA s).product (PB s)),
                  if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0) =
                ∑ s ∈ R, ∑ AB ∈ (PA s).product (PB s),
                  if s = t then h.lift AB.1 * g.lift AB.2 else 0
            rw [Finset.sum_sigma]
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro s hs
            have hst : s ≠ t := by
              intro hEq
              subst t
              exact htRange hs
            simp [hst]
    have htltRange : q - x.1.rowBCount i < t := by
      have hnot : ¬ t < q - x.1.rowBCount i + 1 := by
        simpa [Finset.mem_range] using htRange
      omega
    have hBcompl :
        ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
      rw [Finset.card_compl, hCardQ]
      rfl
    have hPowB : (x.1.rowB i)ᶜ.powersetCard t = ∅ := by
      apply (Finset.powersetCard_eq_empty).mpr
      rw [hBcompl]
      exact htltRange
    have hRHSZero :
        (∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B) = 0 := by
      simp [hPowB]
    calc
      (∑ c ∈ choices.attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          target t
          (linearTargetChoiceState
            (P := P) (Q := Q) p q d next x i target
            hp hCardP hCardQ htarget c))
          = ∑ c ∈ choices.attach,
              if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := hToIf
      _ = ∑ c ∈ choices,
              if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0 := hAttach
      _ = 0 := hChoiceZero
      _ = ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
            ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
              h.lift A * g.lift B := hRHSZero.symm

theorem linearTargetFiber_sum_blockGenerator_eq_product_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1)) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t y) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
  calc
    (∑ y ∈ fiber,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t y)
        =
      ∑ y ∈ fiber.attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          target t y.1 := by
        exact (Finset.sum_attach fiber
          (fun y =>
            compatibleBlockGenerator (linearThreeRowParams p q d next) h g
              target t y)).symm
    _ =
      ∑ c ∈ (linearTargetCompletionChoices
          (P := P) (Q := Q) p q d next x i target).attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          target t
          (linearTargetChoiceState
            (P := P) (Q := Q) p q d next x i target
            hp hCardP hCardQ htarget c) := by
        exact (linearTargetChoices_attach_sum_eq_fiber_attach_sum
          (P := P) (Q := Q) p q d next x h g i target t
          hp hCardP hCardQ htarget).symm
    _ =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
        exact linearTargetChoices_attach_sum_blockGenerator_eq_product_sum
          (P := P) (Q := Q) p q d next x h g i target t
          hp hCardP hCardQ htarget htRange

theorem linearTargetFiber_sum_blockGenerator_eq_product_sum_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t y) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)
  calc
    (∑ y ∈ fiber,
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t y)
        =
      ∑ y ∈ fiber.attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          target t y.1 := by
        exact (Finset.sum_attach fiber
          (fun y =>
            compatibleBlockGenerator (linearThreeRowParams p q d next) h g
              target t y)).symm
    _ =
      ∑ c ∈ (linearTargetCompletionChoices
          (P := P) (Q := Q) p q d next x i target).attach,
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g
          target t
          (linearTargetChoiceState
            (P := P) (Q := Q) p q d next x i target
            hp hCardP hCardQ htarget c) := by
        exact (linearTargetChoices_attach_sum_eq_fiber_attach_sum
          (P := P) (Q := Q) p q d next x h g i target t
          hp hCardP hCardQ htarget).symm
    _ =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (linearA d target t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
        exact linearTargetChoices_attach_sum_blockGenerator_eq_product_sum_all
          (P := P) (Q := Q) p q d next x h g i target t
          hp hCardP hCardQ htarget

theorem linearTargetFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (hTrans :
      (linearThreeRowParams p q d next).canTransition
        i (x.1.rowBCount i) target t) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t y) =
      ((linearThreeRowParams p q d next).completionWeight
        i (x.1.rowBCount i) target t : Rat) *
        productPowersetCardAverage
          (P := P) (Q := Q) (linearA d target t) t
          (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
          (fun A' B' => h.lift A' * g.lift B') := by
  have htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1) := by
    rw [Finset.mem_range]
    have htLe : t ≤ q - x.1.rowBCount i := by
      simpa [linearThreeRowParams] using hTrans.2
    omega
  have hCardPθ :
      Fintype.card P = (linearThreeRowParams p q d next).pCard := by
    simpa [linearThreeRowParams] using hCardP
  have hCardQθ :
      Fintype.card Q = (linearThreeRowParams p q d next).qCard := by
    simpa [linearThreeRowParams] using hCardQ
  have hAcardθ :
      (x.1.rowA i).card =
        (linearThreeRowParams p q d next).aSize i (x.1.rowBCount i) := by
    simpa [rowCompatible] using x.2 i
  have hBcard : (x.1.rowB i).card = x.1.rowBCount i := rfl
  have hAvail :=
    SectorParams.canTransition_availability
      (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next)
      (i := i) (j := target) (s := x.1.rowBCount i) (t := t)
      (A := x.1.rowA i) (B := x.1.rowB i)
      hCardPθ hCardQθ hAcardθ hBcard hTrans
  have hAvailA : linearA d target t ≤ ((x.1.rowA i)ᶜ).card := by
    simpa [linearThreeRowParams] using hAvail.1
  have hAvailB : t ≤ ((x.1.rowB i)ᶜ).card := hAvail.2
  have hAi :
      (x.1.rowA i).card = linearA d i (x.1.rowBCount i) := by
    simpa [rowCompatible, linearThreeRowParams] using x.2 i
  have hAcompl :
      ((x.1.rowA i)ᶜ).card = p - linearA d i (x.1.rowBCount i) := by
    rw [Finset.card_compl, hCardP, hAi]
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  rw [linearTargetFiber_sum_blockGenerator_eq_product_sum
    (P := P) (Q := Q) p q d next x h g i target t
    hp hCardP hCardQ htarget htRange]
  rw [← completionWeight_mul_productPowersetCardAverage_eq_sum
    (P := P) (Q := Q)
    (a := linearA d target t) (b := t)
    (UP := (x.1.rowA i)ᶜ) (UQ := (x.1.rowB i)ᶜ)
    hAvailA hAvailB
    (fun A' B' => h.lift A' * g.lift B')]
  simp [SectorParams.completionWeight, linearThreeRowParams, hAcompl, hBcompl,
    Nat.cast_mul]

theorem linearTargetFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x),
      compatibleBlockGenerator (linearThreeRowParams p q d next) h g
        target t y) =
      ((linearThreeRowParams p q d next).completionWeight
        i (x.1.rowBCount i) target t : Rat) *
        productPowersetCardAverage
          (P := P) (Q := Q) (linearA d target t) t
          (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
          (fun A' B' => h.lift A' * g.lift B') := by
  have hAi :
      (x.1.rowA i).card = linearA d i (x.1.rowBCount i) := by
    simpa [rowCompatible, linearThreeRowParams] using x.2 i
  have hAcompl :
      ((x.1.rowA i)ᶜ).card = p - linearA d i (x.1.rowBCount i) := by
    rw [Finset.card_compl, hCardP, hAi]
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  rw [linearTargetFiber_sum_blockGenerator_eq_product_sum_all
    (P := P) (Q := Q) p q d next x h g i target t
    hp hCardP hCardQ htarget]
  rw [← completionWeight_mul_productPowersetCardAverage_eq_sum_all
    (P := P) (Q := Q)
    (a := linearA d target t) (b := t)
    (UP := (x.1.rowA i)ᶜ) (UQ := (x.1.rowB i)ᶜ)
    (fun A' B' => h.lift A' * g.lift B')]
  simp [SectorParams.completionWeight, linearThreeRowParams, hAcompl, hBcompl,
    Nat.cast_mul]

noncomputable def compatibleConditionalBlockProjection
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (i j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m) :
    CompatibleSignedAllocationState P Q θ → Rat :=
  fun x => conditionalBlockProjection θ i j t h g x.1

noncomputable def compatibleSectorCombination
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat) :
    CompatibleSignedAllocationState P Q θ → Rat :=
  fun x => sectorCombination θ h g coeff x.1

noncomputable def compatibleSectorCombinationLinear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m) :
    (Fin 3 → Nat → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat) where
  toFun coeff := compatibleSectorCombination θ h g coeff
  map_add' coeff coeff' := by
    funext x
    simp [compatibleSectorCombination, sectorCombination]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  map_smul' r coeff := by
    funext x
    simp [compatibleSectorCombination, sectorCombination]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring

noncomputable def compatibleActiveSectorCombinationLinear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m) :
    (ActiveSectorIndex θ ell m → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat) :=
  (compatibleSectorCombinationLinear θ h g).comp
    (activeCoeffToFullLinear θ ell m)

@[simp]
theorem compatibleActiveSectorCombinationLinear_apply
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : ActiveSectorIndex θ ell m → Rat)
    (x : CompatibleSignedAllocationState P Q θ) :
    compatibleActiveSectorCombinationLinear θ h g coeff x =
      compatibleSectorCombination θ h g
        (activeCoeffToFull θ ell m coeff) x := rfl

theorem compatibleSectorCombination_congr_active
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    {coeff coeff' : Fin 3 → Nat → Rat}
    (hcoeff :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        coeff i s = coeff' i s) :
    compatibleSectorCombination θ h g coeff =
      compatibleSectorCombination θ h g coeff' := by
  funext x
  exact congrFun
    (sectorCombination_congr_active (P := P) (Q := Q) θ h g hcoeff) x.1

noncomputable def compatibleHarmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  LinearMap.range (compatibleSectorCombinationLinear θ h g)

noncomputable def compatibleHarmonicPairSectorOfIndex
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  compatibleHarmonicPairSectorSubmodule θ idx.2.2.1 idx.2.2.2

end SignedAllocationState

end KTV.Johnson
