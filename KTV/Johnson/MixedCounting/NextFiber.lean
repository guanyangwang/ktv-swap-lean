import KTV.Johnson.MixedCounting.FeasibleChain

open scoped BigOperators

namespace KTV.Johnson
namespace SignedAllocationState

open SectorParams

universe uSlice

variable {P Q : Type*}

/-- Concrete completion choices for the mixed-offset three-row model after row
`i` has been frozen: choose the minus count `s` for the designated next row,
then choose the plus/minus subsets of the two complements. -/
noncomputable def mixedNextCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3) :
    Finset (Σ _ : Nat, Finset P × Finset Q) :=
  (Finset.range (q - x.1.rowBCount i + 1)).sigma fun s =>
    ((x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s)).product
      ((x.1.rowB i)ᶜ.powersetCard s)

theorem mem_mixedNextCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3) (c : Σ _ : Nat, Finset P × Finset Q) :
    c ∈ mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i ↔
      c.1 ∈ Finset.range (q - x.1.rowBCount i + 1) ∧
        c.2.1 ∈
          (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) c.1) ∧
          c.2.2 ∈ (x.1.rowB i)ᶜ.powersetCard c.1 := by
  simp [mixedNextCompletionChoices]

theorem mixedNextCompletionChoices_card
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3) :
    (mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i).card =
      ∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
        Nat.choose ((x.1.rowA i)ᶜ.card) (mixedLinearA p δ (next i) s) *
          Nat.choose ((x.1.rowB i)ᶜ.card) s := by
  simp [mixedNextCompletionChoices, Finset.card_powersetCard]

theorem mixedNextCompletionChoices_sum_by_count
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3) (H : Nat → Rat) :
    (∑ c ∈ mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i,
      H c.1) =
      ∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
        ((Nat.choose ((x.1.rowA i)ᶜ.card) (mixedLinearA p δ (next i) s) *
          Nat.choose ((x.1.rowB i)ᶜ.card) s : Nat) : Rat) * H s := by
  classical
  let R := Finset.range (q - x.1.rowBCount i + 1)
  let PA : Nat → Finset (Finset P) := fun s =>
    (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s)
  let PB : Nat → Finset (Finset Q) := fun s =>
    (x.1.rowB i)ᶜ.powersetCard s
  calc
    (∑ c ∈ mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i,
      H c.1)
        =
      ∑ s ∈ R, ∑ AB ∈ (PA s).product (PB s), H s := by
        change
          (∑ c ∈ R.sigma (fun s => (PA s).product (PB s)), H c.1) =
            ∑ s ∈ R, ∑ _AB ∈ (PA s).product (PB s), H s
        rw [Finset.sum_sigma]
    _ =
      ∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
        ((Nat.choose ((x.1.rowA i)ᶜ.card) (mixedLinearA p δ (next i) s) *
          Nat.choose ((x.1.rowB i)ᶜ.card) s : Nat) : Rat) * H s := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [PA, PB, Finset.card_product, Finset.card_powersetCard,
          Nat.cast_mul]

theorem mixedNextCompletionChoices_card_eq_normalizer
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    ((mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i).card : Rat) =
      (mixedThreeRowParams p q δ next).normalizer i (x.1.rowBCount i) := by
  have hAi :
      (x.1.rowA i).card = mixedLinearA p δ i (x.1.rowBCount i) := by
    simpa [rowCompatible, mixedThreeRowParams] using x.2 i
  have hAcompl :
      ((x.1.rowA i)ᶜ).card = p - mixedLinearA p δ i (x.1.rowBCount i) := by
    rw [Finset.card_compl, hCardP, hAi]
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  rw [mixedNextCompletionChoices_card]
  unfold mixedThreeRowParams mixedCompletionNormalizer
  simp [hAcompl, hBcompl]

theorem fillTwoRowsState_compatibleWith_mixedThreeRowParams_of_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : SignedAllocationState P Q)
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : (x.rowA i).card = mixedLinearA p δ i (x.rowBCount i))
    (hA : A ⊆ (x.rowA i)ᶜ) (hB : B ⊆ (x.rowB i)ᶜ)
    (hAcard : A.card = mixedLinearA p δ left B.card) :
    (fillTwoRowsState x i left right A B).CompatibleWith
      (mixedThreeRowParams p q δ next) := by
  classical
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
    simpa [mixedThreeRowParams] using hFrozen
  · subst r
    unfold rowCompatible
    rw [fillTwoRowsState_rowA_left
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_left hA]
    rw [fillTwoRowsState_rowBCount_left
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hleft_ne_i hright_ne_left hB]
    simpa [mixedThreeRowParams] using hAcard
  · subst r
    unfold rowCompatible
    rw [fillTwoRowsState_rowA_right
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hright_ne_i hleft_ne_right]
    rw [fillTwoRowsState_rowBCount_right
      (P := P) (Q := Q) x (i := i) (left := left) (right := right)
      A B hright_ne_i hleft_ne_right]
    change ((x.rowA i)ᶜ \ A).card =
      mixedLinearA p δ right (((x.rowB i)ᶜ \ B).card)
    have htotal :
        fin3IntTotal δ = δ i + δ left + δ right :=
      fin3IntTotal_eq_frozen_add_remaining δ hleft hright hlr
    have hp' : (p : Int) = (q : Int) + (δ i + δ left + δ right) := by
      rw [hp, htotal]
    have hAi :
        (x.rowA i).card =
          mixedLinearA p δ i (x.rowBCount i) := hFrozen
    have hBCountLe : x.rowBCount i ≤ q := by
      simpa [hCardQ] using rowBCount_le_card (P := P) (Q := Q) x i
    have hAiLe : mixedLinearA p δ i (x.rowBCount i) ≤ p := by
      rw [← hAi]
      simpa [hCardP] using Finset.card_le_univ (x.rowA i)
    have hiFeas :
        mixedFeasible p q δ i (x.rowBCount i) := by
      exact ⟨hBCountLe,
        (mixedLinearA_le_p_iff (p := p) (δ := δ)
          (i := i) (s := x.rowBCount i)).mp hAiLe⟩
    have hAiCast :
        ((x.rowA i).card : Int) =
          (x.rowBCount i : Int) + δ i := by
      calc
        ((x.rowA i).card : Int) =
            (mixedLinearA p δ i (x.rowBCount i) : Int) := by
              exact_mod_cast hAi
        _ = mixedAInt δ i (x.rowBCount i) :=
              mixedLinearA_cast_eq_of_mixedFeasible
                (p := p) (q := q) (δ := δ) hiFeas
        _ = (x.rowBCount i : Int) + δ i := rfl
    have hAcompl :
        ((x.rowA i)ᶜ).card = p - (x.rowA i).card := by
      rw [Finset.card_compl, hCardP]
    have hBcompl :
        ((x.rowB i)ᶜ).card = q - x.rowBCount i := by
      rw [Finset.card_compl, hCardQ]
      rfl
    have hRightA :
        ((x.rowA i)ᶜ \ A).card =
          p - (x.rowA i).card - A.card := by
      rw [Finset.card_sdiff_of_subset hA, hAcompl]
    have hRightB :
        ((x.rowB i)ᶜ \ B).card =
          q - x.rowBCount i - B.card := by
      rw [Finset.card_sdiff_of_subset hB, hBcompl]
    have hARemLe : A.card ≤ p - (x.rowA i).card := by
      rw [← hAcompl]
      exact Finset.card_mono hA
    have hBRemLe : B.card ≤ q - x.rowBCount i := by
      rw [← hBcompl]
      exact Finset.card_mono hB
    have hLeftLe : mixedLinearA p δ left B.card ≤ p := by
      rw [← hAcard]
      exact (Finset.card_mono hA).trans
        (by
          rw [Finset.card_compl, hCardP]
          exact Nat.sub_le p (x.rowA i).card)
    have hBLeQ : B.card ≤ q := by
      exact (Finset.card_mono hB).trans
        (by
          rw [Finset.card_compl, hCardQ]
          exact Nat.sub_le q (x.rowB i).card)
    have hleftFeas :
        mixedFeasible p q δ left B.card := by
      exact ⟨hBLeQ,
        (mixedLinearA_le_p_iff (p := p) (δ := δ)
          (i := left) (s := B.card)).mp hLeftLe⟩
    have hLeftCast :
        (A.card : Int) = (B.card : Int) + δ left := by
      calc
        (A.card : Int) =
            (mixedLinearA p δ left B.card : Int) := by
              exact_mod_cast hAcard
        _ = mixedAInt δ left B.card :=
              mixedLinearA_cast_eq_of_mixedFeasible
                (p := p) (q := q) (δ := δ) hleftFeas
        _ = (B.card : Int) + δ left := rfl
    have hRightCast :
        (((x.rowA i)ᶜ \ A).card : Int) =
          (((x.rowB i)ᶜ \ B).card : Int) + δ right := by
      have hRightAInt :
          (((x.rowA i)ᶜ \ A).card : Int) =
            (p : Int) - ((x.rowA i).card : Int) - (A.card : Int) := by
        rw [hRightA]
        omega
      have hRightBInt :
          (((x.rowB i)ᶜ \ B).card : Int) =
            (q : Int) - (x.rowBCount i : Int) - (B.card : Int) := by
        rw [hRightB]
        omega
      rw [hRightAInt, hRightBInt, hAiCast, hLeftCast]
      omega
    have hRightMixed :
        mixedAInt δ right (((x.rowB i)ᶜ \ B).card) =
          (((x.rowA i)ᶜ \ A).card : Int) := by
      simpa [mixedAInt, add_comm] using hRightCast.symm
    have hRightNonneg :
        0 ≤ mixedAInt δ right (((x.rowB i)ᶜ \ B).card) := by
      rw [hRightMixed]
      exact_mod_cast Nat.zero_le _
    have hRightLe :
        mixedAInt δ right (((x.rowB i)ᶜ \ B).card) ≤ (p : Int) := by
      rw [hRightMixed]
      have hNat : ((x.rowA i)ᶜ \ A).card ≤ p := by
        exact (Finset.card_le_univ ((x.rowA i)ᶜ \ A)).trans_eq hCardP
      exact_mod_cast hNat
    rw [mixedLinearA_eq_of_nonneg
      (p := p) (δ := δ) (i := right)
      (s := ((x.rowB i)ᶜ \ B).card) hRightNonneg]
    apply Int.ofNat.inj
    calc
      (((x.rowA i)ᶜ \ A).card : Int) =
          mixedAInt δ right (((x.rowB i)ᶜ \ B).card) := hRightMixed.symm
      _ =
          ((Int.toNat
            (mixedAInt δ right (((x.rowB i)ᶜ \ B).card)) : Nat) : Int) := by
            rw [Int.toNat_of_nonneg hRightNonneg]

noncomputable def mixedCompatibleFillTwoRowsStateOfRowKey
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q) (A : Finset P) (B : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card)
    (hA : A ⊆ A0ᶜ) (hB : B ⊆ B0ᶜ)
    (hAcard : A.card = mixedLinearA p δ left B.card) :
    CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next) := by
  classical
  let seed := rowSeedState (P := P) (Q := Q) i left A0 B0
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hFrozenSeed :
      (seed.rowA i).card = mixedLinearA p δ i (seed.rowBCount i) := by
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
      fillTwoRowsState_compatibleWith_mixedThreeRowParams_of_frozen
        (P := P) (Q := Q) p q δ next seed
        (i := i) (left := left) (right := right)
        A B hp hCardP hCardQ hleft hright hlr
        hFrozenSeed hASeed hBSeed hAcard⟩

theorem mixedCompatibleFillTwoRowsStateOfRowKey_rowSigmaKey_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q) (A : Finset P) (B : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card)
    (hA : A ⊆ A0ᶜ) (hB : B ⊆ B0ᶜ)
    (hAcard : A.card = mixedLinearA p δ left B.card) :
    compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i
        (mixedCompatibleFillTwoRowsStateOfRowKey
          (P := P) (Q := Q) p q δ next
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

/-- Completion choices for an arbitrary frozen row key `(A0, B0)` in the
mixed-offset model.  This is the row-key version of
`mixedNextCompletionChoices`, needed to evaluate fiber sizes inside the
row-slice inner product. -/
noncomputable def mixedRowKeyCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int)
    (_i left : Fin 3) (A0 : Finset P) (B0 : Finset Q) :
    Finset (Σ _ : Nat, Finset P × Finset Q) :=
  (Finset.range (q - B0.card + 1)).sigma fun s =>
    (A0ᶜ.powersetCard (mixedLinearA p δ left s)).product
      (B0ᶜ.powersetCard s)

theorem mem_mixedRowKeyCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int)
    (i left : Fin 3) (A0 : Finset P) (B0 : Finset Q)
    (c : Σ _ : Nat, Finset P × Finset Q) :
    c ∈ mixedRowKeyCompletionChoices
        (P := P) (Q := Q) p q δ i left A0 B0 ↔
      c.1 ∈ Finset.range (q - B0.card + 1) ∧
        c.2.1 ∈ A0ᶜ.powersetCard (mixedLinearA p δ left c.1) ∧
          c.2.2 ∈ B0ᶜ.powersetCard c.1 := by
  simp [mixedRowKeyCompletionChoices]

noncomputable def mixedRowKeyChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card)
    (c : {c // c ∈ mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0}) :
    CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ A0ᶜ.powersetCard (mixedLinearA p δ left s) := hc'.2.1
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hA : A ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ left s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ left B.card := by
    rw [hAcard_s, hBcard]
  exact mixedCompatibleFillTwoRowsStateOfRowKey
    (P := P) (Q := Q) p q δ next
    (i := i) (left := left) (right := right)
    A0 B0 A B hp hCardP hCardQ hleft hright hlr
    hFrozen hA hB hAcard

theorem mixedRowKeyChoiceState_mem_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card)
    (c : {c // c ∈ mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0}) :
    mixedRowKeyChoiceState
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c ∈
      fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (A0, B0) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ A0ᶜ.powersetCard (mixedLinearA p δ left s) := hc'.2.1
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hA : A ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ left s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ left B.card := by
    rw [hAcard_s, hBcard]
  rw [mem_fiberFinset]
  change
    compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i
        (mixedCompatibleFillTwoRowsStateOfRowKey
          (P := P) (Q := Q) p q δ next
          (i := i) (left := left) (right := right)
          A0 B0 A B hp hCardP hCardQ hleft hright hlr
          hFrozen hA hB hAcard) =
      (A0, B0)
  exact mixedCompatibleFillTwoRowsStateOfRowKey_rowSigmaKey_frozen
    (P := P) (Q := Q) p q δ next
    (i := i) (left := left) (right := right)
    A0 B0 A B hp hCardP hCardQ hleft hright hlr
    hFrozen hA hB hAcard

theorem mixedRowKeyChoiceState_rowA_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card)
    (c : {c // c ∈ mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0}) :
    (mixedRowKeyChoiceState
      (P := P) (Q := Q) p q δ next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c).1.rowA left =
      c.1.2.1 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ A0ᶜ.powersetCard (mixedLinearA p δ left s) := hc'.2.1
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hA : A ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ left s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ left B.card := by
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

theorem mixedRowKeyChoiceState_rowB_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card)
    (c : {c // c ∈ mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0}) :
    (mixedRowKeyChoiceState
      (P := P) (Q := Q) p q δ next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c).1.rowB left =
      c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ A0ᶜ.powersetCard (mixedLinearA p δ left s) := hc'.2.1
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hA : A ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ left s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ left B.card := by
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

noncomputable def mixedRowKeyFiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left : Fin 3} (A0 : Finset P) (B0 : Finset Q)
    (_hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (A0, B0)}) :
    {c // c ∈ mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0} := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i y =
        (A0, B0) :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (b := (A0, B0)) (x := y)).mp hy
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
  have hAcard : A.card = mixedLinearA p δ left s := by
    simpa [A, s, rowCompatible, mixedThreeRowParams]
      using y.2 left
  have hBcard : B.card = s := by
    simp [B, s, rowBCount]
  have hA_mem : A ∈ A0ᶜ.powersetCard (mixedLinearA p δ left s) :=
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
  rw [mem_mixedRowKeyCompletionChoices
    (P := P) (Q := Q) p q δ i left A0 B0 ⟨s, (A, B)⟩]
  exact ⟨hs_range, hA_mem, hB_mem⟩

theorem mixedRowKeyChoiceState_fiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (A0, B0)}) :
    mixedRowKeyChoiceState
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen
        (mixedRowKeyFiberStateChoice
          (P := P) (Q := Q) p q δ next
          (i := i) (left := left) A0 B0 hCardP hCardQ hleft y) =
      y.1 := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i y =
        (A0, B0) :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (b := (A0, B0)) (x := y)).mp hy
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

theorem mixedRowKeyFiberStateChoice_choiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card)
    (c : {c // c ∈ mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0}) :
    mixedRowKeyFiberStateChoice
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) A0 B0 hCardP hCardQ hleft
        ⟨mixedRowKeyChoiceState
            (P := P) (Q := Q) p q δ next
            (i := i) (left := left) (right := right)
            A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c,
          mixedRowKeyChoiceState_mem_fiber
            (P := P) (Q := Q) p q δ next
            (i := i) (left := left) (right := right)
            A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c⟩ =
      c := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0 ⟨s, (A, B)⟩).mp hc
  have hBmem : B ∈ B0ᶜ.powersetCard s := hc'.2.2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  let c0 : {c // c ∈ mixedRowKeyCompletionChoices
      (P := P) (Q := Q) p q δ i left A0 B0} := ⟨⟨s, (A, B)⟩, hc⟩
  have hRowA :
      (mixedRowKeyChoiceState
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0).1.rowA left =
        A := by
    simpa [c0] using
      mixedRowKeyChoiceState_rowA_left
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0
  have hRowB :
      (mixedRowKeyChoiceState
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0).1.rowB left =
        B := by
    simpa [c0] using
      mixedRowKeyChoiceState_rowB_left
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0
  have hCount :
      (mixedRowKeyChoiceState
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen c0).1.rowBCount left =
        s := by
    unfold rowBCount
    rw [hRowB, hBcard]
  apply Subtype.ext
  rw [Sigma.ext_iff]
  refine ⟨hCount, ?_⟩
  exact heq_of_eq (Prod.ext hRowA hRowB)

theorem mixedRowKeyCompletionChoices_card_eq_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {i left right : Fin 3}
    (A0 : Finset P) (B0 : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card) :
    (mixedRowKeyCompletionChoices
        (P := P) (Q := Q) p q δ i left A0 B0).card =
      (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (A0, B0)).card := by
  classical
  let choices := mixedRowKeyCompletionChoices
    (P := P) (Q := Q) p q δ i left A0 B0
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
    (A0, B0)
  refine Finset.card_bij'
    (s := choices) (t := fiber)
    (i := fun c hc =>
      mixedRowKeyChoiceState
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨c, hc⟩)
    (j := fun y hy =>
      (mixedRowKeyFiberStateChoice
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) A0 B0 hCardP hCardQ hleft
        ⟨y, hy⟩).1)
    ?_ ?_ ?_ ?_
  · intro c hc
    exact mixedRowKeyChoiceState_mem_fiber
      (P := P) (Q := Q) p q δ next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨c, hc⟩
  · intro y hy
    exact (mixedRowKeyFiberStateChoice
      (P := P) (Q := Q) p q δ next
      (i := i) (left := left) A0 B0 hCardP hCardQ hleft
      ⟨y, hy⟩).2
  · intro c hc
    exact congrArg Subtype.val
      (mixedRowKeyFiberStateChoice_choiceState
        (P := P) (Q := Q) p q δ next
        (i := i) (left := left) (right := right)
        A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨c, hc⟩)
  · intro y hy
    exact mixedRowKeyChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q δ next
      (i := i) (left := left) (right := right)
      A0 B0 hp hCardP hCardQ hleft hright hlr hFrozen ⟨y, hy⟩

theorem mixedRowKeyCompletionChoices_card
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int)
    (i left : Fin 3) (A0 : Finset P) (B0 : Finset Q) :
    (mixedRowKeyCompletionChoices
        (P := P) (Q := Q) p q δ i left A0 B0).card =
      ∑ s ∈ Finset.range (q - B0.card + 1),
        Nat.choose (A0ᶜ.card) (mixedLinearA p δ left s) *
          Nat.choose (B0ᶜ.card) s := by
  simp [mixedRowKeyCompletionChoices, Finset.card_powersetCard]

theorem mixedRowKeyCompletionChoices_card_eq_normalizer_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) (A0 : Finset P) (B0 : Finset Q)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card) :
    ((mixedRowKeyCompletionChoices
        (P := P) (Q := Q) p q δ i (next i) A0 B0).card : Rat) =
      (mixedThreeRowParams p q δ next).normalizer i B0.card := by
  have hAcompl :
      (A0ᶜ).card = p - mixedLinearA p δ i B0.card := by
    rw [Finset.card_compl, hCardP, hFrozen]
  have hBcompl :
      (B0ᶜ).card = q - B0.card := by
    rw [Finset.card_compl, hCardQ]
  rw [mixedRowKeyCompletionChoices_card]
  unfold mixedThreeRowParams mixedCompletionNormalizer
  simp [hAcompl, hBcompl]

theorem mixedRowKeyFiber_card_eq_normalizer_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) (A0 : Finset P) (B0 : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (hFrozen : A0.card = mixedLinearA p δ i B0.card) :
    (((fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (A0, B0)).card : Nat) : Rat) =
      (mixedThreeRowParams p q δ next).normalizer i B0.card := by
  have hCard :=
    mixedRowKeyCompletionChoices_card_eq_fiber
      (P := P) (Q := Q) p q δ next
      (i := i) (left := next i) (right := otherRemainingRow i (next i))
      A0 B0 hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
      ((otherRemainingRow_ne_left hnext).symm) hFrozen
  rw [← hCard]
  exact mixedRowKeyCompletionChoices_card_eq_normalizer_next
    (P := P) (Q := Q) p q δ next i A0 B0
    hCardP hCardQ hFrozen

theorem mixedThreeRowParams_compatibleRowSliceLift_inner_eq_normalizer_mul
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (row : Fin 3) (s : Nat)
    (F H : Slice P (mixedLinearA p δ row s) × Slice Q s → Rat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row) :
    finiteInner
        (compatibleRowSliceLift P Q (mixedThreeRowParams p q δ next) row s F)
        (compatibleRowSliceLift P Q (mixedThreeRowParams p q δ next) row s H) =
      (mixedThreeRowParams p q δ next).normalizer row s *
        finiteInner F H := by
  classical
  let θ := mixedThreeRowParams p q δ next
  let key := compatibleRowSigmaKey (P := P) (Q := Q) θ row
  let FV := compatibleRowSliceKeyValue P Q θ row s F
  let HV := compatibleRowSliceKeyValue P Q θ row s H
  rw [compatibleRowSliceLift_inner_eq_fiberWeightedInner
    (P := P) (Q := Q) (θ := θ) (row := row) (s := s) (t := s)
    (F := F) (H := H)]
  unfold fiberWeightedInner
  have hTerm :
      (∑ b : Finset P × Finset Q,
          ((fiberFinset key b).card : Rat) * FV b * HV b) =
        ∑ b : Finset P × Finset Q,
          if hb : b.1.card = mixedLinearA p δ row s ∧ b.2.card = s then
            θ.normalizer row s *
              (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
          else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases hB : b.2.card = s
    · by_cases hA : b.1.card = mixedLinearA p δ row s
      · have hFrozen : b.1.card = mixedLinearA p δ row b.2.card := by
          rw [hB]
          exact hA
        have hThetaA : mixedLinearA p δ row s = θ.aSize row s := by
          rfl
        have hATheta : b.1.card = θ.aSize row s := by
          rw [← hThetaA]
          exact hA
        have hCard :
            ((fiberFinset key b).card : Rat) = θ.normalizer row s := by
          simpa [θ, key, hB] using
            mixedRowKeyFiber_card_eq_normalizer_next
              (P := P) (Q := Q) p q δ next row b.1 b.2
              hp hCardP hCardQ hnext hFrozen
        have hPair : b.1.card = mixedLinearA p δ row s ∧ b.2.card = s :=
          ⟨hA, hB⟩
        have hFV :
            FV b = F (⟨b.1, hA⟩, ⟨b.2, hB⟩) := by
          simp [FV, compatibleRowSliceKeyValue, θ, hB, hATheta]
          congr
        have hHV :
            HV b = H (⟨b.1, hA⟩, ⟨b.2, hB⟩) := by
          simp [HV, compatibleRowSliceKeyValue, θ, hB, hATheta]
          congr
        calc
          ((fiberFinset key b).card : Rat) * FV b * HV b
              =
            θ.normalizer row s *
              F (⟨b.1, hA⟩, ⟨b.2, hB⟩) *
                H (⟨b.1, hA⟩, ⟨b.2, hB⟩) := by
              rw [hCard, hFV, hHV]
          _ =
            θ.normalizer row s *
              (F (⟨b.1, hA⟩, ⟨b.2, hB⟩) *
                H (⟨b.1, hA⟩, ⟨b.2, hB⟩)) := by
              ring
          _ =
            (if hb : b.1.card = mixedLinearA p δ row s ∧ b.2.card = s then
              θ.normalizer row s *
                (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                  H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
            else 0) := by
              simp [hPair]
      · have hPairFalse :
            ¬(b.1.card = mixedLinearA p δ row s ∧ b.2.card = s) := by
          intro hb
          exact hA hb.1
        have hANegTheta : ¬ b.1.card = θ.aSize row s := by
          intro h
          have hThetaA' : θ.aSize row s = mixedLinearA p δ row s := by
            rfl
          exact hA (by simpa [hThetaA'] using h)
        have hFV : FV b = 0 := by
          simp [FV, compatibleRowSliceKeyValue, θ, hB, hANegTheta]
        have hRhs :
            (if hb : b.1.card = mixedLinearA p δ row s ∧ b.2.card = s then
              θ.normalizer row s *
                (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                  H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
            else 0) = 0 := by
          simp [hPairFalse]
        calc
          ((fiberFinset key b).card : Rat) * FV b * HV b = 0 := by
            rw [hFV]
            ring
          _ =
            (if hb : b.1.card = mixedLinearA p δ row s ∧ b.2.card = s then
              θ.normalizer row s *
                (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                  H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
            else 0) := by
              rw [hRhs]
    · have hPairFalse :
          ¬(b.1.card = mixedLinearA p δ row s ∧ b.2.card = s) := by
        intro hb
        exact hB hb.2
      have hFV : FV b = 0 := by
        simp [FV, compatibleRowSliceKeyValue, θ, hB]
      have hRhs :
          (if hb : b.1.card = mixedLinearA p δ row s ∧ b.2.card = s then
            θ.normalizer row s *
              (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
          else 0) = 0 := by
        simp [hPairFalse]
      calc
        ((fiberFinset key b).card : Rat) * FV b * HV b = 0 := by
          rw [hFV]
          ring
        _ =
          (if hb : b.1.card = mixedLinearA p δ row s ∧ b.2.card = s then
            θ.normalizer row s *
              (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
          else 0) := by
            rw [hRhs]
  rw [hTerm]
  have hIndicator :=
    sum_finset_pair_card_indicator_eq_sum_sliceProduct
      (P := P) (Q := Q) (a := mixedLinearA p δ row s) (b := s)
      (T := fun z : Slice P (mixedLinearA p δ row s) × Slice Q s =>
        F z * H z)
  calc
    (∑ b : Finset P × Finset Q,
      if hb : b.1.card = mixedLinearA p δ row s ∧ b.2.card = s then
        θ.normalizer row s *
          (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
            H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
      else 0)
        =
      θ.normalizer row s *
        (∑ z : Slice P (mixedLinearA p δ row s) × Slice Q s, F z * H z) := by
        rw [← hIndicator]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b.1.card = mixedLinearA p δ row s ∧ b.2.card = s
        · simp [hb]
        · simp [hb]
    _ = θ.normalizer row s * finiteInner F H := by
        rfl

theorem SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_same_row_active_degree_ne_mixedThreeRowParams
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell ell' m m' : Nat}
    (h : Harmonic P ell) (h' : Harmonic P ell')
    (g : Harmonic Q m) (g' : Harmonic Q m')
    (row : Fin 3) (s t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (hActive :
      s ∈ (mixedThreeRowParams p q δ next).activeCounts ell m row)
    (hActive' :
      t ∈ (mixedThreeRowParams p q δ next).activeCounts ell' m' row)
    (hdeg : (ell, m) ≠ (ell', m')) :
    finiteInner
        (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g row s)
        (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h' g' row t) = 0 := by
  classical
  let θ := mixedThreeRowParams p q δ next
  rw [
    compatibleBlockGenerator_eq_compatibleRowSliceLift
      (P := P) (Q := Q) θ h g row s,
    compatibleBlockGenerator_eq_compatibleRowSliceLift
      (P := P) (Q := Q) θ h' g' row t]
  by_cases hst : s = t
  · subst t
    change
      finiteInner
          (compatibleRowSliceLift P Q θ row s
            (fun z : Slice P (mixedLinearA p δ row s) × Slice Q s =>
              h.lift z.1.1 * g.lift z.2.1))
          (compatibleRowSliceLift P Q θ row s
            (fun z : Slice P (mixedLinearA p δ row s) × Slice Q s =>
              h'.lift z.1.1 * g'.lift z.2.1)) = 0
    rw [
      mixedThreeRowParams_compatibleRowSliceLift_inner_eq_normalizer_mul
        (P := P) (Q := Q) p q δ next row s
        (F := fun z : Slice P (mixedLinearA p δ row s) × Slice Q s =>
          h.lift z.1.1 * g.lift z.2.1)
        (H := fun z : Slice P (mixedLinearA p δ row s) × Slice Q s =>
          h'.lift z.1.1 * g'.lift z.2.1)
        hp hCardP hCardQ hnext]
    have hEllTheta :
        ell ≤ θ.aSize row s :=
      SectorParams.active_ell_le_aSize_of_mem_activeCounts
        (θ := θ) (ell := ell) (m := m) (i := row) (s := s) hActive
    have hEll : ell ≤ mixedLinearA p δ row s := by
      simpa [θ, mixedThreeRowParams] using hEllTheta
    have hEllTheta' :
        ell' ≤ θ.aSize row s :=
      SectorParams.active_ell_le_aSize_of_mem_activeCounts
        (θ := θ) (ell := ell') (m := m') (i := row) (s := s) hActive'
    have hEll' : ell' ≤ mixedLinearA p δ row s := by
      simpa [θ, mixedThreeRowParams] using hEllTheta'
    have hM : m ≤ s :=
      SectorParams.active_m_le_count_of_mem_activeCounts
        (θ := θ) (ell := ell) (m := m) (i := row) (s := s) hActive
    have hM' : m' ≤ s :=
      SectorParams.active_m_le_count_of_mem_activeCounts
        (θ := θ) (ell := ell') (m := m') (i := row) (s := s) hActive'
    have hProd :
        finiteInner
            (fun z : Slice P (mixedLinearA p δ row s) × Slice Q s =>
              h.lift z.1.1 * g.lift z.2.1)
            (fun z : Slice P (mixedLinearA p δ row s) × Slice Q s =>
              h'.lift z.1.1 * g'.lift z.2.1) = 0 :=
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.finiteInner_product_lift_eq_zero_of_degree_ne
        (B := B) P Q h h' g g' hEll hEll' hM hM' hdeg
    rw [hProd, mul_zero]
  · exact
      compatibleRowSliceLift_inner_eq_zero_of_count_ne
        (P := P) (Q := Q) θ row hst
        (fun z : Slice P (θ.aSize row s) × Slice Q s =>
          h.lift z.1.1 * g.lift z.2.1)
        (fun z : Slice P (θ.aSize row t) × Slice Q t =>
          h'.lift z.1.1 * g'.lift z.2.1)

theorem fillTwoRowsState_compatibleWith_mixedThreeRowParams
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = mixedLinearA p δ left B.card) :
    (fillTwoRowsState x.1 i left right A B).CompatibleWith
      (mixedThreeRowParams p q δ next) := by
  classical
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
    simpa [mixedThreeRowParams] using hAcard
  · subst r
    unfold rowCompatible
    rw [fillTwoRowsState_rowA_right
      (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
      A B hright_ne_i hleft_ne_right]
    rw [fillTwoRowsState_rowBCount_right
      (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
      A B hright_ne_i hleft_ne_right]
    change ((x.1.rowA i)ᶜ \ A).card =
      mixedLinearA p δ right (((x.1.rowB i)ᶜ \ B).card)
    have htotal :
        fin3IntTotal δ = δ i + δ left + δ right :=
      fin3IntTotal_eq_frozen_add_remaining δ hleft hright hlr
    have hp' : (p : Int) = (q : Int) + (δ i + δ left + δ right) := by
      rw [hp, htotal]
    have hiCompat := x.2 i
    have hAi :
        (x.1.rowA i).card =
          mixedLinearA p δ i (x.1.rowBCount i) := by
      simpa [rowCompatible, mixedThreeRowParams] using hiCompat
    have hBCountLe : x.1.rowBCount i ≤ q := by
      simpa [hCardQ] using rowBCount_le_card (P := P) (Q := Q) x.1 i
    have hAiLe : mixedLinearA p δ i (x.1.rowBCount i) ≤ p := by
      rw [← hAi]
      simpa [hCardP] using Finset.card_le_univ (x.1.rowA i)
    have hiFeas :
        mixedFeasible p q δ i (x.1.rowBCount i) := by
      exact ⟨hBCountLe,
        (mixedLinearA_le_p_iff (p := p) (δ := δ)
          (i := i) (s := x.1.rowBCount i)).mp hAiLe⟩
    have hAiCast :
        ((x.1.rowA i).card : Int) =
          (x.1.rowBCount i : Int) + δ i := by
      calc
        ((x.1.rowA i).card : Int) =
            (mixedLinearA p δ i (x.1.rowBCount i) : Int) := by
              exact_mod_cast hAi
        _ = mixedAInt δ i (x.1.rowBCount i) :=
              mixedLinearA_cast_eq_of_mixedFeasible
                (p := p) (q := q) (δ := δ) hiFeas
        _ = (x.1.rowBCount i : Int) + δ i := rfl
    have hAcompl :
        ((x.1.rowA i)ᶜ).card = p - (x.1.rowA i).card := by
      rw [Finset.card_compl, hCardP]
    have hBcompl :
        ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
      rw [Finset.card_compl, hCardQ]
      rfl
    have hRightA :
        ((x.1.rowA i)ᶜ \ A).card =
          p - (x.1.rowA i).card - A.card := by
      rw [Finset.card_sdiff_of_subset hA, hAcompl]
    have hRightB :
        ((x.1.rowB i)ᶜ \ B).card =
          q - x.1.rowBCount i - B.card := by
      rw [Finset.card_sdiff_of_subset hB, hBcompl]
    have hARemLe : A.card ≤ p - (x.1.rowA i).card := by
      rw [← hAcompl]
      exact Finset.card_mono hA
    have hBRemLe : B.card ≤ q - x.1.rowBCount i := by
      rw [← hBcompl]
      exact Finset.card_mono hB
    have hLeftLe : mixedLinearA p δ left B.card ≤ p := by
      rw [← hAcard]
      exact (Finset.card_mono hA).trans
        (by
          rw [Finset.card_compl, hCardP]
          exact Nat.sub_le p (x.1.rowA i).card)
    have hBLeQ : B.card ≤ q := by
      exact (Finset.card_mono hB).trans
        (by
          rw [Finset.card_compl, hCardQ]
          exact Nat.sub_le q (x.1.rowB i).card)
    have hleftFeas :
        mixedFeasible p q δ left B.card := by
      exact ⟨hBLeQ,
        (mixedLinearA_le_p_iff (p := p) (δ := δ)
          (i := left) (s := B.card)).mp hLeftLe⟩
    have hLeftCast :
        (A.card : Int) = (B.card : Int) + δ left := by
      calc
        (A.card : Int) =
            (mixedLinearA p δ left B.card : Int) := by
              exact_mod_cast hAcard
        _ = mixedAInt δ left B.card :=
              mixedLinearA_cast_eq_of_mixedFeasible
                (p := p) (q := q) (δ := δ) hleftFeas
        _ = (B.card : Int) + δ left := rfl
    have hRightCast :
        (((x.1.rowA i)ᶜ \ A).card : Int) =
          (((x.1.rowB i)ᶜ \ B).card : Int) + δ right := by
      have hRightAInt :
          (((x.1.rowA i)ᶜ \ A).card : Int) =
            (p : Int) - ((x.1.rowA i).card : Int) - (A.card : Int) := by
        rw [hRightA]
        omega
      have hRightBInt :
          (((x.1.rowB i)ᶜ \ B).card : Int) =
            (q : Int) - (x.1.rowBCount i : Int) - (B.card : Int) := by
        rw [hRightB]
        omega
      rw [hRightAInt, hRightBInt, hAiCast, hLeftCast]
      omega
    have hRightMixed :
        mixedAInt δ right (((x.1.rowB i)ᶜ \ B).card) =
          (((x.1.rowA i)ᶜ \ A).card : Int) := by
      simpa [mixedAInt, add_comm] using hRightCast.symm
    have hRightNonneg :
        0 ≤ mixedAInt δ right (((x.1.rowB i)ᶜ \ B).card) := by
      rw [hRightMixed]
      exact_mod_cast Nat.zero_le _
    have hRightLe :
        mixedAInt δ right (((x.1.rowB i)ᶜ \ B).card) ≤ (p : Int) := by
      rw [hRightMixed]
      have hNat : ((x.1.rowA i)ᶜ \ A).card ≤ p := by
        exact (Finset.card_le_univ ((x.1.rowA i)ᶜ \ A)).trans_eq hCardP
      exact_mod_cast hNat
    rw [mixedLinearA_eq_of_nonneg
      (p := p) (δ := δ) (i := right)
      (s := ((x.1.rowB i)ᶜ \ B).card) hRightNonneg]
    apply Int.ofNat.inj
    calc
      (((x.1.rowA i)ᶜ \ A).card : Int) =
          mixedAInt δ right (((x.1.rowB i)ᶜ \ B).card) := hRightMixed.symm
      _ =
          ((Int.toNat
            (mixedAInt δ right (((x.1.rowB i)ᶜ \ B).card)) : Nat) : Int) := by
            rw [Int.toNat_of_nonneg hRightNonneg]

noncomputable def mixedCompatibleFillTwoRowsState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = mixedLinearA p δ left B.card) :
    CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next) :=
  ⟨fillTwoRowsState x.1 i left right A B,
    fillTwoRowsState_compatibleWith_mixedThreeRowParams
      (P := P) (Q := Q) p q δ next x A B hp hCardP hCardQ
      hleft hright hlr hA hB hAcard⟩

theorem mixedCompatibleFillTwoRowsState_rowSigmaKey_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = mixedLinearA p δ left B.card) :
    compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i
        (mixedCompatibleFillTwoRowsState
          (P := P) (Q := Q) p q δ next x (i := i) (left := left)
          (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard) =
      compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x := by
  have hleft_ne_i : left ≠ i := ne_of_mem_remainingRows hleft
  have hright_ne_i : right ≠ i := ne_of_mem_remainingRows hright
  simp [compatibleRowSigmaKey, rowSigmaKey, mixedCompatibleFillTwoRowsState,
    fillTwoRowsState_rowA_frozen (P := P) (Q := Q) x.1
      (i := i) (left := left) (right := right) A B hleft_ne_i hright_ne_i,
    fillTwoRowsState_rowB_frozen (P := P) (Q := Q) x.1
      (i := i) (left := left) (right := right) A B hleft_ne_i hright_ne_i]

theorem mixedCompatibleFillTwoRowsState_rowA_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = mixedLinearA p δ left B.card) :
    ((mixedCompatibleFillTwoRowsState
      (P := P) (Q := Q) p q δ next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard).1.rowA left) =
      A := by
  exact fillTwoRowsState_rowA_left
    (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
    A B (ne_of_mem_remainingRows hleft) (fun h => hlr h.symm) hA

theorem mixedCompatibleFillTwoRowsState_rowB_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {i left right : Fin 3} (A : Finset P) (B : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = mixedLinearA p δ left B.card) :
    ((mixedCompatibleFillTwoRowsState
      (P := P) (Q := Q) p q δ next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard).1.rowB left) =
      B := by
  exact fillTwoRowsState_rowB_left
    (P := P) (Q := Q) x.1 (i := i) (left := left) (right := right)
    A B (ne_of_mem_remainingRows hleft) (fun h => hlr h.symm) hB

theorem compatibleBlockGenerator_mixedCompatibleFillTwoRowsState_left
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    {i left right : Fin 3} {t : Nat} (A : Finset P) (B : Finset Q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (hA : A ⊆ (x.1.rowA i)ᶜ) (hB : B ⊆ (x.1.rowB i)ᶜ)
    (hAcard : A.card = mixedLinearA p δ left B.card)
    (hBcard : B.card = t) :
    compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g left t
        (mixedCompatibleFillTwoRowsState
          (P := P) (Q := Q) p q δ next x (i := i) (left := left)
          (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard) =
      h.lift A * g.lift B := by
  unfold compatibleBlockGenerator
  rw [blockGenerator_eq_of_rowB_card (h := h) (g := g)]
  · rw [mixedCompatibleFillTwoRowsState_rowA_left
      (P := P) (Q := Q) p q δ next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard]
    rw [mixedCompatibleFillTwoRowsState_rowB_left
      (P := P) (Q := Q) p q δ next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard]
  · rw [mixedCompatibleFillTwoRowsState_rowB_left
      (P := P) (Q := Q) p q δ next x (i := i) (left := left)
      (right := right) A B hp hCardP hCardQ hleft hright hlr hA hB hAcard]
    exact hBcard

noncomputable def mixedNextChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ (next i) B.card := by
    rw [hAcard_s, hBcard]
  exact mixedCompatibleFillTwoRowsState
    (P := P) (Q := Q) p q δ next x
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard

theorem mixedNextChoiceState_mem_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    mixedNextChoiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c ∈
      fiberFinset (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ (next i) B.card := by
    rw [hAcard_s, hBcard]
  rw [mem_fiberFinset]
  change
    compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i
        (mixedCompatibleFillTwoRowsState
          (P := P) (Q := Q) p q δ next x
          (i := i) (left := next i) (right := otherRemainingRow i (next i))
          A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
          ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard) =
      compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x
  exact mixedCompatibleFillTwoRowsState_rowSigmaKey_frozen
    (P := P) (Q := Q) p q δ next x
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard

theorem compatibleBlockGenerator_mixedNextChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        (next i) c.1.1
        (mixedNextChoiceState
          (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c) =
      h.lift c.1.2.1 * g.lift c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ (next i) B.card := by
    rw [hAcard_s, hBcard]
  change
    compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        (next i) s
        (mixedCompatibleFillTwoRowsState
          (P := P) (Q := Q) p q δ next x
          (i := i) (left := next i) (right := otherRemainingRow i (next i))
          A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
          ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard) =
      h.lift A * g.lift B
  exact compatibleBlockGenerator_mixedCompatibleFillTwoRowsState_left
    (P := P) (Q := Q) p q δ next x h g
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    (t := s) A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard hBcard

theorem mixedNextChoiceState_rowA_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    (mixedNextChoiceState
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1.rowA
        (next i) = c.1.2.1 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ (next i) B.card := by
    rw [hAcard_s, hBcard]
  change
    (mixedCompatibleFillTwoRowsState
      (P := P) (Q := Q) p q δ next x
      (i := i) (left := next i) (right := otherRemainingRow i (next i))
      A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
      ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard).1.rowA
        (next i) = A
  exact mixedCompatibleFillTwoRowsState_rowA_left
    (P := P) (Q := Q) p q δ next x
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard

theorem mixedNextChoiceState_rowB_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    (mixedNextChoiceState
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1.rowB
        (next i) = c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ (next i) B.card := by
    rw [hAcard_s, hBcard]
  change
    (mixedCompatibleFillTwoRowsState
      (P := P) (Q := Q) p q δ next x
      (i := i) (left := next i) (right := otherRemainingRow i (next i))
      A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
      ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard).1.rowB
        (next i) = B
  exact mixedCompatibleFillTwoRowsState_rowB_left
    (P := P) (Q := Q) p q δ next x
    (i := i) (left := next i) (right := otherRemainingRow i (next i))
    A B hp hCardP hCardQ hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hA hB hAcard

theorem mixedNextChoiceState_rowBCount_frozen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    (mixedNextChoiceState
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1.rowBCount i =
      x.1.rowBCount i := by
  classical
  have hmem :=
    mixedNextChoiceState_mem_fiber
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i
          (mixedNextChoiceState
            (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c) =
        compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (b := compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)
      (x := mixedNextChoiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c)).mp hmem
  have hRowB :
      (mixedNextChoiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1.rowB i =
        x.1.rowB i := by
    simpa [compatibleRowSigmaKey, rowSigmaKey] using congrArg Prod.snd hkey
  unfold rowBCount
  rw [hRowB]

theorem mixedNextChoiceState_rowBCount_next
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    (mixedNextChoiceState
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1.rowBCount
        (next i) = c.1.1 := by
  classical
  have hRowB :=
    mixedNextChoiceState_rowB_next
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c
  have hc :=
    (mem_mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i c.1).mp c.2
  have hBcard : c.1.2.2.card = c.1.1 :=
    (Finset.mem_powersetCard.mp hc.2.2).2
  unfold rowBCount
  rw [hRowB, hBcard]

theorem mixedNextChoiceState_rowBCount_other
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    (mixedNextChoiceState
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1.rowBCount
        (otherRemainingRow i (next i)) =
      q - x.1.rowBCount i - c.1.1 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ (next i) s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ (next i) B.card := by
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

theorem signedCountSimplexOfCard_mixedNextChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    signedCountSimplexOfCard
        (P := P) (Q := Q) q hCardQ
        (mixedNextChoiceState
          (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1 =
      countSimplex3WithFrozenTarget
        (N := q) i (next i)
        (countCoord i (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
        c.1.1
        (countCoord_le_total i
          (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
        hnext
        (by
          have hc :=
            (mem_mixedNextCompletionChoices
              (P := P) (Q := Q) p q δ next x i c.1).mp c.2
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
            (mixedNextChoiceState
              (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1) =
        countCoord i
          (countSimplex3WithFrozenTarget
            (N := q) i (next i)
            (countCoord i (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            c.1.1
            (countCoord_le_total i
              (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            hnext _)
    simp [mixedNextChoiceState_rowBCount_frozen
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c,
      countCoord_signedCountSimplexOfCard]
  · subst r
    change
      countCoord (next i)
          (signedCountSimplexOfCard
            (P := P) (Q := Q) q hCardQ
            (mixedNextChoiceState
              (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1) =
        countCoord (next i)
          (countSimplex3WithFrozenTarget
            (N := q) i (next i)
            (countCoord i (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            c.1.1
            (countCoord_le_total i
              (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            hnext _)
    simp [mixedNextChoiceState_rowBCount_next
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c,
      countCoord_signedCountSimplexOfCard]
  · subst r
    change
      countCoord (otherRemainingRow i (next i))
          (signedCountSimplexOfCard
            (P := P) (Q := Q) q hCardQ
            (mixedNextChoiceState
              (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1) =
        countCoord (otherRemainingRow i (next i))
          (countSimplex3WithFrozenTarget
            (N := q) i (next i)
            (countCoord i (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            c.1.1
            (countCoord_le_total i
              (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1))
            hnext _)
    simp [mixedNextChoiceState_rowBCount_other
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c,
      countCoord_signedCountSimplexOfCard]

noncomputable def mixedNextFiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (_hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)}) :
    {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i} := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i y =
        compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (b := compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)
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
    simpa [A, hAi] using hAsubY
  have hBsub : B ⊆ (x.1.rowB i)ᶜ := by
    simpa [B, hBi] using hBsubY
  have hAcard : A.card = mixedLinearA p δ (next i) s := by
    simpa [A, s, rowCompatible, mixedThreeRowParams]
      using y.2 (next i)
  have hBcard : B.card = s := by
    simp [B, s, rowBCount]
  have hA_mem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s) :=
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
  rw [mem_mixedNextCompletionChoices
    (P := P) (Q := Q) p q δ next x i ⟨s, (A, B)⟩]
  exact ⟨hs_range, hA_mem, hB_mem⟩

theorem mixedNextChoiceState_fiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)}) :
    mixedNextChoiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext
        (mixedNextFiberStateChoice
          (P := P) (Q := Q) p q δ next x i hCardP hCardQ hnext y) =
      y.1 := by
  classical
  rcases y with ⟨y, hy⟩
  have hkey :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i y =
        compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (b := compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)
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

theorem mixedNextFiberStateChoice_choiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i}) :
    mixedNextFiberStateChoice
        (P := P) (Q := Q) p q δ next x i hCardP hCardQ hnext
        ⟨mixedNextChoiceState
            (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c,
          mixedNextChoiceState_mem_fiber
            (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c⟩ =
      c := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i ⟨s, (A, B)⟩).mp hc
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s := hc'.2.2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  let c0 : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i} := ⟨⟨s, (A, B)⟩, hc⟩
  have hRowA :
      (mixedNextChoiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c0).1.rowA
          (next i) = A := by
    simpa [c0] using
      mixedNextChoiceState_rowA_next
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c0
  have hRowB :
      (mixedNextChoiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c0).1.rowB
          (next i) = B := by
    simpa [c0] using
      mixedNextChoiceState_rowB_next
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c0
  have hCount :
      (mixedNextChoiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c0).1.rowBCount
          (next i) = s := by
    unfold rowBCount
    rw [hRowB, hBcard]
  apply Subtype.ext
  rw [Sigma.ext_iff]
  refine ⟨hCount, ?_⟩
  exact heq_of_eq (Prod.ext hRowA hRowB)

theorem mixedNextCompletionChoices_card_eq_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i).card =
      (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)).card := by
  classical
  let choices := mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)
  refine Finset.card_bij'
    (s := choices) (t := fiber)
    (i := fun c hc =>
      mixedNextChoiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext ⟨c, hc⟩)
    (j := fun y hy =>
      (mixedNextFiberStateChoice
        (P := P) (Q := Q) p q δ next x i hCardP hCardQ hnext
        ⟨y, hy⟩).1)
    ?_ ?_ ?_ ?_
  · intro c hc
    exact mixedNextChoiceState_mem_fiber
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext ⟨c, hc⟩
  · intro y hy
    exact (mixedNextFiberStateChoice
      (P := P) (Q := Q) p q δ next x i hCardP hCardQ hnext
      ⟨y, hy⟩).2
  · intro c hc
    exact congrArg Subtype.val
      (mixedNextFiberStateChoice_choiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext ⟨c, hc⟩)
  · intro y hy
    exact mixedNextChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext ⟨y, hy⟩

theorem mixedNextFiber_card_eq_normalizer
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (((fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)).card : Nat) : Rat) =
      (mixedThreeRowParams p q δ next).normalizer i (x.1.rowBCount i) := by
  have hCard :=
    mixedNextCompletionChoices_card_eq_fiber
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext
  rw [← hCard]
  exact mixedNextCompletionChoices_card_eq_normalizer
    (P := P) (Q := Q) p q δ next x i hCardP hCardQ

theorem mixedSelfFiber_sum_blockGenerator_eq_normalizer_mul
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x),
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g i t y) =
      (mixedThreeRowParams p q δ next).normalizer i (x.1.rowBCount i) *
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g i t x := by
  classical
  let θ := mixedThreeRowParams p q δ next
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
      mixedNextFiber_card_eq_normalizer
        (P := P) (Q := Q) p q δ next x i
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

theorem mixedNextChoices_attach_sum_eq_fiber_attach_sum_function
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (F : CompatibleSignedAllocationState P Q
        (mixedThreeRowParams p q δ next) → Rat) :
    (∑ c ∈ (mixedNextCompletionChoices
        (P := P) (Q := Q) p q δ next x i).attach,
      F (mixedNextChoiceState
          (P := P) (Q := Q) p q δ next x i
          hp hCardP hCardQ hnext c)) =
      ∑ y ∈ (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)).attach,
        F y.1 := by
  classical
  let choices := mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)
  refine Finset.sum_bij'
    (s := choices.attach) (t := fiber.attach)
    (i := fun c _ =>
      ⟨mixedNextChoiceState
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c,
        mixedNextChoiceState_mem_fiber
          (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c⟩)
    (j := fun y _ =>
      mixedNextFiberStateChoice
        (P := P) (Q := Q) p q δ next x i hCardP hCardQ hnext y)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp [fiber]
  · intro y hy
    simp [choices]
  · intro c hc
    exact mixedNextFiberStateChoice_choiceState
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c
  · intro y hy
    apply Subtype.ext
    exact mixedNextChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext y
  · intro c hc
    rfl

theorem compatibleBlockGenerator_mixedNextChoiceState_target
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (c : {c // c ∈ mixedNextCompletionChoices
      (P := P) (Q := Q) p q δ next x i})
    (t : Nat) :
    compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        (next i) t
        (mixedNextChoiceState
          (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c) =
      if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
  classical
  by_cases hst : c.1.1 = t
  · subst t
    simp [compatibleBlockGenerator_mixedNextChoiceState
      (P := P) (Q := Q) p q δ next x h g i hp hCardP hCardQ hnext c]
  · have hRowB :=
      mixedNextChoiceState_rowB_next
        (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c
    have hc :=
      (mem_mixedNextCompletionChoices
        (P := P) (Q := Q) p q δ next x i c.1).mp c.2
    have hBcard : c.1.2.2.card = c.1.1 :=
      (Finset.mem_powersetCard.mp hc.2.2).2
    have hCardNe :
        ((mixedNextChoiceState
          (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c).1.rowB
            (next i)).card ≠ t := by
      rw [hRowB, hBcard]
      exact hst
    simp [compatibleBlockGenerator, blockGenerator, hCardNe, hst]

theorem mixedNextChoices_attach_sum_eq_fiber_attach_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i) :
    (∑ c ∈ (mixedNextCompletionChoices
        (P := P) (Q := Q) p q δ next x i).attach,
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        (next i) t
        (mixedNextChoiceState
          (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c)) =
      ∑ y ∈ (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)).attach,
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
          (next i) t y.1 := by
  exact mixedNextChoices_attach_sum_eq_fiber_attach_sum_function
    (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext
    (fun y => compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
      (next i) t y)

theorem mixedNextChoices_attach_sum_blockGenerator_eq_product_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1)) :
    (∑ c ∈ (mixedNextCompletionChoices
        (P := P) (Q := Q) p q δ next x i).attach,
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        (next i) t
        (mixedNextChoiceState
          (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c)) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  let choices := mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i
  let R := Finset.range (q - x.1.rowBCount i + 1)
  let PA : Nat → Finset (Finset P) := fun s =>
    (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) s)
  let PB : Nat → Finset (Finset Q) := fun s =>
    (x.1.rowB i)ᶜ.powersetCard s
  have hToIf :
      (∑ c ∈ choices.attach,
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
          (next i) t
          (mixedNextChoiceState
            (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c)) =
        ∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
    apply Finset.sum_congr rfl
    intro c hc
    exact compatibleBlockGenerator_mixedNextChoiceState_target
      (P := P) (Q := Q) p q δ next x h g i hp hCardP hCardQ hnext c t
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
        ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) t),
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
        ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := by
          simp [PA, PB, Finset.sum_product]
  calc
    (∑ c ∈ choices.attach,
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        (next i) t
        (mixedNextChoiceState
          (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c))
        = ∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := hToIf
    _ = ∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0 := hAttach
    _ = ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := hChoiceProduct

theorem mixedNextFiber_sum_blockGenerator_eq_product_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1)) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x),
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        (next i) t y) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)
  calc
    (∑ y ∈ fiber,
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        (next i) t y)
        =
      ∑ y ∈ fiber.attach,
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
          (next i) t y.1 := by
        exact (Finset.sum_attach fiber
          (fun y =>
            compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
              (next i) t y)).symm
    _ =
      ∑ c ∈ (mixedNextCompletionChoices
          (P := P) (Q := Q) p q δ next x i).attach,
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
          (next i) t
          (mixedNextChoiceState
            (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ hnext c) := by
        exact (mixedNextChoices_attach_sum_eq_fiber_attach_sum
          (P := P) (Q := Q) p q δ next x h g i t
          hp hCardP hCardQ hnext).symm
    _ =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ (next i) t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
        exact mixedNextChoices_attach_sum_blockGenerator_eq_product_sum
          (P := P) (Q := Q) p q δ next x h g i t
          hp hCardP hCardQ hnext htRange

theorem mixedNextFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next i ∈ remainingRows i)
    (hTrans :
      (mixedThreeRowParams p q δ next).canTransition
        i (x.1.rowBCount i) (next i) t) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x),
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        (next i) t y) =
      ((mixedThreeRowParams p q δ next).completionWeight
        i (x.1.rowBCount i) (next i) t : Rat) *
        productPowersetCardAverage
          (P := P) (Q := Q) (mixedLinearA p δ (next i) t) t
          (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
          (fun A' B' => h.lift A' * g.lift B') := by
  have htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1) := by
    rw [Finset.mem_range]
    have htLe : t ≤ q - x.1.rowBCount i := by
      simpa [mixedThreeRowParams] using hTrans.2
    omega
  have hCardPθ :
      Fintype.card P = (mixedThreeRowParams p q δ next).pCard := by
    simpa [mixedThreeRowParams] using hCardP
  have hCardQθ :
      Fintype.card Q = (mixedThreeRowParams p q δ next).qCard := by
    simpa [mixedThreeRowParams] using hCardQ
  have hAcardθ :
      (x.1.rowA i).card =
        (mixedThreeRowParams p q δ next).aSize i (x.1.rowBCount i) := by
    simpa [rowCompatible] using x.2 i
  have hBcard : (x.1.rowB i).card = x.1.rowBCount i := rfl
  have hAvail :=
    SectorParams.canTransition_availability
      (P := P) (Q := Q)
      (θ := mixedThreeRowParams p q δ next)
      (i := i) (j := next i) (s := x.1.rowBCount i) (t := t)
      (A := x.1.rowA i) (B := x.1.rowB i)
      hCardPθ hCardQθ hAcardθ hBcard hTrans
  have hAvailA :
      mixedLinearA p δ (next i) t ≤ ((x.1.rowA i)ᶜ).card := by
    simpa [mixedThreeRowParams] using hAvail.1
  have hAvailB : t ≤ ((x.1.rowB i)ᶜ).card := hAvail.2
  have hAi :
      (x.1.rowA i).card = mixedLinearA p δ i (x.1.rowBCount i) := by
    simpa [rowCompatible, mixedThreeRowParams] using x.2 i
  have hAcompl :
      ((x.1.rowA i)ᶜ).card = p - mixedLinearA p δ i (x.1.rowBCount i) := by
    rw [Finset.card_compl, hCardP, hAi]
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  rw [mixedNextFiber_sum_blockGenerator_eq_product_sum
    (P := P) (Q := Q) p q δ next x h g i t
    hp hCardP hCardQ hnext htRange]
  rw [← completionWeight_mul_productPowersetCardAverage_eq_sum
    (P := P) (Q := Q)
    (a := mixedLinearA p δ (next i) t) (b := t)
    (UP := (x.1.rowA i)ᶜ) (UQ := (x.1.rowB i)ᶜ)
    hAvailA hAvailB
    (fun A' B' => h.lift A' * g.lift B')]
  simp [SectorParams.completionWeight, mixedThreeRowParams, hAcompl, hBcompl,
    Nat.cast_mul]


end SignedAllocationState
end KTV.Johnson
