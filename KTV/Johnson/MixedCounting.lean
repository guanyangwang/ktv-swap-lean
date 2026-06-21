import KTV.Johnson.MixedCounting.NextFiber

open scoped BigOperators

namespace KTV.Johnson
namespace SignedAllocationState

open SectorParams

universe uSlice

variable {P Q : Type*}

/-- Concrete completion choices for an arbitrary target row after row `i` has
been frozen, for the mixed-offset three-row model. -/
noncomputable def mixedTargetCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i target : Fin 3) :
    Finset (Σ _ : Nat, Finset P × Finset Q) :=
  (Finset.range (q - x.1.rowBCount i + 1)).sigma fun s =>
    ((x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target s)).product
      ((x.1.rowB i)ᶜ.powersetCard s)

theorem mem_mixedTargetCompletionChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i target : Fin 3) (c : Σ _ : Nat, Finset P × Finset Q) :
    c ∈ mixedTargetCompletionChoices (P := P) (Q := Q) p q δ next x i target ↔
      c.1 ∈ Finset.range (q - x.1.rowBCount i + 1) ∧
        c.2.1 ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target c.1) ∧
          c.2.2 ∈ (x.1.rowB i)ᶜ.powersetCard c.1 := by
  simp [mixedTargetCompletionChoices]

noncomputable def mixedTargetChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i target : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target}) :
    CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ target B.card := by
    rw [hAcard_s, hBcard]
  exact mixedCompatibleFillTwoRowsState
    (P := P) (Q := Q) p q δ next x
    (i := i) (left := target) (right := otherRemainingRow i target)
    A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard

theorem mixedTargetChoiceState_mem_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i target : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target}) :
    mixedTargetChoiceState
        (P := P) (Q := Q) p q δ next x i target
        hp hCardP hCardQ htarget c ∈
      fiberFinset (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x) := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ target B.card := by
    rw [hAcard_s, hBcard]
  rw [mem_fiberFinset]
  change
    compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i
        (mixedCompatibleFillTwoRowsState
          (P := P) (Q := Q) p q δ next x
          (i := i) (left := target) (right := otherRemainingRow i target)
          A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
          ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard) =
      compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x
  exact mixedCompatibleFillTwoRowsState_rowSigmaKey_frozen
    (P := P) (Q := Q) p q δ next x
    (i := i) (left := target) (right := otherRemainingRow i target)
    A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard

theorem compatibleBlockGenerator_mixedTargetChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target}) :
    compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        target c.1.1
        (mixedTargetChoiceState
          (P := P) (Q := Q) p q δ next x i target
          hp hCardP hCardQ htarget c) =
      h.lift c.1.2.1 * g.lift c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ target B.card := by
    rw [hAcard_s, hBcard]
  change
    compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        target s
        (mixedCompatibleFillTwoRowsState
          (P := P) (Q := Q) p q δ next x
          (i := i) (left := target) (right := otherRemainingRow i target)
          A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
          ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard) =
      h.lift A * g.lift B
  exact compatibleBlockGenerator_mixedCompatibleFillTwoRowsState_left
    (P := P) (Q := Q) p q δ next x h g
    (i := i) (left := target) (right := otherRemainingRow i target)
    (t := s) A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard hBcard

theorem mixedTargetChoiceState_rowA_target
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i target : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target}) :
    (mixedTargetChoiceState
      (P := P) (Q := Q) p q δ next x i target
      hp hCardP hCardQ htarget c).1.rowA target = c.1.2.1 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ target B.card := by
    rw [hAcard_s, hBcard]
  change
    (mixedCompatibleFillTwoRowsState
      (P := P) (Q := Q) p q δ next x
      (i := i) (left := target) (right := otherRemainingRow i target)
      A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
      ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard).1.rowA target = A
  exact mixedCompatibleFillTwoRowsState_rowA_left
    (P := P) (Q := Q) p q δ next x
    (i := i) (left := target) (right := otherRemainingRow i target)
    A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard

theorem mixedTargetChoiceState_rowB_target
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i target : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target}) :
    (mixedTargetChoiceState
      (P := P) (Q := Q) p q δ next x i target
      hp hCardP hCardQ htarget c).1.rowB target = c.1.2.2 := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target ⟨s, (A, B)⟩).mp hc
  have hAmem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target s) :=
    hc'.2.1
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s :=
    hc'.2.2
  have hA : A ⊆ (x.1.rowA i)ᶜ := (Finset.mem_powersetCard.mp hAmem).1
  have hB : B ⊆ (x.1.rowB i)ᶜ := (Finset.mem_powersetCard.mp hBmem).1
  have hAcard_s : A.card = mixedLinearA p δ target s :=
    (Finset.mem_powersetCard.mp hAmem).2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  have hAcard : A.card = mixedLinearA p δ target B.card := by
    rw [hAcard_s, hBcard]
  change
    (mixedCompatibleFillTwoRowsState
      (P := P) (Q := Q) p q δ next x
      (i := i) (left := target) (right := otherRemainingRow i target)
      A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
      ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard).1.rowB target = B
  exact mixedCompatibleFillTwoRowsState_rowB_left
    (P := P) (Q := Q) p q δ next x
    (i := i) (left := target) (right := otherRemainingRow i target)
    A B hp hCardP hCardQ htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hA hB hAcard

theorem compatibleBlockGenerator_mixedTargetChoiceState_target
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target})
    (t : Nat) :
    compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        target t
        (mixedTargetChoiceState
          (P := P) (Q := Q) p q δ next x i target
          hp hCardP hCardQ htarget c) =
      if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
  classical
  by_cases hst : c.1.1 = t
  · subst t
    simp [compatibleBlockGenerator_mixedTargetChoiceState
      (P := P) (Q := Q) p q δ next x h g i target
      hp hCardP hCardQ htarget c]
  · have hRowB :=
      mixedTargetChoiceState_rowB_target
        (P := P) (Q := Q) p q δ next x i target
        hp hCardP hCardQ htarget c
    have hc :=
      (mem_mixedTargetCompletionChoices
        (P := P) (Q := Q) p q δ next x i target c.1).mp c.2
    have hBcard : c.1.2.2.card = c.1.1 :=
      (Finset.mem_powersetCard.mp hc.2.2).2
    have hCardNe :
        ((mixedTargetChoiceState
          (P := P) (Q := Q) p q δ next x i target
          hp hCardP hCardQ htarget c).1.rowB target).card ≠ t := by
      rw [hRowB, hBcard]
      exact hst
    simp [compatibleBlockGenerator, blockGenerator, hCardNe, hst]

noncomputable def mixedTargetFiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i target : Fin 3)
    (_hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)}) :
    {c // c ∈ mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target} := by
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
  have hAcard : A.card = mixedLinearA p δ target s := by
    simpa [A, s, rowCompatible, mixedThreeRowParams]
      using y.2 target
  have hBcard : B.card = s := by
    simp [B, s, rowBCount]
  have hA_mem : A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target s) :=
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
  rw [mem_mixedTargetCompletionChoices
    (P := P) (Q := Q) p q δ next x i target ⟨s, (A, B)⟩]
  exact ⟨hs_range, hA_mem, hB_mem⟩

theorem mixedTargetChoiceState_fiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i target : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (y : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)}) :
    mixedTargetChoiceState
        (P := P) (Q := Q) p q δ next x i target
        hp hCardP hCardQ htarget
        (mixedTargetFiberStateChoice
          (P := P) (Q := Q) p q δ next x i target
          hCardP hCardQ htarget y) =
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
    (fillTwoRowsState x.1 i target (otherRemainingRow i target)
        (y.1.rowA target) (y.1.rowB target)) = y.1
  exact fillTwoRowsState_reconstruct_of_rowSigmaKey
    (P := P) (Q := Q) x.1 y.1
    (i := i) (left := target) (right := otherRemainingRow i target)
    htarget (otherRemainingRow_mem htarget)
    ((otherRemainingRow_ne_left htarget).symm) hkeyRaw

theorem mixedTargetFiberStateChoice_choiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    (i target : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (c : {c // c ∈ mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target}) :
    mixedTargetFiberStateChoice
        (P := P) (Q := Q) p q δ next x i target hCardP hCardQ htarget
        ⟨mixedTargetChoiceState
            (P := P) (Q := Q) p q δ next x i target
            hp hCardP hCardQ htarget c,
          mixedTargetChoiceState_mem_fiber
            (P := P) (Q := Q) p q δ next x i target
            hp hCardP hCardQ htarget c⟩ =
      c := by
  classical
  rcases c with ⟨⟨s, A, B⟩, hc⟩
  have hc' :=
    (mem_mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target ⟨s, (A, B)⟩).mp hc
  have hBmem : B ∈ (x.1.rowB i)ᶜ.powersetCard s := hc'.2.2
  have hBcard : B.card = s := (Finset.mem_powersetCard.mp hBmem).2
  let c0 : {c // c ∈ mixedTargetCompletionChoices
      (P := P) (Q := Q) p q δ next x i target} := ⟨⟨s, (A, B)⟩, hc⟩
  have hRowA :
      (mixedTargetChoiceState
        (P := P) (Q := Q) p q δ next x i target
        hp hCardP hCardQ htarget c0).1.rowA target = A := by
    simpa [c0] using
      mixedTargetChoiceState_rowA_target
        (P := P) (Q := Q) p q δ next x i target hp hCardP hCardQ htarget c0
  have hRowB :
      (mixedTargetChoiceState
        (P := P) (Q := Q) p q δ next x i target
        hp hCardP hCardQ htarget c0).1.rowB target = B := by
    simpa [c0] using
      mixedTargetChoiceState_rowB_target
        (P := P) (Q := Q) p q δ next x i target hp hCardP hCardQ htarget c0
  have hCount :
      (mixedTargetChoiceState
        (P := P) (Q := Q) p q δ next x i target
        hp hCardP hCardQ htarget c0).1.rowBCount target = s := by
    unfold rowBCount
    rw [hRowB, hBcard]
  apply Subtype.ext
  rw [Sigma.ext_iff]
  refine ⟨hCount, ?_⟩
  exact heq_of_eq (Prod.ext hRowA hRowB)

theorem mixedTargetChoices_attach_sum_eq_fiber_attach_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i) :
    (∑ c ∈ (mixedTargetCompletionChoices
        (P := P) (Q := Q) p q δ next x i target).attach,
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        target t
        (mixedTargetChoiceState
          (P := P) (Q := Q) p q δ next x i target
          hp hCardP hCardQ htarget c)) =
      ∑ y ∈ (fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)).attach,
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
          target t y.1 := by
  classical
  let choices := mixedTargetCompletionChoices (P := P) (Q := Q) p q δ next x i target
  let fiber := fiberFinset
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
    (compatibleRowSigmaKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)
  refine Finset.sum_bij'
    (s := choices.attach) (t := fiber.attach)
    (i := fun c _ =>
      ⟨mixedTargetChoiceState
        (P := P) (Q := Q) p q δ next x i target
        hp hCardP hCardQ htarget c,
        mixedTargetChoiceState_mem_fiber
          (P := P) (Q := Q) p q δ next x i target
          hp hCardP hCardQ htarget c⟩)
    (j := fun y _ =>
      mixedTargetFiberStateChoice
        (P := P) (Q := Q) p q δ next x i target hCardP hCardQ htarget y)
    ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp [fiber]
  · intro y hy
    simp [choices]
  · intro c hc
    exact mixedTargetFiberStateChoice_choiceState
      (P := P) (Q := Q) p q δ next x i target hp hCardP hCardQ htarget c
  · intro y hy
    apply Subtype.ext
    exact mixedTargetChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q δ next x i target hp hCardP hCardQ htarget y
  · intro c hc
    rfl

theorem mixedTargetChoices_attach_sum_blockGenerator_eq_product_sum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i)
    (htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1)) :
    (∑ c ∈ (mixedTargetCompletionChoices
        (P := P) (Q := Q) p q δ next x i target).attach,
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        target t
        (mixedTargetChoiceState
          (P := P) (Q := Q) p q δ next x i target
          hp hCardP hCardQ htarget c)) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  let choices := mixedTargetCompletionChoices (P := P) (Q := Q) p q δ next x i target
  let R := Finset.range (q - x.1.rowBCount i + 1)
  let PA : Nat → Finset (Finset P) := fun s =>
    (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target s)
  let PB : Nat → Finset (Finset Q) := fun s =>
    (x.1.rowB i)ᶜ.powersetCard s
  have hToIf :
      (∑ c ∈ choices.attach,
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
          target t
          (mixedTargetChoiceState
            (P := P) (Q := Q) p q δ next x i target
            hp hCardP hCardQ htarget c)) =
        ∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
    apply Finset.sum_congr rfl
    intro c hc
    exact compatibleBlockGenerator_mixedTargetChoiceState_target
      (P := P) (Q := Q) p q δ next x h g i target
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
        ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target t),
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
        ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := by
          simp [PA, PB, Finset.sum_product]
  calc
    (∑ c ∈ choices.attach,
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        target t
        (mixedTargetChoiceState
          (P := P) (Q := Q) p q δ next x i target
          hp hCardP hCardQ htarget c))
        = ∑ c ∈ choices.attach,
          if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := hToIf
    _ = ∑ c ∈ choices,
          if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0 := hAttach
    _ = ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B := hChoiceProduct

theorem mixedTargetChoices_attach_sum_blockGenerator_eq_product_sum_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i) :
    (∑ c ∈ (mixedTargetCompletionChoices
        (P := P) (Q := Q) p q δ next x i target).attach,
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        target t
        (mixedTargetChoiceState
          (P := P) (Q := Q) p q δ next x i target
          hp hCardP hCardQ htarget c)) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
  classical
  by_cases htRange : t ∈ Finset.range (q - x.1.rowBCount i + 1)
  · exact mixedTargetChoices_attach_sum_blockGenerator_eq_product_sum
      (P := P) (Q := Q) p q δ next x h g i target t
      hp hCardP hCardQ htarget htRange
  · let choices := mixedTargetCompletionChoices (P := P) (Q := Q) p q δ next x i target
    let R := Finset.range (q - x.1.rowBCount i + 1)
    let PA : Nat → Finset (Finset P) := fun s =>
      (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target s)
    let PB : Nat → Finset (Finset Q) := fun s =>
      (x.1.rowB i)ᶜ.powersetCard s
    have hToIf :
        (∑ c ∈ choices.attach,
          compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
            target t
            (mixedTargetChoiceState
              (P := P) (Q := Q) p q δ next x i target
              hp hCardP hCardQ htarget c)) =
          ∑ c ∈ choices.attach,
            if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      exact compatibleBlockGenerator_mixedTargetChoiceState_target
        (P := P) (Q := Q) p q δ next x h g i target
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
        (∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target t),
          ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
            h.lift A * g.lift B) = 0 := by
      simp [hPowB]
    calc
      (∑ c ∈ choices.attach,
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
          target t
          (mixedTargetChoiceState
            (P := P) (Q := Q) p q δ next x i target
            hp hCardP hCardQ htarget c))
          = ∑ c ∈ choices.attach,
              if c.1.1 = t then h.lift c.1.2.1 * g.lift c.1.2.2 else 0 := hToIf
      _ = ∑ c ∈ choices,
              if c.1 = t then h.lift c.2.1 * g.lift c.2.2 else 0 := hAttach
      _ = 0 := hChoiceZero
      _ = ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target t),
            ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
              h.lift A * g.lift B := hRHSZero.symm

theorem mixedTargetFiber_sum_blockGenerator_eq_product_sum_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x),
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        target t y) =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target t),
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
        target t y)
        =
      ∑ y ∈ fiber.attach,
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
          target t y.1 := by
        exact (Finset.sum_attach fiber
          (fun y =>
            compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
              target t y)).symm
    _ =
      ∑ c ∈ (mixedTargetCompletionChoices
          (P := P) (Q := Q) p q δ next x i target).attach,
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
          target t
          (mixedTargetChoiceState
            (P := P) (Q := Q) p q δ next x i target
            hp hCardP hCardQ htarget c) := by
        exact (mixedTargetChoices_attach_sum_eq_fiber_attach_sum
          (P := P) (Q := Q) p q δ next x h g i target t
          hp hCardP hCardQ htarget).symm
    _ =
      ∑ A ∈ (x.1.rowA i)ᶜ.powersetCard (mixedLinearA p δ target t),
        ∑ B ∈ (x.1.rowB i)ᶜ.powersetCard t,
          h.lift A * g.lift B := by
        exact mixedTargetChoices_attach_sum_blockGenerator_eq_product_sum_all
          (P := P) (Q := Q) p q δ next x h g i target t
          hp hCardP hCardQ htarget

theorem mixedTargetFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i target : Fin 3) (t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (htarget : target ∈ remainingRows i) :
    (∑ y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x),
      compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g
        target t y) =
      ((mixedThreeRowParams p q δ next).completionWeight
        i (x.1.rowBCount i) target t : Rat) *
        productPowersetCardAverage
          (P := P) (Q := Q) (mixedLinearA p δ target t) t
          (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
          (fun A' B' => h.lift A' * g.lift B') := by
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
  rw [mixedTargetFiber_sum_blockGenerator_eq_product_sum_all
    (P := P) (Q := Q) p q δ next x h g i target t
    hp hCardP hCardQ htarget]
  rw [← completionWeight_mul_productPowersetCardAverage_eq_sum_all
    (P := P) (Q := Q)
    (a := mixedLinearA p δ target t) (b := t)
    (UP := (x.1.rowA i)ᶜ) (UQ := (x.1.rowB i)ᶜ)
    (fun A' B' => h.lift A' * g.lift B')]
  simp [SectorParams.completionWeight, mixedThreeRowParams, hAcompl, hBcompl,
    Nat.cast_mul]

theorem mixedThreeRowParams_compatibleOffDiagonalFiberCountingOnActive
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    CompatibleOffDiagonalFiberCountingOnActive
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) h g := by
  intro x i j t hij _hSourceActive _hTargetActive _hTrans
  have htarget : j ∈ remainingRows i := mem_remainingRows_of_ne hij
  dsimp
  constructor
  · exact mixedNextFiber_card_eq_normalizer
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ (hnext i)
  · simpa [mixedThreeRowParams] using
      mixedTargetFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage_all
        (P := P) (Q := Q) p q δ next x h g i j t
        hp hCardP hCardQ htarget

theorem mixedThreeRowParams_compatibleOffDiagonalBlockProjectionAgreementOnActive
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    CompatibleOffDiagonalBlockProjectionAgreementOnActive
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) h g :=
  CompatibleOffDiagonalBlockProjectionAgreementOnActive_of_fiberCounting
    (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
    (ell := ell) (m := m) h g
    (mixedThreeRowParams_compatibleOffDiagonalFiberCountingOnActive
      (P := P) (Q := Q) p q δ next h g hp hCardP hCardQ hnext)

theorem mixedThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    CompatibleOffDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) h g := by
  intro x i j t hij _hTargetActive
  have htarget : j ∈ remainingRows i := mem_remainingRows_of_ne hij
  have hFiberCard :
      (((fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x)).card : Nat) :
          Rat) =
        (mixedThreeRowParams p q δ next).normalizer i (x.1.rowBCount i) :=
    mixedNextFiber_card_eq_normalizer
      (P := P) (Q := Q) p q δ next x i hp hCardP hCardQ (hnext i)
  have hFiberSum :
      (∑ y ∈ fiberFinset
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i x),
        compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g j t y) =
        (((mixedThreeRowParams p q δ next).completionWeight
          i (x.1.rowBCount i) j t : Nat) : Rat) *
          productPowersetCardAverage
            (P := P) (Q := Q) (mixedLinearA p δ j t) t
            (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
            (fun A' B' => h.lift A' * g.lift B') := by
    simpa [mixedThreeRowParams] using
      mixedTargetFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage_all
        (P := P) (Q := Q) p q δ next x h g i j t
        hp hCardP hCardQ htarget
  unfold finiteCondExp finsetAverage
  unfold compatibleConditionalBlockProjection conditionalBlockProjection conditionalBlockAverage
  unfold SectorParams.transitionProb
  rw [hFiberSum, hFiberCard]
  simp [mixedThreeRowParams]
  ring_nf

theorem mixedThreeRowParams_harmonicSector_intertwining_offDiagonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (x : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next))
    {i j : Fin 3} {t : Nat}
    (hij : i ≠ j)
    (hTargetActive :
      t ∈ (mixedThreeRowParams p q δ next).activeCounts ell m j) :
    finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g j t) x =
      projectedBlockExpansion
        (mixedThreeRowParams p q δ next) i j t h g x.1 := by
  have hOff :=
    mixedThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) p q δ next h g hp hCardP hCardQ hnext
  calc
    finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g j t) x
        =
      compatibleConditionalBlockProjection
        (mixedThreeRowParams p q δ next) i j t h g x := by
        exact hOff x i j t hij hTargetActive
    _ =
      conditionalBlockProjection
        (mixedThreeRowParams p q δ next) i j t h g x.1 := rfl
    _ =
      projectedBlockExpansion
        (mixedThreeRowParams p q δ next) i j t h g x.1 := by
        exact
          conditionalBlockProjection_eq_projectedBlockExpansion_on_state_all
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
            (ell := ell) (m := m) (i := i) (j := j)
            (t := t) h g x.1
            (by simpa [mixedThreeRowParams] using hCardP)
            (by simpa [mixedThreeRowParams] using hCardQ)
            (x.2 i) hTargetActive

theorem SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_active_degree_ne_mixedThreeRowParams
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell ell' m m' : Nat}
    (h : Harmonic P ell) (h' : Harmonic P ell')
    (g : Harmonic Q m) (g' : Harmonic Q m')
    (row row' : Fin 3) (s t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hActive :
      s ∈ (mixedThreeRowParams p q δ next).activeCounts ell m row)
    (hActive' :
      t ∈ (mixedThreeRowParams p q δ next).activeCounts ell' m' row')
    (hdeg : (ell, m) ≠ (ell', m')) :
    finiteInner
        (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g row s)
        (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h' g' row' t) = 0 := by
  classical
  let θ := mixedThreeRowParams p q δ next
  by_cases hrow : row = row'
  · subst row'
    exact
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_same_row_active_degree_ne_mixedThreeRowParams
        (B := B) P Q p q δ next h h' g g' row s t
        hp hCardP hCardQ (hnext row) hActive hActive' hdeg
  · let f : CompatibleSignedAllocationState P Q θ → Rat :=
      compatibleBlockGenerator θ h g row s
    let kfun : CompatibleSignedAllocationState P Q θ → Rat :=
      compatibleBlockGenerator θ h' g' row' t
    let key := compatibleRowSigmaKey (P := P) (Q := Q) θ row
    have hSelf : finiteCondExp key f = f := by
      dsimp [f, key]
      exact compatible_finiteCondExp_rowSigmaKey_blockGenerator_self
        (P := P) (Q := Q) θ h g row s
    have hAdj :=
      finiteInner_finiteCondExp_eq_finiteCondExp_left
        (Ω := CompatibleSignedAllocationState P Q θ) key f kfun
    have hMove :
        finiteInner f kfun = finiteInner f (finiteCondExp key kfun) := by
      rw [hSelf] at hAdj
      exact hAdj.symm
    rw [hMove]
    have hCond :
        finiteCondExp key kfun =
          fun x : CompatibleSignedAllocationState P Q θ =>
            projectedBlockExpansion θ row row' t h' g' x.1 := by
      funext x
      dsimp [key, kfun]
      simpa [θ] using
        mixedThreeRowParams_harmonicSector_intertwining_offDiagonal
          (P := P) (Q := Q) p q δ next h' g'
          hp hCardP hCardQ hnext x hrow hActive'
    rw [hCond]
    have hExpansion :
        (fun x : CompatibleSignedAllocationState P Q θ =>
            projectedBlockExpansion θ row row' t h' g' x.1) =
          ∑ s' ∈ θ.activeCounts ell' m' row,
            θ.signedProjectionCoeff ell' m' row s' row' t •
              compatibleBlockGenerator θ h' g' row s' := by
      funext x
      simp [projectedBlockExpansion, compatibleBlockGenerator, Finset.sum_apply,
        smul_eq_mul]
    rw [hExpansion, finiteInner_finset_sum_right]
    apply Finset.sum_eq_zero
    intro s' hs'
    rw [finiteInner_smul_right]
    have hSame :
        finiteInner f (compatibleBlockGenerator θ h' g' row s') = 0 := by
      dsimp [f]
      simpa [θ] using
        SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_same_row_active_degree_ne_mixedThreeRowParams
          (B := B) P Q p q δ next h h' g g' row s s'
          hp hCardP hCardQ (hnext row) hActive
          (by simpa [θ] using hs') hdeg
    rw [hSame, mul_zero]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_same_count_ne_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (row : Fin 3) (s : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (idx idx' : G.Index P (mixedLinearA p δ row s) × G.Index Q s)
    (hidx : idx ≠ idx') :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (mixedThreeRowParams p q δ next) row s idx)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (mixedThreeRowParams p q δ next) row s idx') = 0 := by
  classical
  letI : Fintype (G.Index P (mixedLinearA p δ row s)) :=
    G.index_fintype P (mixedLinearA p δ row s)
  letI : Fintype (G.Index Q s) := G.index_fintype Q s
  let D :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
      G P Q (mixedLinearA p δ row s) s
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_sliceLift
      (G := G) (P := P) (Q := Q)
      (θ := mixedThreeRowParams p q δ next) (row := row) (s := s)
      (idx := idx),
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_sliceLift
      (G := G) (P := P) (Q := Q)
      (θ := mixedThreeRowParams p q δ next) (row := row) (s := s)
      (idx := idx')]
  change
    finiteInner
        (compatibleRowSliceLift P Q (mixedThreeRowParams p q δ next) row s
          (D.vec idx))
        (compatibleRowSliceLift P Q (mixedThreeRowParams p q δ next) row s
          (D.vec idx')) = 0
  rw [
    mixedThreeRowParams_compatibleRowSliceLift_inner_eq_normalizer_mul
      (P := P) (Q := Q) p q δ next row s
      (F := D.vec idx) (H := D.vec idx')
      hp hCardP hCardQ hnext]
  rw [D.vec_orthogonal idx idx' hidx, mul_zero]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_sigma_ne_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (a b : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (mixedLinearA p δ row s.1) × G.Index Q s.1)
    (hab : a ≠ b) :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (mixedThreeRowParams p q δ next) row a.1.1 a.2)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (mixedThreeRowParams p q δ next) row b.1.1 b.2) = 0 := by
  classical
  cases a with
  | mk sa ia =>
    cases b with
    | mk sb ib =>
      by_cases hs : sa = sb
      · subst sb
        have hidx : ia ≠ ib := by
          intro hib
          apply hab
          subst ib
          rfl
        exact
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_same_count_ne_mixedThreeRowParams
            (G := G) (P := P) (Q := Q)
            p q δ next row sa.1 hp hCardP hCardQ hnext ia ib hidx
      · have hst : sa.1 ≠ sb.1 := by
          intro hval
          exact hs (Fin.ext hval)
        exact
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_count_ne
            (G := G) (P := P) (Q := Q)
            (θ := mixedThreeRowParams p q δ next) (row := row)
            (s := sa.1) (t := sb.1) hst ia ib

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_inner_eq_zero_of_same_row_ne_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (mixedThreeRowParams p q δ next))
    (hrow : a.1 = b.1)
    (hab : a ≠ b) :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
          G P Q (mixedThreeRowParams p q δ next) a)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector
          G P Q (mixedThreeRowParams p q δ next) b) = 0 := by
  classical
  cases a with
  | mk row sigma =>
    cases b with
    | mk row' sigma' =>
      dsimp at hrow
      subst row'
      have hsigma : sigma ≠ sigma' := by
        intro hsigma
        apply hab
        cases hsigma
        rfl
      simpa [
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector,
        mixedThreeRowParams] using
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_sigma_ne_mixedThreeRowParams
          (G := G) (P := P) (Q := Q)
          p q δ next row hp hCardP hCardQ (hnext row)
          sigma sigma' hsigma

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_ne_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (mixedThreeRowParams p q δ next))
    (hrow : a.1 = b.1)
    (hab : a ≠ b) :
    finiteInner
        (compatibleBlockGenerator
          (mixedThreeRowParams p q δ next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) a).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) a).2.2.2
          a.1 a.2.1.1)
        (compatibleBlockGenerator
          (mixedThreeRowParams p q δ next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) b).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) b).2.2.2
          b.1 b.2.1.1) = 0 := by
  classical
  rw [
    ← SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_eq_compatibleBlockGenerator
      (G := G) (P := P) (Q := Q)
      (θ := mixedThreeRowParams p q δ next) (a := a),
    ← SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_eq_compatibleBlockGenerator
      (G := G) (P := P) (Q := Q)
      (θ := mixedThreeRowParams p q δ next) (a := b)]
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineVector_inner_eq_zero_of_same_row_ne_mixedThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q δ next hp hCardP hCardQ hnext a b hrow hab

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_label_ne_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (mixedThreeRowParams p q δ next))
    (hrow : a.1 = b.1)
    (hlabel :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (mixedThreeRowParams p q δ next) a ≠
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (mixedThreeRowParams p q δ next) b) :
    finiteInner
        (compatibleBlockGenerator
          (mixedThreeRowParams p q δ next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) a).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) a).2.2.2
          a.1 a.2.1.1)
        (compatibleBlockGenerator
          (mixedThreeRowParams p q δ next)
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) b).2.2.1
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q (mixedThreeRowParams p q δ next) b).2.2.2
          b.1 b.2.1.1) = 0 := by
  classical
  have hab : a ≠ b := by
    intro h
    exact hlabel (by simp [h])
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_ne_mixedThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q δ next hp hCardP hCardQ hnext a b hrow hab

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_raw_row_witness_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (idx idx' : HarmonicPairSectorIndex P Q)
    (a b :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q (mixedThreeRowParams p q δ next))
    (hlabel :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (mixedThreeRowParams p q δ next) a = idx)
    (hlabel' :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (mixedThreeRowParams p q δ next) b = idx')
    (hne : idx ≠ idx')
    (hrow : a.1 = b.1)
    (row : ActiveSectorIndex
        (mixedThreeRowParams p q δ next) idx.1 idx.2.1)
    (row' : ActiveSectorIndex
        (mixedThreeRowParams p q δ next) idx'.1 idx'.2.1)
    (hrowLeft : row.1.1 = a.1)
    (hcountLeft : row.1.2 = a.2.1.1)
    (hrowRight : row'.1.1 = b.1)
    (hcountRight : row'.1.2 = b.2.1.1) :
    finiteInner
      (compatibleBlockGenerator
        (mixedThreeRowParams p q δ next)
        idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
      (compatibleBlockGenerator
        (mixedThreeRowParams p q δ next)
        idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0 := by
  classical
  have hlabelNe :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (mixedThreeRowParams p q δ next) a ≠
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q (mixedThreeRowParams p q δ next) b := by
    intro h
    exact hne
      (by
        calc
          idx =
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                G P Q (mixedThreeRowParams p q δ next) a := hlabel.symm
          _ =
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
                G P Q (mixedThreeRowParams p q δ next) b := h
          _ = idx' := hlabel')
  have hraw :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_row_label_ne_mixedThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q δ next hp hCardP hCardQ hnext
      a b hrow hlabelNe
  rw [hlabel, hlabel'] at hraw
  simpa [hrowLeft, hcountLeft, hrowRight, hcountRight] using hraw

theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.exists_compatibleAllRowProductFineIndex_at_active_of_mem_support_mixedThreeRowParams
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (idx : HarmonicPairSectorIndex P Q)
    (hidx :
      idx ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
          P Q (mixedThreeRowParams p q δ next))
    (row : Fin 3) {s : Nat}
    (hs :
      s ∈ (mixedThreeRowParams p q δ next).activeCounts idx.1 idx.2.1 row) :
    ∃ a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
        P Q (mixedThreeRowParams p q δ next),
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
          P Q (mixedThreeRowParams p q δ next) a = idx ∧
        a.1 = row ∧ a.2.1.1 = s := by
  classical
  let θ := mixedThreeRowParams p q δ next
  let G := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C
  rcases
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.mem_compatibleAllRowProductFineLabelSupport_iff_exists_raw
      (G := G) (P := P) (Q := Q) (θ := θ) idx).mp
      (by simpa [G, θ] using hidx) with
    ⟨a0, hlabel0⟩
  let pOld := a0.2.2.1
  let qOld := a0.2.2.2
  have hIdxLeft : idx.1 = pOld.1.1 := by
    calc
      idx.1 =
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q θ a0).1 := (congrArg Sigma.fst hlabel0).symm
      _ = pOld.1.1 := by
        rfl
  have hIdxRight : idx.2.1 = qOld.1.1 := by
    calc
      idx.2.1 =
          (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
            G P Q θ a0).2.1 := (congrArg (fun z => z.2.1) hlabel0).symm
      _ = qOld.1.1 := by
        rfl
  have hsFeasible :
      (mixedThreeRowParams p q δ next).feasible row s :=
    SectorParams.active_feasible_of_mem_activeCounts (θ := θ) hs
  have hsQCard : s ≤ Fintype.card Q := by
    have hsQ : s ≤ θ.qCard := hsFeasible.2
    simpa [θ, mixedThreeRowParams, hCardQ] using hsQ
  let sFin : Fin (Fintype.card Q + 1) := ⟨s, Nat.lt_succ_of_le hsQCard⟩
  have hKCardP : θ.aSize row s ≤ C.card P := by
    have hK : θ.aSize row s ≤ Fintype.card P := by
      have := hsFeasible.1
      simpa [θ, mixedThreeRowParams, hCardP] using this
    simpa [C.card_eq P] using hK
  have hEllPLevel : pOld.1.1 ≤ θ.aSize row s := by
    have h := SectorParams.active_ell_le_aSize_of_mem_activeCounts
      (θ := θ) (ell := idx.1) (m := idx.2.1) (i := row) (s := s) hs
    simpa [hIdxLeft] using h
  have hEllPComp : pOld.1.1 ≤ C.card P - θ.aSize row s := by
    have h := SectorParams.active_ell_le_compl_aSize_of_mem_activeCounts
      (θ := θ) (ell := idx.1) (m := idx.2.1) (i := row) (s := s) hs
    have hCard : θ.pCard = C.card P := by
      simp [θ, mixedThreeRowParams, C.card_eq P, hCardP]
    simpa [hIdxLeft, hCard] using h
  have hKCardQ : sFin.1 ≤ C.card Q := by
    simpa [sFin, C.card_eq Q] using hsQCard
  have hEllQLevel : qOld.1.1 ≤ sFin.1 := by
    have h := SectorParams.active_m_le_count_of_mem_activeCounts
      (θ := θ) (ell := idx.1) (m := idx.2.1) (i := row) (s := s) hs
    simpa [sFin, hIdxRight] using h
  have hEllQComp : qOld.1.1 ≤ C.card Q - sFin.1 := by
    have h := SectorParams.active_m_le_compl_count_of_mem_activeCounts
      (θ := θ) (ell := idx.1) (m := idx.2.1) (i := row) (s := s) hs
    have hCard : θ.qCard = C.card Q := by
      simp [θ, mixedThreeRowParams, C.card_eq Q, hCardQ]
    simpa [sFin, hIdxRight, hCard] using h
  let pEll : Fin (θ.aSize row s + 1) :=
    ⟨pOld.1.1, Nat.lt_succ_of_le hEllPLevel⟩
  let qEll : Fin (sFin.1 + 1) :=
    ⟨qOld.1.1, Nat.lt_succ_of_le hEllQLevel⟩
  let pIdx : G.Index P (θ.aSize row s) :=
    ⟨pEll, ⟨pOld.2.1, ⟨hKCardP, hEllPComp⟩⟩⟩
  let qIdx : G.Index Q sFin.1 :=
    ⟨qEll, ⟨qOld.2.1, ⟨hKCardQ, hEllQComp⟩⟩⟩
  let a :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
        G P Q θ :=
    ⟨row, ⟨sFin, (pIdx, qIdx)⟩⟩
  refine ⟨a, ?_, ?_, ?_⟩
  · calc
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ a =
          (⟨pOld.1.1, qOld.1.1,
            (C.harmonic P pOld.1.1 pOld.2.1,
              C.harmonic Q qOld.1.1 qOld.2.1)⟩ :
            HarmonicPairSectorIndex P Q) := by
          simpa [G, a, pIdx, qIdx, pEll, qEll, sFin, pOld, qOld]
            using
              (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineLabel_eq
                (C := C) (P := P) (Q := Q) (θ := θ) a)
      _ =
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
          G P Q θ a0 := by
          symm
          simpa [G, pOld, qOld]
            using
              (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineLabel_eq
                (C := C) (P := P) (Q := Q) (θ := θ) a0)
      _ = idx := hlabel0
  · rfl
  · rfl

theorem compatibleBlockGenerator_inner_eq_zero_of_same_row_active_inner_zero_mixedThreeRowParams
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell ell' m m' : Nat}
    (h : Harmonic P ell) (h' : Harmonic P ell')
    (g : Harmonic Q m) (g' : Harmonic Q m')
    (row row' : Fin 3) (s t : Nat)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hActive' :
      t ∈ (mixedThreeRowParams p q δ next).activeCounts ell' m' row')
    (hSameRow :
      ∀ u : Nat,
        u ∈ (mixedThreeRowParams p q δ next).activeCounts ell' m' row →
          finiteInner
            (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g row s)
            (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h' g' row u) = 0) :
    finiteInner
        (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h g row s)
        (compatibleBlockGenerator (mixedThreeRowParams p q δ next) h' g' row' t) = 0 := by
  classical
  let θ := mixedThreeRowParams p q δ next
  by_cases hrow : row = row'
  · subst row'
    exact hSameRow t hActive'
  · let f : CompatibleSignedAllocationState P Q θ → Rat :=
      compatibleBlockGenerator θ h g row s
    let kfun : CompatibleSignedAllocationState P Q θ → Rat :=
      compatibleBlockGenerator θ h' g' row' t
    let key := compatibleRowSigmaKey (P := P) (Q := Q) θ row
    have hSelf : finiteCondExp key f = f := by
      dsimp [f, key]
      exact compatible_finiteCondExp_rowSigmaKey_blockGenerator_self
        (P := P) (Q := Q) θ h g row s
    have hAdj :=
      finiteInner_finiteCondExp_eq_finiteCondExp_left
        (Ω := CompatibleSignedAllocationState P Q θ) key f kfun
    have hMove :
        finiteInner f kfun = finiteInner f (finiteCondExp key kfun) := by
      rw [hSelf] at hAdj
      exact hAdj.symm
    rw [hMove]
    have hCond :
        finiteCondExp key kfun =
          fun x : CompatibleSignedAllocationState P Q θ =>
            projectedBlockExpansion θ row row' t h' g' x.1 := by
      funext x
      dsimp [key, kfun]
      simpa [θ] using
        mixedThreeRowParams_harmonicSector_intertwining_offDiagonal
          (P := P) (Q := Q) p q δ next h' g'
          hp hCardP hCardQ hnext x hrow hActive'
    rw [hCond]
    have hExpansion :
        (fun x : CompatibleSignedAllocationState P Q θ =>
            projectedBlockExpansion θ row row' t h' g' x.1) =
          ∑ u ∈ θ.activeCounts ell' m' row,
            θ.signedProjectionCoeff ell' m' row u row' t •
              compatibleBlockGenerator θ h' g' row u := by
      funext x
      simp [projectedBlockExpansion, compatibleBlockGenerator, Finset.sum_apply,
        smul_eq_mul]
    rw [hExpansion, finiteInner_finset_sum_right]
    apply Finset.sum_eq_zero
    intro u hu
    rw [finiteInner_smul_right]
    have hZero : finiteInner f (compatibleBlockGenerator θ h' g' row u) = 0 := by
      dsimp [f]
      exact hSameRow u (by simpa [θ] using hu)
    rw [hZero, mul_zero]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal_of_sameRowResidual_mixedThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hSameRowResidual :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeSameRowResidualActiveBlockOrthogonal
        G P Q (mixedThreeRowParams p q δ next)) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal
      G P Q (mixedThreeRowParams p q δ next) := by
  classical
  intro idx idx' hidx hidx' hne hdeg row row' _hNoWitness
  let θ := mixedThreeRowParams p q δ next
  have hActive' :
      row'.1.2 ∈ θ.activeCounts idx'.1 idx'.2.1 row'.1.1 :=
    (SectorParams.mem_activeIndexFinset
      (θ := θ) (ell := idx'.1) (m := idx'.2.1)
      (i := row'.1.1) (s := row'.1.2)).mp row'.2
  have hSameRow :
      ∀ u : Nat,
        u ∈ θ.activeCounts idx'.1 idx'.2.1 row.1.1 →
          finiteInner
            (compatibleBlockGenerator θ
              idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
            (compatibleBlockGenerator θ
              idx'.2.2.1 idx'.2.2.2 row.1.1 u) = 0 := by
    intro u hu
    have hActiveLeft :
        row.1.2 ∈ θ.activeCounts idx.1 idx.2.1 row.1.1 :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := idx.1) (m := idx.2.1)
        (i := row.1.1) (s := row.1.2)).mp row.2
    by_cases hWitness :
        ∃ a b :
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
            G P Q θ,
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q θ a = idx ∧
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q θ b = idx' ∧
            a.1 = b.1 ∧
            row.1.1 = a.1 ∧
            row.1.2 = a.2.1.1 ∧
            row.1.1 = b.1 ∧
            u = b.2.1.1
    · rcases hWitness with
        ⟨a, b, hlabel, hlabel', hrawRow, hrowLeft, hcountLeft,
          hrowRight, hcountRight⟩
      let rowRight : ActiveSectorIndex θ idx'.1 idx'.2.1 :=
        ⟨(row.1.1, u),
          (SectorParams.mem_activeIndexFinset
            (θ := θ) (ell := idx'.1) (m := idx'.2.1)
            (i := row.1.1) (s := u)).mpr hu⟩
      exact
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_raw_row_witness_mixedThreeRowParams
          (G := G) (P := P) (Q := Q)
          p q δ next hp hCardP hCardQ hnext
          idx idx' a b hlabel hlabel' hne hrawRow
          row rowRight hrowLeft hcountLeft hrowRight hcountRight
    · exact
        hSameRowResidual idx idx'
          (by simpa [θ] using hidx)
          (by simpa [θ] using hidx')
          hne hdeg row.1.1 row.1.2 hActiveLeft u hu
          (by simpa [θ] using hWitness)
  exact
    compatibleBlockGenerator_inner_eq_zero_of_same_row_active_inner_zero_mixedThreeRowParams
      (P := P) (Q := Q)
      p q δ next
      idx.2.2.1 idx'.2.2.1 idx.2.2.2 idx'.2.2.2
      row.1.1 row'.1.1 row.1.2 row'.1.2
      hp hCardP hCardQ hnext
      (by simpa [θ] using hActive') hSameRow

theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineSameDegreeSameRowResidualActiveBlockOrthogonal_mixedThreeRowParams
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeSameRowResidualActiveBlockOrthogonal
      (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
      P Q (mixedThreeRowParams p q δ next) := by
  classical
  intro idx idx' hidx hidx' _hne _hdeg row s hs u hu hNoWitness
  rcases
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.exists_compatibleAllRowProductFineIndex_at_active_of_mem_support_mixedThreeRowParams
      (C := C) (P := P) (Q := Q)
      p q δ next hCardP hCardQ idx hidx row hs with
    ⟨a, haLabel, haRow, haCount⟩
  rcases
    SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.exists_compatibleAllRowProductFineIndex_at_active_of_mem_support_mixedThreeRowParams
      (C := C) (P := P) (Q := Q)
      p q δ next hCardP hCardQ idx' hidx' row hu with
    ⟨b, hbLabel, hbRow, hbCount⟩
  exfalso
  exact
    hNoWitness
      ⟨a, b, haLabel, hbLabel,
        by
          calc
            a.1 = row := haRow
            _ = b.1 := hbRow.symm,
        haRow.symm, haCount.symm, hbRow.symm, hbCount.symm⟩

theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_mixedThreeRowParams
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal
      (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
      P Q (mixedThreeRowParams p q δ next) := by
  classical
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_of_degreeBlockOrthogonal_sameDegreeResidual
      (G := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
      (P := P) (Q := Q) (θ := mixedThreeRowParams p q δ next)
      (by
        intro idx idx' hdeg row row'
        have hActive :
            row.1.2 ∈
              (mixedThreeRowParams p q δ next).activeCounts
                idx.1 idx.2.1 row.1.1 :=
          (SectorParams.mem_activeIndexFinset
            (θ := mixedThreeRowParams p q δ next)
            (ell := idx.1) (m := idx.2.1)
            (i := row.1.1) (s := row.1.2)).mp row.2
        have hActive' :
            row'.1.2 ∈
              (mixedThreeRowParams p q δ next).activeCounts
                idx'.1 idx'.2.1 row'.1.1 :=
          (SectorParams.mem_activeIndexFinset
            (θ := mixedThreeRowParams p q δ next)
            (ell := idx'.1) (m := idx'.2.1)
            (i := row'.1.1) (s := row'.1.2)).mp row'.2
        exact
          SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_active_degree_ne_mixedThreeRowParams
            (B := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toDegreeBlockBasisData C)
            P Q p q δ next
            idx.2.2.1 idx'.2.2.1 idx.2.2.2 idx'.2.2.2
            row.1.1 row'.1.1 row.1.2 row'.1.2
            hp hCardP hCardQ hnext hActive hActive' hdeg)
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal_of_sameRowResidual_mixedThreeRowParams
        (G := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
        (P := P) (Q := Q)
        p q δ next hp hCardP hCardQ hnext
        (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineSameDegreeSameRowResidualActiveBlockOrthogonal_mixedThreeRowParams
          (C := C) (P := P) (Q := Q)
          p q δ next hCardP hCardQ))

/-- On scalar/count-dependent functions, conditioning on the row-fiber in the
mixed-offset signed allocation model is exactly the mixed count-chain
conditional projection. -/
theorem finiteCondExp_compatibleRowSigmaKey_countSimplexDependent_eq_mixedCountConditionalProjection
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (G : CountSimplex3 q → Rat)
    (i : Fin 3)
    (x : CompatibleSignedAllocationState P Q
      (mixedThreeRowParams p q δ next)) :
    finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (fun y : CompatibleSignedAllocationState P Q
            (mixedThreeRowParams p q δ next) =>
          G (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1)) x =
      mixedCountConditionalProjection p q δ next hnext i G
        (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1) := by
  classical
  let θ := mixedThreeRowParams p q δ next
  let fiber := fiberFinset
    (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
    (compatibleRowSigmaKey (P := P) (Q := Q) θ i x)
  let choices :=
    mixedNextCompletionChoices (P := P) (Q := Q) p q δ next x i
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
          F (mixedNextChoiceState
            (P := P) (Q := Q) p q δ next x i
            hp hCardP hCardQ (hnext i) c) := by
    calc
      (∑ y ∈ fiber, F y)
          = ∑ y ∈ fiber.attach, F y.1 := by
            exact (Finset.sum_attach fiber F).symm
      _ =
        ∑ c ∈ choices.attach,
          F (mixedNextChoiceState
            (P := P) (Q := Q) p q δ next x i
            hp hCardP hCardQ (hnext i) c) := by
          simpa [θ, fiber, choices, F] using
            (mixedNextChoices_attach_sum_eq_fiber_attach_sum_function
              (P := P) (Q := Q) p q δ next x i
              hp hCardP hCardQ (hnext i) F).symm
  have hChoicesToValue :
      (∑ c ∈ choices.attach,
          F (mixedNextChoiceState
            (P := P) (Q := Q) p q δ next x i
            hp hCardP hCardQ (hnext i) c)) =
        ∑ c ∈ choices, H c.1 := by
    calc
      (∑ c ∈ choices.attach,
          F (mixedNextChoiceState
            (P := P) (Q := Q) p q δ next x i
            hp hCardP hCardQ (hnext i) c))
          = ∑ c ∈ choices.attach, H c.1.1 := by
            apply Finset.sum_congr rfl
            intro c _hc
            have hc :=
              (mem_mixedNextCompletionChoices
                (P := P) (Q := Q) p q δ next x i c.1).mp c.2
            have hle : c.1.1 ≤ q - x.1.rowBCount i :=
              Nat.le_of_lt_succ (Finset.mem_range.mp hc.1)
            unfold F H
            rw [signedCountSimplexOfCard_mixedNextChoiceState
              (P := P) (Q := Q) p q δ next x i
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
          ((Nat.choose ((x.1.rowA i)ᶜ.card) (mixedLinearA p δ (next i) s) *
            Nat.choose ((x.1.rowB i)ᶜ.card) s : Nat) : Rat) * H s := by
    simpa [choices] using
      mixedNextCompletionChoices_sum_by_count
        (P := P) (Q := Q) p q δ next x i H
  have hFiberCard :
      ((fiber.card : Nat) : Rat) =
        (mixedThreeRowParams p q δ next).normalizer i (x.1.rowBCount i) := by
    simpa [θ, fiber] using
      mixedNextFiber_card_eq_normalizer
        (P := P) (Q := Q) p q δ next x i
        hp hCardP hCardQ (hnext i)
  have hAi :
      (x.1.rowA i).card = mixedLinearA p δ i (x.1.rowBCount i) := by
    simpa [rowCompatible, mixedThreeRowParams] using x.2 i
  have hAcompl :
      ((x.1.rowA i)ᶜ).card =
        p - mixedLinearA p δ i (x.1.rowBCount i) := by
    rw [Finset.card_compl, hCardP, hAi]
  have hBcompl :
      ((x.1.rowB i)ᶜ).card = q - x.1.rowBCount i := by
    rw [Finset.card_compl, hCardQ]
    rfl
  unfold finiteCondExp finsetAverage
  change
    (∑ y ∈ fiber, F y) / (fiber.card : Rat) =
      mixedCountConditionalProjection p q δ next hnext i G
        (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1)
  rw [hFiberToChoices, hChoicesToValue, hChoiceGrouped, hFiberCard]
  have hWeighted :
      (∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
          ((Nat.choose ((x.1.rowA i)ᶜ.card) (mixedLinearA p δ (next i) s) *
            Nat.choose ((x.1.rowB i)ᶜ.card) s : Nat) : Rat) * H s) /
          (mixedThreeRowParams p q δ next).normalizer i (x.1.rowBCount i) =
        ∑ s ∈ Finset.range (q - x.1.rowBCount i + 1),
          mixedCompletionWeight p q δ next i (x.1.rowBCount i) s * H s := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    simp [mixedCompletionWeight, mixedThreeRowParams, hAcompl, hBcompl,
      Nat.cast_mul]
    ring
  rw [hWeighted]
  unfold mixedCountConditionalProjection
  simp only [countCoord_signedCountSimplexOfCard]
  rw [← Fin.sum_univ_eq_sum_range (fun s =>
    mixedCompletionWeight p q δ next i (x.1.rowBCount i) s * H s)]
  apply Finset.sum_congr rfl
  intro s hs
  have hle : s.1 ≤ q - x.1.rowBCount i :=
    Nat.le_of_lt_succ s.2
  unfold H
  rw [dif_pos hle]
  have hStateEq :
      countSimplex3WithFrozenTarget
          (N := q) i (next i) (x.1.rowBCount i) s.1
          hSourceLe (hnext i) hle =
        linearCountFiberState q next hnext i
          (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1) s := by
    unfold linearCountFiberState
    apply Subtype.ext
    funext r
    apply Fin.ext
    simp [countCoord_signedCountSimplexOfCard]
  rw [hStateEq]

theorem compatibleSignedThreeProjectionAverageLinear_countSimplexDependent_eq_mixedCountHeatBathOperator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (G : CountSimplex3 q → Rat)
    (x : CompatibleSignedAllocationState P Q
      (mixedThreeRowParams p q δ next)) :
    compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        (fun y : CompatibleSignedAllocationState P Q
            (mixedThreeRowParams p q δ next) =>
          G (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1)) x =
      mixedCountHeatBathOperator p q δ next hnext G
        (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1) := by
  change
    (∑ i : Fin 3,
      finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) i)
        (fun y : CompatibleSignedAllocationState P Q
            (mixedThreeRowParams p q δ next) =>
          G (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1)) x) / 3 =
      mixedCountHeatBathOperator p q δ next hnext G
        (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1)
  unfold mixedCountHeatBathOperator
  apply congrArg (fun z : Rat => z / 3)
  apply Finset.sum_congr rfl
  intro i _
  exact
    finiteCondExp_compatibleRowSigmaKey_countSimplexDependent_eq_mixedCountConditionalProjection
      (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext G i x

theorem compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_mixedCountHeatBathOperatorReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (G : CountSimplex3 q → ℝ)
    (x : CompatibleSignedAllocationState P Q
      (mixedThreeRowParams p q δ next)) :
    ratLinearMapRealExtension
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next))
        (fun y : CompatibleSignedAllocationState P Q
            (mixedThreeRowParams p q δ next) =>
          G (compatibleSignedCountKey
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
            q hCardQ y)) x =
      mixedCountHeatBathOperatorReal p q δ next hnext G
        (compatibleSignedCountKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
          q hCardQ x) := by
  classical
  let θ := mixedThreeRowParams p q δ next
  let key : CompatibleSignedAllocationState P Q θ → CountSimplex3 q :=
    compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ
  let S := mixedCountHeatBathOperatorLinear p q δ next hnext
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  have hRat :
      ∀ F : CountSimplex3 q → Rat,
        T (pullbackLinearRat key F) =
          pullbackLinearRat key (S F) := by
    intro F
    funext y
    dsimp [T, S, key, pullbackLinearRat]
    rw [mixedCountHeatBathOperatorLinear_apply]
    exact
      compatibleSignedThreeProjectionAverageLinear_countSimplexDependent_eq_mixedCountHeatBathOperator
        (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext F y
  have hReal :=
    ratLinearMapRealExtension_intertwines_pullback
      (key := key) S T hRat G
  exact congrFun hReal x

end SignedAllocationState
end KTV.Johnson
