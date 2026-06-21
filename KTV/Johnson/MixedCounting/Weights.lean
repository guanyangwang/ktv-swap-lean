import KTV.Johnson.MixedSigned

open scoped BigOperators

namespace KTV.Johnson
namespace SignedAllocationState

open SectorParams

universe uSlice

variable {P Q : Type*}

/-- A signed allocation obtained by first assigning row `0` subsets and then
row `1` subsets; row `2` gets the remaining elements. -/
noncomputable def twoStageSignedAllocationState
    [DecidableEq P] [DecidableEq Q]
    (A0 A1 : Finset P) (B0 B1 : Finset Q) :
    SignedAllocationState P Q where
  plusOwner p := if p ∈ A0 then (0 : Fin 3) else if p ∈ A1 then (1 : Fin 3) else 2
  minusOwner q := if q ∈ B0 then (0 : Fin 3) else if q ∈ B1 then (1 : Fin 3) else 2

theorem twoStageSignedAllocationState_rowA_zero
    [Fintype P] [DecidableEq P] [DecidableEq Q]
    (A0 A1 : Finset P) (B0 B1 : Finset Q) :
    (twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1).rowA 0 = A0 := by
  ext p
  by_cases hp0 : p ∈ A0
  · simp [twoStageSignedAllocationState, rowA, hp0]
  · by_cases hp1 : p ∈ A1 <;> simp [twoStageSignedAllocationState, rowA, hp0, hp1]

theorem twoStageSignedAllocationState_rowB_zero
    [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (A0 A1 : Finset P) (B0 B1 : Finset Q) :
    (twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1).rowB 0 = B0 := by
  ext q
  by_cases hq0 : q ∈ B0
  · simp [twoStageSignedAllocationState, rowB, hq0]
  · by_cases hq1 : q ∈ B1 <;> simp [twoStageSignedAllocationState, rowB, hq0, hq1]

theorem twoStageSignedAllocationState_rowA_one
    [Fintype P] [DecidableEq P] [DecidableEq Q]
    {A0 A1 : Finset P} (B0 B1 : Finset Q)
    (hA1 : A1 ⊆ A0ᶜ) :
    (twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1).rowA 1 = A1 := by
  ext p
  by_cases hp0 : p ∈ A0
  · have hp1 : p ∉ A1 := by
      intro hp1
      exact (Finset.mem_compl.mp (hA1 hp1)) hp0
    simp [twoStageSignedAllocationState, rowA, hp0, hp1]
  · by_cases hp1 : p ∈ A1 <;> simp [twoStageSignedAllocationState, rowA, hp0, hp1]

theorem twoStageSignedAllocationState_rowB_one
    [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (A0 A1 : Finset P) {B0 B1 : Finset Q}
    (hB1 : B1 ⊆ B0ᶜ) :
    (twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1).rowB 1 = B1 := by
  ext q
  by_cases hq0 : q ∈ B0
  · have hq1 : q ∉ B1 := by
      intro hq1
      exact (Finset.mem_compl.mp (hB1 hq1)) hq0
    simp [twoStageSignedAllocationState, rowB, hq0, hq1]
  · by_cases hq1 : q ∈ B1 <;> simp [twoStageSignedAllocationState, rowB, hq0, hq1]

theorem twoStageSignedAllocationState_rowA_two
    [Fintype P] [DecidableEq P] [DecidableEq Q]
    (A0 A1 : Finset P) (B0 B1 : Finset Q) :
    (twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1).rowA 2 =
      (A0 ∪ A1)ᶜ := by
  ext p
  by_cases hp0 : p ∈ A0
  · simp [twoStageSignedAllocationState, rowA, hp0]
  · by_cases hp1 : p ∈ A1 <;> simp [twoStageSignedAllocationState, rowA, hp0, hp1]

theorem twoStageSignedAllocationState_rowB_two
    [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (A0 A1 : Finset P) (B0 B1 : Finset Q) :
    (twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1).rowB 2 =
      (B0 ∪ B1)ᶜ := by
  ext q
  by_cases hq0 : q ∈ B0
  · simp [twoStageSignedAllocationState, rowB, hq0]
  · by_cases hq1 : q ∈ B1 <;> simp [twoStageSignedAllocationState, rowB, hq0, hq1]

theorem twoStageSignedAllocationState_reconstruct
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (y : SignedAllocationState P Q) :
    twoStageSignedAllocationState
        (P := P) (Q := Q)
        (y.rowA (0 : Fin 3)) (y.rowA (1 : Fin 3))
        (y.rowB (0 : Fin 3)) (y.rowB (1 : Fin 3)) = y := by
  apply (signedAllocationStateEquivProd (P := P) (Q := Q)).injective
  apply Prod.ext
  · funext p
    change
      (if p ∈ y.rowA (0 : Fin 3) then (0 : Fin 3)
        else if p ∈ y.rowA (1 : Fin 3) then (1 : Fin 3) else 2) =
        y.plusOwner p
    rcases eq_frozen_or_left_or_right_of_remainingRows
        (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
        (r := y.plusOwner p) (by decide) (by decide) (by decide) with h | h | h
    · have hp0 : p ∈ y.rowA (0 : Fin 3) := by
        simpa [rowA] using h
      simp [hp0, h]
    · have hnot0 : y.plusOwner p ≠ (0 : Fin 3) := by
        rw [h]
        decide
      have hp0 : p ∉ y.rowA (0 : Fin 3) := by
        simpa [rowA] using hnot0
      have hp1 : p ∈ y.rowA (1 : Fin 3) := by
        simpa [rowA] using h
      simp [hp0, hp1, h]
    · have hnot0 : y.plusOwner p ≠ (0 : Fin 3) := by
        rw [h]
        decide
      have hnot1 : y.plusOwner p ≠ (1 : Fin 3) := by
        rw [h]
        decide
      have hp0 : p ∉ y.rowA (0 : Fin 3) := by
        simpa [rowA] using hnot0
      have hp1 : p ∉ y.rowA (1 : Fin 3) := by
        simpa [rowA] using hnot1
      simp [hp0, hp1, h]
  · funext q
    change
      (if q ∈ y.rowB (0 : Fin 3) then (0 : Fin 3)
        else if q ∈ y.rowB (1 : Fin 3) then (1 : Fin 3) else 2) =
        y.minusOwner q
    rcases eq_frozen_or_left_or_right_of_remainingRows
        (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
        (r := y.minusOwner q) (by decide) (by decide) (by decide) with h | h | h
    · have hq0 : q ∈ y.rowB (0 : Fin 3) := by
        simpa [rowB] using h
      simp [hq0, h]
    · have hnot0 : y.minusOwner q ≠ (0 : Fin 3) := by
        rw [h]
        decide
      have hq0 : q ∉ y.rowB (0 : Fin 3) := by
        simpa [rowB] using hnot0
      have hq1 : q ∈ y.rowB (1 : Fin 3) := by
        simpa [rowB] using h
      simp [hq0, hq1, h]
    · have hnot0 : y.minusOwner q ≠ (0 : Fin 3) := by
        rw [h]
        decide
      have hnot1 : y.minusOwner q ≠ (1 : Fin 3) := by
        rw [h]
        decide
      have hq0 : q ∉ y.rowB (0 : Fin 3) := by
        simpa [rowB] using hnot0
      have hq1 : q ∉ y.rowB (1 : Fin 3) := by
        simpa [rowB] using hnot1
      simp [hq0, hq1, h]

/-- Concrete choices for a full mixed signed-allocation count fiber. -/
noncomputable def mixedCountKeyFiberChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (δ : Fin 3 → Int) {q : Nat} (x : CountSimplex3 q) :
    Finset (Σ _ : Finset P × Finset Q, Finset P × Finset Q) :=
  (((Finset.univ : Finset P).powersetCard
      (mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x))).product
    ((Finset.univ : Finset Q).powersetCard
      (countCoord (0 : Fin 3) x))).sigma fun row0 =>
    (row0.1ᶜ.powersetCard
        (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x))).product
      (row0.2ᶜ.powersetCard (countCoord (1 : Fin 3) x))

theorem mem_mixedCountKeyFiberChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (δ : Fin 3 → Int) {q : Nat} (x : CountSimplex3 q)
    (c : Σ _ : Finset P × Finset Q, Finset P × Finset Q) :
    c ∈ mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x ↔
      c.1 ∈
          ((Finset.univ : Finset P).powersetCard
              (mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x))).product
            ((Finset.univ : Finset Q).powersetCard
              (countCoord (0 : Fin 3) x)) ∧
        c.2.1 ∈
            c.1.1ᶜ.powersetCard
              (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)) ∧
          c.2.2 ∈ c.1.2ᶜ.powersetCard (countCoord (1 : Fin 3) x) := by
  simp [mixedCountKeyFiberChoices]

theorem mixedCountKeyFiberChoices_card
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p : Nat) (δ : Fin 3 → Int) {q : Nat} (x : CountSimplex3 q) :
    (mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x).card =
      Nat.choose (Fintype.card P)
          (mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x)) *
        Nat.choose (Fintype.card Q) (countCoord (0 : Fin 3) x) *
          Nat.choose
            (Fintype.card P -
              mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x))
            (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)) *
            Nat.choose
              (Fintype.card Q - countCoord (0 : Fin 3) x)
              (countCoord (1 : Fin 3) x) := by
  classical
  let a0 := mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x)
  let b0 := countCoord (0 : Fin 3) x
  let a1 := mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)
  let b1 := countCoord (1 : Fin 3) x
  let S : Finset (Finset P × Finset Q) :=
    ((Finset.univ : Finset P).powersetCard a0).product
      ((Finset.univ : Finset Q).powersetCard b0)
  have hCardS :
      S.card = Nat.choose (Fintype.card P) a0 *
        Nat.choose (Fintype.card Q) b0 := by
    simp [S, Finset.card_product, Finset.card_powersetCard]
  have hCard :
      (mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x).card =
        ∑ row0 ∈ S,
          Nat.choose (Fintype.card P - row0.1.card) a1 *
            Nat.choose (Fintype.card Q - row0.2.card) b1 := by
    simp [mixedCountKeyFiberChoices, S, a0, b0, a1, b1,
      Finset.card_product, Finset.card_powersetCard, Finset.card_compl]
  calc
    (mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x).card =
        ∑ row0 ∈ S,
          Nat.choose (Fintype.card P - row0.1.card) a1 *
            Nat.choose (Fintype.card Q - row0.2.card) b1 := hCard
    _ =
        ∑ _row0 ∈ S,
          Nat.choose (Fintype.card P - a0) a1 *
            Nat.choose (Fintype.card Q - b0) b1 := by
          apply Finset.sum_congr rfl
          intro row0 hrow0
          have hrow0' :
              row0 ∈
                ((Finset.univ : Finset P).powersetCard a0).product
                  ((Finset.univ : Finset Q).powersetCard b0) := by
            simpa [S] using hrow0
          have hAcard : row0.1.card = a0 :=
            (Finset.mem_powersetCard.mp (Finset.mem_product.mp hrow0').1).2
          have hBcard : row0.2.card = b0 :=
            (Finset.mem_powersetCard.mp (Finset.mem_product.mp hrow0').2).2
          simp [hAcard, hBcard]
    _ =
        S.card *
          (Nat.choose (Fintype.card P - a0) a1 *
            Nat.choose (Fintype.card Q - b0) b1) := by
          simp
    _ =
        Nat.choose (Fintype.card P) a0 *
          Nat.choose (Fintype.card Q) b0 *
            Nat.choose (Fintype.card P - a0) a1 *
              Nat.choose (Fintype.card Q - b0) b1 := by
          rw [hCardS]
          ring
    _ =
        Nat.choose (Fintype.card P)
            (mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x)) *
          Nat.choose (Fintype.card Q) (countCoord (0 : Fin 3) x) *
            Nat.choose
              (Fintype.card P -
                mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x))
              (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)) *
            Nat.choose
              (Fintype.card Q - countCoord (0 : Fin 3) x)
              (countCoord (1 : Fin 3) x) := by
          simp [a0, b0, a1, b1]

theorem mixedCountKeyFiberChoices_card_eq_factorial_of_feasible
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hFeas : ∀ i : Fin 3, mixedFeasible p q δ i (countCoord i x)) :
    ((mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x).card : Rat) =
      ((Nat.factorial p : Rat) /
          ((Nat.factorial
              (mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x)) : Rat) *
            (Nat.factorial
              (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)) : Rat) *
            (Nat.factorial
              (mixedLinearA p δ (2 : Fin 3) (countCoord (2 : Fin 3) x)) : Rat))) *
        ((Nat.factorial q : Rat) /
          ((Nat.factorial (countCoord (0 : Fin 3) x) : Rat) *
            (Nat.factorial (countCoord (1 : Fin 3) x) : Rat) *
            (Nat.factorial (countCoord (2 : Fin 3) x) : Rat))) := by
  classical
  let b0 := countCoord (0 : Fin 3) x
  let b1 := countCoord (1 : Fin 3) x
  let b2 := countCoord (2 : Fin 3) x
  let a0 := mixedLinearA p δ (0 : Fin 3) b0
  let a1 := mixedLinearA p δ (1 : Fin 3) b1
  let a2 := mixedLinearA p δ (2 : Fin 3) b2
  have hQtotal : q = b0 + b1 + b2 := by
    have hx := countCoord_zero_add_one_add_two (N := q) x
    simpa [b0, b1, b2] using hx.symm
  have hA0Int : (a0 : Int) = (b0 : Int) + δ (0 : Fin 3) := by
    simpa [a0, b0, mixedAInt] using
      (mixedLinearA_cast_eq_of_mixedFeasible
        (p := p) (q := q) (δ := δ) (i := (0 : Fin 3)) (s := b0)
        (hFeas (0 : Fin 3)))
  have hA1Int : (a1 : Int) = (b1 : Int) + δ (1 : Fin 3) := by
    simpa [a1, b1, mixedAInt] using
      (mixedLinearA_cast_eq_of_mixedFeasible
        (p := p) (q := q) (δ := δ) (i := (1 : Fin 3)) (s := b1)
        (hFeas (1 : Fin 3)))
  have hA2Int : (a2 : Int) = (b2 : Int) + δ (2 : Fin 3) := by
    simpa [a2, b2, mixedAInt] using
      (mixedLinearA_cast_eq_of_mixedFeasible
        (p := p) (q := q) (δ := δ) (i := (2 : Fin 3)) (s := b2)
        (hFeas (2 : Fin 3)))
  have hPtotal : p = a0 + a1 + a2 := by
    apply Int.ofNat.inj
    have hPsum : (p : Int) = (a0 : Int) + (a1 : Int) + (a2 : Int) := by
      have hQtotalInt : (q : Int) = (b0 : Int) + b1 + b2 := by
        exact_mod_cast hQtotal
      unfold fin3IntTotal at hp
      omega
    simpa [Nat.cast_add] using hPsum
  have hPstage :
      ((Nat.choose p a0 * Nat.choose (p - a0) a1 : Nat) : Rat) =
        (Nat.factorial p : Rat) /
          ((Nat.factorial a0 : Rat) * (Nat.factorial a1 : Rat) *
            (Nat.factorial a2 : Rat)) :=
    choose_two_stage_cast_eq_factorial_div hPtotal
  have hQstage :
      ((Nat.choose q b0 * Nat.choose (q - b0) b1 : Nat) : Rat) =
        (Nat.factorial q : Rat) /
          ((Nat.factorial b0 : Rat) * (Nat.factorial b1 : Rat) *
            (Nat.factorial b2 : Rat)) :=
    choose_two_stage_cast_eq_factorial_div hQtotal
  have hCard :=
    mixedCountKeyFiberChoices_card
      (P := P) (Q := Q) p δ x
  have hCardRat :
      ((mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x).card : Rat) =
        ((Nat.choose p a0 * Nat.choose (p - a0) a1 : Nat) : Rat) *
          ((Nat.choose q b0 * Nat.choose (q - b0) b1 : Nat) : Rat) := by
    rw [hCard]
    simp [hCardP, hCardQ, a0, a1, b0, b1, Nat.cast_mul]
    ring
  rw [hCardRat, hPstage, hQstage]

def mixedCountSimplexFeasible
    (p q : Nat) (δ : Fin 3 → Int) (x : CountSimplex3 q) : Prop :=
  ∀ i : Fin 3, mixedFeasible p q δ i (countCoord i x)

abbrev MixedFeasibleCountState
    (p q : Nat) (δ : Fin 3 → Int) :=
  {x : CountSimplex3 q // mixedCountSimplexFeasible p q δ x}

theorem mixedFeasible_of_le_of_le
    {p q : Nat} {δ : Fin 3 → Int} {i : Fin 3} {a b r : Nat}
    (ha : mixedFeasible p q δ i a)
    (hb : mixedFeasible p q δ i b)
    (har : a ≤ r) (hrb : r ≤ b) :
    mixedFeasible p q δ i r := by
  rcases ha with ⟨haq, ha0, hap⟩
  rcases hb with ⟨hbq, hb0, hbp⟩
  refine ⟨by omega, ?_, ?_⟩
  · unfold mixedAInt at *
    omega
  · unfold mixedAInt at *
    omega

theorem mixedFeasible_of_ge_of_ge
    {p q : Nat} {δ : Fin 3 → Int} {i : Fin 3} {a b r : Nat}
    (ha : mixedFeasible p q δ i a)
    (hb : mixedFeasible p q δ i b)
    (hbr : b ≤ r) (hra : r ≤ a) :
    mixedFeasible p q δ i r :=
  mixedFeasible_of_le_of_le hb ha hbr hra

noncomputable instance instFintypeMixedFeasibleCountState
    (p q : Nat) (δ : Fin 3 → Int) :
    Fintype (MixedFeasibleCountState p q δ) := by
  classical
  infer_instance

theorem mixedCountKeyFiberChoices_card_pos_of_feasible
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hFeas : mixedCountSimplexFeasible p q δ x) :
    0 < (mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x).card := by
  classical
  have hEq :=
    mixedCountKeyFiberChoices_card_eq_factorial_of_feasible
      (P := P) (Q := Q) p q δ x hp hCardP hCardQ hFeas
  have hRatPos :
      (0 : Rat) <
        ((mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x).card : Rat) := by
    rw [hEq]
    apply mul_pos
    · apply div_pos
      · exact_mod_cast Nat.factorial_pos p
      · apply mul_pos
        · apply mul_pos <;> exact_mod_cast Nat.factorial_pos _
        · exact_mod_cast Nat.factorial_pos _
    · apply div_pos
      · exact_mod_cast Nat.factorial_pos q
      · apply mul_pos
        · apply mul_pos <;> exact_mod_cast Nat.factorial_pos _
        · exact_mod_cast Nat.factorial_pos _
  exact_mod_cast hRatPos

theorem mixedCountSimplexFeasible_of_mem_countKey_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    {y : CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next)}
    (hy : y ∈ fiberFinset
      (compatibleSignedCountKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
      x) :
    mixedCountSimplexFeasible p q δ x := by
  classical
  intro i
  have hkey :
      compatibleSignedCountKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ
          y =
        x :=
    (mem_fiberFinset
      (key := compatibleSignedCountKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
      (b := x) (x := y)).mp hy
  have hBcard :
      y.1.rowBCount i = countCoord i x := by
    have hcoord := congrArg (countCoord i) hkey
    simpa [compatibleSignedCountKey, countCoord_signedCountSimplexOfCard,
      rowBCount] using hcoord
  have hAcard :
      (y.1.rowA i).card =
        mixedLinearA p δ i (countCoord i x) := by
    have hcompat := y.2 i
    have hcompat' :
        (y.1.rowA i).card =
          mixedLinearA p δ i (y.1.rowBCount i) := by
      simpa [rowCompatible, mixedThreeRowParams] using hcompat
    simpa [hBcard] using hcompat'
  have hAle :
      mixedLinearA p δ i (countCoord i x) ≤ p := by
    rw [← hAcard]
    simpa [hCardP] using Finset.card_le_univ (y.1.rowA i)
  have hBounds :
      0 ≤ mixedAInt δ i (countCoord i x) ∧
        mixedAInt δ i (countCoord i x) ≤ (p : Int) :=
    (mixedLinearA_le_p_iff
      (p := p) (δ := δ) (i := i) (s := countCoord i x)).mp hAle
  exact ⟨countCoord_le_total i x, hBounds.1, hBounds.2⟩

theorem mixedCountSimplexFeasible_of_countKey_fiber_card_pos
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hpos :
      0 <
        (fiberFinset
          (compatibleSignedCountKey
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
          x).card) :
    mixedCountSimplexFeasible p q δ x := by
  classical
  rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
  exact
    mixedCountSimplexFeasible_of_mem_countKey_fiber
      (P := P) (Q := Q) p q δ next x hCardP hCardQ hy

noncomputable def mixedCountKeyChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (c : {c // c ∈ mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x}) :
    CompatibleSignedAllocationState P Q (mixedThreeRowParams p q δ next) := by
  classical
  let A0 : Finset P := c.1.1.1
  let B0 : Finset Q := c.1.1.2
  let A1 : Finset P := c.1.2.1
  let B1 : Finset Q := c.1.2.2
  let y : SignedAllocationState P Q :=
    twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1
  have hc :=
    (mem_mixedCountKeyFiberChoices
      (P := P) (Q := Q) p δ x c.1).mp c.2
  have hA0mem :
      A0 ∈ (Finset.univ : Finset P).powersetCard
        (mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x)) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).1
  have hB0mem :
      B0 ∈ (Finset.univ : Finset Q).powersetCard
        (countCoord (0 : Fin 3) x) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).2
  have hA1mem :
      A1 ∈ A0ᶜ.powersetCard
        (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)) := by
    simpa [A0, A1] using hc.2.1
  have hB1mem :
      B1 ∈ B0ᶜ.powersetCard (countCoord (1 : Fin 3) x) := by
    simpa [B0, B1] using hc.2.2
  have hA0card : A0.card =
      mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x) :=
    (Finset.mem_powersetCard.mp hA0mem).2
  have hB0card : B0.card = countCoord (0 : Fin 3) x :=
    (Finset.mem_powersetCard.mp hB0mem).2
  have hA1sub : A1 ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hA1mem).1
  have hB1sub : B1 ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hB1mem).1
  have hA1card : A1.card =
      mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x) :=
    (Finset.mem_powersetCard.mp hA1mem).2
  have hB1card : B1.card = countCoord (1 : Fin 3) x :=
    (Finset.mem_powersetCard.mp hB1mem).2
  have hCompat0 :
      rowCompatible y (mixedThreeRowParams p q δ next) (0 : Fin 3) := by
    unfold rowCompatible
    dsimp [y]
    rw [twoStageSignedAllocationState_rowA_zero
      (P := P) (Q := Q) A0 A1 B0 B1]
    rw [rowBCount, twoStageSignedAllocationState_rowB_zero
      (P := P) (Q := Q) A0 A1 B0 B1]
    simp [mixedThreeRowParams, hA0card, hB0card]
  have hCompat1 :
      rowCompatible y (mixedThreeRowParams p q δ next) (1 : Fin 3) := by
    unfold rowCompatible
    dsimp [y]
    rw [twoStageSignedAllocationState_rowA_one
      (P := P) (Q := Q) (B0 := B0) (B1 := B1) hA1sub]
    rw [rowBCount, twoStageSignedAllocationState_rowB_one
      (P := P) (Q := Q) (A0 := A0) (A1 := A1) hB1sub]
    simp [mixedThreeRowParams, hA1card, hB1card]
  have hCompat2 :
      rowCompatible y (mixedThreeRowParams p q δ next) (2 : Fin 3) := by
    unfold rowCompatible
    dsimp [y]
    rw [twoStageSignedAllocationState_rowA_two
      (P := P) (Q := Q) A0 A1 B0 B1]
    rw [rowBCount, twoStageSignedAllocationState_rowB_two
      (P := P) (Q := Q) A0 A1 B0 B1]
    have hAUnionDisjoint : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro a ha0 ha1
      exact (Finset.mem_compl.mp (hA1sub ha1)) ha0
    have hBUnionDisjoint : Disjoint B0 B1 := by
      rw [Finset.disjoint_left]
      intro b hb0 hb1
      exact (Finset.mem_compl.mp (hB1sub hb1)) hb0
    have hAUnionCard : (A0 ∪ A1).card = A0.card + A1.card := by
      exact Finset.card_union_of_disjoint hAUnionDisjoint
    have hBUnionCard : (B0 ∪ B1).card = B0.card + B1.card := by
      exact Finset.card_union_of_disjoint hBUnionDisjoint
    have hAUnionLe : (A0 ∪ A1).card ≤ p := by
      simpa [hCardP] using Finset.card_le_univ (A0 ∪ A1)
    have hB2card :
        ((B0 ∪ B1)ᶜ).card =
          countCoord (2 : Fin 3) x := by
      rw [Finset.card_compl, hCardQ, hBUnionCard, hB0card, hB1card]
      have hxTotal := countCoord_zero_add_one_add_two (N := q) x
      omega
    have hxTotal := countCoord_zero_add_one_add_two (N := q) x
    have hA0le : mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x) ≤ p := by
      rw [← hA0card]
      simpa [hCardP] using Finset.card_le_univ A0
    have hA1leRem :
        mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x) ≤
          p - mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x) := by
      have hA1leCompl : A1.card ≤ A0ᶜ.card := Finset.card_mono hA1sub
      rw [Finset.card_compl, hCardP, hA0card] at hA1leCompl
      simpa [hA1card] using hA1leCompl
    have hFeas0 :
        mixedFeasible p q δ (0 : Fin 3) (countCoord (0 : Fin 3) x) := by
      refine ⟨?_, ?_⟩
      · exact countCoord_le_total (0 : Fin 3) x
      · exact (mixedLinearA_le_p_iff
          (p := p) (δ := δ) (i := (0 : Fin 3))
          (s := countCoord (0 : Fin 3) x)).mp hA0le
    have hA1leP :
        mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x) ≤ p :=
      Nat.le_trans hA1leRem (Nat.sub_le p _)
    have hFeas1 :
        mixedFeasible p q δ (1 : Fin 3) (countCoord (1 : Fin 3) x) := by
      refine ⟨?_, ?_⟩
      · exact countCoord_le_total (1 : Fin 3) x
      · exact (mixedLinearA_le_p_iff
          (p := p) (δ := δ) (i := (1 : Fin 3))
          (s := countCoord (1 : Fin 3) x)).mp hA1leP
    have hA0cast := mixedLinearA_cast_eq_of_mixedFeasible
      (p := p) (q := q) (δ := δ) (i := (0 : Fin 3))
      (s := countCoord (0 : Fin 3) x) hFeas0
    have hA1cast := mixedLinearA_cast_eq_of_mixedFeasible
      (p := p) (q := q) (δ := δ) (i := (1 : Fin 3))
      (s := countCoord (1 : Fin 3) x) hFeas1
    have hA0cardInt :
        (A0.card : Int) =
          mixedAInt δ (0 : Fin 3) (countCoord (0 : Fin 3) x) := by
      rw [hA0card, hA0cast]
    have hA1cardInt :
        (A1.card : Int) =
          mixedAInt δ (1 : Fin 3) (countCoord (1 : Fin 3) x) := by
      rw [hA1card, hA1cast]
    have hA2Int :
        (((A0 ∪ A1)ᶜ).card : Int) =
          mixedAInt δ (2 : Fin 3) (countCoord (2 : Fin 3) x) := by
      have hA2calc :
          (((A0 ∪ A1)ᶜ).card : Int) =
            (p : Int) - (A0.card : Int) - (A1.card : Int) := by
        rw [Finset.card_compl, hCardP, hAUnionCard]
        omega
      have hx : (countCoord (0 : Fin 3) x : Int) +
          (countCoord (1 : Fin 3) x : Int) +
          (countCoord (2 : Fin 3) x : Int) = (q : Int) := by
        exact_mod_cast hxTotal
      calc
        (((A0 ∪ A1)ᶜ).card : Int) =
            (p : Int) - (A0.card : Int) - (A1.card : Int) := hA2calc
        _ =
            (q : Int) + fin3IntTotal δ -
              mixedAInt δ (0 : Fin 3) (countCoord (0 : Fin 3) x) -
              mixedAInt δ (1 : Fin 3) (countCoord (1 : Fin 3) x) := by
              rw [hp, hA0cardInt, hA1cardInt]
        _ =
            mixedAInt δ (2 : Fin 3) (countCoord (2 : Fin 3) x) := by
              rw [fin3IntTotal]
              unfold mixedAInt
              omega
    have hA2nonneg :
        0 ≤ mixedAInt δ (2 : Fin 3) (countCoord (2 : Fin 3) x) := by
      rw [← hA2Int]
      exact_mod_cast Nat.zero_le ((A0 ∪ A1)ᶜ).card
    have hA2eq :
        ((A0 ∪ A1)ᶜ).card =
          mixedLinearA p δ (2 : Fin 3) (countCoord (2 : Fin 3) x) := by
      rw [mixedLinearA_eq_of_nonneg
        (p := p) (δ := δ) (i := (2 : Fin 3))
        (s := countCoord (2 : Fin 3) x) hA2nonneg]
      apply Int.ofNat.inj
      change
        (((A0 ∪ A1)ᶜ).card : Int) =
          ((Int.toNat (mixedAInt δ (2 : Fin 3) (countCoord (2 : Fin 3) x)) : Nat) : Int)
      rw [Int.toNat_of_nonneg hA2nonneg]
      exact hA2Int
    rw [hB2card]
    simpa [mixedThreeRowParams] using hA2eq
  refine ⟨y, ?_⟩
  intro i
  fin_cases i
  · simpa using hCompat0
  · simpa using hCompat1
  · simpa using hCompat2

theorem mixedCountKeyChoiceState_mem_countKey_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (c : {c // c ∈ mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x}) :
    mixedCountKeyChoiceState
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c ∈
      fiberFinset
        (compatibleSignedCountKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
        x := by
  classical
  let A0 : Finset P := c.1.1.1
  let B0 : Finset Q := c.1.1.2
  let A1 : Finset P := c.1.2.1
  let B1 : Finset Q := c.1.2.2
  have hc :=
    (mem_mixedCountKeyFiberChoices
      (P := P) (Q := Q) p δ x c.1).mp c.2
  have hB0mem :
      B0 ∈ (Finset.univ : Finset Q).powersetCard
        (countCoord (0 : Fin 3) x) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).2
  have hB1mem :
      B1 ∈ B0ᶜ.powersetCard (countCoord (1 : Fin 3) x) := by
    simpa [B0, B1] using hc.2.2
  have hB1sub : B1 ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hB1mem).1
  have hB0card : B0.card = countCoord (0 : Fin 3) x :=
    (Finset.mem_powersetCard.mp hB0mem).2
  have hB1card : B1.card = countCoord (1 : Fin 3) x :=
    (Finset.mem_powersetCard.mp hB1mem).2
  have hBUnionDisjoint : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro b hb0 hb1
    exact (Finset.mem_compl.mp (hB1sub hb1)) hb0
  have hBUnionCard : (B0 ∪ B1).card = B0.card + B1.card := by
    exact Finset.card_union_of_disjoint hBUnionDisjoint
  have hB2card :
      ((B0 ∪ B1)ᶜ).card =
        countCoord (2 : Fin 3) x := by
    rw [Finset.card_compl, hCardQ, hBUnionCard, hB0card, hB1card]
    have hxTotal := countCoord_zero_add_one_add_two (N := q) x
    omega
  have hy0 :
      (mixedCountKeyChoiceState
          (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1.rowBCount
          (0 : Fin 3) =
        countCoord (0 : Fin 3) x := by
    dsimp [mixedCountKeyChoiceState]
    change
      (twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1).rowBCount
          (0 : Fin 3) =
        countCoord (0 : Fin 3) x
    rw [rowBCount, twoStageSignedAllocationState_rowB_zero
      (P := P) (Q := Q) A0 A1 B0 B1, hB0card]
  have hy1 :
      (mixedCountKeyChoiceState
          (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1.rowBCount
          (1 : Fin 3) =
        countCoord (1 : Fin 3) x := by
    dsimp [mixedCountKeyChoiceState]
    change
      (twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1).rowBCount
          (1 : Fin 3) =
        countCoord (1 : Fin 3) x
    rw [rowBCount, twoStageSignedAllocationState_rowB_one
      (P := P) (Q := Q) (A0 := A0) (A1 := A1) hB1sub, hB1card]
  have hy2 :
      (mixedCountKeyChoiceState
          (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1.rowBCount
          (2 : Fin 3) =
        countCoord (2 : Fin 3) x := by
    dsimp [mixedCountKeyChoiceState]
    change
      (twoStageSignedAllocationState (P := P) (Q := Q) A0 A1 B0 B1).rowBCount
          (2 : Fin 3) =
        countCoord (2 : Fin 3) x
    rw [rowBCount, twoStageSignedAllocationState_rowB_two
      (P := P) (Q := Q) A0 A1 B0 B1, hB2card]
  rw [mem_fiberFinset]
  apply Subtype.ext
  funext i
  apply Fin.ext
  fin_cases i
  · change
      countCoord (0 : Fin 3)
          (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ
            (mixedCountKeyChoiceState
              (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1) =
        countCoord (0 : Fin 3) x
    simpa [countCoord_signedCountSimplexOfCard] using hy0
  · change
      countCoord (1 : Fin 3)
          (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ
            (mixedCountKeyChoiceState
              (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1) =
        countCoord (1 : Fin 3) x
    simpa [countCoord_signedCountSimplexOfCard] using hy1
  · change
      countCoord (2 : Fin 3)
          (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ
            (mixedCountKeyChoiceState
              (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1) =
        countCoord (2 : Fin 3) x
    simpa [countCoord_signedCountSimplexOfCard] using hy2

noncomputable def mixedCountKeyFiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hCardQ : Fintype.card Q = q)
    (y : {y // y ∈ fiberFinset
      (compatibleSignedCountKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
      x}) :
    {c // c ∈ mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x} := by
  classical
  let A0 : Finset P := y.1.1.rowA (0 : Fin 3)
  let B0 : Finset Q := y.1.1.rowB (0 : Fin 3)
  let A1 : Finset P := y.1.1.rowA (1 : Fin 3)
  let B1 : Finset Q := y.1.1.rowB (1 : Fin 3)
  have hkey :
      compatibleSignedCountKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ
          y.1 =
        x :=
    (mem_fiberFinset
      (key := compatibleSignedCountKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
      (b := x) (x := y.1)).mp y.2
  have hB0card : B0.card = countCoord (0 : Fin 3) x := by
    have hcoord := congrArg (countCoord (0 : Fin 3)) hkey
    simpa [compatibleSignedCountKey, countCoord_signedCountSimplexOfCard,
      B0, rowBCount] using hcoord
  have hB1card : B1.card = countCoord (1 : Fin 3) x := by
    have hcoord := congrArg (countCoord (1 : Fin 3)) hkey
    simpa [compatibleSignedCountKey, countCoord_signedCountSimplexOfCard,
      B1, rowBCount] using hcoord
  have hA0card : A0.card =
      mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x) := by
    have hcompat := y.1.2 (0 : Fin 3)
    have hcompat' :
        (y.1.1.rowA (0 : Fin 3)).card =
          mixedLinearA p δ (0 : Fin 3) (y.1.1.rowBCount (0 : Fin 3)) := by
      simpa [rowCompatible, mixedThreeRowParams] using hcompat
    simpa [A0, rowBCount, B0, hB0card] using hcompat'
  have hA1card : A1.card =
      mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x) := by
    have hcompat := y.1.2 (1 : Fin 3)
    have hcompat' :
        (y.1.1.rowA (1 : Fin 3)).card =
          mixedLinearA p δ (1 : Fin 3) (y.1.1.rowBCount (1 : Fin 3)) := by
      simpa [rowCompatible, mixedThreeRowParams] using hcompat
    simpa [A1, rowBCount, B1, hB1card] using hcompat'
  have hA0mem :
      A0 ∈ (Finset.univ : Finset P).powersetCard
        (mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A0, hA0card⟩
  have hB0mem :
      B0 ∈ (Finset.univ : Finset Q).powersetCard
        (countCoord (0 : Fin 3) x) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B0, hB0card⟩
  have hA1sub : A1 ⊆ A0ᶜ := by
    simpa [A0, A1] using
      rowA_subset_compl_of_ne
        (P := P) (Q := Q) y.1.1
        (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  have hB1sub : B1 ⊆ B0ᶜ := by
    simpa [B0, B1] using
      rowB_subset_compl_of_ne
        (P := P) (Q := Q) y.1.1
        (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  have hA1mem :
      A1 ∈ A0ᶜ.powersetCard
        (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)) :=
    Finset.mem_powersetCard.mpr ⟨hA1sub, hA1card⟩
  have hB1mem :
      B1 ∈ B0ᶜ.powersetCard (countCoord (1 : Fin 3) x) :=
    Finset.mem_powersetCard.mpr ⟨hB1sub, hB1card⟩
  refine ⟨⟨(A0, B0), (A1, B1)⟩, ?_⟩
  rw [mem_mixedCountKeyFiberChoices]
  exact ⟨Finset.mem_product.mpr ⟨hA0mem, hB0mem⟩, hA1mem, hB1mem⟩

theorem mixedCountKeyChoiceState_fiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (y : {y // y ∈ fiberFinset
      (compatibleSignedCountKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
      x}) :
    mixedCountKeyChoiceState
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ
        (mixedCountKeyFiberStateChoice
          (P := P) (Q := Q) p q δ next x hCardQ y) =
      y.1 := by
  apply Subtype.ext
  dsimp [mixedCountKeyChoiceState, mixedCountKeyFiberStateChoice]
  exact twoStageSignedAllocationState_reconstruct (P := P) (Q := Q) y.1.1

theorem mixedCountKeyFiberStateChoice_choiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (c : {c // c ∈ mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x}) :
    mixedCountKeyFiberStateChoice
        (P := P) (Q := Q) p q δ next x hCardQ
        ⟨mixedCountKeyChoiceState
            (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c,
          mixedCountKeyChoiceState_mem_countKey_fiber
            (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c⟩ =
      c := by
  classical
  let A0 : Finset P := c.1.1.1
  let B0 : Finset Q := c.1.1.2
  let A1 : Finset P := c.1.2.1
  let B1 : Finset Q := c.1.2.2
  have hc :=
    (mem_mixedCountKeyFiberChoices
      (P := P) (Q := Q) p δ x c.1).mp c.2
  have hA1mem :
      A1 ∈ A0ᶜ.powersetCard
        (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)) := by
    simpa [A0, A1] using hc.2.1
  have hB1mem :
      B1 ∈ B0ᶜ.powersetCard (countCoord (1 : Fin 3) x) := by
    simpa [B0, B1] using hc.2.2
  have hA1sub : A1 ⊆ A0ᶜ := (Finset.mem_powersetCard.mp hA1mem).1
  have hB1sub : B1 ⊆ B0ᶜ := (Finset.mem_powersetCard.mp hB1mem).1
  have hRowA0 :
      (mixedCountKeyChoiceState
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1.rowA
          (0 : Fin 3) = A0 := by
    dsimp [mixedCountKeyChoiceState]
    rw [twoStageSignedAllocationState_rowA_zero
      (P := P) (Q := Q) A0 A1 B0 B1]
  have hRowB0 :
      (mixedCountKeyChoiceState
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1.rowB
          (0 : Fin 3) = B0 := by
    dsimp [mixedCountKeyChoiceState]
    rw [twoStageSignedAllocationState_rowB_zero
      (P := P) (Q := Q) A0 A1 B0 B1]
  have hRowA1 :
      (mixedCountKeyChoiceState
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1.rowA
          (1 : Fin 3) = A1 := by
    dsimp [mixedCountKeyChoiceState]
    rw [twoStageSignedAllocationState_rowA_one
      (P := P) (Q := Q) (B0 := B0) (B1 := B1) hA1sub]
  have hRowB1 :
      (mixedCountKeyChoiceState
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ c).1.rowB
          (1 : Fin 3) = B1 := by
    dsimp [mixedCountKeyChoiceState]
    rw [twoStageSignedAllocationState_rowB_one
      (P := P) (Q := Q) (A0 := A0) (A1 := A1) hB1sub]
  apply Subtype.ext
  rw [Sigma.ext_iff]
  refine ⟨?_, ?_⟩
  · exact Prod.ext hRowA0 hRowB0
  · exact heq_of_eq (Prod.ext hRowA1 hRowB1)

theorem mixedCountKeyFiberChoices_card_eq_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    (mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x).card =
      (fiberFinset
        (compatibleSignedCountKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
        x).card := by
  classical
  let choices := mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x
  let fiber := fiberFinset
    (compatibleSignedCountKey
      (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
    x
  refine Finset.card_bij'
    (s := choices) (t := fiber)
    (i := fun c hc =>
      mixedCountKeyChoiceState
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ ⟨c, hc⟩)
    (j := fun y hy =>
      (mixedCountKeyFiberStateChoice
        (P := P) (Q := Q) p q δ next x hCardQ ⟨y, hy⟩).1)
    ?_ ?_ ?_ ?_
  · intro c hc
    exact mixedCountKeyChoiceState_mem_countKey_fiber
      (P := P) (Q := Q) p q δ next x hp hCardP hCardQ ⟨c, hc⟩
  · intro y hy
    exact (mixedCountKeyFiberStateChoice
      (P := P) (Q := Q) p q δ next x hCardQ ⟨y, hy⟩).2
  · intro c hc
    exact congrArg Subtype.val
      (mixedCountKeyFiberStateChoice_choiceState
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ ⟨c, hc⟩)
  · intro y hy
    exact mixedCountKeyChoiceState_fiberStateChoice
      (P := P) (Q := Q) p q δ next x hp hCardP hCardQ ⟨y, hy⟩

theorem mixedCompatibleCountFiber_card_pos_of_feasible
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hFeas : mixedCountSimplexFeasible p q δ x) :
    0 <
      (fiberFinset
        (compatibleSignedCountKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
        x).card := by
  classical
  have hChoicesPos :=
    mixedCountKeyFiberChoices_card_pos_of_feasible
      (P := P) (Q := Q) p q δ x hp hCardP hCardQ hFeas
  have hCard :=
    mixedCountKeyFiberChoices_card_eq_fiber
      (P := P) (Q := Q) p q δ next x hp hCardP hCardQ
  rwa [← hCard]

theorem mixedCompatibleCountFiber_card_pos_iff_feasible
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    0 <
        (fiberFinset
          (compatibleSignedCountKey
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
          x).card ↔
      mixedCountSimplexFeasible p q δ x := by
  constructor
  · exact
      mixedCountSimplexFeasible_of_countKey_fiber_card_pos
        (P := P) (Q := Q) p q δ next x hCardP hCardQ
  · exact
      mixedCompatibleCountFiber_card_pos_of_feasible
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ

noncomputable def mixedCountFiberWeightRat
    (p q : Nat) (δ : Fin 3 → Int) (x : CountSimplex3 q) : Rat := by
  classical
  exact if mixedCountSimplexFeasible p q δ x then
    ((Nat.factorial p : Rat) /
        ((Nat.factorial
            (mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x)) : Rat) *
          (Nat.factorial
            (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)) : Rat) *
          (Nat.factorial
            (mixedLinearA p δ (2 : Fin 3) (countCoord (2 : Fin 3) x)) : Rat))) *
      ((Nat.factorial q : Rat) /
        ((Nat.factorial (countCoord (0 : Fin 3) x) : Rat) *
          (Nat.factorial (countCoord (1 : Fin 3) x) : Rat) *
          (Nat.factorial (countCoord (2 : Fin 3) x) : Rat)))
  else
    0

noncomputable def mixedCountFiberWeightReal
    (p q : Nat) (δ : Fin 3 → Int) (x : CountSimplex3 q) : ℝ :=
  (mixedCountFiberWeightRat p q δ x : ℝ)

theorem mixedCompatibleCountFiber_card_eq_mixedCountFiberWeightRat
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    ((fiberFinset
      (compatibleSignedCountKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
      x).card : Rat) =
      mixedCountFiberWeightRat p q δ x := by
  classical
  by_cases hFeas : mixedCountSimplexFeasible p q δ x
  · simp [mixedCountFiberWeightRat, hFeas]
    have hChoices :=
      mixedCountKeyFiberChoices_card_eq_factorial_of_feasible
        (P := P) (Q := Q) p q δ x hp hCardP hCardQ hFeas
    have hFiber :=
      mixedCountKeyFiberChoices_card_eq_fiber
        (P := P) (Q := Q) p q δ next x hp hCardP hCardQ
    calc
      ((fiberFinset
        (compatibleSignedCountKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
        x).card : Rat)
          =
        ((mixedCountKeyFiberChoices (P := P) (Q := Q) p δ x).card : Rat) := by
          exact_mod_cast hFiber.symm
      _ =
        ((Nat.factorial p : Rat) /
            ((Nat.factorial
                (mixedLinearA p δ (0 : Fin 3) (countCoord (0 : Fin 3) x)) : Rat) *
              (Nat.factorial
                (mixedLinearA p δ (1 : Fin 3) (countCoord (1 : Fin 3) x)) : Rat) *
              (Nat.factorial
                (mixedLinearA p δ (2 : Fin 3) (countCoord (2 : Fin 3) x)) : Rat))) *
          ((Nat.factorial q : Rat) /
            ((Nat.factorial (countCoord (0 : Fin 3) x) : Rat) *
              (Nat.factorial (countCoord (1 : Fin 3) x) : Rat) *
              (Nat.factorial (countCoord (2 : Fin 3) x) : Rat))) := hChoices
  · simp [mixedCountFiberWeightRat, hFeas]
    have hnotpos :
        ¬ 0 <
          (fiberFinset
            (compatibleSignedCountKey
              (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
            x).card := by
      intro hpos
      exact hFeas
        (mixedCountSimplexFeasible_of_countKey_fiber_card_pos
          (P := P) (Q := Q) p q δ next x hCardP hCardQ hpos)
    have hzero :
        (fiberFinset
          (compatibleSignedCountKey
            (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
          x).card = 0 :=
      Nat.eq_zero_of_not_pos hnotpos
    exact Finset.card_eq_zero.mp hzero

theorem mixedCompatibleCountFiber_card_eq_mixedCountFiberWeightReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    ((fiberFinset
      (compatibleSignedCountKey
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
      x).card : ℝ) =
      mixedCountFiberWeightReal p q δ x := by
  have hRat :=
    mixedCompatibleCountFiber_card_eq_mixedCountFiberWeightRat
      (P := P) (Q := Q) p q δ next x hp hCardP hCardQ
  have hReal := congrArg (fun r : Rat => (r : ℝ)) hRat
  simpa [mixedCountFiberWeightReal] using hReal

theorem mixedCompatibleCountWeightedSumReal_eq_sum_weight
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (F : CountSimplex3 q → ℝ) :
    fiberWeightedSumReal
        (Ω := CompatibleSignedAllocationState P Q
          (mixedThreeRowParams p q δ next))
        (compatibleSignedCountKey
          (P := P) (Q := Q) (mixedThreeRowParams p q δ next) q hCardQ)
        F =
      ∑ x : CountSimplex3 q, mixedCountFiberWeightReal p q δ x * F x := by
  classical
  unfold fiberWeightedSumReal
  apply Finset.sum_congr rfl
  intro x _
  rw [mixedCompatibleCountFiber_card_eq_mixedCountFiberWeightReal
    (P := P) (Q := Q) p q δ next x hp hCardP hCardQ]

theorem mixedCompatibleCountWeightedInnerReal_eq_sum_weight
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (F G : CountSimplex3 q → ℝ) :
    compatibleCountWeightedInnerReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ F G =
      ∑ x : CountSimplex3 q,
        mixedCountFiberWeightReal p q δ x * F x * G x := by
  classical
  unfold compatibleCountWeightedInnerReal fiberWeightedInnerReal
  apply Finset.sum_congr rfl
  intro x _
  rw [mixedCompatibleCountFiber_card_eq_mixedCountFiberWeightReal
    (P := P) (Q := Q) p q δ next x hp hCardP hCardQ]

theorem mixedCompatibleCountWeightedMeanZeroReal_iff_sum_weight
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (F : CountSimplex3 q → ℝ) :
    compatibleCountWeightedMeanZeroReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ F ↔
      (∑ x : CountSimplex3 q,
        mixedCountFiberWeightReal p q δ x * F x) = 0 := by
  unfold compatibleCountWeightedMeanZeroReal fiberWeightedMeanZeroReal
  rw [mixedCompatibleCountWeightedSumReal_eq_sum_weight
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ F]

theorem mixedCountFiberWeightReal_eq_zero_of_not_feasible
    (p q : Nat) (δ : Fin 3 → Int) (x : CountSimplex3 q)
    (hx : ¬ mixedCountSimplexFeasible p q δ x) :
    mixedCountFiberWeightReal p q δ x = 0 := by
  simp [mixedCountFiberWeightReal, mixedCountFiberWeightRat, hx]

theorem mixedCountFiberWeightReal_pos_of_feasible
    (p q : Nat) (δ : Fin 3 → Int) (x : CountSimplex3 q)
    (hx : mixedCountSimplexFeasible p q δ x) :
    0 < mixedCountFiberWeightReal p q δ x := by
  simp [mixedCountFiberWeightReal, mixedCountFiberWeightRat, hx]
  apply mul_pos
  · apply div_pos
    · exact_mod_cast Nat.factorial_pos p
    · apply mul_pos
      · apply mul_pos <;> exact_mod_cast Nat.factorial_pos _
      · exact_mod_cast Nat.factorial_pos _
  · apply div_pos
    · exact_mod_cast Nat.factorial_pos q
    · apply mul_pos
      · apply mul_pos <;> exact_mod_cast Nat.factorial_pos _
      · exact_mod_cast Nat.factorial_pos _

/-- The lower of the two row counts `s` and `s + δᵢ`, written in the native
count coordinate.  This is the count variable used by the absolute-value
Bessel reduction for mixed signs. -/
def mixedRowBaseCount (δ : Fin 3 → Int) (i : Fin 3) (s : Nat) : Nat :=
  if 0 ≤ δ i then s else Int.toNat (mixedAInt δ i s)

/-- The absolute row offset, written using only `Int.toNat` so that sign cases
simplify directly in arithmetic proofs. -/
def mixedRowAbsOffset (δ : Fin 3 → Int) (i : Fin 3) : Nat :=
  if 0 ≤ δ i then Int.toNat (δ i) else Int.toNat (-(δ i))

/-- The amount by which the native `B`-count exceeds the base count in a row
with negative signed offset. -/
def mixedRowNegOffset (δ : Fin 3 → Int) (i : Fin 3) : Nat :=
  if 0 ≤ δ i then 0 else Int.toNat (-(δ i))

/-- The amount by which the `A`-count exceeds the base count in a row with
nonnegative signed offset. -/
def mixedRowPosOffset (δ : Fin 3 → Int) (i : Fin 3) : Nat :=
  if 0 ≤ δ i then Int.toNat (δ i) else 0

def mixedNegOffsetTotal (δ : Fin 3 → Int) : Nat :=
  ∑ i : Fin 3, mixedRowNegOffset δ i

def mixedPosOffsetTotal (δ : Fin 3 → Int) : Nat :=
  ∑ i : Fin 3, mixedRowPosOffset δ i

def mixedBaseTotal (q : Nat) (δ : Fin 3 → Int) : Nat :=
  q - mixedNegOffsetTotal δ

theorem mixedRowAbsOffset_eq_pos_add_neg
    (δ : Fin 3 → Int) (i : Fin 3) :
    mixedRowAbsOffset δ i =
      mixedRowPosOffset δ i + mixedRowNegOffset δ i := by
  by_cases hδ : 0 ≤ δ i
  · simp [mixedRowAbsOffset, mixedRowPosOffset, mixedRowNegOffset, hδ]
  · simp [mixedRowAbsOffset, mixedRowPosOffset, mixedRowNegOffset, hδ]

theorem fin3Total_mixedRowAbsOffset_eq_pos_add_neg
    (δ : Fin 3 → Int) :
    fin3Total (mixedRowAbsOffset δ) =
      mixedPosOffsetTotal δ + mixedNegOffsetTotal δ := by
  unfold fin3Total mixedPosOffsetTotal mixedNegOffsetTotal
  simp [Fin.sum_univ_three, mixedRowAbsOffset_eq_pos_add_neg]
  omega

theorem mixedIntOffset_eq_pos_sub_neg
    (δ : Fin 3 → Int) (i : Fin 3) :
    δ i = (mixedRowPosOffset δ i : Int) -
      (mixedRowNegOffset δ i : Int) := by
  by_cases hδ : 0 ≤ δ i
  · unfold mixedRowPosOffset mixedRowNegOffset
    simp [hδ]
  · have hneg : 0 ≤ -(δ i) := by omega
    unfold mixedRowPosOffset mixedRowNegOffset
    simp [hδ]
    rw [max_eq_left hneg]
    omega

theorem fin3IntTotal_eq_pos_sub_neg
    (δ : Fin 3 → Int) :
    fin3IntTotal δ =
      (mixedPosOffsetTotal δ : Int) - (mixedNegOffsetTotal δ : Int) := by
  have h0 := mixedIntOffset_eq_pos_sub_neg δ (0 : Fin 3)
  have h1 := mixedIntOffset_eq_pos_sub_neg δ (1 : Fin 3)
  have h2 := mixedIntOffset_eq_pos_sub_neg δ (2 : Fin 3)
  unfold fin3IntTotal mixedPosOffsetTotal mixedNegOffsetTotal
  simp [Fin.sum_univ_three] at *
  omega

theorem mixedBaseTotal_add_posOffsetTotal_eq_p
    {p q : Nat} {δ : Fin 3 → Int}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q) :
    mixedBaseTotal q δ + mixedPosOffsetTotal δ = p := by
  have htotal := fin3IntTotal_eq_pos_sub_neg δ
  apply Int.ofNat.inj
  change ((mixedBaseTotal q δ + mixedPosOffsetTotal δ : Nat) : Int) = (p : Int)
  unfold mixedBaseTotal
  rw [Nat.cast_add, Nat.cast_sub hneg]
  rw [hp, htotal]
  omega

theorem mixedAInt_base_add_negOffset_eq_base_add_posOffset
    (δ : Fin 3 → Int) (i : Fin 3) (b : Nat) :
    mixedAInt δ i (b + mixedRowNegOffset δ i) =
      ((b + mixedRowPosOffset δ i : Nat) : Int) := by
  by_cases hδ : 0 ≤ δ i
  · unfold mixedAInt mixedRowNegOffset mixedRowPosOffset
    simp [hδ]
  · have hneg : 0 ≤ -(δ i) := by omega
    unfold mixedAInt mixedRowNegOffset mixedRowPosOffset
    simp [hδ]
    rw [max_eq_left hneg]
    omega

theorem mixedRowBaseCount_base_add_negOffset
    (δ : Fin 3 → Int) (i : Fin 3) (b : Nat) :
    mixedRowBaseCount δ i (b + mixedRowNegOffset δ i) = b := by
  by_cases hδ : 0 ≤ δ i
  · simp [mixedRowBaseCount, mixedRowNegOffset, hδ]
  · have hA :
        0 ≤ mixedAInt δ i (b + mixedRowNegOffset δ i) := by
      rw [mixedAInt_base_add_negOffset_eq_base_add_posOffset
        (δ := δ) (i := i) (b := b)]
      exact_mod_cast Nat.zero_le (b + mixedRowPosOffset δ i)
    unfold mixedRowBaseCount
    simp [hδ]
    apply Int.ofNat.inj
    change ((mixedAInt δ i (b + mixedRowNegOffset δ i)).toNat : Int) =
      (b : Int)
    rw [Int.toNat_of_nonneg hA]
    rw [mixedAInt_base_add_negOffset_eq_base_add_posOffset
      (δ := δ) (i := i) (b := b)]
    simp [mixedRowPosOffset, hδ]

theorem mixedLinearA_eq_base_add_abs_of_nonneg_delta
    {p : Nat} {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hδ : 0 ≤ δ i) :
    mixedLinearA p δ i s =
      mixedRowBaseCount δ i s + mixedRowAbsOffset δ i := by
  have hA : 0 ≤ mixedAInt δ i s := by
    unfold mixedAInt
    exact add_nonneg (Int.natCast_nonneg s) hδ
  rw [mixedLinearA_eq_of_nonneg (p := p) (δ := δ) (i := i) (s := s) hA]
  unfold mixedRowBaseCount mixedRowAbsOffset
  simp [hδ]
  apply Int.ofNat.inj
  change ((mixedAInt δ i s).toNat : Int) =
    ((s + (δ i).toNat : Nat) : Int)
  rw [Int.toNat_of_nonneg hA, Nat.cast_add, Int.toNat_of_nonneg hδ]
  simp [mixedAInt]

theorem rowBCount_eq_base_add_abs_of_neg_delta
    {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hs : 0 ≤ mixedAInt δ i s)
    (hδ : ¬ 0 ≤ δ i) :
    s = mixedRowBaseCount δ i s + mixedRowAbsOffset δ i := by
  have hneg : 0 ≤ -(δ i) := by omega
  unfold mixedRowBaseCount mixedRowAbsOffset
  simp [hδ]
  apply Int.ofNat.inj
  change (s : Int) =
    (((mixedAInt δ i s).toNat + (-δ i).toNat : Nat) : Int)
  rw [Nat.cast_add, Int.toNat_of_nonneg hs, Int.toNat_of_nonneg hneg]
  unfold mixedAInt
  omega

theorem rowBCount_eq_base_add_negOffset_of_feasible
    {p q : Nat} {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hs : mixedFeasible p q δ i s) :
    s = mixedRowBaseCount δ i s + mixedRowNegOffset δ i := by
  by_cases hδ : 0 ≤ δ i
  · simp [mixedRowBaseCount, mixedRowNegOffset, hδ]
  · simpa [mixedRowNegOffset, mixedRowAbsOffset, hδ] using
      (rowBCount_eq_base_add_abs_of_neg_delta
        (δ := δ) (i := i) (s := s) hs.2.1 hδ)

theorem mixedLinearA_eq_base_of_neg_delta
    {p q : Nat} {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hs : mixedFeasible p q δ i s)
    (hδ : ¬ 0 ≤ δ i) :
    mixedLinearA p δ i s = mixedRowBaseCount δ i s := by
  rw [mixedLinearA_eq_of_nonneg (p := p) (δ := δ) (i := i) (s := s) hs.2.1]
  unfold mixedRowBaseCount
  simp [hδ]

theorem mixedLinearA_eq_base_add_posOffset_of_feasible
    {p q : Nat} {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hs : mixedFeasible p q δ i s) :
    mixedLinearA p δ i s =
      mixedRowBaseCount δ i s + mixedRowPosOffset δ i := by
  by_cases hδ : 0 ≤ δ i
  · rw [mixedLinearA_eq_base_add_abs_of_nonneg_delta
      (p := p) (δ := δ) (i := i) (s := s) hδ]
    simp [mixedRowAbsOffset, mixedRowPosOffset, hδ]
  · rw [mixedLinearA_eq_base_of_neg_delta
      (p := p) (q := q) (δ := δ) (i := i) (s := s) hs hδ]
    simp [mixedRowPosOffset, hδ]

theorem mixedBaseRemaining_add_negOffsets_eq_q_sub_of_state
    {p q : Nat} {δ : Fin 3 → Int} {i left right : Fin 3}
    (hleft : left ∈ remainingRows i)
    (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (x : MixedFeasibleCountState p q δ) :
    mixedBaseTotal q δ -
        mixedRowBaseCount δ i (countCoord i x.1) +
        mixedRowNegOffset δ left + mixedRowNegOffset δ right =
      q - countCoord i x.1 := by
  have h0 := rowBCount_eq_base_add_negOffset_of_feasible
    (p := p) (q := q) (δ := δ) (i := (0 : Fin 3))
    (s := countCoord (0 : Fin 3) x.1) (x.2 (0 : Fin 3))
  have h1 := rowBCount_eq_base_add_negOffset_of_feasible
    (p := p) (q := q) (δ := δ) (i := (1 : Fin 3))
    (s := countCoord (1 : Fin 3) x.1) (x.2 (1 : Fin 3))
  have h2 := rowBCount_eq_base_add_negOffset_of_feasible
    (p := p) (q := q) (δ := δ) (i := (2 : Fin 3))
    (s := countCoord (2 : Fin 3) x.1) (x.2 (2 : Fin 3))
  have hOrigTotal := countCoord_zero_add_one_add_two (N := q) x.1
  fin_cases i <;> fin_cases left <;> fin_cases right <;>
    simp [remainingRows] at hleft hright hlr ⊢ <;>
    unfold mixedBaseTotal mixedNegOffsetTotal at * <;>
    simp [Fin.sum_univ_three] at * <;>
    omega

theorem mixedBaseRemaining_add_posOffsets_eq_p_sub_of_state
    {p q : Nat} {δ : Fin 3 → Int} {i left right : Fin 3}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : left ∈ remainingRows i)
    (hright : right ∈ remainingRows i)
    (hlr : left ≠ right)
    (x : MixedFeasibleCountState p q δ) :
    mixedBaseTotal q δ -
        mixedRowBaseCount δ i (countCoord i x.1) +
        mixedRowPosOffset δ left + mixedRowPosOffset δ right =
      p - mixedLinearA p δ i (countCoord i x.1) := by
  have hA0 :=
    mixedLinearA_eq_base_add_posOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := (0 : Fin 3))
      (s := countCoord (0 : Fin 3) x.1) (x.2 (0 : Fin 3))
  have hA1 :=
    mixedLinearA_eq_base_add_posOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := (1 : Fin 3))
      (s := countCoord (1 : Fin 3) x.1) (x.2 (1 : Fin 3))
  have hA2 :=
    mixedLinearA_eq_base_add_posOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := (2 : Fin 3))
      (s := countCoord (2 : Fin 3) x.1) (x.2 (2 : Fin 3))
  have h0 :=
    rowBCount_eq_base_add_negOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := (0 : Fin 3))
      (s := countCoord (0 : Fin 3) x.1) (x.2 (0 : Fin 3))
  have h1 := rowBCount_eq_base_add_negOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := (1 : Fin 3))
      (s := countCoord (1 : Fin 3) x.1) (x.2 (1 : Fin 3))
  have h2 := rowBCount_eq_base_add_negOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := (2 : Fin 3))
      (s := countCoord (2 : Fin 3) x.1) (x.2 (2 : Fin 3))
  have hOrigTotal := countCoord_zero_add_one_add_two (N := q) x.1
  have hneg : mixedNegOffsetTotal δ ≤ q := by
    unfold mixedNegOffsetTotal
    simp [Fin.sum_univ_three] at *
    omega
  have hpBase :=
    mixedBaseTotal_add_posOffsetTotal_eq_p
      (p := p) (q := q) (δ := δ) hp hneg
  have hBaseLe0 :
      mixedRowBaseCount δ (0 : Fin 3) (countCoord (0 : Fin 3) x.1) ≤
        mixedBaseTotal q δ := by
    unfold mixedBaseTotal mixedNegOffsetTotal
    simp [Fin.sum_univ_three] at *
    omega
  have hBaseLe1 :
      mixedRowBaseCount δ (1 : Fin 3) (countCoord (1 : Fin 3) x.1) ≤
        mixedBaseTotal q δ := by
    unfold mixedBaseTotal mixedNegOffsetTotal
    simp [Fin.sum_univ_three] at *
    omega
  have hBaseLe2 :
      mixedRowBaseCount δ (2 : Fin 3) (countCoord (2 : Fin 3) x.1) ≤
        mixedBaseTotal q δ := by
    unfold mixedBaseTotal mixedNegOffsetTotal
    simp [Fin.sum_univ_three] at *
    omega
  fin_cases i <;> fin_cases left <;> fin_cases right <;>
    simp [remainingRows] at hleft hright hlr ⊢ <;>
    unfold mixedPosOffsetTotal mixedNegOffsetTotal mixedBaseTotal at * <;>
    simp [Fin.sum_univ_three] at * <;>
    omega

theorem mixedRowBaseCount_succ_of_feasible_adjacent
    {p q : Nat} {δ : Fin 3 → Int} {i : Fin 3} {a : Nat}
    (ha : mixedFeasible p q δ i a)
    (ha1 : mixedFeasible p q δ i (a + 1)) :
    mixedRowBaseCount δ i (a + 1) =
      mixedRowBaseCount δ i a + 1 := by
  by_cases hδ : 0 ≤ δ i
  · simp [mixedRowBaseCount, hδ]
  · unfold mixedRowBaseCount
    simp [hδ]
    apply Int.ofNat.inj
    have hStep :
        mixedAInt δ i (a + 1) = mixedAInt δ i a + 1 := by
      unfold mixedAInt
      omega
    change
      ((mixedAInt δ i (a + 1)).toNat : Int) =
        ((mixedAInt δ i a).toNat : Int) + 1
    rw [Int.toNat_of_nonneg ha1.2.1,
      Int.toNat_of_nonneg ha.2.1, hStep]

theorem mixedRowPosOffset_eq_zero_of_negOffset_pos
    {δ : Fin 3 → Int} {i : Fin 3}
    (h : 0 < mixedRowNegOffset δ i) :
    mixedRowPosOffset δ i = 0 := by
  by_cases hδ : 0 ≤ δ i
  · simp [mixedRowNegOffset, hδ] at h
  · simp [mixedRowPosOffset, hδ]

theorem mixedRowNegOffset_eq_zero_of_posOffset_pos
    {δ : Fin 3 → Int} {i : Fin 3}
    (h : 0 < mixedRowPosOffset δ i) :
    mixedRowNegOffset δ i = 0 := by
  by_cases hδ : 0 ≤ δ i
  · simp [mixedRowNegOffset, hδ]
  · simp [mixedRowPosOffset, hδ] at h

theorem mixedRowPosOffset_eq_zero_or_negOffset_eq_zero
    (δ : Fin 3 → Int) (i : Fin 3) :
    mixedRowPosOffset δ i = 0 ∨ mixedRowNegOffset δ i = 0 := by
  by_cases hδ : 0 ≤ δ i
  · exact Or.inr (by simp [mixedRowNegOffset, hδ])
  · exact Or.inl (by simp [mixedRowPosOffset, hδ])

theorem mixedLinearA_eq_sub_negOffset_add_posOffset_of_ge_negOffset
    {p : Nat} {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hs : mixedRowNegOffset δ i ≤ s) :
    mixedLinearA p δ i s =
      s - mixedRowNegOffset δ i + mixedRowPosOffset δ i := by
  by_cases hδ : 0 ≤ δ i
  · have hA : 0 ≤ mixedAInt δ i s := by
      unfold mixedAInt
      exact add_nonneg (Int.natCast_nonneg s) hδ
    rw [mixedLinearA_eq_of_nonneg (p := p) (δ := δ) (i := i) (s := s) hA]
    unfold mixedAInt mixedRowNegOffset mixedRowPosOffset
    simp [hδ]
    apply Int.ofNat.inj
    change (((s : Int) + δ i).toNat : Int) =
      ((s + (δ i).toNat : Nat) : Int)
    have hA' : 0 ≤ (s : Int) + δ i := by
      simpa [mixedAInt] using hA
    rw [Int.toNat_of_nonneg hA', Nat.cast_add, Int.toNat_of_nonneg hδ]
  · have hneg : 0 ≤ -(δ i) := by omega
    have hNegOffsetCast :
        ((mixedRowNegOffset δ i : Nat) : Int) = -(δ i) := by
      simp [mixedRowNegOffset, hδ, Int.toNat_of_nonneg hneg]
    have hA : 0 ≤ mixedAInt δ i s := by
      unfold mixedAInt
      have hsInt : (mixedRowNegOffset δ i : Int) ≤ (s : Int) := by
        exact_mod_cast hs
      omega
    rw [mixedLinearA_eq_of_nonneg (p := p) (δ := δ) (i := i) (s := s) hA]
    unfold mixedAInt mixedRowNegOffset mixedRowPosOffset
    simp [hδ]
    apply Int.ofNat.inj
    change (((s : Int) + δ i).toNat : Int) =
      ((s - (-(δ i)).toNat + 0 : Nat) : Int)
    have hA' : 0 ≤ (s : Int) + δ i := by
      simpa [mixedAInt] using hA
    have hle : (-δ i).toNat ≤ s := by
      simpa [mixedRowNegOffset, hδ] using hs
    rw [Int.toNat_of_nonneg hA', Nat.cast_add,
      Nat.cast_sub hle, Int.toNat_of_nonneg hneg]
    simp

theorem mixedLinearA_eq_succ_of_lt_negOffset
    {p : Nat} {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hs : s < mixedRowNegOffset δ i) :
    mixedLinearA p δ i s = p + 1 := by
  by_cases hδ : 0 ≤ δ i
  · simp [mixedRowNegOffset, hδ] at hs
  · have hneg : 0 ≤ -(δ i) := by omega
    have hNegOffsetCast :
        ((mixedRowNegOffset δ i : Nat) : Int) = -(δ i) := by
      simp [mixedRowNegOffset, hδ, Int.toNat_of_nonneg hneg]
    have hAneg : ¬ 0 ≤ mixedAInt δ i s := by
      intro hA
      unfold mixedAInt at hA
      have hsInt : (s : Int) < (mixedRowNegOffset δ i : Int) := by
        exact_mod_cast hs
      omega
    exact
      mixedLinearA_eq_succ_of_not_nonneg
        (p := p) (δ := δ) (i := i) (s := s) hAneg

/-- Unnormalized two-sided shifted hypergeometric weight.  This is the
completion distribution that appears after converting arbitrary signed row
offsets to base counts: one binomial factor comes from the plus rows and the
other from the minus rows. -/
def twoSidedShiftedHypergeomNumeratorNat
    (B αA βA αB βB r : Nat) : Nat :=
  Nat.choose (B + αA + βA) (r + αA) *
    Nat.choose (B + αB + βB) (r + αB)

noncomputable def twoSidedShiftedHypergeomNumerator
    (B αA βA αB βB r : Nat) : Rat :=
  (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB r : Rat)

noncomputable def twoSidedShiftedHypergeomNormalizer
    (B αA βA αB βB : Nat) : Rat :=
  ∑ r ∈ Finset.range (B + 1),
    twoSidedShiftedHypergeomNumerator B αA βA αB βB r

noncomputable def twoSidedShiftedHypergeomCompletionWeight
    (B αA βA αB βB r : Nat) : Rat :=
  twoSidedShiftedHypergeomNumerator B αA βA αB βB r /
    twoSidedShiftedHypergeomNormalizer B αA βA αB βB

/-- The probability mass with its natural finite support made explicit.  The
raw numerator can be nonzero outside `0, ..., B` when both shifted factors have
offsets, so adjacent-level CDF arguments should use this supported mass. -/
noncomputable def twoSidedShiftedHypergeomSupportedWeight
    (B αA βA αB βB r : Nat) : Rat :=
  if r ≤ B then
    twoSidedShiftedHypergeomCompletionWeight B αA βA αB βB r
  else 0

theorem twoSidedShiftedHypergeomNumerator_nonneg
    (B αA βA αB βB r : Nat) :
    0 ≤ twoSidedShiftedHypergeomNumerator B αA βA αB βB r := by
  unfold twoSidedShiftedHypergeomNumerator
  exact_mod_cast
    (Nat.zero_le
      (Nat.choose (B + αA + βA) (r + αA) *
        Nat.choose (B + αB + βB) (r + αB)))

theorem twoSidedShiftedHypergeomNormalizer_nonneg
    (B αA βA αB βB : Nat) :
    0 ≤ twoSidedShiftedHypergeomNormalizer B αA βA αB βB := by
  unfold twoSidedShiftedHypergeomNormalizer
  apply Finset.sum_nonneg
  intro r _
  exact twoSidedShiftedHypergeomNumerator_nonneg B αA βA αB βB r

theorem twoSidedShiftedHypergeomNormalizer_pos
    (B αA βA αB βB : Nat) :
    0 < twoSidedShiftedHypergeomNormalizer B αA βA αB βB := by
  classical
  let term : Nat → Rat :=
    fun r => twoSidedShiftedHypergeomNumerator B αA βA αB βB r
  have h0mem : 0 ∈ Finset.range (B + 1) := by
    simp
  have hTermPos : 0 < term 0 := by
    dsimp [term]
    unfold twoSidedShiftedHypergeomNumerator
      twoSidedShiftedHypergeomNumeratorNat
    exact_mod_cast
      Nat.mul_pos
        (Nat.choose_pos (by omega))
        (Nat.choose_pos (by omega))
  have hNonneg : ∀ r ∈ Finset.range (B + 1), 0 ≤ term r := by
    intro r _
    exact twoSidedShiftedHypergeomNumerator_nonneg B αA βA αB βB r
  have hSingleLe :
      term 0 ≤ ∑ r ∈ Finset.range (B + 1), term r :=
    Finset.single_le_sum hNonneg h0mem
  unfold twoSidedShiftedHypergeomNormalizer
  exact lt_of_lt_of_le hTermPos hSingleLe

theorem twoSidedShiftedHypergeomCompletionWeight_nonneg
    (B αA βA αB βB r : Nat) :
    0 ≤ twoSidedShiftedHypergeomCompletionWeight B αA βA αB βB r := by
  unfold twoSidedShiftedHypergeomCompletionWeight
  exact div_nonneg
    (twoSidedShiftedHypergeomNumerator_nonneg B αA βA αB βB r)
    (le_of_lt
      (twoSidedShiftedHypergeomNormalizer_pos B αA βA αB βB))

theorem twoSidedShiftedHypergeomSupportedWeight_nonneg
    (B αA βA αB βB r : Nat) :
    0 ≤ twoSidedShiftedHypergeomSupportedWeight B αA βA αB βB r := by
  unfold twoSidedShiftedHypergeomSupportedWeight
  by_cases hr : r ≤ B
  · simp [hr, twoSidedShiftedHypergeomCompletionWeight_nonneg]
  · simp [hr]

theorem twoSidedShiftedHypergeomSupportedWeight_of_le
    {B αA βA αB βB r : Nat} (hr : r ≤ B) :
    twoSidedShiftedHypergeomSupportedWeight B αA βA αB βB r =
      twoSidedShiftedHypergeomCompletionWeight B αA βA αB βB r := by
  simp [twoSidedShiftedHypergeomSupportedWeight, hr]

theorem twoSidedShiftedHypergeomSupportedWeight_of_not_le
    {B αA βA αB βB r : Nat} (hr : ¬ r ≤ B) :
    twoSidedShiftedHypergeomSupportedWeight B αA βA αB βB r = 0 := by
  simp [twoSidedShiftedHypergeomSupportedWeight, hr]

theorem twoSidedShiftedHypergeomSupportedWeight_sum_eq_one
    (B αA βA αB βB : Nat) :
    (∑ r ∈ Finset.range (B + 1),
      twoSidedShiftedHypergeomSupportedWeight B αA βA αB βB r) = 1 := by
  unfold twoSidedShiftedHypergeomSupportedWeight
  have hRewrite :
      (∑ r ∈ Finset.range (B + 1),
        (if r ≤ B then
          twoSidedShiftedHypergeomCompletionWeight B αA βA αB βB r
        else 0)) =
        ∑ r ∈ Finset.range (B + 1),
          twoSidedShiftedHypergeomCompletionWeight B αA βA αB βB r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrle : r ≤ B := by
      have hrlt : r < B + 1 := Finset.mem_range.mp hr
      omega
    simp [hrle]
  rw [hRewrite]
  unfold twoSidedShiftedHypergeomCompletionWeight
  rw [← Finset.sum_div]
  unfold twoSidedShiftedHypergeomNormalizer
  exact div_self (ne_of_gt
    (twoSidedShiftedHypergeomNormalizer_pos B αA βA αB βB))

theorem twoSidedShiftedHypergeomSupportedWeight_pred_level_endpoint_zero
    {B αA βA αB βB : Nat} (hB : 0 < B) :
    twoSidedShiftedHypergeomSupportedWeight (B - 1) αA βA αB βB B = 0 := by
  exact twoSidedShiftedHypergeomSupportedWeight_of_not_le
    (B := B - 1) (αA := αA) (βA := βA)
    (αB := αB) (βB := βB) (r := B) (by omega)

/-- Adjacent-level numerator ratio for the two-sided shifted hypergeometric
family. -/
theorem twoSidedShiftedHypergeomNumeratorNat_pred_level_mul
    {B αA βA αB βB r : Nat} (hB : 0 < B) (hr : r < B) :
    twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB r *
        ((B + βA - r) * (B + βB - r)) =
      twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB r *
        ((B + αA + βA) * (B + αB + βB)) := by
  have hA :
      Nat.choose (B + αA + βA) (r + αA) * (B + βA - r) =
        Nat.choose (B - 1 + αA + βA) (r + αA) *
          (B + αA + βA) := by
    have h := Nat.choose_mul_succ_eq (B - 1 + αA + βA) (r + αA)
    have hSucc : B - 1 + αA + βA + 1 = B + αA + βA := by omega
    have hSucc' : αA + (βA + (1 + (B - 1))) = B + (αA + βA) := by omega
    have hDiff : αA + (βA + (1 + (B - 1))) - (αA + r) =
        B + βA - r := by omega
    have hDiff' : B + (αA + βA) - (αA + r) =
        B + βA - r := by omega
    simpa [hSucc, hSucc', hDiff, hDiff',
      add_comm, add_left_comm, add_assoc] using h.symm
  have hBfac :
      Nat.choose (B + αB + βB) (r + αB) * (B + βB - r) =
        Nat.choose (B - 1 + αB + βB) (r + αB) *
          (B + αB + βB) := by
    have h := Nat.choose_mul_succ_eq (B - 1 + αB + βB) (r + αB)
    have hSucc : B - 1 + αB + βB + 1 = B + αB + βB := by omega
    have hSucc' : αB + (βB + (1 + (B - 1))) = B + (αB + βB) := by omega
    have hDiff : αB + (βB + (1 + (B - 1))) - (αB + r) =
        B + βB - r := by omega
    have hDiff' : B + (αB + βB) - (αB + r) =
        B + βB - r := by omega
    simpa [hSucc, hSucc', hDiff, hDiff',
      add_comm, add_left_comm, add_assoc] using h.symm
  unfold twoSidedShiftedHypergeomNumeratorNat
  calc
    (Nat.choose (B + αA + βA) (r + αA) *
        Nat.choose (B + αB + βB) (r + αB)) *
        ((B + βA - r) * (B + βB - r))
        =
      (Nat.choose (B + αA + βA) (r + αA) * (B + βA - r)) *
        (Nat.choose (B + αB + βB) (r + αB) * (B + βB - r)) := by
          ring
    _ =
      (Nat.choose (B - 1 + αA + βA) (r + αA) *
          (B + αA + βA)) *
        (Nat.choose (B - 1 + αB + βB) (r + αB) *
          (B + αB + βB)) := by
          rw [hA, hBfac]
    _ =
      (Nat.choose (B - 1 + αA + βA) (r + αA) *
          Nat.choose (B - 1 + αB + βB) (r + αB)) *
        ((B + αA + βA) * (B + αB + βB)) := by
          ring

/-- Adjacent-level shifted numerator ratio. -/
theorem twoSidedShiftedHypergeomNumeratorNat_succ_pred_level_mul
    {B αA βA αB βB r : Nat} (hB : 0 < B) (hr : r < B) :
    twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB (r + 1) *
        ((r + 1 + αA) * (r + 1 + αB)) =
      twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB r *
        ((B + αA + βA) * (B + αB + βB)) := by
  have hAstep :
      Nat.choose (B + αA + βA) (r + 1 + αA) * (r + 1 + αA) =
        Nat.choose (B + αA + βA) (r + αA) * (B + βA - r) := by
    have h := Nat.choose_succ_right_eq (B + αA + βA) (r + αA)
    simpa [show r + αA + 1 = r + 1 + αA by omega,
      show B + (αA + βA) - (αA + r) = B + βA - r by omega,
      add_comm, add_left_comm, add_assoc] using h
  have hBstep :
      Nat.choose (B + αB + βB) (r + 1 + αB) * (r + 1 + αB) =
        Nat.choose (B + αB + βB) (r + αB) * (B + βB - r) := by
    have h := Nat.choose_succ_right_eq (B + αB + βB) (r + αB)
    simpa [show r + αB + 1 = r + 1 + αB by omega,
      show B + (αB + βB) - (αB + r) = B + βB - r by omega,
      add_comm, add_left_comm, add_assoc] using h
  have hPred :=
    twoSidedShiftedHypergeomNumeratorNat_pred_level_mul
      (B := B) (αA := αA) (βA := βA)
      (αB := αB) (βB := βB) (r := r) hB hr
  unfold twoSidedShiftedHypergeomNumeratorNat at *
  calc
    (Nat.choose (B + αA + βA) (r + 1 + αA) *
        Nat.choose (B + αB + βB) (r + 1 + αB)) *
        ((r + 1 + αA) * (r + 1 + αB))
        =
      (Nat.choose (B + αA + βA) (r + 1 + αA) * (r + 1 + αA)) *
        (Nat.choose (B + αB + βB) (r + 1 + αB) * (r + 1 + αB)) := by
          ring
    _ =
      (Nat.choose (B + αA + βA) (r + αA) * (B + βA - r)) *
        (Nat.choose (B + αB + βB) (r + αB) * (B + βB - r)) := by
          rw [hAstep, hBstep]
    _ =
      (Nat.choose (B + αA + βA) (r + αA) *
          Nat.choose (B + αB + βB) (r + αB)) *
        ((B + βA - r) * (B + βB - r)) := by
          ring
    _ =
      (Nat.choose (B - 1 + αA + βA) (r + αA) *
          Nat.choose (B - 1 + αB + βB) (r + αB)) *
        ((B + αA + βA) * (B + αB + βB)) := hPred

theorem twoSidedShiftedHypergeomNumeratorNat_level_pred_cross_le
    {B αA βA αB βB i j : Nat} (hB : 0 < B) (hi : i < B)
    (hij : i ≤ j) (hj : j < B) :
    twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB j ≤
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j *
        twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB i := by
  let Ai : Nat := (B + βA - i) * (B + βB - i)
  let Aj : Nat := (B + βA - j) * (B + βB - j)
  let C : Nat := (B + αA + βA) * (B + αB + βB)
  have hAjAi : Aj ≤ Ai := by
    dsimp [Aj, Ai]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hI :
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i * Ai =
        twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB i * C := by
    simpa [Ai, C] using
      twoSidedShiftedHypergeomNumeratorNat_pred_level_mul
        (B := B) (αA := αA) (βA := βA)
        (αB := αB) (βB := βB) (r := i) hB hi
  have hJ :
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j * Aj =
        twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB j * C := by
    simpa [Aj, C] using
      twoSidedShiftedHypergeomNumeratorNat_pred_level_mul
        (B := B) (αA := αA) (βA := βA)
        (αB := αB) (βB := βB) (r := j) hB hj
  have hCpos : 0 < C := by
    dsimp [C]
    exact Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right (c := C) ?_ hCpos
  calc
    (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB j) * C
        =
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        (twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB j * C) := by
          ring
    _ =
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j * Aj) := by
          rw [← hJ]
    _ =
      (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j) * Aj := by
          ring
    _ ≤
      (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j) * Ai :=
          Nat.mul_le_mul_left
            (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
              twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j) hAjAi
    _ =
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j *
        (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i * Ai) := by
          ring
    _ =
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j *
        (twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB i * C) := by
          rw [hI]
    _ =
      (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j *
        twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB i) * C := by
          ring

theorem twoSidedShiftedHypergeomNumeratorNat_shifted_pred_cross_le
    {B αA βA αB βB i j : Nat} (hB : 0 < B) (hi0 : 0 < i)
    (hij : i ≤ j) (hj : j ≤ B) :
    twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB (i - 1) *
        twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j ≤
      twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB (j - 1) *
        twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i := by
  have hj0 : 0 < j := by omega
  let Di : Nat := (i + αA) * (i + αB)
  let Dj : Nat := (j + αA) * (j + αB)
  let C : Nat := (B + αA + βA) * (B + αB + βB)
  have hDiDj : Di ≤ Dj := by
    dsimp [Di, Dj]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hiPred : i - 1 < B := by omega
  have hjPred : j - 1 < B := by omega
  have hI :
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i * Di =
        twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB (i - 1) * C := by
    have h :=
      twoSidedShiftedHypergeomNumeratorNat_succ_pred_level_mul
        (B := B) (αA := αA) (βA := βA)
        (αB := αB) (βB := βB) (r := i - 1) hB hiPred
    simpa [Di, C, show i - 1 + 1 = i by omega,
      add_comm, add_left_comm, add_assoc] using h
  have hJ :
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j * Dj =
        twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB (j - 1) * C := by
    have h :=
      twoSidedShiftedHypergeomNumeratorNat_succ_pred_level_mul
        (B := B) (αA := αA) (βA := βA)
        (αB := αB) (βB := βB) (r := j - 1) hB hjPred
    simpa [Dj, C, show j - 1 + 1 = j by omega,
      add_comm, add_left_comm, add_assoc] using h
  have hCpos : 0 < C := by
    dsimp [C]
    exact Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right (c := C) ?_ hCpos
  calc
    (twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB (i - 1) *
        twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j) * C
        =
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j *
        (twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB (i - 1) * C) := by
          ring
    _ =
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j *
        (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i * Di) := by
          rw [← hI]
    _ =
      (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j) * Di := by
          ring
    _ ≤
      (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j) * Dj :=
          Nat.mul_le_mul_left
            (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
              twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j) hDiDj
    _ =
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        (twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB j * Dj) := by
          ring
    _ =
      twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i *
        (twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB (j - 1) * C) := by
          rw [hJ]
    _ =
      (twoSidedShiftedHypergeomNumeratorNat (B - 1) αA βA αB βB (j - 1) *
        twoSidedShiftedHypergeomNumeratorNat B αA βA αB βB i) * C := by
          ring

theorem rat_cross_le_of_normalized_rat_den_nat_cross
    {a b c d : Nat} {ZA ZB : Rat} (hZA : 0 < ZA) (hZB : 0 < ZB)
    (hcross : a * b ≤ c * d) :
    ((a : Rat) / ZA) * ((b : Rat) / ZB) ≤
      ((c : Rat) / ZA) * ((d : Rat) / ZB) := by
  have hden : 0 < ZA * ZB := mul_pos hZA hZB
  have hcross' : ((a * b : Nat) : Rat) ≤ ((c * d : Nat) : Rat) := by
    exact_mod_cast hcross
  have h1 :
      ((a : Rat) / ZA) * ((b : Rat) / ZB) =
        ((a * b : Nat) : Rat) / (ZA * ZB) := by
    field_simp [ne_of_gt hZA, ne_of_gt hZB]
    norm_num
  have h2 :
      ((c : Rat) / ZA) * ((d : Rat) / ZB) =
        ((c * d : Nat) : Rat) / (ZA * ZB) := by
    field_simp [ne_of_gt hZA, ne_of_gt hZB]
    norm_num
  rw [h1, h2]
  exact (div_le_div_iff_of_pos_right hden).mpr hcross'

theorem twoSidedShiftedHypergeomCompletionWeight_level_pred_cross_le
    {B αA βA αB βB i j : Nat} (hB : 0 < B) (hi : i < B)
    (hij : i ≤ j) (hj : j < B) :
    twoSidedShiftedHypergeomCompletionWeight B αA βA αB βB i *
        twoSidedShiftedHypergeomCompletionWeight (B - 1) αA βA αB βB j ≤
      twoSidedShiftedHypergeomCompletionWeight B αA βA αB βB j *
        twoSidedShiftedHypergeomCompletionWeight (B - 1) αA βA αB βB i := by
  unfold twoSidedShiftedHypergeomCompletionWeight
    twoSidedShiftedHypergeomNumerator
  exact
    rat_cross_le_of_normalized_rat_den_nat_cross
      (hZA := twoSidedShiftedHypergeomNormalizer_pos B αA βA αB βB)
      (hZB := twoSidedShiftedHypergeomNormalizer_pos
        (B - 1) αA βA αB βB)
      (twoSidedShiftedHypergeomNumeratorNat_level_pred_cross_le
        (B := B) (αA := αA) (βA := βA)
        (αB := αB) (βB := βB) (i := i) (j := j) hB hi hij hj)

theorem twoSidedShiftedHypergeomCompletionWeight_shifted_pred_cross_le
    {B αA βA αB βB i j : Nat} (hB : 0 < B) (hi0 : 0 < i)
    (hij : i ≤ j) (hj : j ≤ B) :
    twoSidedShiftedHypergeomCompletionWeight (B - 1) αA βA αB βB (i - 1) *
        twoSidedShiftedHypergeomCompletionWeight B αA βA αB βB j ≤
      twoSidedShiftedHypergeomCompletionWeight (B - 1) αA βA αB βB (j - 1) *
        twoSidedShiftedHypergeomCompletionWeight B αA βA αB βB i := by
  unfold twoSidedShiftedHypergeomCompletionWeight
    twoSidedShiftedHypergeomNumerator
  exact
    rat_cross_le_of_normalized_rat_den_nat_cross
      (hZA := twoSidedShiftedHypergeomNormalizer_pos
        (B - 1) αA βA αB βB)
      (hZB := twoSidedShiftedHypergeomNormalizer_pos B αA βA αB βB)
      (twoSidedShiftedHypergeomNumeratorNat_shifted_pred_cross_le
        (B := B) (αA := αA) (βA := βA)
        (αB := αB) (βB := βB) (i := i) (j := j) hB hi0 hij hj)

theorem twoSidedShiftedHypergeomSupportedWeight_level_pred_cross_le
    {B αA βA αB βB i j : Nat} (hB : 0 < B) (hi : i < B)
    (hij : i ≤ j) (hj : j ≤ B) :
    twoSidedShiftedHypergeomSupportedWeight B αA βA αB βB i *
        twoSidedShiftedHypergeomSupportedWeight (B - 1) αA βA αB βB j ≤
      twoSidedShiftedHypergeomSupportedWeight B αA βA αB βB j *
        twoSidedShiftedHypergeomSupportedWeight (B - 1) αA βA αB βB i := by
  by_cases hjlt : j < B
  · rw [twoSidedShiftedHypergeomSupportedWeight_of_le (B := B) (r := i) (by omega),
      twoSidedShiftedHypergeomSupportedWeight_of_le (B := B - 1) (r := j) (by omega),
      twoSidedShiftedHypergeomSupportedWeight_of_le (B := B) (r := j) (by omega),
      twoSidedShiftedHypergeomSupportedWeight_of_le (B := B - 1) (r := i) (by omega)]
    exact
      twoSidedShiftedHypergeomCompletionWeight_level_pred_cross_le
        (B := B) (αA := αA) (βA := βA)
        (αB := αB) (βB := βB) (i := i) (j := j) hB hi hij hjlt
  · have hjEq : j = B := by omega
    subst j
    rw [twoSidedShiftedHypergeomSupportedWeight_pred_level_endpoint_zero
      (B := B) (αA := αA) (βA := βA)
      (αB := αB) (βB := βB) hB]
    have hNonneg :
        0 ≤ twoSidedShiftedHypergeomSupportedWeight B αA βA αB βB B *
          twoSidedShiftedHypergeomSupportedWeight (B - 1) αA βA αB βB i :=
      mul_nonneg
        (twoSidedShiftedHypergeomSupportedWeight_nonneg B αA βA αB βB B)
        (twoSidedShiftedHypergeomSupportedWeight_nonneg
          (B - 1) αA βA αB βB i)
    simpa using hNonneg

theorem twoSidedShiftedHypergeomSupportedWeight_shifted_pred_cross_le
    {B αA βA αB βB i j : Nat} (hB : 0 < B) (hi0 : 0 < i)
    (hij : i ≤ j) (hj : j ≤ B) :
    twoSidedShiftedHypergeomSupportedWeight (B - 1) αA βA αB βB (i - 1) *
        twoSidedShiftedHypergeomSupportedWeight B αA βA αB βB j ≤
      twoSidedShiftedHypergeomSupportedWeight (B - 1) αA βA αB βB (j - 1) *
        twoSidedShiftedHypergeomSupportedWeight B αA βA αB βB i := by
  have hj0 : 0 < j := by omega
  rw [twoSidedShiftedHypergeomSupportedWeight_of_le
      (B := B - 1) (r := i - 1) (by omega),
    twoSidedShiftedHypergeomSupportedWeight_of_le
      (B := B) (r := j) hj,
    twoSidedShiftedHypergeomSupportedWeight_of_le
      (B := B - 1) (r := j - 1) (by omega),
    twoSidedShiftedHypergeomSupportedWeight_of_le
      (B := B) (r := i) (by omega)]
  exact
    twoSidedShiftedHypergeomCompletionWeight_shifted_pred_cross_le
      (B := B) (αA := αA) (βA := βA)
      (αB := αB) (βB := βB) (i := i) (j := j) hB hi0 hij hj

def TwoSidedShiftedHypergeomAdjacentCdfInequalities
    (B αA βA αB βB : Nat) : Prop :=
  (∀ u : Fin B,
    ratPrefixStrict
        (fun r => twoSidedShiftedHypergeomSupportedWeight
          (B - 1) αA βA αB βB r) u.1 ≤
      ratPrefixInclusive
        (fun r => twoSidedShiftedHypergeomSupportedWeight
          B αA βA αB βB r) u.1) ∧
  (∀ u : Fin B,
    ratPrefixInclusive
        (fun r => twoSidedShiftedHypergeomSupportedWeight
          B αA βA αB βB r) u.1 ≤
      ratPrefixInclusive
        (fun r => twoSidedShiftedHypergeomSupportedWeight
          (B - 1) αA βA αB βB r) u.1)

theorem twoSidedShiftedHypergeomAdjacentCdfInequalities_zero
    (αA βA αB βB : Nat) :
    TwoSidedShiftedHypergeomAdjacentCdfInequalities 0 αA βA αB βB := by
  constructor <;> intro u <;> exact Fin.elim0 u

theorem twoSidedShiftedHypergeomSupportedWeight_pred_level_sum_range_succ_eq_one
    {B αA βA αB βB : Nat} (hB : 0 < B) :
    (∑ r ∈ Finset.range (B + 1),
      twoSidedShiftedHypergeomSupportedWeight (B - 1) αA βA αB βB r) = 1 := by
  have hsum :=
    twoSidedShiftedHypergeomSupportedWeight_sum_eq_one
      (B - 1) αA βA αB βB
  have hend :
      twoSidedShiftedHypergeomSupportedWeight (B - 1) αA βA αB βB B = 0 :=
    twoSidedShiftedHypergeomSupportedWeight_pred_level_endpoint_zero
      (B := B) (αA := αA) (βA := βA)
      (αB := αB) (βB := βB) hB
  rw [Finset.sum_range_succ]
  rw [hend, add_zero]
  simpa [show B - 1 + 1 = B by omega] using hsum

theorem twoSidedShiftedHypergeomAdjacentCdfInequalities_all
    (B αA βA αB βB : Nat) :
    TwoSidedShiftedHypergeomAdjacentCdfInequalities B αA βA αB βB := by
  by_cases hBzero : B = 0
  · subst B
    exact twoSidedShiftedHypergeomAdjacentCdfInequalities_zero
      αA βA αB βB
  have hB : 0 < B := Nat.pos_of_ne_zero hBzero
  constructor
  · intro u
    let old : Nat → Rat :=
      fun r => twoSidedShiftedHypergeomSupportedWeight
        (B - 1) αA βA αB βB r
    let new : Nat → Rat :=
      fun r => twoSidedShiftedHypergeomSupportedWeight
        B αA βA αB βB r
    let shiftedOld : Nat → Rat :=
      fun r => if r = 0 then 0 else old (r - 1)
    have hk : u.1 ≤ B := Nat.le_of_lt u.2
    have hShiftTotal :
        (∑ i ∈ Finset.range (B + 1), shiftedOld i) = 1 := by
      have hReindex := ratPrefixStrict_eq_shifted_inclusive old B
      have hOld :
          ratPrefixStrict old B = 1 := by
        have hsum :=
          twoSidedShiftedHypergeomSupportedWeight_sum_eq_one
            (B - 1) αA βA αB βB
        simpa [old, ratPrefixStrict, show B - 1 + 1 = B by omega]
          using hsum
      have hInc :
          ratPrefixInclusive shiftedOld B = 1 := by
        rw [← hReindex]
        exact hOld
      simpa [shiftedOld, ratPrefixInclusive] using hInc
    have hNewTotal :
        (∑ i ∈ Finset.range (B + 1), new i) = 1 := by
      simpa [new] using
        twoSidedShiftedHypergeomSupportedWeight_sum_eq_one
          B αA βA αB βB
    have hTotal :
        (∑ i ∈ Finset.range (B + 1), shiftedOld i) =
          ∑ i ∈ Finset.range (B + 1), new i := by
      rw [hShiftTotal, hNewTotal]
    have hTotalPos :
        0 < ∑ i ∈ Finset.range (B + 1), new i := by
      rw [hNewTotal]
      norm_num
    have hCross :
        ∀ i ∈ Finset.range (u.1 + 1),
          ∀ j ∈ (Finset.range (B + 1) \ Finset.range (u.1 + 1)),
            shiftedOld i * new j ≤ shiftedOld j * new i := by
      intro i hi j hj
      have hiRange : i < u.1 + 1 := Finset.mem_range.mp hi
      have hjRange : j < B + 1 :=
        Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
      have hjNotRange : ¬ j < u.1 + 1 := by
        simpa using (Finset.mem_sdiff.mp hj).2
      have hij : i ≤ j := by omega
      have hjLeB : j ≤ B := by omega
      by_cases hi0 : i = 0
      · have hj0 : j ≠ 0 := by omega
        have hShiftNonneg : 0 ≤ shiftedOld j := by
          simp [shiftedOld, old, hj0,
            twoSidedShiftedHypergeomSupportedWeight_nonneg]
        have hNewNonneg : 0 ≤ new i := by
          simp [new, twoSidedShiftedHypergeomSupportedWeight_nonneg]
        have hNonneg : 0 ≤ shiftedOld j * new i :=
          mul_nonneg hShiftNonneg hNewNonneg
        simpa [shiftedOld, hi0] using hNonneg
      · have hj0 : j ≠ 0 := by omega
        have hRat :=
          twoSidedShiftedHypergeomSupportedWeight_shifted_pred_cross_le
            (B := B) (αA := αA) (βA := βA)
            (αB := αB) (βB := βB) (i := i) (j := j)
            hB (by omega) hij hjLeB
        simpa [shiftedOld, old, new, hi0, hj0] using hRat
    have hPrefix :=
      rat_prefix_le_of_cross_range shiftedOld new
        (n := B) (k := u.1) hk hTotal hTotalPos hCross
    change ratPrefixStrict old u.1 ≤ ratPrefixInclusive new u.1
    rw [ratPrefixStrict_eq_shifted_inclusive old u.1]
    simpa [shiftedOld, ratPrefixInclusive] using hPrefix
  · intro u
    let old : Nat → Rat :=
      fun r => twoSidedShiftedHypergeomSupportedWeight
        (B - 1) αA βA αB βB r
    let new : Nat → Rat :=
      fun r => twoSidedShiftedHypergeomSupportedWeight
        B αA βA αB βB r
    have hk : u.1 ≤ B := Nat.le_of_lt u.2
    have hNewTotal :
        (∑ i ∈ Finset.range (B + 1), new i) = 1 := by
      simpa [new] using
        twoSidedShiftedHypergeomSupportedWeight_sum_eq_one
          B αA βA αB βB
    have hOldTotal :
        (∑ i ∈ Finset.range (B + 1), old i) = 1 := by
      simpa [old] using
        twoSidedShiftedHypergeomSupportedWeight_pred_level_sum_range_succ_eq_one
          (B := B) (αA := αA) (βA := βA)
          (αB := αB) (βB := βB) hB
    have hTotal :
        (∑ i ∈ Finset.range (B + 1), new i) =
          ∑ i ∈ Finset.range (B + 1), old i := by
      rw [hNewTotal, hOldTotal]
    have hTotalPos :
        0 < ∑ i ∈ Finset.range (B + 1), old i := by
      rw [hOldTotal]
      norm_num
    have hCross :
        ∀ i ∈ Finset.range (u.1 + 1),
          ∀ j ∈ (Finset.range (B + 1) \ Finset.range (u.1 + 1)),
            new i * old j ≤ new j * old i := by
      intro i hi j hj
      have hiRange : i < u.1 + 1 := Finset.mem_range.mp hi
      have hjRange : j < B + 1 :=
        Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
      have hjNotRange : ¬ j < u.1 + 1 := by
        simpa using (Finset.mem_sdiff.mp hj).2
      have hij : i ≤ j := by omega
      have hjLeB : j ≤ B := by omega
      have hiLtB : i < B := by omega
      simpa [old, new] using
        twoSidedShiftedHypergeomSupportedWeight_level_pred_cross_le
          (B := B) (αA := αA) (βA := βA)
          (αB := αB) (βB := βB) (i := i) (j := j)
          hB hiLtB hij hjLeB
    have hPrefix :=
      rat_prefix_le_of_cross_range new old
        (n := B) (k := u.1) hk hTotal hTotalPos hCross
    change ratPrefixInclusive new u.1 ≤ ratPrefixInclusive old u.1
    simpa [ratPrefixInclusive] using hPrefix

end SignedAllocationState
end KTV.Johnson
