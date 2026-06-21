import KTV.Johnson.MixedCounting.Weights

open scoped BigOperators

namespace KTV.Johnson
namespace SignedAllocationState

open SectorParams

universe uSlice

variable {P Q : Type*}

/-- Base-coordinate completion mass for the mixed count chain.  The source row
has base count `b`, the chosen remaining row has base count `r`, and the other
remaining row gets the rest. -/
noncomputable def mixedBaseCompletionWeight
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) (b r : Nat) : Rat :=
  twoSidedShiftedHypergeomSupportedWeight
    (mixedBaseTotal q δ - b)
    (mixedRowPosOffset δ (next i))
    (mixedRowPosOffset δ (otherRemainingRow i (next i)))
    (mixedRowNegOffset δ (next i))
    (mixedRowNegOffset δ (otherRemainingRow i (next i)))
    r

theorem mixedBaseCompletionWeight_nonneg
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) (b r : Nat) :
    0 ≤ mixedBaseCompletionWeight q δ next i b r := by
  unfold mixedBaseCompletionWeight
  exact twoSidedShiftedHypergeomSupportedWeight_nonneg
    (mixedBaseTotal q δ - b)
    (mixedRowPosOffset δ (next i))
    (mixedRowPosOffset δ (otherRemainingRow i (next i)))
    (mixedRowNegOffset δ (next i))
    (mixedRowNegOffset δ (otherRemainingRow i (next i))) r

theorem mixedBaseCompletionWeight_sum_eq_one
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) {b : Nat} (_hb : b ≤ mixedBaseTotal q δ) :
    (∑ r ∈ Finset.range (mixedBaseTotal q δ - b + 1),
      mixedBaseCompletionWeight q δ next i b r) = 1 := by
  unfold mixedBaseCompletionWeight
  exact twoSidedShiftedHypergeomSupportedWeight_sum_eq_one
    (mixedBaseTotal q δ - b)
    (mixedRowPosOffset δ (next i))
    (mixedRowPosOffset δ (otherRemainingRow i (next i)))
    (mixedRowNegOffset δ (next i))
    (mixedRowNegOffset δ (otherRemainingRow i (next i)))

theorem mixedBaseCompletionWeight_adjacentCdfInterlacing
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) {b : Nat}
    (hb : b ≤ mixedBaseTotal q δ)
    (hb1 : b + 1 ≤ mixedBaseTotal q δ) :
    AdjacentCdfInterlacing (mixedBaseTotal q δ - b)
      (fun r => mixedBaseCompletionWeight q δ next i b r)
      (fun r => mixedBaseCompletionWeight q δ next i (b + 1) r) := by
  let B : Nat := mixedBaseTotal q δ - b
  have hBpos : 0 < B := by
    dsimp [B]
    omega
  let αA : Nat := mixedRowPosOffset δ (next i)
  let βA : Nat := mixedRowPosOffset δ (otherRemainingRow i (next i))
  let αB : Nat := mixedRowNegOffset δ (next i)
  let βB : Nat := mixedRowNegOffset δ (otherRemainingRow i (next i))
  have hBnext : mixedBaseTotal q δ - (b + 1) = B - 1 := by
    dsimp [B]
    omega
  have H :=
    twoSidedShiftedHypergeomAdjacentCdfInequalities_all B αA βA αB βB
  refine
    { diagonal_prefix := ?_
      subdiagonal_prefix := ?_
      total := ?_ }
  · intro u
    have h := H.1 u
    simpa [mixedBaseCompletionWeight, B, αA, βA, αB, βB, hBnext] using h
  · intro u
    have h := H.2 u
    simpa [mixedBaseCompletionWeight, B, αA, βA, αB, βB, hBnext] using h
  · have hLeft :
        ratPrefixInclusive
            (fun r => mixedBaseCompletionWeight q δ next i b r)
            (mixedBaseTotal q δ - b) = 1 := by
      simpa [ratPrefixInclusive] using
        mixedBaseCompletionWeight_sum_eq_one
          (q := q) (δ := δ) (next := next) (i := i) hb
    have hRight :
        ratPrefixStrict
            (fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)
            (mixedBaseTotal q δ - b) = 1 := by
      have hsum :=
        twoSidedShiftedHypergeomSupportedWeight_sum_eq_one
          (B - 1) αA βA αB βB
      have hRange :
          mixedBaseTotal q δ - b - 1 + 1 = mixedBaseTotal q δ - b := by
        dsimp [B] at hBpos ⊢
        omega
      simpa [mixedBaseCompletionWeight, ratPrefixStrict,
        B, αA, βA, αB, βB, hBnext, hRange] using hsum
    rw [hLeft, hRight]

/-- Conditional projection for the mixed count chain in base-count
coordinates.  The state space has total `mixedBaseTotal q δ`; row `i` is
frozen and `next i` receives the base completion count. -/
noncomputable def mixedBaseCountConditionalProjectionReal
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    (x : CountSimplex3 (mixedBaseTotal q δ)) : ℝ :=
  ∑ r : Fin (mixedBaseTotal q δ - countCoord i x + 1),
    (mixedBaseCompletionWeight q δ next i (countCoord i x) r.1 : ℝ) *
      F (linearCountFiberState (mixedBaseTotal q δ) next hnext i x r)

noncomputable def mixedBaseCountHeatBathOperatorReal
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    (x : CountSimplex3 (mixedBaseTotal q δ)) : ℝ :=
  (∑ i : Fin 3,
      mixedBaseCountConditionalProjectionReal q δ next hnext i F x) / 3

noncomputable def mixedBaseCountConditionalProjectionRealAtSource
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    (b : Nat) (hb : b ≤ mixedBaseTotal q δ) : ℝ :=
  ∑ r : Fin (mixedBaseTotal q δ - b + 1),
    (mixedBaseCompletionWeight q δ next i b r.1 : ℝ) *
      F (countSimplex3WithFrozenTarget
        (N := mixedBaseTotal q δ) i (next i) b r.1
        hb (hnext i) (Nat.le_of_lt_succ r.2))

theorem mixedBaseCountConditionalProjectionRealAtSource_congr_proof
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    {b : Nat} (hb hb' : b ≤ mixedBaseTotal q δ) :
    mixedBaseCountConditionalProjectionRealAtSource
        q δ next hnext i F b hb =
      mixedBaseCountConditionalProjectionRealAtSource
        q δ next hnext i F b hb' := by
  unfold mixedBaseCountConditionalProjectionRealAtSource
  apply Finset.sum_congr rfl
  intro r _
  congr 1

theorem mixedBaseCountConditionalProjectionRealAtSource_congr
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    {b c : Nat} (hb : b ≤ mixedBaseTotal q δ)
    (hc : c ≤ mixedBaseTotal q δ) (hbc : b = c) :
    mixedBaseCountConditionalProjectionRealAtSource
        q δ next hnext i F b hb =
      mixedBaseCountConditionalProjectionRealAtSource
        q δ next hnext i F c hc := by
  subst c
  exact
    mixedBaseCountConditionalProjectionRealAtSource_congr_proof
      q δ next hnext i F hb hc

theorem mixedBaseCountConditionalProjectionReal_eq_atSource
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    (x : CountSimplex3 (mixedBaseTotal q δ)) :
    mixedBaseCountConditionalProjectionReal q δ next hnext i F x =
      mixedBaseCountConditionalProjectionRealAtSource
        q δ next hnext i F (countCoord i x) (countCoord_le_total i x) := by
  rfl

theorem mixedBaseCountConditionalProjectionReal_eq_of_countCoord_eq
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    {x y : CountSimplex3 (mixedBaseTotal q δ)}
    (hxy : countCoord i x = countCoord i y) :
    mixedBaseCountConditionalProjectionReal q δ next hnext i F x =
      mixedBaseCountConditionalProjectionReal q δ next hnext i F y := by
  rw [mixedBaseCountConditionalProjectionReal_eq_atSource
      (q := q) (δ := δ) (next := next) hnext i F x,
    mixedBaseCountConditionalProjectionReal_eq_atSource
      (q := q) (δ := δ) (next := next) hnext i F y]
  exact
    mixedBaseCountConditionalProjectionRealAtSource_congr
      q δ next hnext i F (countCoord_le_total i x)
      (countCoord_le_total i y) hxy

theorem mixedBaseCountConditionalProjectionReal_eq_canonical
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    (x : CountSimplex3 (mixedBaseTotal q δ)) :
    mixedBaseCountConditionalProjectionReal q δ next hnext i F x =
      mixedBaseCountConditionalProjectionReal q δ next hnext i F
        (countSimplex3WithCoord
          (N := mixedBaseTotal q δ) i (countCoord i x)
          (countCoord_le_total i x)) := by
  apply mixedBaseCountConditionalProjectionReal_eq_of_countCoord_eq
  simp

noncomputable def mixedBaseCountConditionalProjectionRealAtCoord
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    (b : Nat) (hb : b ≤ mixedBaseTotal q δ) : ℝ :=
  mixedBaseCountConditionalProjectionReal q δ next hnext i F
    (countSimplex3WithCoord (N := mixedBaseTotal q δ) i b hb)

theorem mixedBaseCountConditionalProjectionRealAtCoord_congr_proof
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ)
    {b : Nat} (hb hb' : b ≤ mixedBaseTotal q δ) :
    mixedBaseCountConditionalProjectionRealAtCoord
        q δ next hnext i F b hb =
      mixedBaseCountConditionalProjectionRealAtCoord
        q δ next hnext i F b hb' := by
  unfold mixedBaseCountConditionalProjectionRealAtCoord
  apply mixedBaseCountConditionalProjectionReal_eq_of_countCoord_eq
  simp

/-- One-dimensional adjacent completion coupling for the base-count mixed
chain.  This is built from the canonical CDF coupling and has nearest-neighbor
support. -/
structure MixedBaseAdjacentCompletionWeightCouplingData
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) {b : Nat}
    (hb : b ≤ mixedBaseTotal q δ)
    (hb1 : b + 1 ≤ mixedBaseTotal q δ) where
  weight :
    Fin (mixedBaseTotal q δ -
        countCoord i
          (countSimplex3WithCoord
            (N := mixedBaseTotal q δ) i b hb) + 1) →
      Fin (mixedBaseTotal q δ -
        countCoord i
          (countSimplex3WithCoord
            (N := mixedBaseTotal q δ) i (b + 1) hb1) + 1) → Rat
  weight_nonneg : ∀ t u, 0 ≤ weight t u
  left_marginal :
    ∀ t,
      (∑ u : Fin (mixedBaseTotal q δ -
          countCoord i
            (countSimplex3WithCoord
              (N := mixedBaseTotal q δ) i (b + 1) hb1) + 1),
        weight t u) =
        mixedBaseCompletionWeight q δ next i b t.1
  right_marginal :
    ∀ u,
      (∑ t : Fin (mixedBaseTotal q δ -
          countCoord i
            (countSimplex3WithCoord
              (N := mixedBaseTotal q δ) i b hb) + 1),
        weight t u) =
        mixedBaseCompletionWeight q δ next i (b + 1) u.1
  support_adjacent :
    ∀ t u, weight t u ≠ 0 → t.1 = u.1 ∨ t.1 = u.1 + 1

noncomputable def mixedBaseAdjacentCompletionWeightCouplingData_of_cdfInterlacing
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    (i : Fin 3) {b : Nat}
    (hb : b ≤ mixedBaseTotal q δ)
    (hb1 : b + 1 ≤ mixedBaseTotal q δ)
    (I : AdjacentCdfInterlacing (mixedBaseTotal q δ - b)
      (fun r => mixedBaseCompletionWeight q δ next i b r)
      (fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)) :
    MixedBaseAdjacentCompletionWeightCouplingData q δ next i hb hb1 where
  weight := fun t u =>
    adjacentCdfCouplingWeight
      (fun r => mixedBaseCompletionWeight q δ next i b r)
      (fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)
      t.1 u.1
  weight_nonneg := by
    intro t u
    have huBound : u.1 < mixedBaseTotal q δ - b := by
      have hu := u.2
      simp at hu
      omega
    let u' : Fin (mixedBaseTotal q δ - b) := ⟨u.1, huBound⟩
    exact
      adjacentCdfCouplingWeight_nonneg_at
        (L := fun r => mixedBaseCompletionWeight q δ next i b r)
        (R := fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)
        (t := t.1) (u := u.1)
        (I.diagonal_prefix u') (I.subdiagonal_prefix u')
  left_marginal := by
    intro t
    rcases t with ⟨t, ht⟩
    have hM : 0 < mixedBaseTotal q δ - b := by omega
    have htBound : t < mixedBaseTotal q δ - b + 1 := by
      simp at ht
      omega
    let t' : Fin (mixedBaseTotal q δ - b + 1) := ⟨t, htBound⟩
    have h :=
      adjacentCdfCouplingWeight_row_marginal
        (M := mixedBaseTotal q δ - b) hM
        (L := fun r => mixedBaseCompletionWeight q δ next i b r)
        (R := fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)
        I.total t'
    rw [Fin.sum_univ_eq_sum_range
      (fun u : Nat =>
        adjacentCdfCouplingWeight
          (fun r => mixedBaseCompletionWeight q δ next i b r)
          (fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)
          t u)] at h
    rw [Fin.sum_univ_eq_sum_range
      (fun u : Nat =>
        adjacentCdfCouplingWeight
          (fun r => mixedBaseCompletionWeight q δ next i b r)
          (fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)
          t u)]
    simpa [t', countSimplex3WithCoord_coord,
      show mixedBaseTotal q δ - (b + 1) + 1 =
        mixedBaseTotal q δ - b by omega] using h
  right_marginal := by
    intro u
    rcases u with ⟨u, hu⟩
    have huBound : u < mixedBaseTotal q δ - b := by
      simp at hu
      omega
    let u' : Fin (mixedBaseTotal q δ - b) := ⟨u, huBound⟩
    have h :=
      adjacentCdfCouplingWeight_col_marginal
        (M := mixedBaseTotal q δ - b)
        (L := fun r => mixedBaseCompletionWeight q δ next i b r)
        (R := fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)
        u'
    rw [Fin.sum_univ_eq_sum_range
      (fun t : Nat =>
        adjacentCdfCouplingWeight
          (fun r => mixedBaseCompletionWeight q δ next i b r)
          (fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)
          t u)] at h
    rw [Fin.sum_univ_eq_sum_range
      (fun t : Nat =>
        adjacentCdfCouplingWeight
          (fun r => mixedBaseCompletionWeight q δ next i b r)
          (fun r => mixedBaseCompletionWeight q δ next i (b + 1) r)
          t u)]
    simpa [u', countSimplex3WithCoord_coord] using h
  support_adjacent := by
    intro t u hweight
    exact adjacentCdfCouplingWeight_support hweight

noncomputable def mixedBaseAdjacentCompletionWeightCouplingData
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) {b : Nat}
    (hb : b ≤ mixedBaseTotal q δ)
    (hb1 : b + 1 ≤ mixedBaseTotal q δ) :
    MixedBaseAdjacentCompletionWeightCouplingData q δ next i hb hb1 :=
  mixedBaseAdjacentCompletionWeightCouplingData_of_cdfInterlacing
    (q := q) (δ := δ) (next := next) i hb hb1
    (mixedBaseCompletionWeight_adjacentCdfInterlacing
      q δ next i hb hb1)

/-- Fiber coupling for the base-coordinate mixed count chain. -/
structure MixedBaseCountFiberCouplingData
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3)
    (x y : CountSimplex3 (mixedBaseTotal q δ)) where
  weight :
    Fin (mixedBaseTotal q δ - countCoord i x + 1) →
      Fin (mixedBaseTotal q δ - countCoord i y + 1) → Rat
  weight_nonneg : ∀ t u, 0 ≤ weight t u
  left_marginal :
    ∀ t,
      (∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
        weight t u) =
        mixedBaseCompletionWeight q δ next i (countCoord i x) t.1
  right_marginal :
    ∀ u,
      (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
        weight t u) =
        mixedBaseCompletionWeight q δ next i (countCoord i y) u.1
  support_distance :
    ∀ t u, weight t u ≠ 0 →
      countGraphDistance
          (linearCountFiberState (mixedBaseTotal q δ) next hnext i x t)
          (linearCountFiberState (mixedBaseTotal q δ) next hnext i y u) ≤
        (natAbsDiff (countCoord i x) (countCoord i y) : Rat)

def MixedBaseCountAdjacentFiberCouplings
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ b : Nat,
    ∀ (hb : b ≤ mixedBaseTotal q δ),
    ∀ (hb1 : b + 1 ≤ mixedBaseTotal q δ),
      Nonempty
        (MixedBaseCountFiberCouplingData q δ next hnext i
          (countSimplex3WithCoord
            (N := mixedBaseTotal q δ) i b hb)
          (countSimplex3WithCoord
            (N := mixedBaseTotal q δ) i (b + 1) hb1))

noncomputable def mixedBaseCountAdjacentFiberCouplingData_of_completionWeightCoupling
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (i : Fin 3) {b : Nat}
    (hb : b ≤ mixedBaseTotal q δ)
    (hb1 : b + 1 ≤ mixedBaseTotal q δ)
    (C : MixedBaseAdjacentCompletionWeightCouplingData q δ next i hb hb1) :
    MixedBaseCountFiberCouplingData q δ next hnext i
      (countSimplex3WithCoord
        (N := mixedBaseTotal q δ) i b hb)
      (countSimplex3WithCoord
        (N := mixedBaseTotal q δ) i (b + 1) hb1) where
  weight := C.weight
  weight_nonneg := C.weight_nonneg
  left_marginal := by
    intro t
    simpa [countSimplex3WithCoord_coord] using C.left_marginal t
  right_marginal := by
    intro u
    simpa [countSimplex3WithCoord_coord] using C.right_marginal u
  support_distance := by
    intro t u hweight
    have ht : t.1 ≤ mixedBaseTotal q δ - b := by
      have ht' : t.1 ≤
          mixedBaseTotal q δ -
            countCoord i
              (countSimplex3WithCoord
                (N := mixedBaseTotal q δ) i b hb) :=
        Nat.le_of_lt_succ t.2
      simpa using ht'
    have hu : u.1 ≤ mixedBaseTotal q δ - (b + 1) := by
      have hu' : u.1 ≤
          mixedBaseTotal q δ -
            countCoord i
              (countSimplex3WithCoord
                (N := mixedBaseTotal q δ) i (b + 1) hb1) :=
        Nat.le_of_lt_succ u.2
      simpa using hu'
    have hdist :
        countGraphDistance
            (countSimplex3WithFrozenTarget
              (N := mixedBaseTotal q δ) i (next i) b t.1
              hb (hnext i) ht)
            (countSimplex3WithFrozenTarget
              (N := mixedBaseTotal q δ) i (next i) (b + 1) u.1
              hb1 (hnext i) hu) ≤
          1 :=
      countGraphDistance_adjacent_frozenTarget_le_one
        (N := mixedBaseTotal q δ) (i := i) (target := next i)
        hb hb1 (hnext i) ht hu (C.support_adjacent t u hweight)
    have hDeltaNat : natAbsDiff b (b + 1) = 1 := by
      simp [natAbsDiff]
    simpa [linearCountFiberState, hDeltaNat] using hdist

noncomputable def mixedBaseCountAdjacentFiberCouplings_of_cdf
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i} :
    MixedBaseCountAdjacentFiberCouplings q δ next hnext := by
  intro i b hb hb1
  exact
    ⟨mixedBaseCountAdjacentFiberCouplingData_of_completionWeightCoupling
      (q := q) (δ := δ) (next := next) (hnext := hnext)
      i hb hb1
      (mixedBaseAdjacentCompletionWeightCouplingData
        q δ next i hb hb1)⟩

theorem mixedBaseCountCompletionWeight_fin_sum_eq_one
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) (x : CountSimplex3 (mixedBaseTotal q δ)) :
    (∑ r : Fin (mixedBaseTotal q δ - countCoord i x + 1),
      mixedBaseCompletionWeight q δ next i (countCoord i x) r.1) = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact
    mixedBaseCompletionWeight_sum_eq_one
      (q := q) (δ := δ) (next := next) (i := i)
      (b := countCoord i x) (countCoord_le_total i x)

def MixedBaseCountConditionalProjectionCoordLipschitzReal
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3,
    ∀ F : CountSimplex3 (mixedBaseTotal q δ) → ℝ, ∀ L : ℝ,
      0 ≤ L →
        LipschitzWithReal
            (countGraphDistance (N := mixedBaseTotal q δ)) L F →
          ∀ x y : CountSimplex3 (mixedBaseTotal q δ),
            |mixedBaseCountConditionalProjectionReal q δ next hnext i F x -
              mixedBaseCountConditionalProjectionReal q δ next hnext i F y| ≤
                L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ)

def MixedBaseCountHeatBathContractsReal
    (q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (c : ℝ) : Prop :=
  OperatorLipschitzContractionReal
    (Ω := CountSimplex3 (mixedBaseTotal q δ))
    (fun F : CountSimplex3 (mixedBaseTotal q δ) → ℝ =>
      mixedBaseCountHeatBathOperatorReal q δ next hnext F)
    (countGraphDistance (N := mixedBaseTotal q δ)) c

theorem mixedBaseCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    {i : Fin 3} {x y : CountSimplex3 (mixedBaseTotal q δ)}
    (C : MixedBaseCountFiberCouplingData q δ next hnext i x y)
    (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF :
      LipschitzWithReal
        (countGraphDistance (N := mixedBaseTotal q δ)) L F) :
    |mixedBaseCountConditionalProjectionReal q δ next hnext i F x -
      mixedBaseCountConditionalProjectionReal q δ next hnext i F y| ≤
        L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ) := by
  classical
  let X :
      Fin (mixedBaseTotal q δ - countCoord i x + 1) →
        CountSimplex3 (mixedBaseTotal q δ) :=
    fun t => linearCountFiberState (mixedBaseTotal q δ) next hnext i x t
  let Y :
      Fin (mixedBaseTotal q δ - countCoord i y + 1) →
        CountSimplex3 (mixedBaseTotal q δ) :=
    fun u => linearCountFiberState (mixedBaseTotal q δ) next hnext i y u
  let delta : ℝ := (natAbsDiff (countCoord i x) (countCoord i y) : ℝ)
  have hAvgX :
      mixedBaseCountConditionalProjectionReal q δ next hnext i F x =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t) := by
    unfold mixedBaseCountConditionalProjectionReal
    change
      (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
        (mixedBaseCompletionWeight q δ next i (countCoord i x) t.1 : ℝ) *
          F (X t)) =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t)
    calc
      (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
        (mixedBaseCompletionWeight q δ next i (countCoord i x) t.1 : ℝ) *
          F (X t))
          =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          (∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ)) * F (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          have hleft :
              (∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
                (C.weight t u : ℝ)) =
                (mixedBaseCompletionWeight q δ next i
                  (countCoord i x) t.1 : ℝ) := by
            exact_mod_cast C.left_marginal t
          rw [hleft]
      _ =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
  have hAvgY :
      mixedBaseCountConditionalProjectionReal q δ next hnext i F y =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * F (Y u) := by
    unfold mixedBaseCountConditionalProjectionReal
    change
      (∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
        (mixedBaseCompletionWeight q δ next i (countCoord i y) u.1 : ℝ) *
          F (Y u)) =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * F (Y u)
    calc
      (∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
        (mixedBaseCompletionWeight q δ next i (countCoord i y) u.1 : ℝ) *
          F (Y u))
          =
        ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
          (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
            (C.weight t u : ℝ)) * F (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          have hright :
              (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
                (C.weight t u : ℝ)) =
                (mixedBaseCompletionWeight q δ next i
                  (countCoord i y) u.1 : ℝ) := by
            exact_mod_cast C.right_marginal u
          rw [hright]
      _ =
        ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
          ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
            (C.weight t u : ℝ) * F (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul]
      _ =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * F (Y u) := by
          rw [Finset.sum_comm]
  have hDiff :
      mixedBaseCountConditionalProjectionReal q δ next hnext i F x -
          mixedBaseCountConditionalProjectionReal q δ next hnext i F y =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u)) := by
    rw [hAvgX, hAvgY]
    calc
      (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t)) -
          (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
            ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
              (C.weight t u : ℝ) * F (Y u))
          =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ((∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
              (C.weight t u : ℝ) * F (X t)) -
            (∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
              (C.weight t u : ℝ) * F (Y u))) := by
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            ((C.weight t u : ℝ) * F (X t) -
              (C.weight t u : ℝ) * F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro u _
          ring
  have hAbsSum :
      |∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u))| ≤
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            |(C.weight t u : ℝ) * (F (X t) - F (Y u))| := by
    calc
      |∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u))|
          ≤
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          |∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            |(C.weight t u : ℝ) * (F (X t) - F (Y u))| := by
          apply Finset.sum_le_sum
          intro t _
          exact Finset.abs_sum_le_sum_abs _ _
  have hTerm :
      ∀ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
        ∀ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
          |(C.weight t u : ℝ) * (F (X t) - F (Y u))| ≤
            (C.weight t u : ℝ) * (L * delta) := by
    intro t u
    have hwNonnegRat : 0 ≤ C.weight t u := C.weight_nonneg t u
    have hwNonneg : 0 ≤ (C.weight t u : ℝ) := by
      exact_mod_cast hwNonnegRat
    by_cases hwZero : C.weight t u = 0
    · simp [hwZero]
    · rw [abs_mul, abs_of_nonneg hwNonneg]
      have hfd :
          |F (X t) - F (Y u)| ≤
            L * (countGraphDistance (X t) (Y u) : ℝ) :=
        hF (X t) (Y u)
      have hdRat : countGraphDistance (X t) (Y u) ≤
          (natAbsDiff (countCoord i x) (countCoord i y) : Rat) :=
        C.support_distance t u hwZero
      have hd :
          (countGraphDistance (X t) (Y u) : ℝ) ≤ delta := by
        have hd' :
            (countGraphDistance (X t) (Y u) : ℝ) ≤
              ((natAbsDiff (countCoord i x) (countCoord i y) : Rat) : ℝ) := by
          exact_mod_cast hdRat
        have hCast :
            ((natAbsDiff (countCoord i x) (countCoord i y) : Rat) : ℝ) =
              (natAbsDiff (countCoord i x) (countCoord i y) : ℝ) := by
          norm_num
        rw [hCast] at hd'
        simpa [delta] using hd'
      have hLd :
          L * (countGraphDistance (X t) (Y u) : ℝ) ≤ L * delta :=
        mul_le_mul_of_nonneg_left hd hL
      exact mul_le_mul_of_nonneg_left (hfd.trans hLd) hwNonneg
  have hWeighted :
      (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            |(C.weight t u : ℝ) * (F (X t) - F (Y u))|) ≤
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * (L * delta) := by
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro u _
    exact hTerm t u
  have hWeightTotal :
      (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ)) = 1 := by
    calc
      (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ))
          =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          (mixedBaseCompletionWeight q δ next i
            (countCoord i x) t.1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro t _
          exact_mod_cast C.left_marginal t
      _ = 1 := by
          exact_mod_cast
            mixedBaseCountCompletionWeight_fin_sum_eq_one
              (q := q) (δ := δ) (next := next) i x
  have hConst :
      (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * (L * delta)) =
        L * delta := by
    calc
      (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ) * (L * delta))
          =
        ∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          (∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ)) * (L * delta) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
      _ =
        (∑ t : Fin (mixedBaseTotal q δ - countCoord i x + 1),
          ∑ u : Fin (mixedBaseTotal q δ - countCoord i y + 1),
            (C.weight t u : ℝ)) * (L * delta) := by
          rw [Finset.sum_mul]
      _ = L * delta := by
          rw [hWeightTotal]
          ring
  rw [hDiff]
  exact hAbsSum.trans (hWeighted.trans (le_of_eq hConst))

theorem mixedBaseCountConditionalProjectionReal_adjacentCoordLipschitz_of_coupling
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (i : Fin 3) {b : Nat}
    (hb : b ≤ mixedBaseTotal q δ)
    (hb1 : b + 1 ≤ mixedBaseTotal q δ)
    (C : MixedBaseCountFiberCouplingData q δ next hnext i
      (countSimplex3WithCoord
        (N := mixedBaseTotal q δ) i b hb)
      (countSimplex3WithCoord
        (N := mixedBaseTotal q δ) i (b + 1) hb1))
    (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF :
      LipschitzWithReal
        (countGraphDistance (N := mixedBaseTotal q δ)) L F) :
    |mixedBaseCountConditionalProjectionReal q δ next hnext i F
        (countSimplex3WithCoord
          (N := mixedBaseTotal q δ) i b hb) -
      mixedBaseCountConditionalProjectionReal q δ next hnext i F
        (countSimplex3WithCoord
          (N := mixedBaseTotal q δ) i (b + 1) hb1)| ≤ L := by
  have h :=
    mixedBaseCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
      (q := q) (δ := δ) (next := next) (hnext := hnext)
      C F L hL hF
  have hDeltaNat : natAbsDiff b (b + 1) = 1 := by
    simp [natAbsDiff]
  simpa [hDeltaNat] using h

theorem mixedBaseCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedBaseCountAdjacentFiberCouplings q δ next hnext)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF :
      LipschitzWithReal
        (countGraphDistance (N := mixedBaseTotal q δ)) L F) :
    ∀ (r b : Nat) (hbr : b + r ≤ mixedBaseTotal q δ),
      |mixedBaseCountConditionalProjectionRealAtCoord
          q δ next hnext i F b ((Nat.le_add_right b r).trans hbr) -
        mixedBaseCountConditionalProjectionRealAtCoord
          q δ next hnext i F (b + r) hbr| ≤
        L * (r : ℝ)
  | 0, b, hbr => by
      simp
  | r + 1, b, hbr => by
      have hbrMid : b + r ≤ mixedBaseTotal q δ := by omega
      have hbrStep : (b + r) + 1 ≤ mixedBaseTotal q δ := by omega
      have hIH :=
        mixedBaseCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
          (q := q) (δ := δ) (next := next) (hnext := hnext)
          hAdj i F L hL hF r b hbrMid
      rcases hAdj i (b + r) hbrMid hbrStep with ⟨C⟩
      have hStep :
          |mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F (b + r) hbrMid -
            mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F ((b + r) + 1) hbrStep| ≤
            L := by
        simpa [mixedBaseCountConditionalProjectionRealAtCoord] using
          mixedBaseCountConditionalProjectionReal_adjacentCoordLipschitz_of_coupling
            (q := q) (δ := δ) (next := next) (hnext := hnext)
            i hbrMid hbrStep C F L hL hF
      have hEnd :
          mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F (b + (r + 1)) hbr =
            mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F ((b + r) + 1) hbrStep := by
        apply mixedBaseCountConditionalProjectionRealAtCoord_congr_proof
      have hTri :
          |mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F b
              ((Nat.le_add_right b (r + 1)).trans hbr) -
            mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F (b + (r + 1)) hbr| ≤
            |mixedBaseCountConditionalProjectionRealAtCoord
                q δ next hnext i F b
                ((Nat.le_add_right b r).trans hbrMid) -
              mixedBaseCountConditionalProjectionRealAtCoord
                q δ next hnext i F (b + r) hbrMid| +
            |mixedBaseCountConditionalProjectionRealAtCoord
                q δ next hnext i F (b + r) hbrMid -
              mixedBaseCountConditionalProjectionRealAtCoord
                q δ next hnext i F ((b + r) + 1) hbrStep| := by
        rw [hEnd]
        have hStart :
            mixedBaseCountConditionalProjectionRealAtCoord
                q δ next hnext i F b
                ((Nat.le_add_right b (r + 1)).trans hbr) =
              mixedBaseCountConditionalProjectionRealAtCoord
                q δ next hnext i F b
                ((Nat.le_add_right b r).trans hbrMid) :=
          mixedBaseCountConditionalProjectionRealAtCoord_congr_proof
            q δ next hnext i F _ _
        rw [hStart]
        have hdecomp :
            mixedBaseCountConditionalProjectionRealAtCoord
                q δ next hnext i F b
                ((Nat.le_add_right b r).trans hbrMid) -
              mixedBaseCountConditionalProjectionRealAtCoord
                q δ next hnext i F ((b + r) + 1) hbrStep =
              (mixedBaseCountConditionalProjectionRealAtCoord
                  q δ next hnext i F b
                  ((Nat.le_add_right b r).trans hbrMid) -
                mixedBaseCountConditionalProjectionRealAtCoord
                  q δ next hnext i F (b + r) hbrMid) +
              (mixedBaseCountConditionalProjectionRealAtCoord
                  q δ next hnext i F (b + r) hbrMid -
                mixedBaseCountConditionalProjectionRealAtCoord
                  q δ next hnext i F ((b + r) + 1) hbrStep) := by
          ring
        rw [hdecomp]
        exact abs_add_le _ _
      calc
        |mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F b
            ((Nat.le_add_right b (r + 1)).trans hbr) -
          mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F (b + (r + 1)) hbr|
            ≤
          |mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F b
              ((Nat.le_add_right b r).trans hbrMid) -
            mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F (b + r) hbrMid| +
          |mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F (b + r) hbrMid -
            mixedBaseCountConditionalProjectionRealAtCoord
              q δ next hnext i F ((b + r) + 1) hbrStep| := hTri
        _ ≤ L * (r : ℝ) + L := add_le_add hIH hStep
        _ = L * ((r + 1 : Nat) : ℝ) := by
          norm_num
          ring

theorem mixedBaseCountConditionalProjectionRealAtCoord_lipschitz_of_adjacentCouplings
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedBaseCountAdjacentFiberCouplings q δ next hnext)
    (i : Fin 3) (F : CountSimplex3 (mixedBaseTotal q δ) → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF :
      LipschitzWithReal
        (countGraphDistance (N := mixedBaseTotal q δ)) L F)
    {a b : Nat} (ha : a ≤ mixedBaseTotal q δ)
    (hb : b ≤ mixedBaseTotal q δ) :
    |mixedBaseCountConditionalProjectionRealAtCoord
        q δ next hnext i F a ha -
      mixedBaseCountConditionalProjectionRealAtCoord
        q δ next hnext i F b hb| ≤
      L * (natAbsDiff a b : ℝ) := by
  by_cases hab : a ≤ b
  · have har : a + (b - a) ≤ mixedBaseTotal q δ := by omega
    have hfwd :=
      mixedBaseCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
        (q := q) (δ := δ) (next := next) (hnext := hnext)
        hAdj i F L hL hF (b - a) a har
    have hStart :
        mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) =
          mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F a ha :=
      mixedBaseCountConditionalProjectionRealAtCoord_congr_proof
        q δ next hnext i F _ _
    have hEnd :
        mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F (a + (b - a)) har =
          mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F b hb := by
      unfold mixedBaseCountConditionalProjectionRealAtCoord
      apply mixedBaseCountConditionalProjectionReal_eq_of_countCoord_eq
      simp
      omega
    calc
      |mixedBaseCountConditionalProjectionRealAtCoord
          q δ next hnext i F a ha -
        mixedBaseCountConditionalProjectionRealAtCoord
          q δ next hnext i F b hb|
          =
        |mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) -
          mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F (a + (b - a)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((b - a : Nat) : ℝ) := hfwd
      _ = L * (natAbsDiff a b : ℝ) := by
          simp [natAbsDiff, hab]
  · have hba : b ≤ a := by omega
    have har : b + (a - b) ≤ mixedBaseTotal q δ := by omega
    have hfwd :=
      mixedBaseCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
        (q := q) (δ := δ) (next := next) (hnext := hnext)
        hAdj i F L hL hF (a - b) b har
    have hStart :
        mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) =
          mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F b hb :=
      mixedBaseCountConditionalProjectionRealAtCoord_congr_proof
        q δ next hnext i F _ _
    have hEnd :
        mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F (b + (a - b)) har =
          mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F a ha := by
      unfold mixedBaseCountConditionalProjectionRealAtCoord
      apply mixedBaseCountConditionalProjectionReal_eq_of_countCoord_eq
      simp
      omega
    calc
      |mixedBaseCountConditionalProjectionRealAtCoord
          q δ next hnext i F a ha -
        mixedBaseCountConditionalProjectionRealAtCoord
          q δ next hnext i F b hb|
          =
        |mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F b hb -
          mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F a ha| := by
          rw [abs_sub_comm]
      _ =
        |mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) -
          mixedBaseCountConditionalProjectionRealAtCoord
            q δ next hnext i F (b + (a - b)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((a - b : Nat) : ℝ) := hfwd
      _ = L * (natAbsDiff a b : ℝ) := by
          simp [natAbsDiff, hab]

theorem mixedBaseCountConditionalProjectionReal_coordLipschitz_of_adjacentCouplings
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedBaseCountAdjacentFiberCouplings q δ next hnext) :
    MixedBaseCountConditionalProjectionCoordLipschitzReal
      q δ next hnext := by
  intro i F L hL hF x y
  rw [mixedBaseCountConditionalProjectionReal_eq_canonical
      (q := q) (δ := δ) (next := next) hnext i F x,
    mixedBaseCountConditionalProjectionReal_eq_canonical
      (q := q) (δ := δ) (next := next) hnext i F y]
  exact
    mixedBaseCountConditionalProjectionRealAtCoord_lipschitz_of_adjacentCouplings
      (q := q) (δ := δ) (next := next) (hnext := hnext)
      hAdj i F L hL hF
      (countCoord_le_total i x) (countCoord_le_total i y)

theorem mixedBaseCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCond :
      MixedBaseCountConditionalProjectionCoordLipschitzReal
        q δ next hnext) :
    MixedBaseCountHeatBathContractsReal
      q δ next hnext ((2 : ℝ) / 3) := by
  intro F L hL hF x y
  have hAvg :
      |mixedBaseCountHeatBathOperatorReal q δ next hnext F x -
        mixedBaseCountHeatBathOperatorReal q δ next hnext F y| ≤
        (∑ i : Fin 3,
          |mixedBaseCountConditionalProjectionReal q δ next hnext i F x -
            mixedBaseCountConditionalProjectionReal q δ next hnext i F y|) / 3 := by
    unfold mixedBaseCountHeatBathOperatorReal
    have hDiff :
        (∑ i : Fin 3,
            mixedBaseCountConditionalProjectionReal q δ next hnext i F x) / 3 -
            (∑ i : Fin 3,
              mixedBaseCountConditionalProjectionReal q δ next hnext i F y) / 3 =
          (∑ i : Fin 3,
            (mixedBaseCountConditionalProjectionReal q δ next hnext i F x -
              mixedBaseCountConditionalProjectionReal q δ next hnext i F y)) / 3 := by
      have hSumSub :
          (∑ i : Fin 3,
            (mixedBaseCountConditionalProjectionReal q δ next hnext i F x -
              mixedBaseCountConditionalProjectionReal q δ next hnext i F y)) =
            (∑ i : Fin 3,
              mixedBaseCountConditionalProjectionReal q δ next hnext i F x) -
              (∑ i : Fin 3,
                mixedBaseCountConditionalProjectionReal q δ next hnext i F y) := by
        rw [Finset.sum_sub_distrib]
      rw [hSumSub]
      ring
    rw [hDiff, abs_div]
    have hThree : |(3 : ℝ)| = 3 := by norm_num
    rw [hThree]
    exact div_le_div_of_nonneg_right
      (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  have hEach :
      (∑ i : Fin 3,
          |mixedBaseCountConditionalProjectionReal q δ next hnext i F x -
            mixedBaseCountConditionalProjectionReal q δ next hnext i F y|) ≤
        ∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact hCond i F L hL hF x y
  have hDiv :
      (∑ i : Fin 3,
          |mixedBaseCountConditionalProjectionReal q δ next hnext i F x -
            mixedBaseCountConditionalProjectionReal q δ next hnext i F y|) / 3 ≤
        (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ)) / 3 := by
    exact div_le_div_of_nonneg_right hEach (by norm_num)
  have hTarget :
      (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ)) / 3 =
        (((2 : ℝ) / 3) * L) * (countGraphDistance x y : ℝ) := by
    unfold countGraphDistance countL1Distance
    rw [← Finset.mul_sum]
    norm_num
    ring
  exact le_trans hAvg (le_trans hDiv (le_of_eq hTarget))

theorem mixedBaseCountHeatBathContractsReal_of_adjacentCouplings
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedBaseCountAdjacentFiberCouplings q δ next hnext) :
    MixedBaseCountHeatBathContractsReal
      q δ next hnext ((2 : ℝ) / 3) :=
  mixedBaseCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    (q := q) (δ := δ) (next := next) (hnext := hnext)
    (mixedBaseCountConditionalProjectionReal_coordLipschitz_of_adjacentCouplings
      (q := q) (δ := δ) (next := next) (hnext := hnext) hAdj)

theorem mixedBaseCountHeatBathContractsReal_of_cdf
    {q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i} :
    MixedBaseCountHeatBathContractsReal
      q δ next hnext ((2 : ℝ) / 3) :=
  mixedBaseCountHeatBathContractsReal_of_adjacentCouplings
    (q := q) (δ := δ) (next := next) (hnext := hnext)
    (mixedBaseCountAdjacentFiberCouplings_of_cdf
      (q := q) (δ := δ) (next := next) (hnext := hnext))

theorem mixedCompletionNormalizer_prefixTerm_eq_zero
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {i : Fin 3} (x : MixedFeasibleCountState p q δ)
    {t : Nat} (ht : t < mixedRowNegOffset δ (next i)) :
    ((Nat.choose
        (p - mixedLinearA p δ i (countCoord i x.1))
        (mixedLinearA p δ (next i) t) *
      Nat.choose (q - countCoord i x.1) t : Nat) : Rat) = 0 := by
  have hA :
      mixedLinearA p δ (next i) t = p + 1 :=
    mixedLinearA_eq_succ_of_lt_negOffset
      (p := p) (δ := δ) (i := next i) (s := t) ht
  have hTop : p - mixedLinearA p δ i (countCoord i x.1) < p + 1 := by
    omega
  rw [hA, Nat.choose_eq_zero_of_lt hTop]
  simp

theorem mixedCompletionNormalizer_middleTerm_eq_twoSided
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {i : Fin 3} (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : next i ∈ remainingRows i)
    (x : MixedFeasibleCountState p q δ) (r : Nat) :
    ((Nat.choose
        (p - mixedLinearA p δ i (countCoord i x.1))
        (mixedLinearA p δ (next i)
          (mixedRowNegOffset δ (next i) + r)) *
      Nat.choose (q - countCoord i x.1)
        (mixedRowNegOffset δ (next i) + r) : Nat) : Rat) =
      twoSidedShiftedHypergeomNumerator
        (mixedBaseTotal q δ -
          mixedRowBaseCount δ i (countCoord i x.1))
        (mixedRowPosOffset δ (next i))
        (mixedRowPosOffset δ (otherRemainingRow i (next i)))
        (mixedRowNegOffset δ (next i))
        (mixedRowNegOffset δ (otherRemainingRow i (next i)))
        r := by
  let right := otherRemainingRow i (next i)
  have hright : right ∈ remainingRows i :=
    otherRemainingRow_mem hnext
  have hne : next i ≠ right :=
    (otherRemainingRow_ne_left hnext).symm
  have hP_remaining :=
    mixedBaseRemaining_add_posOffsets_eq_p_sub_of_state
      (p := p) (q := q) (δ := δ) (i := i)
      (left := next i) (right := right) hp hnext hright hne x
  have hQ_remaining :=
    mixedBaseRemaining_add_negOffsets_eq_q_sub_of_state
      (p := p) (q := q) (δ := δ) (i := i)
      (left := next i) (right := right) hnext hright hne x
  have hAleft :
      mixedLinearA p δ (next i)
          (mixedRowNegOffset δ (next i) + r) =
        r + mixedRowPosOffset δ (next i) := by
    have h :=
      mixedLinearA_eq_sub_negOffset_add_posOffset_of_ge_negOffset
        (p := p) (δ := δ) (i := next i)
        (s := mixedRowNegOffset δ (next i) + r) (by omega)
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  unfold twoSidedShiftedHypergeomNumerator
    twoSidedShiftedHypergeomNumeratorNat
  rw [← hP_remaining, ← hQ_remaining, hAleft]
  simp [right, Nat.add_comm, Nat.add_assoc]

theorem mixedCompletionNormalizer_tailTerm_eq_zero
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {i : Fin 3} (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : next i ∈ remainingRows i)
    (x : MixedFeasibleCountState p q δ) {u : Nat}
    (hu : u < mixedRowNegOffset δ (otherRemainingRow i (next i))) :
    ((Nat.choose
        (p - mixedLinearA p δ i (countCoord i x.1))
        (mixedLinearA p δ (next i)
          (mixedRowNegOffset δ (next i) +
            ((mixedBaseTotal q δ -
              mixedRowBaseCount δ i (countCoord i x.1)) + 1 + u))) *
      Nat.choose (q - countCoord i x.1)
        (mixedRowNegOffset δ (next i) +
          ((mixedBaseTotal q δ -
            mixedRowBaseCount δ i (countCoord i x.1)) + 1 + u)) : Nat) :
        Rat) = 0 := by
  let right := otherRemainingRow i (next i)
  have hright : right ∈ remainingRows i :=
    otherRemainingRow_mem hnext
  have hne : next i ≠ right :=
    (otherRemainingRow_ne_left hnext).symm
  have hP_remaining :=
    mixedBaseRemaining_add_posOffsets_eq_p_sub_of_state
      (p := p) (q := q) (δ := δ) (i := i)
      (left := next i) (right := right) hp hnext hright hne x
  have hPosRightZero :
      mixedRowPosOffset δ right = 0 :=
    mixedRowPosOffset_eq_zero_of_negOffset_pos
      (δ := δ) (i := right)
      (by
        have hpos : 0 < mixedRowNegOffset δ right := by
          simpa [right] using (by omega : 0 < mixedRowNegOffset δ (otherRemainingRow i (next i)))
        exact hpos)
  have hAleft :
      mixedLinearA p δ (next i)
          (mixedRowNegOffset δ (next i) +
            ((mixedBaseTotal q δ -
              mixedRowBaseCount δ i (countCoord i x.1)) + 1 + u)) =
        (mixedBaseTotal q δ -
            mixedRowBaseCount δ i (countCoord i x.1)) + 1 + u +
          mixedRowPosOffset δ (next i) := by
    have h :=
      mixedLinearA_eq_sub_negOffset_add_posOffset_of_ge_negOffset
        (p := p) (δ := δ) (i := next i)
        (s := mixedRowNegOffset δ (next i) +
          ((mixedBaseTotal q δ -
            mixedRowBaseCount δ i (countCoord i x.1)) + 1 + u)) (by omega)
    rw [h]
    omega
  rw [← hP_remaining, hAleft, hPosRightZero]
  have hTooLarge :
      mixedBaseTotal q δ -
          mixedRowBaseCount δ i (countCoord i x.1) +
            mixedRowPosOffset δ (next i) + 0 <
        mixedBaseTotal q δ -
          mixedRowBaseCount δ i (countCoord i x.1) + 1 + u +
            mixedRowPosOffset δ (next i) := by
    omega
  rw [Nat.choose_eq_zero_of_lt hTooLarge]
  simp

theorem mixedCompletionNormalizer_eq_twoSidedShiftedHypergeomNormalizer
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {i : Fin 3} (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : next i ∈ remainingRows i)
    (x : MixedFeasibleCountState p q δ) :
    mixedCompletionNormalizer p q δ next i (countCoord i x.1) =
      twoSidedShiftedHypergeomNormalizer
        (mixedBaseTotal q δ -
          mixedRowBaseCount δ i (countCoord i x.1))
        (mixedRowPosOffset δ (next i))
        (mixedRowPosOffset δ (otherRemainingRow i (next i)))
        (mixedRowNegOffset δ (next i))
        (mixedRowNegOffset δ (otherRemainingRow i (next i))) := by
  classical
  let B := mixedBaseTotal q δ -
    mixedRowBaseCount δ i (countCoord i x.1)
  let nL := mixedRowNegOffset δ (next i)
  let nR := mixedRowNegOffset δ (otherRemainingRow i (next i))
  let f : Nat → Rat := fun t =>
    ((Nat.choose
        (p - mixedLinearA p δ i (countCoord i x.1))
        (mixedLinearA p δ (next i) t) : Rat) *
      (Nat.choose (q - countCoord i x.1) t : Rat))
  let g : Nat → Rat := fun r =>
    twoSidedShiftedHypergeomNumerator
      (mixedBaseTotal q δ -
        mixedRowBaseCount δ i (countCoord i x.1))
      (mixedRowPosOffset δ (next i))
      (mixedRowPosOffset δ (otherRemainingRow i (next i)))
      (mixedRowNegOffset δ (next i))
      (mixedRowNegOffset δ (otherRemainingRow i (next i)))
      r
  let right := otherRemainingRow i (next i)
  have hright : right ∈ remainingRows i :=
    otherRemainingRow_mem hnext
  have hne : next i ≠ right :=
    (otherRemainingRow_ne_left hnext).symm
  have hQ_remaining :=
    mixedBaseRemaining_add_negOffsets_eq_q_sub_of_state
      (p := p) (q := q) (δ := δ) (i := i)
      (left := next i) (right := right) hnext hright hne x
  have hLen :
      q - countCoord i x.1 + 1 = nL + ((B + 1) + nR) := by
    have hQ' : B + nL + nR = q - countCoord i x.1 := by
      simpa [B, nL, nR, right] using hQ_remaining
    omega
  unfold mixedCompletionNormalizer twoSidedShiftedHypergeomNormalizer
  change (∑ t ∈ Finset.range (q - countCoord i x.1 + 1), f t) =
    ∑ r ∈ Finset.range
      (mixedBaseTotal q δ -
          mixedRowBaseCount δ i (countCoord i x.1) + 1), g r
  rw [hLen]
  change (∑ t ∈ Finset.range (nL + ((B + 1) + nR)), f t) =
    ∑ r ∈ Finset.range (B + 1), g r
  rw [Finset.sum_range_add f nL ((B + 1) + nR)]
  have hPrefix : (∑ t ∈ Finset.range nL, f t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    dsimp [f, nL] at *
    simpa [Nat.cast_mul] using
      mixedCompletionNormalizer_prefixTerm_eq_zero
        (p := p) (q := q) (δ := δ) (next := next)
        (i := i) x (Finset.mem_range.mp ht)
  rw [hPrefix, zero_add]
  rw [Finset.sum_range_add (fun r => f (nL + r)) (B + 1) nR]
  have hTail :
      (∑ u ∈ Finset.range nR, f (nL + ((B + 1) + u))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    dsimp [f, B, nL, nR] at *
    simpa [Nat.cast_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      mixedCompletionNormalizer_tailTerm_eq_zero
        (p := p) (q := q) (δ := δ) (next := next)
        (i := i) hp hnext x (Finset.mem_range.mp hu)
  rw [hTail, add_zero]
  apply Finset.sum_congr rfl
  intro r hr
  dsimp [f, g, nL]
  simpa [Nat.cast_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    mixedCompletionNormalizer_middleTerm_eq_twoSided
      (p := p) (q := q) (δ := δ) (next := next)
      (i := i) hp hnext x r

theorem mixedCompletionWeight_eq_zero_of_lt_negOffset
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {i : Fin 3} (x : MixedFeasibleCountState p q δ)
    {t : Nat} (ht : t < mixedRowNegOffset δ (next i)) :
    mixedCompletionWeight p q δ next i (countCoord i x.1) t = 0 := by
  unfold mixedCompletionWeight
  have hnum :
      ((Nat.choose
          (p - mixedLinearA p δ i (countCoord i x.1))
          (mixedLinearA p δ (next i) t) : Rat) *
        (Nat.choose (q - countCoord i x.1) t : Rat)) = 0 := by
    simpa [Nat.cast_mul] using
      mixedCompletionNormalizer_prefixTerm_eq_zero
        (p := p) (q := q) (δ := δ) (next := next)
        (i := i) x ht
  rw [hnum]
  simp

theorem mixedCompletionWeight_eq_baseCompletionWeight_middle
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {i : Fin 3} (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : next i ∈ remainingRows i)
    (x : MixedFeasibleCountState p q δ) {r : Nat}
    (hr :
      r ≤ mixedBaseTotal q δ -
        mixedRowBaseCount δ i (countCoord i x.1)) :
    mixedCompletionWeight p q δ next i (countCoord i x.1)
        (mixedRowNegOffset δ (next i) + r) =
      mixedBaseCompletionWeight q δ next i
        (mixedRowBaseCount δ i (countCoord i x.1)) r := by
  have hNorm :=
    mixedCompletionNormalizer_eq_twoSidedShiftedHypergeomNormalizer
      (p := p) (q := q) (δ := δ) (next := next)
      (i := i) hp hnext x
  unfold mixedCompletionWeight mixedBaseCompletionWeight
  rw [twoSidedShiftedHypergeomSupportedWeight_of_le (B :=
      mixedBaseTotal q δ -
        mixedRowBaseCount δ i (countCoord i x.1)) (r := r) hr]
  unfold twoSidedShiftedHypergeomCompletionWeight
  rw [hNorm]
  have hnum :
      ((Nat.choose
          (p - mixedLinearA p δ i (countCoord i x.1))
          (mixedLinearA p δ (next i)
            (mixedRowNegOffset δ (next i) + r)) : Rat) *
        (Nat.choose (q - countCoord i x.1)
          (mixedRowNegOffset δ (next i) + r) : Rat)) =
        twoSidedShiftedHypergeomNumerator
          (mixedBaseTotal q δ -
            mixedRowBaseCount δ i (countCoord i x.1))
          (mixedRowPosOffset δ (next i))
          (mixedRowPosOffset δ (otherRemainingRow i (next i)))
          (mixedRowNegOffset δ (next i))
          (mixedRowNegOffset δ (otherRemainingRow i (next i)))
          r := by
    simpa [Nat.cast_mul] using
      mixedCompletionNormalizer_middleTerm_eq_twoSided
        (p := p) (q := q) (δ := δ) (next := next)
        (i := i) hp hnext x r
  rw [hnum]

theorem mixedCompletionWeight_eq_zero_of_tail
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {i : Fin 3} (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : next i ∈ remainingRows i)
    (x : MixedFeasibleCountState p q δ) {u : Nat}
    (hu : u < mixedRowNegOffset δ (otherRemainingRow i (next i))) :
    mixedCompletionWeight p q δ next i (countCoord i x.1)
        (mixedRowNegOffset δ (next i) +
          ((mixedBaseTotal q δ -
            mixedRowBaseCount δ i (countCoord i x.1)) + 1 + u)) = 0 := by
  unfold mixedCompletionWeight
  have hnum :
      ((Nat.choose
          (p - mixedLinearA p δ i (countCoord i x.1))
          (mixedLinearA p δ (next i)
            (mixedRowNegOffset δ (next i) +
              ((mixedBaseTotal q δ -
                mixedRowBaseCount δ i (countCoord i x.1)) + 1 + u))) : Rat) *
        (Nat.choose (q - countCoord i x.1)
          (mixedRowNegOffset δ (next i) +
            ((mixedBaseTotal q δ -
              mixedRowBaseCount δ i (countCoord i x.1)) + 1 + u)) : Rat)) = 0 := by
    simpa [Nat.cast_mul] using
      mixedCompletionNormalizer_tailTerm_eq_zero
        (p := p) (q := q) (δ := δ) (next := next)
        (i := i) hp hnext x hu
  rw [hnum]
  simp

theorem mixedCompletionWeight_eq_twoSidedShiftedHypergeom_of_normalizer
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {i : Fin 3} (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : next i ∈ remainingRows i)
    (x : MixedFeasibleCountState p q δ)
    {t : Nat}
    (ht : t ∈ mixedCompletionSupport p q δ next i (countCoord i x.1))
    (hNorm :
      mixedCompletionNormalizer p q δ next i (countCoord i x.1) =
        twoSidedShiftedHypergeomNormalizer
          (mixedBaseTotal q δ -
            mixedRowBaseCount δ i (countCoord i x.1))
          (mixedRowPosOffset δ (next i))
          (mixedRowPosOffset δ (otherRemainingRow i (next i)))
          (mixedRowNegOffset δ (next i))
          (mixedRowNegOffset δ (otherRemainingRow i (next i)))) :
    mixedCompletionWeight p q δ next i (countCoord i x.1) t =
      twoSidedShiftedHypergeomCompletionWeight
        (mixedBaseTotal q δ -
          mixedRowBaseCount δ i (countCoord i x.1))
        (mixedRowPosOffset δ (next i))
        (mixedRowPosOffset δ (otherRemainingRow i (next i)))
        (mixedRowNegOffset δ (next i))
        (mixedRowNegOffset δ (otherRemainingRow i (next i)))
        (mixedRowBaseCount δ (next i) t) := by
  classical
  let right := otherRemainingRow i (next i)
  have hright : right ∈ remainingRows i := by
    exact otherRemainingRow_mem hnext
  have hne : next i ≠ right := by
    exact (otherRemainingRow_ne_left hnext).symm
  have hTarget :
      mixedFeasible p q δ (next i) t :=
    mixedCompletionSupport_target_mixedFeasible
      (p := p) (q := q) (δ := δ) (left := next)
      (i := i) (s := countCoord i x.1) (t := t) (x.2 i) ht
  have hA_target :=
    mixedLinearA_eq_base_add_posOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := next i) (s := t) hTarget
  have hB_target :=
    rowBCount_eq_base_add_negOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := next i) (s := t) hTarget
  have hP_remaining :=
    mixedBaseRemaining_add_posOffsets_eq_p_sub_of_state
      (p := p) (q := q) (δ := δ) (i := i)
      (left := next i) (right := right) hp hnext hright hne x
  have hQ_remaining :=
    mixedBaseRemaining_add_negOffsets_eq_q_sub_of_state
      (p := p) (q := q) (δ := δ) (i := i)
      (left := next i) (right := right) hnext hright hne x
  unfold mixedCompletionWeight twoSidedShiftedHypergeomCompletionWeight
    twoSidedShiftedHypergeomNumerator
    twoSidedShiftedHypergeomNumeratorNat
  rw [hNorm]
  rw [hP_remaining, hQ_remaining, hA_target, hB_target]
  rw [mixedRowBaseCount_base_add_negOffset
    (δ := δ) (i := next i) (b := mixedRowBaseCount δ (next i) t)]
  rw [Nat.cast_mul]

theorem mixedCompletionWeight_eq_twoSidedShiftedHypergeom
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {i : Fin 3} (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : next i ∈ remainingRows i)
    (x : MixedFeasibleCountState p q δ)
    {t : Nat}
    (ht : t ∈ mixedCompletionSupport p q δ next i (countCoord i x.1)) :
    mixedCompletionWeight p q δ next i (countCoord i x.1) t =
      twoSidedShiftedHypergeomCompletionWeight
        (mixedBaseTotal q δ -
          mixedRowBaseCount δ i (countCoord i x.1))
        (mixedRowPosOffset δ (next i))
        (mixedRowPosOffset δ (otherRemainingRow i (next i)))
        (mixedRowNegOffset δ (next i))
        (mixedRowNegOffset δ (otherRemainingRow i (next i)))
        (mixedRowBaseCount δ (next i) t) :=
  mixedCompletionWeight_eq_twoSidedShiftedHypergeom_of_normalizer
    (p := p) (q := q) (δ := δ) (next := next) (i := i)
    hp hnext x ht
    (mixedCompletionNormalizer_eq_twoSidedShiftedHypergeomNormalizer
      (p := p) (q := q) (δ := δ) (next := next) (i := i)
      hp hnext x)

end SignedAllocationState
end KTV.Johnson
