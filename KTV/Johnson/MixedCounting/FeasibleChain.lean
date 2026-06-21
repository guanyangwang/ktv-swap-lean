import KTV.Johnson.MixedCounting.BaseChain

open scoped BigOperators

namespace KTV.Johnson
namespace SignedAllocationState

open SectorParams

universe uSlice

variable {P Q : Type*}

theorem mixedLinearA_factorial_mul_rowB_factorial_eq_base_abs
    {p q : Nat} {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hs : mixedFeasible p q δ i s) :
    Nat.factorial (mixedLinearA p δ i s) * Nat.factorial s =
      Nat.factorial (mixedRowBaseCount δ i s) *
        Nat.factorial (mixedRowBaseCount δ i s + mixedRowAbsOffset δ i) := by
  by_cases hδ : 0 ≤ δ i
  · rw [mixedLinearA_eq_base_add_abs_of_nonneg_delta
      (p := p) (δ := δ) (i := i) (s := s) hδ]
    simp [mixedRowBaseCount, mixedRowAbsOffset, hδ, Nat.mul_comm]
  · have hsBase :=
      rowBCount_eq_base_add_abs_of_neg_delta
        (δ := δ) (i := i) (s := s) hs.2.1 hδ
    rw [mixedLinearA_eq_base_of_neg_delta
      (p := p) (q := q) (δ := δ) (i := i) (s := s) hs hδ]
    set b := mixedRowBaseCount δ i s
    have hsBase' : s = b + mixedRowAbsOffset δ i := by
      simpa [b] using hsBase
    change Nat.factorial b * Nat.factorial s =
      Nat.factorial b * Nat.factorial (b + mixedRowAbsOffset δ i)
    rw [hsBase']

theorem mixedNegOffsetTotal_le_of_countSimplexFeasible
    {p q : Nat} {δ : Fin 3 → Int} {x : CountSimplex3 q}
    (hx : mixedCountSimplexFeasible p q δ x) :
    mixedNegOffsetTotal δ ≤ q := by
  have h0 := rowBCount_eq_base_add_negOffset_of_feasible
    (p := p) (q := q) (δ := δ) (i := (0 : Fin 3))
    (s := countCoord (0 : Fin 3) x) (hx (0 : Fin 3))
  have h1 := rowBCount_eq_base_add_negOffset_of_feasible
    (p := p) (q := q) (δ := δ) (i := (1 : Fin 3))
    (s := countCoord (1 : Fin 3) x) (hx (1 : Fin 3))
  have h2 := rowBCount_eq_base_add_negOffset_of_feasible
    (p := p) (q := q) (δ := δ) (i := (2 : Fin 3))
    (s := countCoord (2 : Fin 3) x) (hx (2 : Fin 3))
  have htotal := countCoord_zero_add_one_add_two (N := q) x
  unfold mixedNegOffsetTotal
  simp [Fin.sum_univ_three] at *
  omega

theorem mixedRowBaseCount_sum_eq_mixedBaseTotal_of_feasible
    {p q : Nat} {δ : Fin 3 → Int} {x : CountSimplex3 q}
    (hx : mixedCountSimplexFeasible p q δ x) :
    (∑ i : Fin 3, mixedRowBaseCount δ i (countCoord i x)) =
      mixedBaseTotal q δ := by
  have h0 := rowBCount_eq_base_add_negOffset_of_feasible
    (p := p) (q := q) (δ := δ) (i := (0 : Fin 3))
    (s := countCoord (0 : Fin 3) x) (hx (0 : Fin 3))
  have h1 := rowBCount_eq_base_add_negOffset_of_feasible
    (p := p) (q := q) (δ := δ) (i := (1 : Fin 3))
    (s := countCoord (1 : Fin 3) x) (hx (1 : Fin 3))
  have h2 := rowBCount_eq_base_add_negOffset_of_feasible
    (p := p) (q := q) (δ := δ) (i := (2 : Fin 3))
    (s := countCoord (2 : Fin 3) x) (hx (2 : Fin 3))
  have htotal := countCoord_zero_add_one_add_two (N := q) x
  have hnegLe : mixedNegOffsetTotal δ ≤ q :=
    mixedNegOffsetTotal_le_of_countSimplexFeasible
      (p := p) (q := q) (δ := δ) (x := x) hx
  unfold mixedBaseTotal mixedNegOffsetTotal
  simp [Fin.sum_univ_three] at *
  omega

/-- Map a feasible mixed count vector to the base-count simplex
`xᵢ = min(Aᵢ,Bᵢ)`.  Its total is `q` minus the total negative offset. -/
def mixedFeasibleBaseCountSimplex
    (p q : Nat) (δ : Fin 3 → Int)
    (x : MixedFeasibleCountState p q δ) :
    CountSimplex3 (mixedBaseTotal q δ) := by
  refine
    ⟨fun i =>
      ⟨mixedRowBaseCount δ i (countCoord i x.1), ?_⟩, ?_⟩
  · have hsum :=
      mixedRowBaseCount_sum_eq_mixedBaseTotal_of_feasible
        (p := p) (q := q) (δ := δ) (x := x.1) x.2
    fin_cases i <;> simp [Fin.sum_univ_three] at hsum ⊢ <;> omega
  · have hsum :=
      mixedRowBaseCount_sum_eq_mixedBaseTotal_of_feasible
        (p := p) (q := q) (δ := δ) (x := x.1) x.2
    unfold boundedCountTotal
    simpa [Fin.sum_univ_three] using hsum

@[simp]
theorem mixedFeasibleBaseCountSimplex_coord
    (p q : Nat) (δ : Fin 3 → Int)
    (x : MixedFeasibleCountState p q δ) (i : Fin 3) :
    countCoord i (mixedFeasibleBaseCountSimplex p q δ x) =
      mixedRowBaseCount δ i (countCoord i x.1) := by
  simp [mixedFeasibleBaseCountSimplex, countCoord]

/-- Inverse count-simplex map for the mixed/base-count transformation: add the
negative row offsets back to the base counts. -/
def mixedBaseCountSimplexToCountSimplex
    (q : Nat) (δ : Fin 3 → Int)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (y : CountSimplex3 (mixedBaseTotal q δ)) :
    CountSimplex3 q := by
  refine
    ⟨fun i =>
      ⟨countCoord i y + mixedRowNegOffset δ i, ?_⟩, ?_⟩
  · have hy := countCoord_zero_add_one_add_two
      (N := mixedBaseTotal q δ) y
    have hneg3 :
        mixedRowNegOffset δ (0 : Fin 3) +
          mixedRowNegOffset δ (1 : Fin 3) +
          mixedRowNegOffset δ (2 : Fin 3) ≤ q := by
      simpa [mixedNegOffsetTotal, Fin.sum_univ_three] using hneg
    have hbaseNeg : mixedBaseTotal q δ + mixedNegOffsetTotal δ = q := by
      unfold mixedBaseTotal
      exact Nat.sub_add_cancel hneg
    have htotal :
        countCoord (0 : Fin 3) y + mixedRowNegOffset δ (0 : Fin 3) +
          (countCoord (1 : Fin 3) y + mixedRowNegOffset δ (1 : Fin 3)) +
          (countCoord (2 : Fin 3) y + mixedRowNegOffset δ (2 : Fin 3)) =
            q := by
      calc
        countCoord (0 : Fin 3) y + mixedRowNegOffset δ (0 : Fin 3) +
            (countCoord (1 : Fin 3) y + mixedRowNegOffset δ (1 : Fin 3)) +
            (countCoord (2 : Fin 3) y + mixedRowNegOffset δ (2 : Fin 3))
            =
          (countCoord (0 : Fin 3) y + countCoord (1 : Fin 3) y +
              countCoord (2 : Fin 3) y) +
            (mixedRowNegOffset δ (0 : Fin 3) +
              mixedRowNegOffset δ (1 : Fin 3) +
              mixedRowNegOffset δ (2 : Fin 3)) := by
            omega
        _ = mixedBaseTotal q δ + mixedNegOffsetTotal δ := by
            rw [hy]
            simp [mixedNegOffsetTotal, Fin.sum_univ_three]
        _ = q := hbaseNeg
    fin_cases i
    · change
        countCoord (0 : Fin 3) y + mixedRowNegOffset δ (0 : Fin 3) < q + 1
      exact Nat.lt_succ_of_le (by omega)
    · change
        countCoord (1 : Fin 3) y + mixedRowNegOffset δ (1 : Fin 3) < q + 1
      exact Nat.lt_succ_of_le (by omega)
    · change
        countCoord (2 : Fin 3) y + mixedRowNegOffset δ (2 : Fin 3) < q + 1
      exact Nat.lt_succ_of_le (by omega)
  · have hy := countCoord_zero_add_one_add_two
      (N := mixedBaseTotal q δ) y
    have hneg3 :
        mixedRowNegOffset δ (0 : Fin 3) +
          mixedRowNegOffset δ (1 : Fin 3) +
          mixedRowNegOffset δ (2 : Fin 3) ≤ q := by
      simpa [mixedNegOffsetTotal, Fin.sum_univ_three] using hneg
    have hbaseNeg : mixedBaseTotal q δ + mixedNegOffsetTotal δ = q := by
      unfold mixedBaseTotal
      exact Nat.sub_add_cancel hneg
    unfold boundedCountTotal
    simp [countCoord, Fin.sum_univ_three]
    calc
      (countCoord (0 : Fin 3) y + mixedRowNegOffset δ (0 : Fin 3)) +
          (countCoord (1 : Fin 3) y + mixedRowNegOffset δ (1 : Fin 3)) +
          (countCoord (2 : Fin 3) y + mixedRowNegOffset δ (2 : Fin 3))
          =
        (countCoord (0 : Fin 3) y + countCoord (1 : Fin 3) y +
            countCoord (2 : Fin 3) y) +
          (mixedRowNegOffset δ (0 : Fin 3) +
            mixedRowNegOffset δ (1 : Fin 3) +
            mixedRowNegOffset δ (2 : Fin 3)) := by
          omega
      _ = mixedBaseTotal q δ + mixedNegOffsetTotal δ := by
          rw [hy]
          simp [mixedNegOffsetTotal, Fin.sum_univ_three]
      _ = q := hbaseNeg

@[simp]
theorem mixedBaseCountSimplexToCountSimplex_coord
    (q : Nat) (δ : Fin 3 → Int)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (y : CountSimplex3 (mixedBaseTotal q δ)) (i : Fin 3) :
    countCoord i (mixedBaseCountSimplexToCountSimplex q δ hneg y) =
      countCoord i y + mixedRowNegOffset δ i := by
  simp [mixedBaseCountSimplexToCountSimplex, countCoord]

theorem mixedBaseCountSimplexToCountSimplex_linearCountFiberState
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (x : MixedFeasibleCountState p q δ)
    (r : Fin (mixedBaseTotal q δ -
      countCoord i (mixedFeasibleBaseCountSimplex p q δ x) + 1))
    (ht :
      mixedRowNegOffset δ (next i) + r.1 <
        q - countCoord i x.1 + 1) :
    mixedBaseCountSimplexToCountSimplex q δ hneg
        (linearCountFiberState (mixedBaseTotal q δ) next hnext i
          (mixedFeasibleBaseCountSimplex p q δ x) r) =
      linearCountFiberState q next hnext i x.1
        ⟨mixedRowNegOffset δ (next i) + r.1, ht⟩ := by
  let right := otherRemainingRow i (next i)
  have hright : right ∈ remainingRows i :=
    otherRemainingRow_mem (hnext i)
  have hne : next i ≠ right :=
    (otherRemainingRow_ne_left (hnext i)).symm
  have hQ_remaining :=
    mixedBaseRemaining_add_negOffsets_eq_q_sub_of_state
      (p := p) (q := q) (δ := δ) (i := i)
      (left := next i) (right := right) (hnext i) hright hne x
  apply Subtype.ext
  funext j
  apply Fin.ext
  change
    countCoord j
        (mixedBaseCountSimplexToCountSimplex q δ hneg
          (linearCountFiberState (mixedBaseTotal q δ) next hnext i
            (mixedFeasibleBaseCountSimplex p q δ x) r)) =
      countCoord j
        (linearCountFiberState q next hnext i x.1
          ⟨mixedRowNegOffset δ (next i) + r.1, ht⟩)
  by_cases hji : j = i
  · subst j
    rw [mixedBaseCountSimplexToCountSimplex_coord]
    simp [linearCountFiberState]
    exact (rowBCount_eq_base_add_negOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := i)
      (s := countCoord i x.1) (x.2 i)).symm
  · by_cases hjt : j = next i
    · subst j
      rw [mixedBaseCountSimplexToCountSimplex_coord]
      simp [linearCountFiberState]
      omega
    · have hother : j = right := by
        have hCases :
            j = next i ∨ j = right :=
          fin3_eq_left_or_right_of_mem_remaining
            (i := i) (left := next i) (right := right) (j := j)
            (hnext i) hright hne
            hji
        exact hCases.elim (fun h => (hjt h).elim) id
      subst j
      rw [mixedBaseCountSimplexToCountSimplex_coord]
      simp [linearCountFiberState, right]
      have hrle :
          r.1 ≤ mixedBaseTotal q δ -
            countCoord i (mixedFeasibleBaseCountSimplex p q δ x) :=
        Nat.le_of_lt_succ r.2
      have hrle' :
          r.1 ≤ mixedBaseTotal q δ -
            mixedRowBaseCount δ i (countCoord i x.1) := by
        simpa [mixedFeasibleBaseCountSimplex_coord] using hrle
      have hQ' :
          mixedBaseTotal q δ - mixedRowBaseCount δ i (countCoord i x.1) +
              mixedRowNegOffset δ (next i) +
              mixedRowNegOffset δ (otherRemainingRow i (next i)) =
            q - countCoord i x.1 := by
        simpa [right] using hQ_remaining
      omega

/-- Add the negative offsets back to a base-count simplex and package the
result as a feasible mixed count state. -/
def mixedBaseCountSimplexToFeasibleState
    (p q : Nat) (δ : Fin 3 → Int)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (y : CountSimplex3 (mixedBaseTotal q δ)) :
    MixedFeasibleCountState p q δ := by
  refine ⟨mixedBaseCountSimplexToCountSimplex q δ hneg y, ?_⟩
  intro i
  constructor
  · exact countCoord_le_total i
      (mixedBaseCountSimplexToCountSimplex q δ hneg y)
  · constructor
    · rw [mixedBaseCountSimplexToCountSimplex_coord]
      rw [mixedAInt_base_add_negOffset_eq_base_add_posOffset]
      exact_mod_cast Nat.zero_le (countCoord i y + mixedRowPosOffset δ i)
    · have hP :=
        mixedBaseTotal_add_posOffsetTotal_eq_p
          (p := p) (q := q) (δ := δ) hp hneg
      have hy := countCoord_zero_add_one_add_two
        (N := mixedBaseTotal q δ) y
      have hAle :
          countCoord i y + mixedRowPosOffset δ i ≤ p := by
        fin_cases i <;>
          simp [mixedPosOffsetTotal, Fin.sum_univ_three] at hP hy ⊢ <;>
          omega
      rw [mixedBaseCountSimplexToCountSimplex_coord]
      rw [mixedAInt_base_add_negOffset_eq_base_add_posOffset]
      exact_mod_cast hAle

theorem mixedFeasibleBaseCountSimplex_toFeasibleState
    (p q : Nat) (δ : Fin 3 → Int)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (y : CountSimplex3 (mixedBaseTotal q δ)) :
    mixedFeasibleBaseCountSimplex p q δ
        (mixedBaseCountSimplexToFeasibleState p q δ hp hneg y) = y := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change
    countCoord i
        (mixedFeasibleBaseCountSimplex p q δ
          (mixedBaseCountSimplexToFeasibleState p q δ hp hneg y)) =
      countCoord i y
  rw [mixedFeasibleBaseCountSimplex_coord]
  change
    mixedRowBaseCount δ i
      (countCoord i (mixedBaseCountSimplexToCountSimplex q δ hneg y)) =
        countCoord i y
  rw [mixedBaseCountSimplexToCountSimplex_coord]
  exact mixedRowBaseCount_base_add_negOffset δ i (countCoord i y)

theorem mixedBaseCountSimplexToFeasibleState_baseCount
    (p q : Nat) (δ : Fin 3 → Int)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (x : MixedFeasibleCountState p q δ) :
    mixedBaseCountSimplexToFeasibleState p q δ hp hneg
        (mixedFeasibleBaseCountSimplex p q δ x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Fin.ext
  change
    countCoord i
        (mixedBaseCountSimplexToFeasibleState p q δ hp hneg
          (mixedFeasibleBaseCountSimplex p q δ x)).1 =
      countCoord i x.1
  change
    countCoord i
        (mixedBaseCountSimplexToCountSimplex q δ hneg
          (mixedFeasibleBaseCountSimplex p q δ x)) =
      countCoord i x.1
  rw [mixedBaseCountSimplexToCountSimplex_coord]
  rw [mixedFeasibleBaseCountSimplex_coord]
  exact
    (rowBCount_eq_base_add_negOffset_of_feasible
      (p := p) (q := q) (δ := δ) (i := i)
      (s := countCoord i x.1) (x.2 i)).symm

noncomputable def mixedFeasibleBaseCountEquiv
    (p q : Nat) (δ : Fin 3 → Int)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q) :
    MixedFeasibleCountState p q δ ≃ CountSimplex3 (mixedBaseTotal q δ) where
  toFun := mixedFeasibleBaseCountSimplex p q δ
  invFun := mixedBaseCountSimplexToFeasibleState p q δ hp hneg
  left_inv := mixedBaseCountSimplexToFeasibleState_baseCount p q δ hp hneg
  right_inv := mixedFeasibleBaseCountSimplex_toFeasibleState p q δ hp hneg

theorem natAbsDiff_add_right (a b c : Nat) :
    natAbsDiff (a + c) (b + c) = natAbsDiff a b := by
  unfold natAbsDiff
  by_cases h : a ≤ b
  · have h' : a + c ≤ b + c := by omega
    simp [h, h']
    omega
  · have h' : ¬ a + c ≤ b + c := by omega
    simp [h, h']
    omega

theorem mixedFeasibleCountGraphDistance_eq_baseCountDistance
    (p q : Nat) (δ : Fin 3 → Int)
    (x y : MixedFeasibleCountState p q δ) :
    countGraphDistance x.1 y.1 =
      countGraphDistance
        (mixedFeasibleBaseCountSimplex p q δ x)
        (mixedFeasibleBaseCountSimplex p q δ y) := by
  have hL1 :
      countL1Distance x.1 y.1 =
        countL1Distance
          (mixedFeasibleBaseCountSimplex p q δ x)
          (mixedFeasibleBaseCountSimplex p q δ y) := by
    unfold countL1Distance
    apply Finset.sum_congr rfl
    intro i _
    have hx :=
      rowBCount_eq_base_add_negOffset_of_feasible
        (p := p) (q := q) (δ := δ) (i := i)
        (s := countCoord i x.1) (x.2 i)
    have hy :=
      rowBCount_eq_base_add_negOffset_of_feasible
        (p := p) (q := q) (δ := δ) (i := i)
        (s := countCoord i y.1) (y.2 i)
    rw [hx, hy]
    simp [mixedFeasibleBaseCountSimplex_coord, natAbsDiff_add_right]
  unfold countGraphDistance
  rw [hL1]

theorem mixedCountFiberWeightRat_eq_factorial_besselWeight_base
    (p q : Nat) (δ : Fin 3 → Int)
    (x : MixedFeasibleCountState p q δ) :
    mixedCountFiberWeightRat p q δ x.1 =
      (((Nat.factorial p * Nat.factorial q : Nat) : Rat) *
        besselWeight (mixedRowAbsOffset δ)
          (fun i => countCoord i
            (mixedFeasibleBaseCountSimplex p q δ x))) := by
  classical
  have h0 := mixedLinearA_factorial_mul_rowB_factorial_eq_base_abs
    (p := p) (q := q) (δ := δ) (i := (0 : Fin 3))
    (s := countCoord (0 : Fin 3) x.1) (x.2 (0 : Fin 3))
  have h1 := mixedLinearA_factorial_mul_rowB_factorial_eq_base_abs
    (p := p) (q := q) (δ := δ) (i := (1 : Fin 3))
    (s := countCoord (1 : Fin 3) x.1) (x.2 (1 : Fin 3))
  have h2 := mixedLinearA_factorial_mul_rowB_factorial_eq_base_abs
    (p := p) (q := q) (δ := δ) (i := (2 : Fin 3))
    (s := countCoord (2 : Fin 3) x.1) (x.2 (2 : Fin 3))
  have h0r :
      ((Nat.factorial
          (SectorParams.mixedLinearA p δ (0 : Fin 3)
            (countCoord (0 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (0 : Fin 3) x.1) : Rat)) =
      ((Nat.factorial
          (mixedRowBaseCount δ (0 : Fin 3)
            (countCoord (0 : Fin 3) x.1)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (0 : Fin 3)
              (countCoord (0 : Fin 3) x.1) +
            mixedRowAbsOffset δ (0 : Fin 3)) : Rat)) := by
    exact_mod_cast h0
  have h1r :
      ((Nat.factorial
          (SectorParams.mixedLinearA p δ (1 : Fin 3)
            (countCoord (1 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (1 : Fin 3) x.1) : Rat)) =
      ((Nat.factorial
          (mixedRowBaseCount δ (1 : Fin 3)
            (countCoord (1 : Fin 3) x.1)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (1 : Fin 3)
              (countCoord (1 : Fin 3) x.1) +
            mixedRowAbsOffset δ (1 : Fin 3)) : Rat)) := by
    exact_mod_cast h1
  have h2r :
      ((Nat.factorial
          (SectorParams.mixedLinearA p δ (2 : Fin 3)
            (countCoord (2 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (2 : Fin 3) x.1) : Rat)) =
      ((Nat.factorial
          (mixedRowBaseCount δ (2 : Fin 3)
            (countCoord (2 : Fin 3) x.1)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (2 : Fin 3)
              (countCoord (2 : Fin 3) x.1) +
            mixedRowAbsOffset δ (2 : Fin 3)) : Rat)) := by
    exact_mod_cast h2
  simp [mixedCountFiberWeightRat, x.2, besselWeight,
    Fin.prod_univ_three, mixedFeasibleBaseCountSimplex_coord] at *
  field_simp [h0r, h1r, h2r]
  have h0r' :
      ((Nat.factorial
          (mixedRowBaseCount δ (0 : Fin 3)
              (countCoord (0 : Fin 3) x.1) +
            mixedRowAbsOffset δ (0 : Fin 3)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (0 : Fin 3)
            (countCoord (0 : Fin 3) x.1)) : Rat)) =
      ((Nat.factorial
          (SectorParams.mixedLinearA p δ (0 : Fin 3)
            (countCoord (0 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (0 : Fin 3) x.1) : Rat)) := by
    rw [mul_comm]
    exact h0r.symm
  have h1r' :
      ((Nat.factorial
          (mixedRowBaseCount δ (1 : Fin 3)
              (countCoord (1 : Fin 3) x.1) +
            mixedRowAbsOffset δ (1 : Fin 3)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (1 : Fin 3)
            (countCoord (1 : Fin 3) x.1)) : Rat)) =
      ((Nat.factorial
          (SectorParams.mixedLinearA p δ (1 : Fin 3)
            (countCoord (1 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (1 : Fin 3) x.1) : Rat)) := by
    rw [mul_comm]
    exact h1r.symm
  have h2r' :
      ((Nat.factorial
          (mixedRowBaseCount δ (2 : Fin 3)
              (countCoord (2 : Fin 3) x.1) +
            mixedRowAbsOffset δ (2 : Fin 3)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (2 : Fin 3)
            (countCoord (2 : Fin 3) x.1)) : Rat)) =
      ((Nat.factorial
          (SectorParams.mixedLinearA p δ (2 : Fin 3)
            (countCoord (2 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (2 : Fin 3) x.1) : Rat)) := by
    rw [mul_comm]
    exact h2r.symm
  calc
    ((Nat.factorial
        (mixedRowBaseCount δ (0 : Fin 3)
            (countCoord (0 : Fin 3) x.1) +
          mixedRowAbsOffset δ (0 : Fin 3)) : Rat) *
          (Nat.factorial
            (mixedRowBaseCount δ (0 : Fin 3)
              (countCoord (0 : Fin 3) x.1)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (1 : Fin 3)
              (countCoord (1 : Fin 3) x.1) +
            mixedRowAbsOffset δ (1 : Fin 3)) : Rat) *
          (Nat.factorial
            (mixedRowBaseCount δ (1 : Fin 3)
              (countCoord (1 : Fin 3) x.1)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (2 : Fin 3)
              (countCoord (2 : Fin 3) x.1) +
            mixedRowAbsOffset δ (2 : Fin 3)) : Rat) *
          (Nat.factorial
            (mixedRowBaseCount δ (2 : Fin 3)
              (countCoord (2 : Fin 3) x.1)) : Rat))
        =
      ((Nat.factorial
          (mixedRowBaseCount δ (0 : Fin 3)
              (countCoord (0 : Fin 3) x.1) +
            mixedRowAbsOffset δ (0 : Fin 3)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (0 : Fin 3)
            (countCoord (0 : Fin 3) x.1)) : Rat)) *
      ((Nat.factorial
          (mixedRowBaseCount δ (1 : Fin 3)
              (countCoord (1 : Fin 3) x.1) +
            mixedRowAbsOffset δ (1 : Fin 3)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (1 : Fin 3)
            (countCoord (1 : Fin 3) x.1)) : Rat)) *
      ((Nat.factorial
          (mixedRowBaseCount δ (2 : Fin 3)
              (countCoord (2 : Fin 3) x.1) +
            mixedRowAbsOffset δ (2 : Fin 3)) : Rat) *
        (Nat.factorial
          (mixedRowBaseCount δ (2 : Fin 3)
            (countCoord (2 : Fin 3) x.1)) : Rat)) := by
          ring
    _ =
      ((Nat.factorial
          (SectorParams.mixedLinearA p δ (0 : Fin 3)
            (countCoord (0 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (0 : Fin 3) x.1) : Rat)) *
      ((Nat.factorial
          (SectorParams.mixedLinearA p δ (1 : Fin 3)
            (countCoord (1 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (1 : Fin 3) x.1) : Rat)) *
      ((Nat.factorial
          (SectorParams.mixedLinearA p δ (2 : Fin 3)
            (countCoord (2 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (2 : Fin 3) x.1) : Rat)) := by
          rw [h0r', h1r', h2r']
    _ =
      (Nat.factorial
          (SectorParams.mixedLinearA p δ (0 : Fin 3)
            (countCoord (0 : Fin 3) x.1)) : Rat) *
        (Nat.factorial
          (SectorParams.mixedLinearA p δ (1 : Fin 3)
            (countCoord (1 : Fin 3) x.1)) : Rat) *
        (Nat.factorial
          (SectorParams.mixedLinearA p δ (2 : Fin 3)
            (countCoord (2 : Fin 3) x.1)) : Rat) *
        (Nat.factorial (countCoord (0 : Fin 3) x.1) : Rat) *
        (Nat.factorial (countCoord (1 : Fin 3) x.1) : Rat) *
        (Nat.factorial (countCoord (2 : Fin 3) x.1) : Rat) := by
          ring

noncomputable def mixedFeasibleCountWeightedSumReal
    (p q : Nat) (δ : Fin 3 → Int)
    (F : MixedFeasibleCountState p q δ → ℝ) : ℝ :=
  ∑ x : MixedFeasibleCountState p q δ,
    mixedCountFiberWeightReal p q δ x.1 * F x

noncomputable def mixedFeasibleCountWeightedInnerReal
    (p q : Nat) (δ : Fin 3 → Int)
    (F G : MixedFeasibleCountState p q δ → ℝ) : ℝ :=
  ∑ x : MixedFeasibleCountState p q δ,
    mixedCountFiberWeightReal p q δ x.1 * F x * G x

def mixedFeasibleCountWeightedMeanZeroReal
    (p q : Nat) (δ : Fin 3 → Int)
    (F : MixedFeasibleCountState p q δ → ℝ) : Prop :=
  mixedFeasibleCountWeightedSumReal p q δ F = 0

theorem mixedCountFiberWeightReal_eq_factorial_besselWeight_base
    (p q : Nat) (δ : Fin 3 → Int)
    (x : MixedFeasibleCountState p q δ) :
    mixedCountFiberWeightReal p q δ x.1 =
      (((Nat.factorial p * Nat.factorial q : Nat) : ℝ) *
        linearCountBesselWeightReal (mixedRowAbsOffset δ)
          (mixedFeasibleBaseCountSimplex p q δ x)) := by
  have hRat :=
    mixedCountFiberWeightRat_eq_factorial_besselWeight_base p q δ x
  have hReal := congrArg (fun r : Rat => (r : ℝ)) hRat
  simpa [mixedCountFiberWeightReal, linearCountBesselWeightReal,
    Nat.cast_mul] using hReal

theorem mixedFeasibleCountWeightedSumReal_eq_baseBessel
    (p q : Nat) (δ : Fin 3 → Int)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (F : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountWeightedSumReal p q δ F =
      (((Nat.factorial p * Nat.factorial q : Nat) : ℝ) *
        linearCountBesselWeightedSumReal (mixedRowAbsOffset δ)
          (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
            F ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm y))) := by
  classical
  let e := mixedFeasibleBaseCountEquiv p q δ hp hneg
  let scale : ℝ := ((Nat.factorial p * Nat.factorial q : Nat) : ℝ)
  calc
    mixedFeasibleCountWeightedSumReal p q δ F =
        ∑ y : CountSimplex3 (mixedBaseTotal q δ),
          scale *
            linearCountBesselWeightReal (mixedRowAbsOffset δ) y *
            F (e.symm y) := by
          unfold mixedFeasibleCountWeightedSumReal
          refine Fintype.sum_equiv e
            (fun x : MixedFeasibleCountState p q δ =>
              mixedCountFiberWeightReal p q δ x.1 * F x)
            (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
              scale *
                linearCountBesselWeightReal (mixedRowAbsOffset δ) y *
                F (e.symm y)) ?_
          intro x
          have hWeight :=
            mixedCountFiberWeightReal_eq_factorial_besselWeight_base p q δ x
          calc
            mixedCountFiberWeightReal p q δ x.1 * F x =
                (scale *
                  linearCountBesselWeightReal (mixedRowAbsOffset δ)
                    (mixedFeasibleBaseCountSimplex p q δ x)) * F x := by
                  exact congrArg (fun w : ℝ => w * F x) hWeight
            _ =
                scale *
                  linearCountBesselWeightReal (mixedRowAbsOffset δ) (e x) *
                    F (e.symm (e x)) := by
                  have hBase :
                      e x = mixedFeasibleBaseCountSimplex p q δ x := rfl
                  have hBack : e.symm (e x) = x := e.left_inv x
                  have hBackBase :
                      e.symm (mixedFeasibleBaseCountSimplex p q δ x) = x := by
                    simp [← hBase, hBack]
                  rw [hBase, hBackBase]
    _ =
        scale *
          (∑ y : CountSimplex3 (mixedBaseTotal q δ),
            linearCountBesselWeightReal (mixedRowAbsOffset δ) y *
              F (e.symm y)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ =
        scale *
          linearCountBesselWeightedSumReal (mixedRowAbsOffset δ)
            (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
              F (e.symm y)) := by
          rfl

theorem mixedFeasibleCountWeightedInnerReal_eq_baseBessel
    (p q : Nat) (δ : Fin 3 → Int)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (F G : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountWeightedInnerReal p q δ F G =
      (((Nat.factorial p * Nat.factorial q : Nat) : ℝ) *
        linearCountBesselWeightedInnerReal (mixedRowAbsOffset δ)
          (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
            F ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm y))
          (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
            G ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm y))) := by
  classical
  let e := mixedFeasibleBaseCountEquiv p q δ hp hneg
  let scale : ℝ := ((Nat.factorial p * Nat.factorial q : Nat) : ℝ)
  calc
    mixedFeasibleCountWeightedInnerReal p q δ F G =
        ∑ y : CountSimplex3 (mixedBaseTotal q δ),
          scale *
            linearCountBesselWeightReal (mixedRowAbsOffset δ) y *
            F (e.symm y) * G (e.symm y) := by
          unfold mixedFeasibleCountWeightedInnerReal
          refine Fintype.sum_equiv e
            (fun x : MixedFeasibleCountState p q δ =>
              mixedCountFiberWeightReal p q δ x.1 * F x * G x)
            (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
              scale *
                linearCountBesselWeightReal (mixedRowAbsOffset δ) y *
                F (e.symm y) * G (e.symm y)) ?_
          intro x
          have hWeight :=
            mixedCountFiberWeightReal_eq_factorial_besselWeight_base p q δ x
          calc
            mixedCountFiberWeightReal p q δ x.1 * F x * G x =
                (scale *
                  linearCountBesselWeightReal (mixedRowAbsOffset δ)
                    (mixedFeasibleBaseCountSimplex p q δ x)) * F x * G x := by
                  exact congrArg (fun w : ℝ => w * F x * G x) hWeight
            _ =
                scale *
                  linearCountBesselWeightReal (mixedRowAbsOffset δ) (e x) *
                    F (e.symm (e x)) * G (e.symm (e x)) := by
                  have hBase :
                      e x = mixedFeasibleBaseCountSimplex p q δ x := rfl
                  have hBack : e.symm (e x) = x := e.left_inv x
                  have hBackBase :
                      e.symm (mixedFeasibleBaseCountSimplex p q δ x) = x := by
                    simp [← hBase, hBack]
                  rw [hBase, hBackBase]
    _ =
        scale *
          (∑ y : CountSimplex3 (mixedBaseTotal q δ),
            linearCountBesselWeightReal (mixedRowAbsOffset δ) y *
              F (e.symm y) * G (e.symm y)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ =
        scale *
          linearCountBesselWeightedInnerReal (mixedRowAbsOffset δ)
            (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
              F (e.symm y))
            (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
              G (e.symm y)) := by
          rfl

theorem mixedFeasibleCountWeightedMeanZeroReal_iff_baseBessel
    (p q : Nat) (δ : Fin 3 → Int)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (F : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountWeightedMeanZeroReal p q δ F ↔
      linearCountBesselWeightedMeanZeroReal (mixedRowAbsOffset δ)
        (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
          F ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm y)) := by
  classical
  have hscale :
      (((Nat.factorial p * Nat.factorial q : Nat) : ℝ) ≠ 0) := by
    exact ne_of_gt (by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q))
  constructor
  · intro hF
    unfold mixedFeasibleCountWeightedMeanZeroReal at hF
    unfold linearCountBesselWeightedMeanZeroReal
    rw [mixedFeasibleCountWeightedSumReal_eq_baseBessel
      (p := p) (q := q) (δ := δ) hp hneg F] at hF
    exact (mul_eq_zero.mp hF).resolve_left hscale
  · intro hF
    unfold mixedFeasibleCountWeightedMeanZeroReal
    rw [mixedFeasibleCountWeightedSumReal_eq_baseBessel
      (p := p) (q := q) (δ := δ) hp hneg F]
    unfold linearCountBesselWeightedMeanZeroReal at hF
    rw [hF]
    ring

theorem sum_mixedCountFiberWeightReal_eq_feasibleSubtype
    (p q : Nat) (δ : Fin 3 → Int) (F : CountSimplex3 q → ℝ) :
    (∑ x : CountSimplex3 q, mixedCountFiberWeightReal p q δ x * F x) =
      ∑ x : MixedFeasibleCountState p q δ,
        mixedCountFiberWeightReal p q δ x.1 * F x.1 := by
  classical
  let S : Finset (CountSimplex3 q) :=
    Finset.univ.filter fun x => mixedCountSimplexFeasible p q δ x
  calc
    (∑ x : CountSimplex3 q, mixedCountFiberWeightReal p q δ x * F x)
        =
      ∑ x : CountSimplex3 q,
        if mixedCountSimplexFeasible p q δ x then
          mixedCountFiberWeightReal p q δ x * F x
        else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : mixedCountSimplexFeasible p q δ x
          · simp [hx]
          · rw [mixedCountFiberWeightReal_eq_zero_of_not_feasible
              (p := p) (q := q) (δ := δ) (x := x) hx]
            simp [hx]
    _ =
      ∑ x ∈ S, mixedCountFiberWeightReal p q δ x * F x := by
        rw [← Finset.sum_filter]
    _ =
      ∑ x : MixedFeasibleCountState p q δ,
        mixedCountFiberWeightReal p q δ x.1 * F x.1 := by
        rw [Finset.sum_subtype
          (p := fun x : CountSimplex3 q =>
            mixedCountSimplexFeasible p q δ x)
          (s := S)
          (h := by
            intro x
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and])
          (f := fun x => mixedCountFiberWeightReal p q δ x * F x)]

theorem sum_mixedCountFiberWeightReal_mul_eq_feasibleSubtype
    (p q : Nat) (δ : Fin 3 → Int) (F G : CountSimplex3 q → ℝ) :
    (∑ x : CountSimplex3 q, mixedCountFiberWeightReal p q δ x * F x * G x) =
      ∑ x : MixedFeasibleCountState p q δ,
        mixedCountFiberWeightReal p q δ x.1 * F x.1 * G x.1 := by
  simpa [mul_assoc] using
    (sum_mixedCountFiberWeightReal_eq_feasibleSubtype
      p q δ (fun x => F x * G x))

theorem mixedCompatibleCountWeightedSumReal_eq_feasible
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
      mixedFeasibleCountWeightedSumReal p q δ
        (fun x : MixedFeasibleCountState p q δ => F x.1) := by
  rw [mixedCompatibleCountWeightedSumReal_eq_sum_weight
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ F]
  exact sum_mixedCountFiberWeightReal_eq_feasibleSubtype p q δ F

theorem mixedCompatibleCountWeightedInnerReal_eq_feasible
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (F G : CountSimplex3 q → ℝ) :
    compatibleCountWeightedInnerReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ F G =
      mixedFeasibleCountWeightedInnerReal p q δ
        (fun x : MixedFeasibleCountState p q δ => F x.1)
        (fun x : MixedFeasibleCountState p q δ => G x.1) := by
  rw [mixedCompatibleCountWeightedInnerReal_eq_sum_weight
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ F G]
  exact sum_mixedCountFiberWeightReal_mul_eq_feasibleSubtype p q δ F G

theorem mixedCompatibleCountWeightedMeanZeroReal_iff_feasible
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (F : CountSimplex3 q → ℝ) :
    compatibleCountWeightedMeanZeroReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ F ↔
      mixedFeasibleCountWeightedMeanZeroReal p q δ
        (fun x : MixedFeasibleCountState p q δ => F x.1) := by
  unfold compatibleCountWeightedMeanZeroReal fiberWeightedMeanZeroReal
    mixedFeasibleCountWeightedMeanZeroReal
  rw [mixedCompatibleCountWeightedSumReal_eq_feasible
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ F]

theorem mixedCountSimplexFeasible_linearCountFiberState_of_mem_support
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (x : CountSimplex3 q)
    (t : Fin (q - countCoord i x + 1))
    (hx : mixedCountSimplexFeasible p q δ x)
    (ht : t.1 ∈ mixedCompletionSupport p q δ next i (countCoord i x)) :
    mixedCountSimplexFeasible p q δ
      (linearCountFiberState q next hnext i x t) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa [linearCountFiberState] using hx i
  · by_cases hjt : j = next i
    · subst j
      have hTarget :
          mixedFeasible p q δ (next i) t.1 :=
        mixedCompletionSupport_target_mixedFeasible
          (p := p) (q := q) (δ := δ) (left := next)
          (i := i) (s := countCoord i x) (t := t.1)
          (hx i) ht
      simpa [linearCountFiberState] using hTarget
    · have hother : j = otherRemainingRow i (next i) := by
        have hCases :
            j = next i ∨ j = otherRemainingRow i (next i) :=
          fin3_eq_left_or_right_of_mem_remaining
            (i := i) (left := next i)
            (right := otherRemainingRow i (next i)) (j := j)
            (hnext i) (otherRemainingRow_mem (hnext i))
            ((otherRemainingRow_ne_left (hnext i)).symm) hji
        exact hCases.elim (fun h => (hjt h).elim) id
      subst j
      have hOther :
          mixedFeasible p q δ (otherRemainingRow i (next i))
            (q - countCoord i x - t.1) :=
        mixedCompletionSupport_other_mixedFeasible
          (p := p) (q := q) (δ := δ) (left := next)
          (i := i) (right := otherRemainingRow i (next i))
          (s := countCoord i x) (t := t.1)
          hp (hnext i) (otherRemainingRow_mem (hnext i))
          ((otherRemainingRow_ne_left (hnext i)).symm)
          (hx i) ht
      simpa [linearCountFiberState] using hOther

theorem mixedCountSimplexFeasible_linearCountFiberState_of_weight_ne_zero
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (x : CountSimplex3 q)
    (t : Fin (q - countCoord i x + 1))
    (hx : mixedCountSimplexFeasible p q δ x)
    (ht :
      mixedCompletionWeight p q δ next i (countCoord i x) t.1 ≠ 0) :
    mixedCountSimplexFeasible p q δ
      (linearCountFiberState q next hnext i x t) := by
  by_cases hmem :
      t.1 ∈ mixedCompletionSupport p q δ next i (countCoord i x)
  · exact
      mixedCountSimplexFeasible_linearCountFiberState_of_mem_support
        p q δ next hp hnext i x t hx hmem
  · have hzero :
        mixedCompletionWeight p q δ next i (countCoord i x) t.1 = 0 :=
      mixedCompletionWeight_eq_zero_of_not_mem_support
        (p := p) (q := q) (δ := δ) (left := next)
        (i := i) (s := countCoord i x) (t := t.1) (ht := hmem)
    exact (ht hzero).elim

theorem mixedCountSimplexFeasible_linearCountFiberState_of_mem_support_of_source
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (x : CountSimplex3 q)
    (t : Fin (q - countCoord i x + 1))
    (hsource : mixedFeasible p q δ i (countCoord i x))
    (ht : t.1 ∈ mixedCompletionSupport p q δ next i (countCoord i x)) :
    mixedCountSimplexFeasible p q δ
      (linearCountFiberState q next hnext i x t) := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa [linearCountFiberState] using hsource
  · by_cases hjt : j = next i
    · subst j
      have hTarget :
          mixedFeasible p q δ (next i) t.1 :=
        mixedCompletionSupport_target_mixedFeasible
          (p := p) (q := q) (δ := δ) (left := next)
          (i := i) (s := countCoord i x) (t := t.1)
          hsource ht
      simpa [linearCountFiberState] using hTarget
    · have hother : j = otherRemainingRow i (next i) := by
        have hCases :
            j = next i ∨ j = otherRemainingRow i (next i) :=
          fin3_eq_left_or_right_of_mem_remaining
            (i := i) (left := next i)
            (right := otherRemainingRow i (next i)) (j := j)
            (hnext i) (otherRemainingRow_mem (hnext i))
            ((otherRemainingRow_ne_left (hnext i)).symm) hji
        exact hCases.elim (fun h => (hjt h).elim) id
      subst j
      have hOther :
          mixedFeasible p q δ (otherRemainingRow i (next i))
            (q - countCoord i x - t.1) :=
        mixedCompletionSupport_other_mixedFeasible
          (p := p) (q := q) (δ := δ) (left := next)
          (i := i) (right := otherRemainingRow i (next i))
          (s := countCoord i x) (t := t.1)
          hp (hnext i) (otherRemainingRow_mem (hnext i))
          ((otherRemainingRow_ne_left (hnext i)).symm)
          hsource ht
      simpa [linearCountFiberState] using hOther

theorem mixedCountSimplexFeasible_linearCountFiberState_of_weight_ne_zero_of_source
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (x : CountSimplex3 q)
    (t : Fin (q - countCoord i x + 1))
    (hsource : mixedFeasible p q δ i (countCoord i x))
    (ht :
      mixedCompletionWeight p q δ next i (countCoord i x) t.1 ≠ 0) :
    mixedCountSimplexFeasible p q δ
      (linearCountFiberState q next hnext i x t) := by
  by_cases hmem :
      t.1 ∈ mixedCompletionSupport p q δ next i (countCoord i x)
  · exact
      mixedCountSimplexFeasible_linearCountFiberState_of_mem_support_of_source
        p q δ next hp hnext i x t hsource hmem
  · have hzero :
        mixedCompletionWeight p q δ next i (countCoord i x) t.1 = 0 :=
      mixedCompletionWeight_eq_zero_of_not_mem_support
        (p := p) (q := q) (δ := δ) (left := next)
        (i := i) (s := countCoord i x) (t := t.1) (ht := hmem)
    exact (ht hzero).elim

/-- Extend a function on the feasible mixed count states by zero to the ambient
count simplex. -/
noncomputable def mixedFeasibleCountExtendReal
    (p q : Nat) (δ : Fin 3 → Int)
    (F : MixedFeasibleCountState p q δ → ℝ) :
    CountSimplex3 q → ℝ := by
  classical
  exact fun x =>
    if hx : mixedCountSimplexFeasible p q δ x then F ⟨x, hx⟩ else 0

theorem mixedFeasibleCountExtendReal_apply_of_feasible
    (p q : Nat) (δ : Fin 3 → Int)
    (F : MixedFeasibleCountState p q δ → ℝ)
    (x : CountSimplex3 q) (hx : mixedCountSimplexFeasible p q δ x) :
    mixedFeasibleCountExtendReal p q δ F x = F ⟨x, hx⟩ := by
  classical
  simp [mixedFeasibleCountExtendReal, hx]

theorem mixedFeasibleCountExtendReal_add
    (p q : Nat) (δ : Fin 3 → Int)
    (F G : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountExtendReal p q δ (F + G) =
      mixedFeasibleCountExtendReal p q δ F +
        mixedFeasibleCountExtendReal p q δ G := by
  classical
  funext x
  by_cases hx : mixedCountSimplexFeasible p q δ x <;>
    simp [mixedFeasibleCountExtendReal, hx]

theorem mixedFeasibleCountExtendReal_smul
    (p q : Nat) (δ : Fin 3 → Int)
    (c : ℝ) (F : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountExtendReal p q δ (c • F) =
      c • mixedFeasibleCountExtendReal p q δ F := by
  classical
  funext x
  by_cases hx : mixedCountSimplexFeasible p q δ x <;>
    simp [mixedFeasibleCountExtendReal, hx]

/-- The mixed conditional count update at a feasible source only depends on
the values of the input function on feasible target count states. -/
theorem mixedCountConditionalProjectionReal_congr_on_feasible
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F G : CountSimplex3 q → ℝ) (x : CountSimplex3 q)
    (hx : mixedCountSimplexFeasible p q δ x)
    (hFG :
      ∀ y : CountSimplex3 q,
        mixedCountSimplexFeasible p q δ y → F y = G y) :
    mixedCountConditionalProjectionReal p q δ next hnext i F x =
      mixedCountConditionalProjectionReal p q δ next hnext i G x := by
  classical
  unfold mixedCountConditionalProjectionReal
  apply Finset.sum_congr rfl
  intro t _
  by_cases htWeight :
      mixedCompletionWeight p q δ next i (countCoord i x) t.1 = 0
  · simp [htWeight]
  · have hTarget :
        mixedCountSimplexFeasible p q δ
          (linearCountFiberState q next hnext i x t) :=
      mixedCountSimplexFeasible_linearCountFiberState_of_weight_ne_zero
        p q δ next hp hnext i x t hx htWeight
    rw [hFG _ hTarget]

/-- The mixed heat-bath count operator at a feasible source only depends on
feasible target count states. -/
theorem mixedCountHeatBathOperatorReal_congr_on_feasible
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F G : CountSimplex3 q → ℝ) (x : CountSimplex3 q)
    (hx : mixedCountSimplexFeasible p q δ x)
    (hFG :
      ∀ y : CountSimplex3 q,
        mixedCountSimplexFeasible p q δ y → F y = G y) :
    mixedCountHeatBathOperatorReal p q δ next hnext F x =
      mixedCountHeatBathOperatorReal p q δ next hnext G x := by
  rw [mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
      p q δ next hnext F x,
    mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
      p q δ next hnext G x]
  apply congrArg (fun z : ℝ => z / 3)
  apply Finset.sum_congr rfl
  intro i _
  exact
    mixedCountConditionalProjectionReal_congr_on_feasible
      p q δ next hp hnext i F G x hx hFG

/-- The mixed heat-bath count operator restricted to the feasible support of the
compatible count fibers. -/
noncomputable def mixedFeasibleCountHeatBathOperatorReal
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (_hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    (MixedFeasibleCountState p q δ → ℝ) →ₗ[ℝ]
      (MixedFeasibleCountState p q δ → ℝ) where
  toFun F := fun x =>
    mixedCountHeatBathOperatorReal p q δ next hnext
      (mixedFeasibleCountExtendReal p q δ F) x.1
  map_add' F G := by
    funext x
    rw [mixedFeasibleCountExtendReal_add]
    simp
  map_smul' c F := by
    funext x
    rw [mixedFeasibleCountExtendReal_smul]
    simp

theorem mixedCountHeatBathOperatorReal_eq_mixedFeasibleCountHeatBathOperatorReal
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : CountSimplex3 q → ℝ) (x : MixedFeasibleCountState p q δ) :
    mixedCountHeatBathOperatorReal p q δ next hnext F x.1 =
      mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext
        (fun y : MixedFeasibleCountState p q δ => F y.1) x := by
  classical
  simpa [mixedFeasibleCountHeatBathOperatorReal] using
    mixedCountHeatBathOperatorReal_congr_on_feasible
      p q δ next hp hnext F
      (mixedFeasibleCountExtendReal p q δ
        (fun y : MixedFeasibleCountState p q δ => F y.1))
      x.1 x.2
      (by
        intro y hy
        classical
        simp [mixedFeasibleCountExtendReal, hy])

theorem mixedFeasibleCountConditionalProjectionReal_eq_base
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : MixedFeasibleCountState p q δ → ℝ)
    (x : MixedFeasibleCountState p q δ) :
    mixedCountConditionalProjectionReal p q δ next hnext i
        (mixedFeasibleCountExtendReal p q δ F) x.1 =
      mixedBaseCountConditionalProjectionReal q δ next hnext i
        (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
          F ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm y))
        (mixedFeasibleBaseCountSimplex p q δ x) := by
  classical
  let xb := mixedFeasibleBaseCountSimplex p q δ x
  let B := mixedBaseTotal q δ - countCoord i xb
  let nL := mixedRowNegOffset δ (next i)
  let nR := mixedRowNegOffset δ (otherRemainingRow i (next i))
  let E := mixedFeasibleCountExtendReal p q δ F
  let G : CountSimplex3 (mixedBaseTotal q δ) → ℝ :=
    fun y => F ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm y)
  let nativeTerm : Nat → ℝ := fun t =>
    if ht : t < q - countCoord i x.1 + 1 then
      (mixedCompletionWeight p q δ next i (countCoord i x.1) t : ℝ) *
        E (linearCountFiberState q next hnext i x.1 ⟨t, ht⟩)
    else 0
  let baseTerm : Nat → ℝ := fun r =>
    if hr : r < B + 1 then
      (mixedBaseCompletionWeight q δ next i (countCoord i xb) r : ℝ) *
        G (linearCountFiberState (mixedBaseTotal q δ) next hnext i xb ⟨r, hr⟩)
    else 0
  let right := otherRemainingRow i (next i)
  have hright : right ∈ remainingRows i :=
    otherRemainingRow_mem (hnext i)
  have hne : next i ≠ right :=
    (otherRemainingRow_ne_left (hnext i)).symm
  have hQ_remaining :=
    mixedBaseRemaining_add_negOffsets_eq_q_sub_of_state
      (p := p) (q := q) (δ := δ) (i := i)
      (left := next i) (right := right) (hnext i) hright hne x
  have hLen :
      q - countCoord i x.1 + 1 = nL + ((B + 1) + nR) := by
    have hQ' : B + nL + nR = q - countCoord i x.1 := by
      dsimp [B, nL, nR, xb, right]
      simpa [mixedFeasibleBaseCountSimplex_coord] using hQ_remaining
    omega
  have hNative :
      mixedCountConditionalProjectionReal p q δ next hnext i E x.1 =
        ∑ t ∈ Finset.range (q - countCoord i x.1 + 1), nativeTerm t := by
    unfold mixedCountConditionalProjectionReal
    conv_rhs => rw [← Fin.sum_univ_eq_sum_range (fun t => nativeTerm t)]
    apply Finset.sum_congr rfl
    intro t _
    rcases t with ⟨t, ht⟩
    dsimp [nativeTerm]
    rw [dif_pos ht]
  have hBase :
      mixedBaseCountConditionalProjectionReal q δ next hnext i G xb =
        ∑ r ∈ Finset.range (B + 1), baseTerm r := by
    unfold mixedBaseCountConditionalProjectionReal
    conv_rhs => rw [← Fin.sum_univ_eq_sum_range (fun r => baseTerm r)]
    apply Finset.sum_congr rfl
    intro r _
    rcases r with ⟨r, hr⟩
    have hrB : r < B + 1 := by
      simpa [B] using hr
    dsimp [baseTerm]
    rw [dif_pos hrB]
  have hPrefix : (∑ t ∈ Finset.range nL, nativeTerm t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have htlt : t < mixedRowNegOffset δ (next i) := by
      simpa [nL] using Finset.mem_range.mp ht
    have hzero :=
      mixedCompletionWeight_eq_zero_of_lt_negOffset
        (p := p) (q := q) (δ := δ) (next := next)
        (i := i) x htlt
    dsimp [nativeTerm]
    split
    · simp [hzero]
    · simp
  have hMiddle :
      (∑ r ∈ Finset.range (B + 1), nativeTerm (nL + r)) =
        ∑ r ∈ Finset.range (B + 1), baseTerm r := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrlt : r < B + 1 := Finset.mem_range.mp hr
    have hrle : r ≤ B := Nat.le_of_lt_succ hrlt
    have hNativeLt : nL + r < q - countCoord i x.1 + 1 := by
      rw [hLen]
      omega
    have hWeight :
        mixedCompletionWeight p q δ next i (countCoord i x.1) (nL + r) =
          mixedBaseCompletionWeight q δ next i (countCoord i xb) r := by
      have h :=
        mixedCompletionWeight_eq_baseCompletionWeight_middle
          (p := p) (q := q) (δ := δ) (next := next)
          (i := i) hp (hnext i) x (r := r) ?_
      · simpa [nL, xb, mixedFeasibleBaseCountSimplex_coord] using h
      · simpa [B, xb, mixedFeasibleBaseCountSimplex_coord] using hrle
    have hStateVal :
        mixedBaseCountSimplexToCountSimplex q δ hneg
            (linearCountFiberState (mixedBaseTotal q δ) next hnext i xb
              ⟨r, hrlt⟩) =
          linearCountFiberState q next hnext i x.1
            ⟨nL + r, hNativeLt⟩ := by
      simpa [xb, nL] using
        mixedBaseCountSimplexToCountSimplex_linearCountFiberState
          (p := p) (q := q) (δ := δ) (next := next)
          hneg hnext i x ⟨r, hrlt⟩ hNativeLt
    have hFeas :
        mixedCountSimplexFeasible p q δ
          (linearCountFiberState q next hnext i x.1
            ⟨nL + r, hNativeLt⟩) := by
      rw [← hStateVal]
      exact
        (mixedBaseCountSimplexToFeasibleState p q δ hp hneg
          (linearCountFiberState (mixedBaseTotal q δ) next hnext i xb
            ⟨r, hrlt⟩)).2
    have hValue :
        E (linearCountFiberState q next hnext i x.1
            ⟨nL + r, hNativeLt⟩) =
          G (linearCountFiberState (mixedBaseTotal q δ) next hnext i xb
            ⟨r, hrlt⟩) := by
      dsimp [E]
      rw [mixedFeasibleCountExtendReal_apply_of_feasible
        p q δ F _ hFeas]
      dsimp [G]
      congr 1
      apply Subtype.ext
      exact hStateVal.symm
    dsimp [nativeTerm, baseTerm]
    simp [hNativeLt, hrlt, hWeight, hValue]
  have hTail :
      (∑ u ∈ Finset.range nR, nativeTerm (nL + ((B + 1) + u))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hult : u < mixedRowNegOffset δ (otherRemainingRow i (next i)) := by
      simpa [nR] using Finset.mem_range.mp hu
    have hNativeLt :
        nL + ((B + 1) + u) < q - countCoord i x.1 + 1 := by
      rw [hLen]
      omega
    have hzero :=
      mixedCompletionWeight_eq_zero_of_tail
        (p := p) (q := q) (δ := δ) (next := next)
        (i := i) hp (hnext i) x hult
    dsimp [nativeTerm]
    simp [nL, B, xb, hzero, mixedFeasibleBaseCountSimplex_coord]
  rw [hNative, hBase, hLen]
  rw [Finset.sum_range_add nativeTerm nL ((B + 1) + nR)]
  rw [hPrefix, zero_add]
  rw [Finset.sum_range_add (fun r => nativeTerm (nL + r)) (B + 1) nR]
  rw [hTail, add_zero]
  exact hMiddle

theorem mixedFeasibleCountHeatBathOperatorReal_eq_base
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : MixedFeasibleCountState p q δ → ℝ)
    (x : MixedFeasibleCountState p q δ) :
    mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F x =
      mixedBaseCountHeatBathOperatorReal q δ next hnext
        (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
          F ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm y))
        (mixedFeasibleBaseCountSimplex p q δ x) := by
  let E := mixedFeasibleCountExtendReal p q δ F
  let G : CountSimplex3 (mixedBaseTotal q δ) → ℝ :=
    fun y => F ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm y)
  change mixedCountHeatBathOperatorReal p q δ next hnext E x.1 =
    mixedBaseCountHeatBathOperatorReal q δ next hnext G
      (mixedFeasibleBaseCountSimplex p q δ x)
  rw [mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
    (p := p) (q := q) (δ := δ) (next := next) hnext E x.1]
  unfold mixedBaseCountHeatBathOperatorReal
  apply congrArg (fun z : ℝ => z / 3)
  apply Finset.sum_congr rfl
  intro i _
  exact
    mixedFeasibleCountConditionalProjectionReal_eq_base
      p q δ next hp hneg hnext i F x

theorem mixedCompatibleCountWeightedInnerReal_operator_eq_feasible
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F G : CountSimplex3 q → ℝ) :
    compatibleCountWeightedInnerReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ F
        (mixedCountHeatBathOperatorReal p q δ next hnext G) =
      mixedFeasibleCountWeightedInnerReal p q δ
        (fun x : MixedFeasibleCountState p q δ => F x.1)
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext
          (fun x : MixedFeasibleCountState p q δ => G x.1)) := by
  rw [mixedCompatibleCountWeightedInnerReal_eq_feasible
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ F
    (mixedCountHeatBathOperatorReal p q δ next hnext G)]
  unfold mixedFeasibleCountWeightedInnerReal
  apply Finset.sum_congr rfl
  intro x _
  have hxOp :=
    mixedCountHeatBathOperatorReal_eq_mixedFeasibleCountHeatBathOperatorReal
      p q δ next hp hnext G x
  simpa using congrArg
    (fun z : ℝ =>
      mixedCountFiberWeightReal p q δ x.1 *
        (fun x : MixedFeasibleCountState p q δ => F x.1) x * z)
    hxOp

theorem mixedCompatibleCountWeightedMeanZeroReal_extend_iff
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (F : MixedFeasibleCountState p q δ → ℝ) :
    compatibleCountWeightedMeanZeroReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ (mixedFeasibleCountExtendReal p q δ F) ↔
      mixedFeasibleCountWeightedMeanZeroReal p q δ F := by
  rw [mixedCompatibleCountWeightedMeanZeroReal_iff_feasible
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ
    (mixedFeasibleCountExtendReal p q δ F)]
  constructor
  · intro h
    unfold mixedFeasibleCountWeightedMeanZeroReal
      mixedFeasibleCountWeightedSumReal at *
    have hsum :
        (∑ x : MixedFeasibleCountState p q δ,
          mixedCountFiberWeightReal p q δ x.1 *
            (fun x : MixedFeasibleCountState p q δ =>
              mixedFeasibleCountExtendReal p q δ F x.1) x) =
        ∑ x : MixedFeasibleCountState p q δ,
          mixedCountFiberWeightReal p q δ x.1 * F x := by
      apply Finset.sum_congr rfl
      intro x _
      simp [mixedFeasibleCountExtendReal, x.2]
    rwa [hsum] at h
  · intro h
    unfold mixedFeasibleCountWeightedMeanZeroReal
      mixedFeasibleCountWeightedSumReal at *
    have hsum :
        (∑ x : MixedFeasibleCountState p q δ,
          mixedCountFiberWeightReal p q δ x.1 *
            (fun x : MixedFeasibleCountState p q δ =>
              mixedFeasibleCountExtendReal p q δ F x.1) x) =
        ∑ x : MixedFeasibleCountState p q δ,
          mixedCountFiberWeightReal p q δ x.1 * F x := by
      apply Finset.sum_congr rfl
      intro x _
      simp [mixedFeasibleCountExtendReal, x.2]
    rwa [hsum]

theorem mixedCompatibleCountWeightedInnerReal_operator_eq_feasible_extend
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F G : MixedFeasibleCountState p q δ → ℝ) :
    compatibleCountWeightedInnerReal
        (P := P) (Q := Q) (mixedThreeRowParams p q δ next)
        q hCardQ
        (mixedFeasibleCountExtendReal p q δ F)
        (mixedCountHeatBathOperatorReal p q δ next hnext
          (mixedFeasibleCountExtendReal p q δ G)) =
      mixedFeasibleCountWeightedInnerReal p q δ F
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) := by
  rw [mixedCompatibleCountWeightedInnerReal_operator_eq_feasible
    (P := P) (Q := Q) p q δ next hp hCardP hCardQ hnext
    (mixedFeasibleCountExtendReal p q δ F)
    (mixedFeasibleCountExtendReal p q δ G)]
  have hF :
      (fun x : MixedFeasibleCountState p q δ =>
        mixedFeasibleCountExtendReal p q δ F x.1) = F := by
    funext x
    simp [mixedFeasibleCountExtendReal, x.2]
  have hG :
      (fun x : MixedFeasibleCountState p q δ =>
        mixedFeasibleCountExtendReal p q δ G x.1) = G := by
    funext x
    simp [mixedFeasibleCountExtendReal, x.2]
  rw [hF, hG]

theorem mixedFeasibleCountWeightedSumReal_ext
    (p q : Nat) (δ : Fin 3 → Int)
    {F G : MixedFeasibleCountState p q δ → ℝ}
    (hFG : ∀ x, F x = G x) :
    mixedFeasibleCountWeightedSumReal p q δ F =
      mixedFeasibleCountWeightedSumReal p q δ G := by
  unfold mixedFeasibleCountWeightedSumReal
  apply Finset.sum_congr rfl
  intro x _
  rw [hFG x]

theorem mixedFeasibleCountWeightedInnerReal_ext
    (p q : Nat) (δ : Fin 3 → Int)
    {F F' G G' : MixedFeasibleCountState p q δ → ℝ}
    (hF : ∀ x, F x = F' x) (hG : ∀ x, G x = G' x) :
    mixedFeasibleCountWeightedInnerReal p q δ F G =
      mixedFeasibleCountWeightedInnerReal p q δ F' G' := by
  unfold mixedFeasibleCountWeightedInnerReal
  apply Finset.sum_congr rfl
  intro x _
  rw [hF x, hG x]

theorem mixedFeasibleCountWeightedInnerReal_comm
    (p q : Nat) (δ : Fin 3 → Int)
    (F G : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountWeightedInnerReal p q δ F G =
      mixedFeasibleCountWeightedInnerReal p q δ G F := by
  unfold mixedFeasibleCountWeightedInnerReal
  apply Finset.sum_congr rfl
  intro x _
  ring

noncomputable def mixedFeasibleCountWeightedToEuclideanLinear
    (p q : Nat) (δ : Fin 3 → Int) :
    (MixedFeasibleCountState p q δ → ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (MixedFeasibleCountState p q δ) where
  toFun F :=
    functionToEuclidean fun x : MixedFeasibleCountState p q δ =>
      Real.sqrt (mixedCountFiberWeightReal p q δ x.1) * F x
  map_add' F G := by
    ext x
    simp [functionToEuclidean, PiLp.add_apply, mul_add]
  map_smul' c F := by
    ext x
    simp [functionToEuclidean, PiLp.smul_apply, smul_eq_mul]
    ring_nf

noncomputable def mixedFeasibleCountWeightedFromEuclideanLinear
    (p q : Nat) (δ : Fin 3 → Int) :
    EuclideanSpace ℝ (MixedFeasibleCountState p q δ) →ₗ[ℝ]
      (MixedFeasibleCountState p q δ → ℝ) where
  toFun U := fun x : MixedFeasibleCountState p q δ =>
    U x / Real.sqrt (mixedCountFiberWeightReal p q δ x.1)
  map_add' U V := by
    funext x
    simp only [Pi.add_apply, PiLp.add_apply]
    ring_nf
  map_smul' c U := by
    funext x
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring_nf

theorem mixedFeasibleCountWeightedFrom_toEuclidean
    (p q : Nat) (δ : Fin 3 → Int)
    (F : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountWeightedFromEuclideanLinear p q δ
        (mixedFeasibleCountWeightedToEuclideanLinear p q δ F) = F := by
  funext x
  unfold mixedFeasibleCountWeightedFromEuclideanLinear
    mixedFeasibleCountWeightedToEuclideanLinear functionToEuclidean
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hsqrt_ne :
      Real.sqrt (mixedCountFiberWeightReal p q δ x.1) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos
      (mixedCountFiberWeightReal_pos_of_feasible p q δ x.1 x.2))
  field_simp [hsqrt_ne]

theorem mixedFeasibleCountWeightedTo_fromEuclidean
    (p q : Nat) (δ : Fin 3 → Int)
    (U : EuclideanSpace ℝ (MixedFeasibleCountState p q δ)) :
    mixedFeasibleCountWeightedToEuclideanLinear p q δ
        (mixedFeasibleCountWeightedFromEuclideanLinear p q δ U) = U := by
  ext x
  unfold mixedFeasibleCountWeightedFromEuclideanLinear
    mixedFeasibleCountWeightedToEuclideanLinear functionToEuclidean
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  have hsqrt_ne :
      Real.sqrt (mixedCountFiberWeightReal p q δ x.1) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos
      (mixedCountFiberWeightReal_pos_of_feasible p q δ x.1 x.2))
  field_simp [hsqrt_ne]

theorem mixedFeasibleCountWeightedToEuclidean_inner
    (p q : Nat) (δ : Fin 3 → Int)
    (F G : MixedFeasibleCountState p q δ → ℝ) :
    finiteInnerEuclidean
        (mixedFeasibleCountWeightedToEuclideanLinear p q δ F)
        (mixedFeasibleCountWeightedToEuclideanLinear p q δ G) =
      mixedFeasibleCountWeightedInnerReal p q δ F G := by
  classical
  unfold finiteInnerEuclidean mixedFeasibleCountWeightedInnerReal
    mixedFeasibleCountWeightedToEuclideanLinear functionToEuclidean
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro x _
  let w : ℝ := mixedCountFiberWeightReal p q δ x.1
  change
    (Real.sqrt w * F x) * (Real.sqrt w * G x) =
      w * F x * G x
  have hw : 0 ≤ w :=
    le_of_lt (mixedCountFiberWeightReal_pos_of_feasible p q δ x.1 x.2)
  have hsqrt : Real.sqrt w * Real.sqrt w = w := by
    simpa [pow_two] using Real.sq_sqrt hw
  calc
    (Real.sqrt w * F x) * (Real.sqrt w * G x) =
        (Real.sqrt w * Real.sqrt w) * F x * G x := by ring
    _ = w * F x * G x := by rw [hsqrt]

def mixedFeasibleCountWeightedEuclideanMeanZero
    (p q : Nat) (δ : Fin 3 → Int)
    (U : EuclideanSpace ℝ (MixedFeasibleCountState p q δ)) : Prop :=
  ∑ x : MixedFeasibleCountState p q δ,
    Real.sqrt (mixedCountFiberWeightReal p q δ x.1) * U x = 0

def mixedFeasibleCountWeightedEuclideanMeanZeroSubmodule
    (p q : Nat) (δ : Fin 3 → Int) :
    Submodule ℝ (EuclideanSpace ℝ (MixedFeasibleCountState p q δ)) where
  carrier := {U | mixedFeasibleCountWeightedEuclideanMeanZero p q δ U}
  zero_mem' := by
    unfold mixedFeasibleCountWeightedEuclideanMeanZero
    simp
  add_mem' := by
    intro U V hU hV
    unfold mixedFeasibleCountWeightedEuclideanMeanZero at *
    calc
      (∑ x : MixedFeasibleCountState p q δ,
        Real.sqrt (mixedCountFiberWeightReal p q δ x.1) * (U x + V x))
          =
        (∑ x : MixedFeasibleCountState p q δ,
          Real.sqrt (mixedCountFiberWeightReal p q δ x.1) * U x) +
        (∑ x : MixedFeasibleCountState p q δ,
          Real.sqrt (mixedCountFiberWeightReal p q δ x.1) * V x) := by
          simp [mul_add, Finset.sum_add_distrib]
      _ = 0 := by rw [hU, hV]; ring
  smul_mem' := by
    intro c U hU
    unfold mixedFeasibleCountWeightedEuclideanMeanZero at *
    calc
      (∑ x : MixedFeasibleCountState p q δ,
        Real.sqrt (mixedCountFiberWeightReal p q δ x.1) * (c * U x))
          =
        c *
          (∑ x : MixedFeasibleCountState p q δ,
            Real.sqrt (mixedCountFiberWeightReal p q δ x.1) * U x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = 0 := by rw [hU]; ring

theorem mixedFeasibleCountWeightedEuclideanMeanZero_toEuclidean_iff
    (p q : Nat) (δ : Fin 3 → Int)
    (F : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountWeightedEuclideanMeanZero p q δ
        (mixedFeasibleCountWeightedToEuclideanLinear p q δ F) ↔
      mixedFeasibleCountWeightedMeanZeroReal p q δ F := by
  classical
  unfold mixedFeasibleCountWeightedEuclideanMeanZero
    mixedFeasibleCountWeightedMeanZeroReal mixedFeasibleCountWeightedSumReal
    mixedFeasibleCountWeightedToEuclideanLinear functionToEuclidean
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  have hsum :
      (∑ x : MixedFeasibleCountState p q δ,
        Real.sqrt (mixedCountFiberWeightReal p q δ x.1) *
          (Real.sqrt (mixedCountFiberWeightReal p q δ x.1) * F x)) =
      ∑ x : MixedFeasibleCountState p q δ,
        mixedCountFiberWeightReal p q δ x.1 * F x := by
    apply Finset.sum_congr rfl
    intro x _
    let w : ℝ := mixedCountFiberWeightReal p q δ x.1
    change Real.sqrt w * (Real.sqrt w * F x) = w * F x
    have hw : 0 ≤ w :=
      le_of_lt (mixedCountFiberWeightReal_pos_of_feasible p q δ x.1 x.2)
    have hsqrt : Real.sqrt w * Real.sqrt w = w := by
      simpa [pow_two] using Real.sq_sqrt hw
    calc
      Real.sqrt w * (Real.sqrt w * F x) =
          (Real.sqrt w * Real.sqrt w) * F x := by ring
      _ = w * F x := by rw [hsqrt]
  rw [hsum]

theorem mixedFeasibleCountWeightedMeanZeroReal_fromEuclidean_iff
    (p q : Nat) (δ : Fin 3 → Int)
    (U : EuclideanSpace ℝ (MixedFeasibleCountState p q δ)) :
    mixedFeasibleCountWeightedMeanZeroReal p q δ
        (mixedFeasibleCountWeightedFromEuclideanLinear p q δ U) ↔
      mixedFeasibleCountWeightedEuclideanMeanZero p q δ U := by
  have h :=
    mixedFeasibleCountWeightedEuclideanMeanZero_toEuclidean_iff p q δ
      (mixedFeasibleCountWeightedFromEuclideanLinear p q δ U)
  rw [mixedFeasibleCountWeightedTo_fromEuclidean] at h
  exact h.symm

theorem mixedFeasibleCountWeightedSumReal_const
    (p q : Nat) (δ : Fin 3 → Int) (c : ℝ) :
    mixedFeasibleCountWeightedSumReal p q δ
        (fun _ : MixedFeasibleCountState p q δ => c) =
      mixedFeasibleCountWeightedSumReal p q δ
        (fun _ : MixedFeasibleCountState p q δ => (1 : ℝ)) * c := by
  classical
  unfold mixedFeasibleCountWeightedSumReal
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem mixedFeasibleCountWeightedTotalWeightReal_pos_of_state
    (p q : Nat) (δ : Fin 3 → Int)
    (x0 : MixedFeasibleCountState p q δ) :
    0 <
      mixedFeasibleCountWeightedSumReal p q δ
        (fun _ : MixedFeasibleCountState p q δ => (1 : ℝ)) := by
  classical
  unfold mixedFeasibleCountWeightedSumReal
  have hNonneg :
      ∀ x ∈ (Finset.univ : Finset (MixedFeasibleCountState p q δ)),
        0 ≤ mixedCountFiberWeightReal p q δ x.1 *
          (fun _ : MixedFeasibleCountState p q δ => (1 : ℝ)) x := by
    intro x _
    exact le_of_lt
      (mul_pos (mixedCountFiberWeightReal_pos_of_feasible p q δ x.1 x.2)
        zero_lt_one)
  have hTermPos :
      0 < mixedCountFiberWeightReal p q δ x0.1 *
          (fun _ : MixedFeasibleCountState p q δ => (1 : ℝ)) x0 := by
    exact mul_pos
      (mixedCountFiberWeightReal_pos_of_feasible p q δ x0.1 x0.2)
      zero_lt_one
  have hTermLe :
      mixedCountFiberWeightReal p q δ x0.1 *
          (fun _ : MixedFeasibleCountState p q δ => (1 : ℝ)) x0 ≤
        ∑ x : MixedFeasibleCountState p q δ,
          mixedCountFiberWeightReal p q δ x.1 *
            (fun _ : MixedFeasibleCountState p q δ => (1 : ℝ)) x := by
    exact Finset.single_le_sum hNonneg (Finset.mem_univ x0)
  exact lt_of_lt_of_le hTermPos hTermLe

theorem mixedFeasibleCountWeightedMeanZeroReal_const_eq_zero_of_state
    (p q : Nat) (δ : Fin 3 → Int)
    (x0 : MixedFeasibleCountState p q δ) (c : ℝ)
    (hMean :
      mixedFeasibleCountWeightedMeanZeroReal p q δ
        (fun _ : MixedFeasibleCountState p q δ => c)) :
    c = 0 := by
  unfold mixedFeasibleCountWeightedMeanZeroReal at hMean
  rw [mixedFeasibleCountWeightedSumReal_const] at hMean
  exact
    (mul_eq_zero.mp hMean).resolve_left
      (ne_of_gt
        (mixedFeasibleCountWeightedTotalWeightReal_pos_of_state p q δ x0))

theorem mixedFeasibleCountWeightedMeanZeroReal_exists_ne_of_ne_zero
    {p q : Nat} {δ : Fin 3 → Int}
    {F : MixedFeasibleCountState p q δ → ℝ}
    (hMean : mixedFeasibleCountWeightedMeanZeroReal p q δ F)
    (hNe : F ≠ 0) :
    ∃ x y : MixedFeasibleCountState p q δ, F x ≠ F y := by
  classical
  by_contra hConst
  have hAll :
      ∀ x y : MixedFeasibleCountState p q δ, F x = F y := by
    intro x y
    by_contra hxy
    exact hConst ⟨x, y, hxy⟩
  have hExists : ∃ x : MixedFeasibleCountState p q δ, F x ≠ 0 := by
    by_contra hZero
    have hZeroAll : ∀ x : MixedFeasibleCountState p q δ, F x = 0 := by
      intro x
      by_contra hx
      exact hZero ⟨x, hx⟩
    exact hNe (funext hZeroAll)
  rcases hExists with ⟨x0, hx0ne⟩
  have hFconst :
      F = fun _ : MixedFeasibleCountState p q δ => F x0 := by
    funext x
    exact hAll x x0
  have hx0_zero : F x0 = 0 := by
    have hConstMean :
        mixedFeasibleCountWeightedMeanZeroReal p q δ
          (fun _ : MixedFeasibleCountState p q δ => F x0) := by
      rwa [← hFconst]
    exact
      mixedFeasibleCountWeightedMeanZeroReal_const_eq_zero_of_state
        p q δ x0 (F x0) hConstMean
  exact hx0ne hx0_zero

noncomputable def mixedFeasibleCountDistance
    (p q : Nat) (δ : Fin 3 → Int)
    (x y : MixedFeasibleCountState p q δ) : Rat :=
  countGraphDistance x.1 y.1

theorem mixedFeasibleCountDistance_nonnegative
    (p q : Nat) (δ : Fin 3 → Int) :
    DistanceNonnegative (mixedFeasibleCountDistance p q δ) := by
  intro x y
  exact countGraphDistance_nonnegative x.1 y.1

theorem mixedFeasibleCountDistance_separates
    (p q : Nat) (δ : Fin 3 → Int) :
    DistanceSeparates (mixedFeasibleCountDistance p q δ) := by
  intro x y hxy
  apply Subtype.ext
  exact countGraphDistance_separates x.1 y.1 hxy

theorem mixedFeasibleBasePullback_lipschitz
    (p q : Nat) (δ : Fin 3 → Int)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hneg : mixedNegOffsetTotal δ ≤ q)
    (F : MixedFeasibleCountState p q δ → ℝ) {L : ℝ}
    (hF : LipschitzWithReal (mixedFeasibleCountDistance p q δ) L F) :
    LipschitzWithReal
      (countGraphDistance (N := mixedBaseTotal q δ)) L
      (fun y : CountSimplex3 (mixedBaseTotal q δ) =>
        F ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm y)) := by
  intro x y
  let e := mixedFeasibleBaseCountEquiv p q δ hp hneg
  have h := hF (e.symm x) (e.symm y)
  have hdist :
      mixedFeasibleCountDistance p q δ (e.symm x) (e.symm y) =
        countGraphDistance x y := by
    unfold mixedFeasibleCountDistance
    rw [mixedFeasibleCountGraphDistance_eq_baseCountDistance]
    have hx : mixedFeasibleBaseCountSimplex p q δ (e.symm x) = x := e.right_inv x
    have hy : mixedFeasibleBaseCountSimplex p q δ (e.symm y) = y := e.right_inv y
    rw [hx, hy]
  simpa [e, hdist] using h

def MixedFeasibleCountHeatBathContractsReal
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (c : ℝ) : Prop :=
  OperatorLipschitzContractionReal
    (Ω := MixedFeasibleCountState p q δ)
    (fun F : MixedFeasibleCountState p q δ → ℝ =>
      mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F)
    (mixedFeasibleCountDistance p q δ) c

theorem mixedFeasibleCountHeatBathContractsReal_of_baseCdf
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i} :
    MixedFeasibleCountHeatBathContractsReal
      p q δ next hp hnext ((2 : ℝ) / 3) := by
  intro F L hL hF x y
  have hneg : mixedNegOffsetTotal δ ≤ q :=
    mixedNegOffsetTotal_le_of_countSimplexFeasible
      (p := p) (q := q) (δ := δ) (x := x.1) x.2
  let G : CountSimplex3 (mixedBaseTotal q δ) → ℝ :=
    fun z => F ((mixedFeasibleBaseCountEquiv p q δ hp hneg).symm z)
  have hG :
      LipschitzWithReal
        (countGraphDistance (N := mixedBaseTotal q δ)) L G :=
    mixedFeasibleBasePullback_lipschitz
      p q δ hp hneg F hF
  have hBase :=
    mixedBaseCountHeatBathContractsReal_of_cdf
      (q := q) (δ := δ) (next := next) (hnext := hnext)
      G L hL hG
      (mixedFeasibleBaseCountSimplex p q δ x)
      (mixedFeasibleBaseCountSimplex p q δ y)
  have hxOp :=
    mixedFeasibleCountHeatBathOperatorReal_eq_base
      p q δ next hp hneg hnext F x
  have hyOp :=
    mixedFeasibleCountHeatBathOperatorReal_eq_base
      p q δ next hp hneg hnext F y
  have hdist :
      countGraphDistance
          (mixedFeasibleBaseCountSimplex p q δ x)
          (mixedFeasibleBaseCountSimplex p q δ y) =
        mixedFeasibleCountDistance p q δ x y := by
    unfold mixedFeasibleCountDistance
    rw [← mixedFeasibleCountGraphDistance_eq_baseCountDistance]
  change
      |mixedBaseCountHeatBathOperatorReal q δ next hnext G
          (mixedFeasibleBaseCountSimplex p q δ x) -
        mixedBaseCountHeatBathOperatorReal q δ next hnext G
          (mixedFeasibleBaseCountSimplex p q δ y)| ≤
        ((2 : ℝ) / 3) * L *
          (countGraphDistance
            (mixedFeasibleBaseCountSimplex p q δ x)
            (mixedFeasibleBaseCountSimplex p q δ y) : ℝ) at hBase
  rw [← hxOp, ← hyOp, hdist] at hBase
  exact hBase

def MixedFeasibleCountConditionalProjectionCoordLipschitzReal
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ F : MixedFeasibleCountState p q δ → ℝ, ∀ L : ℝ,
    0 ≤ L →
      LipschitzWithReal (mixedFeasibleCountDistance p q δ) L F →
        ∀ x y : MixedFeasibleCountState p q δ,
          |mixedCountConditionalProjectionReal p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F) x.1 -
            mixedCountConditionalProjectionReal p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F) y.1| ≤
            L * (natAbsDiff (countCoord i x.1) (countCoord i y.1) : ℝ)

def MixedFeasibleCountAdjacentFiberCouplings
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ a : Nat, ∀ (ha : a ≤ q), ∀ (ha1 : a + 1 ≤ q),
    mixedFeasible p q δ i a →
      mixedFeasible p q δ i (a + 1) →
        Nonempty
          (MixedCountFiberCouplingData p q δ next hnext i
            (countSimplex3WithCoord (N := q) i a ha)
            (countSimplex3WithCoord (N := q) i (a + 1) ha1))

def MixedFeasibleAdjacentCompletionWeightCouplings
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3) : Prop :=
  ∀ i : Fin 3, ∀ a : Nat, ∀ (ha : a ≤ q), ∀ (ha1 : a + 1 ≤ q),
    mixedFeasible p q δ i a →
      mixedFeasible p q δ i (a + 1) →
        Nonempty
          (MixedAdjacentCompletionWeightCouplingData p q δ next i ha ha1)

theorem mixedFeasibleCountAdjacentFiberCouplings_of_completionWeightCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hWeight : MixedFeasibleAdjacentCompletionWeightCouplings p q δ next) :
    MixedFeasibleCountAdjacentFiberCouplings p q δ next hnext := by
  intro i a ha ha1 hfa hfa1
  rcases hWeight i a ha ha1 hfa hfa1 with ⟨C⟩
  exact ⟨mixedCountAdjacentFiberCouplingData_of_completionWeightCoupling
    (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
    i ha ha1 C⟩

theorem mixedCountFiberCoupling_left_completionWeight_ne_zero
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    {i : Fin 3} {x y : CountSimplex3 q}
    (C : MixedCountFiberCouplingData p q δ next hnext i x y)
    (t : Fin (q - countCoord i x + 1))
    (u : Fin (q - countCoord i y + 1))
    (htu : C.weight t u ≠ 0) :
    mixedCompletionWeight p q δ next i (countCoord i x) t.1 ≠ 0 := by
  intro hzero
  have hsum :
      (∑ u' : Fin (q - countCoord i y + 1), C.weight t u') = 0 := by
    rw [C.left_marginal t, hzero]
  have hAll :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun u' : Fin (q - countCoord i y + 1) => C.weight t u')
      (by
        intro u' _
        exact C.weight_nonneg t u')).mp hsum
  exact htu (hAll u (Finset.mem_univ u))

theorem mixedCountFiberCoupling_right_completionWeight_ne_zero
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    {i : Fin 3} {x y : CountSimplex3 q}
    (C : MixedCountFiberCouplingData p q δ next hnext i x y)
    (t : Fin (q - countCoord i x + 1))
    (u : Fin (q - countCoord i y + 1))
    (htu : C.weight t u ≠ 0) :
    mixedCompletionWeight p q δ next i (countCoord i y) u.1 ≠ 0 := by
  intro hzero
  have hsum :
      (∑ t' : Fin (q - countCoord i x + 1), C.weight t' u) = 0 := by
    rw [C.right_marginal u, hzero]
  have hAll :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun t' : Fin (q - countCoord i x + 1) => C.weight t' u)
      (by
        intro t' _
        exact C.weight_nonneg t' u)).mp hsum
  exact htu (hAll t (Finset.mem_univ t))

theorem mixedFeasibleCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling_of_source
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    {i : Fin 3} {x y : CountSimplex3 q}
    (hxsource : mixedFeasible p q δ i (countCoord i x))
    (hysource : mixedFeasible p q δ i (countCoord i y))
    (C : MixedCountFiberCouplingData p q δ next hnext i x y)
    (F : MixedFeasibleCountState p q δ → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (mixedFeasibleCountDistance p q δ) L F) :
    |mixedCountConditionalProjectionReal p q δ next hnext i
        (mixedFeasibleCountExtendReal p q δ F) x -
      mixedCountConditionalProjectionReal p q δ next hnext i
        (mixedFeasibleCountExtendReal p q δ F) y| ≤
        L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ) := by
  classical
  let X :
      Fin (q - countCoord i x + 1) → CountSimplex3 q :=
    fun t => linearCountFiberState q next hnext i x t
  let Y :
      Fin (q - countCoord i y + 1) → CountSimplex3 q :=
    fun u => linearCountFiberState q next hnext i y u
  let delta : ℝ := (natAbsDiff (countCoord i x) (countCoord i y) : ℝ)
  let E := mixedFeasibleCountExtendReal p q δ F
  have hAvgX :
      mixedCountConditionalProjectionReal p q δ next hnext i E x =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * E (X t) := by
    unfold mixedCountConditionalProjectionReal
    change
      (∑ t : Fin (q - countCoord i x + 1),
        (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
          E (X t)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * E (X t)
    calc
      (∑ t : Fin (q - countCoord i x + 1),
        (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
          E (X t))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (∑ u : Fin (q - countCoord i y + 1), (C.weight t u : ℝ)) *
            E (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          have hleft :
              (∑ u : Fin (q - countCoord i y + 1),
                (C.weight t u : ℝ)) =
                (mixedCompletionWeight p q δ next i
                  (countCoord i x) t.1 : ℝ) := by
            exact_mod_cast C.left_marginal t
          rw [hleft]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * E (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
  have hAvgY :
      mixedCountConditionalProjectionReal p q δ next hnext i E y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * E (Y u) := by
    unfold mixedCountConditionalProjectionReal
    change
      (∑ u : Fin (q - countCoord i y + 1),
        (mixedCompletionWeight p q δ next i (countCoord i y) u.1 : ℝ) *
          E (Y u)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * E (Y u)
    calc
      (∑ u : Fin (q - countCoord i y + 1),
        (mixedCompletionWeight p q δ next i (countCoord i y) u.1 : ℝ) *
          E (Y u))
          =
        ∑ u : Fin (q - countCoord i y + 1),
          (∑ t : Fin (q - countCoord i x + 1), (C.weight t u : ℝ)) *
            E (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          have hright :
              (∑ t : Fin (q - countCoord i x + 1),
                (C.weight t u : ℝ)) =
                (mixedCompletionWeight p q δ next i
                  (countCoord i y) u.1 : ℝ) := by
            exact_mod_cast C.right_marginal u
          rw [hright]
      _ =
        ∑ u : Fin (q - countCoord i y + 1),
          ∑ t : Fin (q - countCoord i x + 1),
            (C.weight t u : ℝ) * E (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * E (Y u) := by
          rw [Finset.sum_comm]
  have hDiff :
      mixedCountConditionalProjectionReal p q δ next hnext i E x -
          mixedCountConditionalProjectionReal p q δ next hnext i E y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (E (X t) - E (Y u)) := by
    rw [hAvgX, hAvgY]
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * E (X t)) -
          (∑ t : Fin (q - countCoord i x + 1),
            ∑ u : Fin (q - countCoord i y + 1),
              (C.weight t u : ℝ) * E (Y u))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          ((∑ u : Fin (q - countCoord i y + 1),
              (C.weight t u : ℝ) * E (X t)) -
            (∑ u : Fin (q - countCoord i y + 1),
              (C.weight t u : ℝ) * E (Y u))) := by
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            ((C.weight t u : ℝ) * E (X t) -
              (C.weight t u : ℝ) * E (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (E (X t) - E (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro u _
          ring
  have hAbsSum :
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (E (X t) - E (Y u))| ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |(C.weight t u : ℝ) * (E (X t) - E (Y u))| := by
    calc
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (E (X t) - E (Y u))|
          ≤
        ∑ t : Fin (q - countCoord i x + 1),
          |∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (E (X t) - E (Y u))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |(C.weight t u : ℝ) * (E (X t) - E (Y u))| := by
          apply Finset.sum_le_sum
          intro t _
          exact Finset.abs_sum_le_sum_abs _ _
  have hTerm :
      ∀ t : Fin (q - countCoord i x + 1),
        ∀ u : Fin (q - countCoord i y + 1),
          |(C.weight t u : ℝ) * (E (X t) - E (Y u))| ≤
            (C.weight t u : ℝ) * (L * delta) := by
    intro t u
    have hwNonnegRat : 0 ≤ C.weight t u := C.weight_nonneg t u
    have hwNonneg : 0 ≤ (C.weight t u : ℝ) := by
      exact_mod_cast hwNonnegRat
    by_cases hwZero : C.weight t u = 0
    · simp [hwZero]
    · rw [abs_mul, abs_of_nonneg hwNonneg]
      have hLeftWeight :
          mixedCompletionWeight p q δ next i (countCoord i x) t.1 ≠ 0 :=
        mixedCountFiberCoupling_left_completionWeight_ne_zero C t u hwZero
      have hRightWeight :
          mixedCompletionWeight p q δ next i (countCoord i y) u.1 ≠ 0 :=
        mixedCountFiberCoupling_right_completionWeight_ne_zero C t u hwZero
      have hXfeas :
          mixedCountSimplexFeasible p q δ (X t) :=
        mixedCountSimplexFeasible_linearCountFiberState_of_weight_ne_zero_of_source
          p q δ next hp hnext i x t hxsource hLeftWeight
      have hYfeas :
          mixedCountSimplexFeasible p q δ (Y u) :=
        mixedCountSimplexFeasible_linearCountFiberState_of_weight_ne_zero_of_source
          p q δ next hp hnext i y u hysource hRightWeight
      have hfd :
          |E (X t) - E (Y u)| ≤
            L * (countGraphDistance (X t) (Y u) : ℝ) := by
        have hSub := hF ⟨X t, hXfeas⟩ ⟨Y u, hYfeas⟩
        simpa [E, mixedFeasibleCountExtendReal, mixedFeasibleCountDistance,
          hXfeas, hYfeas] using hSub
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
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |(C.weight t u : ℝ) * (E (X t) - E (Y u))|) ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (L * delta) := by
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro u _
    exact hTerm t u
  have hWeightTotalLe :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), (C.weight t u : ℝ)) ≤ 1 := by
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), (C.weight t u : ℝ))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro t _
          exact_mod_cast C.left_marginal t
      _ ≤ 1 := by
          exact_mod_cast
            mixedCountCompletionWeight_fin_sum_le_one
              (p := p) (q := q) (δ := δ) (next := next) i x
  have hDeltaNonneg : 0 ≤ delta := by
    dsimp [delta]
    exact_mod_cast Nat.zero_le (natAbsDiff (countCoord i x) (countCoord i y))
  have hLDNonneg : 0 ≤ L * delta := mul_nonneg hL hDeltaNonneg
  have hConstLe :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (L * delta)) ≤
        L * delta := by
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (L * delta))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (∑ u : Fin (q - countCoord i y + 1), (C.weight t u : ℝ)) *
            (L * delta) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
      _ =
        (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), (C.weight t u : ℝ)) *
            (L * delta) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (L * delta) :=
          mul_le_mul_of_nonneg_right hWeightTotalLe hLDNonneg
      _ = L * delta := by ring
  rw [hDiff]
  exact hAbsSum.trans (hWeighted.trans hConstLe)

theorem mixedFeasibleCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    {i : Fin 3} {x y : MixedFeasibleCountState p q δ}
    (C : MixedCountFiberCouplingData p q δ next hnext i x.1 y.1)
    (F : MixedFeasibleCountState p q δ → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (mixedFeasibleCountDistance p q δ) L F) :
    |mixedCountConditionalProjectionReal p q δ next hnext i
        (mixedFeasibleCountExtendReal p q δ F) x.1 -
      mixedCountConditionalProjectionReal p q δ next hnext i
        (mixedFeasibleCountExtendReal p q δ F) y.1| ≤
        L * (natAbsDiff (countCoord i x.1) (countCoord i y.1) : ℝ) :=
  mixedFeasibleCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling_of_source
    (hp := hp) (hnext := hnext) (i := i) (x := x.1) (y := y.1)
    (x.2 i) (y.2 i) C F L hL hF

theorem mixedFeasibleCountHeatBathContractsReal_of_fiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCouplings : MixedCountFiberCouplings p q δ next hnext) :
    MixedFeasibleCountHeatBathContractsReal
      p q δ next hp hnext ((2 : ℝ) / 3) := by
  intro F L hL hF x y
  let E := mixedFeasibleCountExtendReal p q δ F
  change
    |mixedCountHeatBathOperatorReal p q δ next hnext E x.1 -
      mixedCountHeatBathOperatorReal p q δ next hnext E y.1| ≤
      (((2 : ℝ) / 3) * L) *
        (mixedFeasibleCountDistance p q δ x y : ℝ)
  have hAvg :
      |mixedCountHeatBathOperatorReal p q δ next hnext E x.1 -
        mixedCountHeatBathOperatorReal p q δ next hnext E y.1| ≤
        (∑ i : Fin 3,
          |mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
            mixedCountConditionalProjectionReal p q δ next hnext i E y.1|) / 3 := by
    rw [mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
        (p := p) (q := q) (δ := δ) (next := next) hnext E x.1,
      mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
        (p := p) (q := q) (δ := δ) (next := next) hnext E y.1]
    have hDiff :
        (∑ i : Fin 3,
            mixedCountConditionalProjectionReal p q δ next hnext i E x.1) / 3 -
            (∑ i : Fin 3,
              mixedCountConditionalProjectionReal p q δ next hnext i E y.1) / 3 =
          (∑ i : Fin 3,
            (mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
              mixedCountConditionalProjectionReal p q δ next hnext i E y.1)) / 3 := by
      have hSumSub :
          (∑ i : Fin 3,
            (mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
              mixedCountConditionalProjectionReal p q δ next hnext i E y.1)) =
            (∑ i : Fin 3,
              mixedCountConditionalProjectionReal p q δ next hnext i E x.1) -
              (∑ i : Fin 3,
                mixedCountConditionalProjectionReal p q δ next hnext i E y.1) := by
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
          |mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
            mixedCountConditionalProjectionReal p q δ next hnext i E y.1|) ≤
        ∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x.1) (countCoord i y.1) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    rcases hCouplings i x.1 y.1 with ⟨C⟩
    exact
      mixedFeasibleCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
        (hp := hp) (hnext := hnext) C F L hL hF
  have hDiv :
      (∑ i : Fin 3,
          |mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
            mixedCountConditionalProjectionReal p q δ next hnext i E y.1|) / 3 ≤
        (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x.1) (countCoord i y.1) : ℝ)) / 3 := by
    exact div_le_div_of_nonneg_right hEach (by norm_num)
  have hTarget :
      (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x.1) (countCoord i y.1) : ℝ)) / 3 =
        (((2 : ℝ) / 3) * L) *
          (mixedFeasibleCountDistance p q δ x y : ℝ) := by
    unfold mixedFeasibleCountDistance countGraphDistance countL1Distance
    rw [← Finset.mul_sum]
    norm_num
    ring
  exact le_trans hAvg (le_trans hDiv (le_of_eq hTarget))

theorem mixedFeasibleCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCoord :
      MixedFeasibleCountConditionalProjectionCoordLipschitzReal
        p q δ next hnext) :
    MixedFeasibleCountHeatBathContractsReal
      p q δ next hp hnext ((2 : ℝ) / 3) := by
  intro F L hL hF x y
  let E := mixedFeasibleCountExtendReal p q δ F
  change
    |mixedCountHeatBathOperatorReal p q δ next hnext E x.1 -
      mixedCountHeatBathOperatorReal p q δ next hnext E y.1| ≤
      (((2 : ℝ) / 3) * L) *
        (mixedFeasibleCountDistance p q δ x y : ℝ)
  have hAvg :
      |mixedCountHeatBathOperatorReal p q δ next hnext E x.1 -
        mixedCountHeatBathOperatorReal p q δ next hnext E y.1| ≤
        (∑ i : Fin 3,
          |mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
            mixedCountConditionalProjectionReal p q δ next hnext i E y.1|) / 3 := by
    rw [mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
        (p := p) (q := q) (δ := δ) (next := next) hnext E x.1,
      mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
        (p := p) (q := q) (δ := δ) (next := next) hnext E y.1]
    have hDiff :
        (∑ i : Fin 3,
            mixedCountConditionalProjectionReal p q δ next hnext i E x.1) / 3 -
            (∑ i : Fin 3,
              mixedCountConditionalProjectionReal p q δ next hnext i E y.1) / 3 =
          (∑ i : Fin 3,
            (mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
              mixedCountConditionalProjectionReal p q δ next hnext i E y.1)) / 3 := by
      have hSumSub :
          (∑ i : Fin 3,
            (mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
              mixedCountConditionalProjectionReal p q δ next hnext i E y.1)) =
            (∑ i : Fin 3,
              mixedCountConditionalProjectionReal p q δ next hnext i E x.1) -
              (∑ i : Fin 3,
                mixedCountConditionalProjectionReal p q δ next hnext i E y.1) := by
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
          |mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
            mixedCountConditionalProjectionReal p q δ next hnext i E y.1|) ≤
        ∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x.1) (countCoord i y.1) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact hCoord i F L hL hF x y
  have hDiv :
      (∑ i : Fin 3,
          |mixedCountConditionalProjectionReal p q δ next hnext i E x.1 -
            mixedCountConditionalProjectionReal p q δ next hnext i E y.1|) / 3 ≤
        (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x.1) (countCoord i y.1) : ℝ)) / 3 := by
    exact div_le_div_of_nonneg_right hEach (by norm_num)
  have hTarget :
      (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x.1) (countCoord i y.1) : ℝ)) / 3 =
        (((2 : ℝ) / 3) * L) *
          (mixedFeasibleCountDistance p q δ x y : ℝ) := by
    unfold mixedFeasibleCountDistance countGraphDistance countL1Distance
    rw [← Finset.mul_sum]
    norm_num
    ring
  exact le_trans hAvg (le_trans hDiv (le_of_eq hTarget))

theorem mixedFeasibleCountConditionalProjectionReal_adjacentCoordLipschitz_of_coupling
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q)
    (hfa : mixedFeasible p q δ i a)
    (hfa1 : mixedFeasible p q δ i (a + 1))
    (C : MixedCountFiberCouplingData p q δ next hnext i
      (countSimplex3WithCoord (N := q) i a ha)
      (countSimplex3WithCoord (N := q) i (a + 1) ha1))
    (F : MixedFeasibleCountState p q δ → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (mixedFeasibleCountDistance p q δ) L F) :
    |mixedCountConditionalProjectionReal p q δ next hnext i
        (mixedFeasibleCountExtendReal p q δ F)
        (countSimplex3WithCoord (N := q) i a ha) -
      mixedCountConditionalProjectionReal p q δ next hnext i
        (mixedFeasibleCountExtendReal p q δ F)
        (countSimplex3WithCoord (N := q) i (a + 1) ha1)| ≤ L := by
  have hxsource :
      mixedFeasible p q δ i
        (countCoord i (countSimplex3WithCoord (N := q) i a ha)) := by
    simpa using hfa
  have hysource :
      mixedFeasible p q δ i
        (countCoord i (countSimplex3WithCoord (N := q) i (a + 1) ha1)) := by
    simpa using hfa1
  have h :=
    mixedFeasibleCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling_of_source
      (hp := hp) (hnext := hnext) (i := i)
      (x := countSimplex3WithCoord (N := q) i a ha)
      (y := countSimplex3WithCoord (N := q) i (a + 1) ha1)
      hxsource hysource C F L hL hF
  have hDeltaNat : natAbsDiff a (a + 1) = 1 := by
    simp [natAbsDiff]
  simpa [hDeltaNat] using h

theorem mixedFeasibleCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedFeasibleCountAdjacentFiberCouplings p q δ next hnext)
    (i : Fin 3) (F : MixedFeasibleCountState p q δ → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (mixedFeasibleCountDistance p q δ) L F) :
    ∀ (r a : Nat) (har : a + r ≤ q),
      mixedFeasible p q δ i a →
      mixedFeasible p q δ i (a + r) →
        |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) a
              ((Nat.le_add_right a r).trans har) -
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F)
            (a + r) har| ≤
          L * (r : ℝ)
  | 0, a, har, _hfa, _hEnd => by
      simp
  | r + 1, a, har, hfa, hEndFeas => by
      have harMid : a + r ≤ q := by omega
      have harStep : (a + r) + 1 ≤ q := by omega
      have hmid :
          mixedFeasible p q δ i (a + r) :=
        mixedFeasible_of_le_of_le hfa hEndFeas (by omega) (by omega)
      have hStepEnd :
          mixedFeasible p q δ i ((a + r) + 1) := by
        have hEq : (a + r) + 1 = a + (r + 1) := by omega
        rwa [hEq]
      have hIH :=
        mixedFeasibleCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
          (p := p) (q := q) (δ := δ) (next := next) (hp := hp)
          (hnext := hnext)
          hAdj i F L hL hF r a harMid hfa hmid
      rcases hAdj i (a + r) harMid harStep hmid hStepEnd with ⟨C⟩
      have hStep :
          |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F)
              (a + r) harMid -
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F)
              ((a + r) + 1) harStep| ≤
            L := by
        simpa [mixedCountConditionalProjectionRealAtCoord] using
          mixedFeasibleCountConditionalProjectionReal_adjacentCoordLipschitz_of_coupling
            (p := p) (q := q) (δ := δ) (next := next)
            (hp := hp) (hnext := hnext)
            i harMid harStep hmid hStepEnd C F L hL hF
      have hEnd :
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F)
              (a + (r + 1)) har =
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F)
              ((a + r) + 1) harStep := by
        apply mixedCountConditionalProjectionRealAtCoord_congr_proof
      have hTri :
          |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F) a
              ((Nat.le_add_right a (r + 1)).trans har) -
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F)
              (a + (r + 1)) har| ≤
            |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                (mixedFeasibleCountExtendReal p q δ F) a
                ((Nat.le_add_right a r).trans harMid) -
              mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                (mixedFeasibleCountExtendReal p q δ F)
                (a + r) harMid| +
            |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                (mixedFeasibleCountExtendReal p q δ F)
                (a + r) harMid -
              mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                (mixedFeasibleCountExtendReal p q δ F)
                ((a + r) + 1) harStep| := by
        rw [hEnd]
        have hStart :
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                (mixedFeasibleCountExtendReal p q δ F) a
                ((Nat.le_add_right a (r + 1)).trans har) =
              mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                (mixedFeasibleCountExtendReal p q δ F) a
                ((Nat.le_add_right a r).trans harMid) :=
          mixedCountConditionalProjectionRealAtCoord_congr_proof
            p q δ next hnext i (mixedFeasibleCountExtendReal p q δ F) _ _
        rw [hStart]
        have hdecomp :
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                (mixedFeasibleCountExtendReal p q δ F) a
                ((Nat.le_add_right a r).trans harMid) -
              mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                (mixedFeasibleCountExtendReal p q δ F)
                ((a + r) + 1) harStep =
              (mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                  (mixedFeasibleCountExtendReal p q δ F) a
                  ((Nat.le_add_right a r).trans harMid) -
                mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                  (mixedFeasibleCountExtendReal p q δ F)
                  (a + r) harMid) +
              (mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                  (mixedFeasibleCountExtendReal p q δ F)
                  (a + r) harMid -
                mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
                  (mixedFeasibleCountExtendReal p q δ F)
                  ((a + r) + 1) harStep) := by
          ring
        rw [hdecomp]
        exact abs_add_le _ _
      calc
        |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) a
            ((Nat.le_add_right a (r + 1)).trans har) -
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F)
            (a + (r + 1)) har|
            ≤
          |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F) a
              ((Nat.le_add_right a r).trans harMid) -
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F)
              (a + r) harMid| +
          |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F)
              (a + r) harMid -
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
              (mixedFeasibleCountExtendReal p q δ F)
              ((a + r) + 1) harStep| := hTri
        _ ≤ L * (r : ℝ) + L := add_le_add hIH hStep
        _ = L * ((r + 1 : Nat) : ℝ) := by
          norm_num
          ring

theorem mixedFeasibleCountConditionalProjectionRealAtCoord_lipschitz_of_adjacentCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedFeasibleCountAdjacentFiberCouplings p q δ next hnext)
    (i : Fin 3) (F : MixedFeasibleCountState p q δ → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (mixedFeasibleCountDistance p q δ) L F)
    {a b : Nat} (ha : a ≤ q) (hb : b ≤ q)
    (hfa : mixedFeasible p q δ i a)
    (hfb : mixedFeasible p q δ i b) :
    |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
        (mixedFeasibleCountExtendReal p q δ F) a ha -
      mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
        (mixedFeasibleCountExtendReal p q δ F) b hb| ≤
      L * (natAbsDiff a b : ℝ) := by
  by_cases hab : a ≤ b
  · have har : a + (b - a) ≤ q := by omega
    have hEndFeas :
        mixedFeasible p q δ i (a + (b - a)) := by
      have hEq : a + (b - a) = b := by omega
      rwa [hEq]
    have hfwd :=
      mixedFeasibleCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (δ := δ) (next := next) (hp := hp)
        (hnext := hnext)
        hAdj i F L hL hF (b - a) a har hfa hEndFeas
    have hStart :
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) a
            ((Nat.le_add_right a (b - a)).trans har) =
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) a ha :=
      mixedCountConditionalProjectionRealAtCoord_congr_proof
        p q δ next hnext i (mixedFeasibleCountExtendReal p q δ F) _ _
    have hEnd :
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F)
            (a + (b - a)) har =
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) b hb := by
      unfold mixedCountConditionalProjectionRealAtCoord
      apply mixedCountConditionalProjectionReal_eq_of_countCoord_eq
      simp
      omega
    calc
      |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
          (mixedFeasibleCountExtendReal p q δ F) a ha -
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
          (mixedFeasibleCountExtendReal p q δ F) b hb|
          =
        |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) a
            ((Nat.le_add_right a (b - a)).trans har) -
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F)
            (a + (b - a)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((b - a : Nat) : ℝ) := hfwd
      _ = L * (natAbsDiff a b : ℝ) := by
          simp [natAbsDiff, hab]
  · have hba : b ≤ a := by omega
    have har : b + (a - b) ≤ q := by omega
    have hEndFeas :
        mixedFeasible p q δ i (b + (a - b)) := by
      have hEq : b + (a - b) = a := by omega
      rwa [hEq]
    have hfwd :=
      mixedFeasibleCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (δ := δ) (next := next) (hp := hp)
        (hnext := hnext)
        hAdj i F L hL hF (a - b) b har hfb hEndFeas
    have hStart :
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) b
            ((Nat.le_add_right b (a - b)).trans har) =
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) b hb :=
      mixedCountConditionalProjectionRealAtCoord_congr_proof
        p q δ next hnext i (mixedFeasibleCountExtendReal p q δ F) _ _
    have hEnd :
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F)
            (b + (a - b)) har =
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) a ha := by
      unfold mixedCountConditionalProjectionRealAtCoord
      apply mixedCountConditionalProjectionReal_eq_of_countCoord_eq
      simp
      omega
    calc
      |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
          (mixedFeasibleCountExtendReal p q δ F) a ha -
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
          (mixedFeasibleCountExtendReal p q δ F) b hb|
          =
        |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) b hb -
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) a ha| := by
          rw [abs_sub_comm]
      _ =
        |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F) b
            ((Nat.le_add_right b (a - b)).trans har) -
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i
            (mixedFeasibleCountExtendReal p q δ F)
            (b + (a - b)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((a - b : Nat) : ℝ) := hfwd
      _ = L * (natAbsDiff a b : ℝ) := by
          simp [natAbsDiff, hab]

theorem mixedFeasibleCountConditionalProjectionReal_coordLipschitz_of_adjacentFiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedFeasibleCountAdjacentFiberCouplings p q δ next hnext) :
    MixedFeasibleCountConditionalProjectionCoordLipschitzReal
      p q δ next hnext := by
  intro i F L hL hF x y
  rw [mixedCountConditionalProjectionReal_eq_canonical
      (p := p) (q := q) (δ := δ) (next := next) hnext i
      (mixedFeasibleCountExtendReal p q δ F) x.1,
    mixedCountConditionalProjectionReal_eq_canonical
      (p := p) (q := q) (δ := δ) (next := next) hnext i
      (mixedFeasibleCountExtendReal p q δ F) y.1]
  exact
    mixedFeasibleCountConditionalProjectionRealAtCoord_lipschitz_of_adjacentCouplings
      (p := p) (q := q) (δ := δ) (next := next)
      (hp := hp) (hnext := hnext)
      hAdj i F L hL hF
      (countCoord_le_total i x.1) (countCoord_le_total i y.1)
      (x.2 i) (y.2 i)

theorem mixedFeasibleCountHeatBathContractsReal_of_adjacentFiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedFeasibleCountAdjacentFiberCouplings p q δ next hnext) :
    MixedFeasibleCountHeatBathContractsReal
      p q δ next hp hnext ((2 : ℝ) / 3) :=
  mixedFeasibleCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    (p := p) (q := q) (δ := δ) (next := next)
    (hp := hp) (hnext := hnext)
    (mixedFeasibleCountConditionalProjectionReal_coordLipschitz_of_adjacentFiberCouplings
      (p := p) (q := q) (δ := δ) (next := next)
      (hp := hp) (hnext := hnext) hAdj)

theorem mixedFeasibleCountHeatBathContractsReal_of_feasibleAdjacentCompletionWeightCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hWeight : MixedFeasibleAdjacentCompletionWeightCouplings p q δ next) :
    MixedFeasibleCountHeatBathContractsReal
      p q δ next hp hnext ((2 : ℝ) / 3) :=
  mixedFeasibleCountHeatBathContractsReal_of_adjacentFiberCouplings
    (p := p) (q := q) (δ := δ) (next := next)
    (hp := hp) (hnext := hnext)
    (mixedFeasibleCountAdjacentFiberCouplings_of_completionWeightCouplings
      (p := p) (q := q) (δ := δ) (next := next)
      (hnext := hnext) hWeight)

theorem mixedFeasibleCountAdjacentFiberCouplings_of_global
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedCountAdjacentFiberCouplings p q δ next hnext) :
    MixedFeasibleCountAdjacentFiberCouplings p q δ next hnext := by
  intro i a ha ha1 _hfa _hfa1
  exact hAdj i a ha ha1

theorem mixedFeasibleCountHeatBathContractsReal_of_adjacentCompletionWeightCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hp : (p : Int) = (q : Int) + fin3IntTotal δ}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hWeight : MixedAdjacentCompletionWeightCouplings p q δ next) :
    MixedFeasibleCountHeatBathContractsReal
      p q δ next hp hnext ((2 : ℝ) / 3) :=
  mixedFeasibleCountHeatBathContractsReal_of_adjacentFiberCouplings
    (p := p) (q := q) (δ := δ) (next := next)
    (hp := hp) (hnext := hnext)
    (mixedFeasibleCountAdjacentFiberCouplings_of_global
      (p := p) (q := q) (δ := δ) (next := next)
      (hnext := hnext)
      (mixedCountAdjacentFiberCouplings_of_completionWeightCouplings
        (p := p) (q := q) (δ := δ) (next := next)
        (hnext := hnext) hWeight))

def MixedFeasibleCountWeightedRealEigenvalueUpper
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (bound : ℝ) : Prop :=
  ∀ μ : ℝ, ∀ G : MixedFeasibleCountState p q δ → ℝ,
    mixedFeasibleCountWeightedMeanZeroReal p q δ G →
      G ≠ 0 →
        mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G =
          (fun x => μ * G x) →
            μ ≤ bound

theorem mixedFeasibleCountWeightedRealEigenvalueUpper_of_lipschitz_contraction
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hContract :
      MixedFeasibleCountHeatBathContractsReal
        p q δ next hp hnext ((2 : ℝ) / 3)) :
    MixedFeasibleCountWeightedRealEigenvalueUpper
      p q δ next hp hnext ((2 : ℝ) / 3) := by
  intro μ G hG0 hGne hEig
  have hNonconst : FunctionNonconstantReal G :=
    mixedFeasibleCountWeightedMeanZeroReal_exists_ne_of_ne_zero hG0 hGne
  rcases exactLipschitzWitnessReal_of_nonconstant
      (Ω := MixedFeasibleCountState p q δ)
      (dist := mixedFeasibleCountDistance p q δ)
      (f := G)
      (mixedFeasibleCountDistance_nonnegative p q δ)
      (mixedFeasibleCountDistance_separates p q δ)
      hNonconst with ⟨L, ⟨hL⟩⟩
  exact real_eigenvalue_le_of_lipschitz_contraction hContract hL hEig

noncomputable def mixedFeasibleCountEuclideanConjugateOperator
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    EuclideanSpace ℝ (MixedFeasibleCountState p q δ) →ₗ[ℝ]
      EuclideanSpace ℝ (MixedFeasibleCountState p q δ) :=
  (mixedFeasibleCountWeightedToEuclideanLinear p q δ).comp
    ((mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext).comp
      (mixedFeasibleCountWeightedFromEuclideanLinear p q δ))

theorem mixedFeasibleCountEuclideanConjugateOperator_apply_toEuclidean
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (G : MixedFeasibleCountState p q δ → ℝ) :
    mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext
        (mixedFeasibleCountWeightedToEuclideanLinear p q δ G) =
      mixedFeasibleCountWeightedToEuclideanLinear p q δ
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) := by
  simp [mixedFeasibleCountEuclideanConjugateOperator,
    mixedFeasibleCountWeightedFrom_toEuclidean]

theorem mixedFeasibleCountEuclideanConjugateOperator_preserves_meanZero
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hPreserve :
      ∀ G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedMeanZeroReal p q δ G →
          mixedFeasibleCountWeightedMeanZeroReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G))
    {U : EuclideanSpace ℝ (MixedFeasibleCountState p q δ)}
    (hU : mixedFeasibleCountWeightedEuclideanMeanZero p q δ U) :
    mixedFeasibleCountWeightedEuclideanMeanZero p q δ
      (mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext U) := by
  change
    mixedFeasibleCountWeightedEuclideanMeanZero p q δ
      (mixedFeasibleCountWeightedToEuclideanLinear p q δ
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext
          (mixedFeasibleCountWeightedFromEuclideanLinear p q δ U)))
  exact
    (mixedFeasibleCountWeightedEuclideanMeanZero_toEuclidean_iff p q δ
      (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext
        (mixedFeasibleCountWeightedFromEuclideanLinear p q δ U))).mpr
      (hPreserve
        (mixedFeasibleCountWeightedFromEuclideanLinear p q δ U)
        ((mixedFeasibleCountWeightedMeanZeroReal_fromEuclidean_iff
          p q δ U).mpr hU))

noncomputable def mixedFeasibleCountEuclideanConjugateMeanZeroRestriction
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hPreserve :
      ∀ G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedMeanZeroReal p q δ G →
          mixedFeasibleCountWeightedMeanZeroReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G)) :
    mixedFeasibleCountWeightedEuclideanMeanZeroSubmodule p q δ →ₗ[ℝ]
      mixedFeasibleCountWeightedEuclideanMeanZeroSubmodule p q δ where
  toFun U :=
    ⟨mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext U.1,
      mixedFeasibleCountEuclideanConjugateOperator_preserves_meanZero
        p q δ next hp hnext hPreserve U.2⟩
  map_add' U V := by
    apply Subtype.ext
    exact
      (mixedFeasibleCountEuclideanConjugateOperator
        p q δ next hp hnext).map_add U.1 V.1
  map_smul' c U := by
    apply Subtype.ext
    exact
      (mixedFeasibleCountEuclideanConjugateOperator
        p q δ next hp hnext).map_smul c U.1

@[simp]
theorem mixedFeasibleCountEuclideanConjugateMeanZeroRestriction_apply_val
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hPreserve :
      ∀ G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedMeanZeroReal p q δ G →
          mixedFeasibleCountWeightedMeanZeroReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G))
    (U : mixedFeasibleCountWeightedEuclideanMeanZeroSubmodule p q δ) :
    (mixedFeasibleCountEuclideanConjugateMeanZeroRestriction
      p q δ next hp hnext hPreserve U).1 =
      mixedFeasibleCountEuclideanConjugateOperator
        p q δ next hp hnext U.1 := rfl

theorem mixedFeasibleCountEuclideanConjugateOperator_finiteInner_selfAdjoint
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hSelf :
      ∀ F G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedInnerReal p q δ F
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) =
          mixedFeasibleCountWeightedInnerReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) G)
    (U V : EuclideanSpace ℝ (MixedFeasibleCountState p q δ)) :
    finiteInnerEuclidean
        (mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext U) V =
      finiteInnerEuclidean U
        (mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext V) := by
  classical
  let F := mixedFeasibleCountWeightedFromEuclideanLinear p q δ U
  let G := mixedFeasibleCountWeightedFromEuclideanLinear p q δ V
  have hU :
      U = mixedFeasibleCountWeightedToEuclideanLinear p q δ F := by
    dsimp [F]
    exact (mixedFeasibleCountWeightedTo_fromEuclidean p q δ U).symm
  have hV :
      V = mixedFeasibleCountWeightedToEuclideanLinear p q δ G := by
    dsimp [G]
    exact (mixedFeasibleCountWeightedTo_fromEuclidean p q δ V).symm
  calc
    finiteInnerEuclidean
        (mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext U) V =
      finiteInnerEuclidean
        (mixedFeasibleCountWeightedToEuclideanLinear p q δ
          (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F))
        (mixedFeasibleCountWeightedToEuclideanLinear p q δ G) := by
        rw [hU, hV]
        simp [mixedFeasibleCountEuclideanConjugateOperator, F, G,
          mixedFeasibleCountWeightedFrom_toEuclidean]
    _ =
      mixedFeasibleCountWeightedInnerReal p q δ
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) G := by
        rw [mixedFeasibleCountWeightedToEuclidean_inner]
    _ =
      mixedFeasibleCountWeightedInnerReal p q δ F
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) := by
        exact (hSelf F G).symm
    _ =
      finiteInnerEuclidean
        (mixedFeasibleCountWeightedToEuclideanLinear p q δ F)
        (mixedFeasibleCountWeightedToEuclideanLinear p q δ
          (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G)) := by
        rw [mixedFeasibleCountWeightedToEuclidean_inner]
    _ =
      finiteInnerEuclidean U
        (mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext V) := by
        rw [hU, hV]
        simp [mixedFeasibleCountEuclideanConjugateOperator, F, G,
          mixedFeasibleCountWeightedFrom_toEuclidean]

theorem mixedFeasibleCountEuclideanConjugateOperator_isSymmetric
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hSelf :
      ∀ F G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedInnerReal p q δ F
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) =
          mixedFeasibleCountWeightedInnerReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) G) :
    (mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext).IsSymmetric := by
  intro U V
  rw [← finiteInnerEuclidean_eq_inner
      (mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext U) V,
    ← finiteInnerEuclidean_eq_inner U
      (mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext V)]
  exact
    mixedFeasibleCountEuclideanConjugateOperator_finiteInner_selfAdjoint
      p q δ next hp hnext hSelf U V

theorem mixedFeasibleCountEuclideanConjugateMeanZeroRestriction_isSymmetric
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hPreserve :
      ∀ G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedMeanZeroReal p q δ G →
          mixedFeasibleCountWeightedMeanZeroReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G))
    (hSelf :
      ∀ F G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedInnerReal p q δ F
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) =
          mixedFeasibleCountWeightedInnerReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) G) :
    (mixedFeasibleCountEuclideanConjugateMeanZeroRestriction
      p q δ next hp hnext hPreserve).IsSymmetric := by
  intro U V
  simpa [mixedFeasibleCountEuclideanConjugateMeanZeroRestriction] using
    (mixedFeasibleCountEuclideanConjugateOperator_isSymmetric
      p q δ next hp hnext hSelf U.1 V.1)

theorem mixedFeasibleCountWeightedRealRayleigh_of_eigenvalueUpper
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hPreserve :
      ∀ G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedMeanZeroReal p q δ G →
          mixedFeasibleCountWeightedMeanZeroReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G))
    (hSelf :
      ∀ F G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedInnerReal p q δ F
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) =
          mixedFeasibleCountWeightedInnerReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) G)
    (hEigReal :
      MixedFeasibleCountWeightedRealEigenvalueUpper
        p q δ next hp hnext ((2 : ℝ) / 3))
    (G : MixedFeasibleCountState p q δ → ℝ)
    (hG : mixedFeasibleCountWeightedMeanZeroReal p q δ G) :
    mixedFeasibleCountWeightedInnerReal p q δ G
        (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) ≤
      ((2 : ℝ) / 3) *
        mixedFeasibleCountWeightedInnerReal p q δ G G := by
  classical
  let U := mixedFeasibleCountWeightedToEuclideanLinear p q δ G
  have hU : mixedFeasibleCountWeightedEuclideanMeanZero p q δ U :=
    (mixedFeasibleCountWeightedEuclideanMeanZero_toEuclidean_iff
      p q δ G).mpr hG
  let A := mixedFeasibleCountEuclideanConjugateOperator p q δ next hp hnext
  let R := mixedFeasibleCountEuclideanConjugateMeanZeroRestriction
    p q δ next hp hnext hPreserve
  have hEig :
      ∀ μ : ℝ, Module.End.HasEigenvalue R μ → μ ≤ (2 : ℝ) / 3 := by
    intro μ hμ
    rcases hμ.exists_hasUnifEigenvector with ⟨v, hv⟩
    have hvEig : R v = μ • v := hv.apply_eq_smul
    let Uv : EuclideanSpace ℝ (MixedFeasibleCountState p q δ) := v.1
    let Fv : MixedFeasibleCountState p q δ → ℝ :=
      mixedFeasibleCountWeightedFromEuclideanLinear p q δ Uv
    have hUeig : A Uv = μ • Uv := by
      have hvVal := congrArg Subtype.val hvEig
      change (R v).1 = (μ • v).1 at hvVal
      rw [mixedFeasibleCountEuclideanConjugateMeanZeroRestriction_apply_val] at hvVal
      change
        mixedFeasibleCountEuclideanConjugateOperator
            p q δ next hp hnext v.1 =
          (μ • v).1
      exact hvVal
    have hFv0 : mixedFeasibleCountWeightedMeanZeroReal p q δ Fv := by
      exact
        (mixedFeasibleCountWeightedMeanZeroReal_fromEuclidean_iff
          p q δ Uv).mpr v.2
    have hFvne : Fv ≠ 0 := by
      intro hFzero
      have hTo :=
        congrArg (mixedFeasibleCountWeightedToEuclideanLinear p q δ) hFzero
      have hUvZero : Uv = 0 := by
        have hToFv :
            mixedFeasibleCountWeightedToEuclideanLinear p q δ Fv = Uv := by
          dsimp [Fv]
          exact mixedFeasibleCountWeightedTo_fromEuclidean p q δ Uv
        have hToZero :
            mixedFeasibleCountWeightedToEuclideanLinear p q δ
                (0 : MixedFeasibleCountState p q δ → ℝ) = 0 :=
          (mixedFeasibleCountWeightedToEuclideanLinear p q δ).map_zero
        rw [hToFv, hToZero] at hTo
        exact hTo
      apply hv.2
      apply Subtype.ext
      exact hUvZero
    have hEigFv :
        mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext Fv =
          fun x => μ * Fv x := by
      have hApply :=
        congrArg (mixedFeasibleCountWeightedFromEuclideanLinear p q δ) hUeig
      change
        mixedFeasibleCountWeightedFromEuclideanLinear p q δ
            (mixedFeasibleCountEuclideanConjugateOperator
              p q δ next hp hnext Uv) =
          mixedFeasibleCountWeightedFromEuclideanLinear p q δ (μ • Uv) at hApply
      have hMap :
          mixedFeasibleCountWeightedFromEuclideanLinear p q δ (μ • Uv) =
            μ • Fv := by
        simp [Fv]
      have hLeft :
          mixedFeasibleCountWeightedFromEuclideanLinear p q δ
              (mixedFeasibleCountEuclideanConjugateOperator
                p q δ next hp hnext Uv) =
            mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext Fv := by
        have hUvTo :
            mixedFeasibleCountWeightedToEuclideanLinear p q δ Fv = Uv := by
          dsimp [Fv]
          exact mixedFeasibleCountWeightedTo_fromEuclidean p q δ Uv
        have hApplyTo :=
          mixedFeasibleCountEuclideanConjugateOperator_apply_toEuclidean
            p q δ next hp hnext Fv
        rw [hUvTo] at hApplyTo
        have hFrom :=
          congrArg (mixedFeasibleCountWeightedFromEuclideanLinear p q δ)
            hApplyTo
        rwa [mixedFeasibleCountWeightedFrom_toEuclidean] at hFrom
      calc
        mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext Fv =
            mixedFeasibleCountWeightedFromEuclideanLinear p q δ
              (mixedFeasibleCountEuclideanConjugateOperator
                p q δ next hp hnext Uv) := hLeft.symm
        _ = mixedFeasibleCountWeightedFromEuclideanLinear p q δ
              (μ • Uv) := hApply
        _ = μ • Fv := hMap
        _ = fun x => μ * Fv x := by rfl
    exact hEigReal μ Fv hFv0 hFvne hEigFv
  let v :
      mixedFeasibleCountWeightedEuclideanMeanZeroSubmodule p q δ :=
    ⟨U, hU⟩
  have hRaySub :=
    real_inner_apply_le_of_isSymmetric_eigenvalue_le
      R
      (mixedFeasibleCountEuclideanConjugateMeanZeroRestriction_isSymmetric
        p q δ next hp hnext hPreserve hSelf)
      hEig v
  have hRayEuclidean :
      finiteInnerEuclidean U (A U) ≤
        ((2 : ℝ) / 3) * finiteInnerEuclidean U U := by
    simpa [v, R, A, mixedFeasibleCountEuclideanConjugateMeanZeroRestriction,
      finiteInnerEuclidean_eq_inner] using hRaySub
  have hAU :
      A U =
        mixedFeasibleCountWeightedToEuclideanLinear p q δ
          (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) := by
    simpa [A, U] using
      mixedFeasibleCountEuclideanConjugateOperator_apply_toEuclidean
        p q δ next hp hnext G
  rw [hAU] at hRayEuclidean
  simpa [U, mixedFeasibleCountWeightedToEuclidean_inner] using hRayEuclidean

theorem mixedFeasibleCountWeightedRealRayleigh_of_lipschitz_contraction
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hPreserve :
      ∀ G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedMeanZeroReal p q δ G →
          mixedFeasibleCountWeightedMeanZeroReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G))
    (hSelf :
      ∀ F G : MixedFeasibleCountState p q δ → ℝ,
        mixedFeasibleCountWeightedInnerReal p q δ F
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) =
          mixedFeasibleCountWeightedInnerReal p q δ
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext F) G)
    (hContract :
      MixedFeasibleCountHeatBathContractsReal
        p q δ next hp hnext ((2 : ℝ) / 3)) :
    ∀ G : MixedFeasibleCountState p q δ → ℝ,
      mixedFeasibleCountWeightedMeanZeroReal p q δ G →
        mixedFeasibleCountWeightedInnerReal p q δ G
            (mixedFeasibleCountHeatBathOperatorReal p q δ next hp hnext G) ≤
          ((2 : ℝ) / 3) *
            mixedFeasibleCountWeightedInnerReal p q δ G G :=
  mixedFeasibleCountWeightedRealRayleigh_of_eigenvalueUpper
    p q δ next hp hnext hPreserve hSelf
    (mixedFeasibleCountWeightedRealEigenvalueUpper_of_lipschitz_contraction
      p q δ next hp hnext hContract)

end SignedAllocationState
end KTV.Johnson
