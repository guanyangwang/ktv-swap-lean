import KTV.Johnson.SectorParams.CountHeatBath

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SectorParams

/-- The count state obtained by freezing the source row `i` at its current
count and assigning the chosen remaining row `next i` the completion count
`t`. -/
noncomputable def linearCountFiberState
    (q : Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (x : CountSimplex3 q)
    (t : Fin (q - countCoord i x + 1)) : CountSimplex3 q :=
  countSimplex3WithFrozenTarget
    (N := q) i (next i) (countCoord i x) t.1
    (countCoord_le_total i x) (hnext i) (Nat.le_of_lt_succ t.2)

noncomputable def mixedCountConditionalProjection
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) : Rat :=
  ∑ t : Fin (q - countCoord i x + 1),
    mixedCompletionWeight p q δ next i (countCoord i x) t.1 *
      F (linearCountFiberState q next hnext i x t)

noncomputable def mixedCountHeatBathOperator
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) : Rat :=
  (∑ i : Fin 3,
      mixedCountConditionalProjection p q δ next hnext i F x) / 3

noncomputable def mixedCountConditionalProjectionLinear
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) :
    (CountSimplex3 q → Rat) →ₗ[Rat] (CountSimplex3 q → Rat) where
  toFun F := mixedCountConditionalProjection p q δ next hnext i F
  map_add' F G := by
    funext x
    unfold mixedCountConditionalProjection
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  map_smul' c F := by
    funext x
    unfold mixedCountConditionalProjection
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

@[simp]
theorem mixedCountConditionalProjectionLinear_apply
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    mixedCountConditionalProjectionLinear p q δ next hnext i F x =
      mixedCountConditionalProjection p q δ next hnext i F x := rfl

noncomputable def mixedCountHeatBathOperatorLinear
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    (CountSimplex3 q → Rat) →ₗ[Rat] (CountSimplex3 q → Rat) :=
  ((1 : Rat) / 3) •
    (∑ i : Fin 3, mixedCountConditionalProjectionLinear p q δ next hnext i)

@[simp]
theorem mixedCountHeatBathOperatorLinear_apply
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    mixedCountHeatBathOperatorLinear p q δ next hnext F x =
      mixedCountHeatBathOperator p q δ next hnext F x := by
  unfold mixedCountHeatBathOperatorLinear mixedCountHeatBathOperator
  simp [Finset.sum_apply, smul_eq_mul]
  ring

noncomputable def mixedCountHeatBathOperatorReal
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    (CountSimplex3 q → ℝ) →ₗ[ℝ] (CountSimplex3 q → ℝ) :=
  ratLinearMapRealExtension
    (mixedCountHeatBathOperatorLinear p q δ next hnext)

theorem mixedCountConditionalProjection_eq_sum_fiberState
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    mixedCountConditionalProjection p q δ next hnext i F x =
      ∑ t : Fin (q - countCoord i x + 1),
        mixedCompletionWeight p q δ next i (countCoord i x) t.1 *
          F (linearCountFiberState q next hnext i x t) := by
  rfl

theorem mixedCountCompletionWeight_fin_sum_le_one
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) (x : CountSimplex3 q) :
    (∑ t : Fin (q - countCoord i x + 1),
      mixedCompletionWeight p q δ next i (countCoord i x) t.1) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact mixedCompletionWeight_sum_le_one p q δ next i (countCoord i x)

def MixedCountConditionalProjectionCoordLipschitz
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ F : CountSimplex3 q → Rat, ∀ L : Rat,
    0 ≤ L →
      LipschitzWith (countGraphDistance (N := q)) L F →
        ∀ x y : CountSimplex3 q,
          |mixedCountConditionalProjection p q δ next hnext i F x -
            mixedCountConditionalProjection p q δ next hnext i F y| ≤
              L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat)

def MixedCountHeatBathContracts
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (c : Rat) : Prop :=
  ∀ F : CountSimplex3 q → Rat, ∀ L : Rat,
    0 ≤ L →
      LipschitzWith (countGraphDistance (N := q)) L F →
        LipschitzWith (countGraphDistance (N := q)) (c * L)
          (mixedCountHeatBathOperator p q δ next hnext F)

noncomputable def linearCountConditionalProjectionReal
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) : ℝ :=
  ∑ t : Fin (q - countCoord i x + 1),
    (linearCompletionWeight p q d next i (countCoord i x) t.1 : ℝ) *
      F (linearCountFiberState q next hnext i x t)

noncomputable def mixedCountConditionalProjectionReal
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) : ℝ :=
  ∑ t : Fin (q - countCoord i x + 1),
    (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
      F (linearCountFiberState q next hnext i x t)

theorem linearCountConditionalProjection_eq_sum_fiberState
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    linearCountConditionalProjection p q d next hnext i F x =
      ∑ t : Fin (q - countCoord i x + 1),
        linearCompletionWeight p q d next i (countCoord i x) t.1 *
          F (linearCountFiberState q next hnext i x t) := by
  rfl

theorem linearCountConditionalProjectionReal_eq_extension
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) :
    ratLinearMapRealExtension
        (linearCountConditionalProjectionLinear p q d next hnext i) F x =
      linearCountConditionalProjectionReal p q d next hnext i F x := by
  classical
  let X : Fin (q - countCoord i x + 1) → CountSimplex3 q :=
    fun t => linearCountFiberState q next hnext i x t
  have hBasis :
      ∀ t : Fin (q - countCoord i x + 1),
        (∑ y : CountSimplex3 q,
          ((piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
            F y) = F (X t) := by
    intro t
    calc
      (∑ y : CountSimplex3 q,
          ((piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
            F y)
          =
        (piSingleRat (Ω := CountSimplex3 q) (X t) (X t) : ℝ) *
          F (X t) := by
          apply Finset.sum_eq_single (X t)
          · intro y _ hy
            have hxy : X t ≠ y := fun h => hy h.symm
            simp [piSingleRat, hxy]
          · intro hnot
            exact (hnot (Finset.mem_univ (X t))).elim
      _ = F (X t) := by simp [piSingleRat]
  unfold ratLinearMapRealExtension linearCountConditionalProjectionReal
  change
    (∑ y : CountSimplex3 q,
      ((linearCountConditionalProjectionLinear p q d next hnext i)
          (piSingleRat (Ω := CountSimplex3 q) y) x : ℝ) * F y) =
    ∑ t : Fin (q - countCoord i x + 1),
      (linearCompletionWeight p q d next i (countCoord i x) t.1 : ℝ) *
        F (linearCountFiberState q next hnext i x t)
  calc
    (∑ y : CountSimplex3 q,
      ((linearCountConditionalProjectionLinear p q d next hnext i)
          (piSingleRat (Ω := CountSimplex3 q) y) x : ℝ) * F y)
        =
      ∑ y : CountSimplex3 q,
        ((∑ t : Fin (q - countCoord i x + 1),
            linearCompletionWeight p q d next i (countCoord i x) t.1 *
              piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
          F y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [linearCountConditionalProjectionLinear_apply,
          linearCountConditionalProjection_eq_sum_fiberState]
    _ =
      ∑ y : CountSimplex3 q,
        (∑ t : Fin (q - countCoord i x + 1),
          ((linearCompletionWeight p q d next i (countCoord i x) t.1 *
            piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ)) *
          F y := by
        apply Finset.sum_congr rfl
        intro y _
        norm_num
    _ =
      ∑ y : CountSimplex3 q,
        ∑ t : Fin (q - countCoord i x + 1),
          ((linearCompletionWeight p q d next i (countCoord i x) t.1 *
            piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
            F y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_mul]
    _ =
      ∑ t : Fin (q - countCoord i x + 1),
        ∑ y : CountSimplex3 q,
          ((linearCompletionWeight p q d next i (countCoord i x) t.1 *
            piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
            F y := by
        rw [Finset.sum_comm]
    _ =
      ∑ t : Fin (q - countCoord i x + 1),
        (linearCompletionWeight p q d next i (countCoord i x) t.1 : ℝ) *
          F (X t) := by
        apply Finset.sum_congr rfl
        intro t _
        calc
          (∑ y : CountSimplex3 q,
            ((linearCompletionWeight p q d next i (countCoord i x) t.1 *
                piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
              F y)
              =
            (linearCompletionWeight p q d next i (countCoord i x) t.1 : ℝ) *
              (∑ y : CountSimplex3 q,
                ((piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
                  F y) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _
              rw [Rat.cast_mul]
              ring
          _ =
            (linearCompletionWeight p q d next i (countCoord i x) t.1 : ℝ) *
              F (X t) := by
              rw [hBasis t]
    _ =
      ∑ t : Fin (q - countCoord i x + 1),
        (linearCompletionWeight p q d next i (countCoord i x) t.1 : ℝ) *
          F (linearCountFiberState q next hnext i x t) := by
        rfl

theorem mixedCountConditionalProjectionReal_eq_extension
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) :
    ratLinearMapRealExtension
        (mixedCountConditionalProjectionLinear p q δ next hnext i) F x =
      mixedCountConditionalProjectionReal p q δ next hnext i F x := by
  classical
  let X : Fin (q - countCoord i x + 1) → CountSimplex3 q :=
    fun t => linearCountFiberState q next hnext i x t
  have hBasis :
      ∀ t : Fin (q - countCoord i x + 1),
        (∑ y : CountSimplex3 q,
          ((piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
            F y) = F (X t) := by
    intro t
    calc
      (∑ y : CountSimplex3 q,
          ((piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
            F y)
          =
        (piSingleRat (Ω := CountSimplex3 q) (X t) (X t) : ℝ) *
          F (X t) := by
          apply Finset.sum_eq_single (X t)
          · intro y _ hy
            have hxy : X t ≠ y := fun h => hy h.symm
            simp [piSingleRat, hxy]
          · intro hnot
            exact (hnot (Finset.mem_univ (X t))).elim
      _ = F (X t) := by simp [piSingleRat]
  unfold ratLinearMapRealExtension mixedCountConditionalProjectionReal
  change
    (∑ y : CountSimplex3 q,
      ((mixedCountConditionalProjectionLinear p q δ next hnext i)
          (piSingleRat (Ω := CountSimplex3 q) y) x : ℝ) * F y) =
    ∑ t : Fin (q - countCoord i x + 1),
      (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
        F (linearCountFiberState q next hnext i x t)
  calc
    (∑ y : CountSimplex3 q,
      ((mixedCountConditionalProjectionLinear p q δ next hnext i)
          (piSingleRat (Ω := CountSimplex3 q) y) x : ℝ) * F y)
        =
      ∑ y : CountSimplex3 q,
        ((∑ t : Fin (q - countCoord i x + 1),
            mixedCompletionWeight p q δ next i (countCoord i x) t.1 *
              piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
          F y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [mixedCountConditionalProjectionLinear_apply,
          mixedCountConditionalProjection_eq_sum_fiberState]
    _ =
      ∑ y : CountSimplex3 q,
        (∑ t : Fin (q - countCoord i x + 1),
          ((mixedCompletionWeight p q δ next i (countCoord i x) t.1 *
            piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ)) *
          F y := by
        apply Finset.sum_congr rfl
        intro y _
        norm_num
    _ =
      ∑ y : CountSimplex3 q,
        ∑ t : Fin (q - countCoord i x + 1),
          ((mixedCompletionWeight p q δ next i (countCoord i x) t.1 *
            piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
            F y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_mul]
    _ =
      ∑ t : Fin (q - countCoord i x + 1),
        ∑ y : CountSimplex3 q,
          ((mixedCompletionWeight p q δ next i (countCoord i x) t.1 *
            piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
            F y := by
        rw [Finset.sum_comm]
    _ =
      ∑ t : Fin (q - countCoord i x + 1),
        (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
          F (X t) := by
        apply Finset.sum_congr rfl
        intro t _
        calc
          (∑ y : CountSimplex3 q,
            ((mixedCompletionWeight p q δ next i (countCoord i x) t.1 *
                piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
              F y)
              =
            (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
              (∑ y : CountSimplex3 q,
                ((piSingleRat (Ω := CountSimplex3 q) y (X t) : Rat) : ℝ) *
                  F y) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _
              rw [Rat.cast_mul]
              ring
          _ =
            (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
              F (X t) := by
              rw [hBasis t]
    _ =
      ∑ t : Fin (q - countCoord i x + 1),
        (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
          F (linearCountFiberState q next hnext i x t) := by
        rfl

theorem linearCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) :
    linearCountHeatBathOperatorReal p q d next hnext F x =
      (∑ i : Fin 3,
        linearCountConditionalProjectionReal p q d next hnext i F x) / 3 := by
  unfold linearCountHeatBathOperatorReal linearCountHeatBathOperatorLinear
  rw [ratLinearMapRealExtension_smul,
    ratLinearMapRealExtension_sum]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (((1 : Rat) / 3 : Rat) : ℝ) *
        (∑ i : Fin 3,
          ratLinearMapRealExtension
            (linearCountConditionalProjectionLinear p q d next hnext i) F x)
        =
      ((1 : ℝ) / 3) *
        (∑ i : Fin 3,
          linearCountConditionalProjectionReal p q d next hnext i F x) := by
        norm_num
        apply Finset.sum_congr rfl
        intro i _
        exact linearCountConditionalProjectionReal_eq_extension
          p q d next hnext i F x
    _ =
      (∑ i : Fin 3,
        linearCountConditionalProjectionReal p q d next hnext i F x) / 3 := by
        ring

theorem mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) :
    mixedCountHeatBathOperatorReal p q δ next hnext F x =
      (∑ i : Fin 3,
        mixedCountConditionalProjectionReal p q δ next hnext i F x) / 3 := by
  unfold mixedCountHeatBathOperatorReal mixedCountHeatBathOperatorLinear
  rw [ratLinearMapRealExtension_smul,
    ratLinearMapRealExtension_sum]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (((1 : Rat) / 3 : Rat) : ℝ) *
        (∑ i : Fin 3,
          ratLinearMapRealExtension
            (mixedCountConditionalProjectionLinear p q δ next hnext i) F x)
        =
      ((1 : ℝ) / 3) *
        (∑ i : Fin 3,
          mixedCountConditionalProjectionReal p q δ next hnext i F x) := by
        norm_num
        apply Finset.sum_congr rfl
        intro i _
        exact mixedCountConditionalProjectionReal_eq_extension
          p q δ next hnext i F x
    _ =
      (∑ i : Fin 3,
        mixedCountConditionalProjectionReal p q δ next hnext i F x) / 3 := by
        ring

/-- Weighted fiber coupling for the linear count conditional projection.  The
two marginal identities are exactly the `linearCompletionWeight` distributions
appearing in the source and target fibers; the support estimate is the metric
transport input needed for Section 5.2 scalar-count. -/
structure LinearCountFiberCouplingData
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (x y : CountSimplex3 q) where
  weight :
    Fin (q - countCoord i x + 1) →
      Fin (q - countCoord i y + 1) → Rat
  weight_nonneg :
    ∀ t u, 0 ≤ weight t u
  left_marginal :
    ∀ t,
      (∑ u : Fin (q - countCoord i y + 1), weight t u) =
        linearCompletionWeight p q d next i (countCoord i x) t.1
  right_marginal :
    ∀ u,
      (∑ t : Fin (q - countCoord i x + 1), weight t u) =
        linearCompletionWeight p q d next i (countCoord i y) u.1
  support_distance :
    ∀ t u, weight t u ≠ 0 →
      countGraphDistance
          (linearCountFiberState q next hnext i x t)
          (linearCountFiberState q next hnext i y u) ≤
        (natAbsDiff (countCoord i x) (countCoord i y) : Rat)

def LinearCountFiberCouplings
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ x y : CountSimplex3 q,
    Nonempty (LinearCountFiberCouplingData p q d next hnext i x y)

/-- Weighted fiber coupling for the mixed-sign count conditional projection.
This is the Sec. 5/6 scalar/count-sector analogue of
`LinearCountFiberCouplingData`, with `mixedCompletionWeight` in both
marginals. -/
structure MixedCountFiberCouplingData
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (x y : CountSimplex3 q) where
  weight :
    Fin (q - countCoord i x + 1) →
      Fin (q - countCoord i y + 1) → Rat
  weight_nonneg :
    ∀ t u, 0 ≤ weight t u
  left_marginal :
    ∀ t,
      (∑ u : Fin (q - countCoord i y + 1), weight t u) =
        mixedCompletionWeight p q δ next i (countCoord i x) t.1
  right_marginal :
    ∀ u,
      (∑ t : Fin (q - countCoord i x + 1), weight t u) =
        mixedCompletionWeight p q δ next i (countCoord i y) u.1
  support_distance :
    ∀ t u, weight t u ≠ 0 →
      countGraphDistance
          (linearCountFiberState q next hnext i x t)
          (linearCountFiberState q next hnext i y u) ≤
        (natAbsDiff (countCoord i x) (countCoord i y) : Rat)

def MixedCountFiberCouplings
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ x y : CountSimplex3 q,
    Nonempty (MixedCountFiberCouplingData p q δ next hnext i x y)

/-- Real-coordinate Lipschitz statement for the weighted mixed conditional
projection.  This is the real-coefficient analogue of
`MixedCountConditionalProjectionCoordLipschitz`. -/
def MixedCountConditionalProjectionCoordLipschitzReal
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ F : CountSimplex3 q → ℝ, ∀ L : ℝ,
    0 ≤ L →
      LipschitzWithReal (countGraphDistance (N := q)) L F →
        ∀ x y : CountSimplex3 q,
          |mixedCountConditionalProjectionReal p q δ next hnext i F x -
            mixedCountConditionalProjectionReal p q δ next hnext i F y| ≤
              L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ)

def MixedCountHeatBathContractsReal
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (c : ℝ) : Prop :=
  OperatorLipschitzContractionReal
    (Ω := CountSimplex3 q)
    (fun F : CountSimplex3 q → ℝ =>
      mixedCountHeatBathOperatorReal p q δ next hnext F)
    (countGraphDistance (N := q)) c

theorem mixedCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    {i : Fin 3} {x y : CountSimplex3 q}
    (C : MixedCountFiberCouplingData p q δ next hnext i x y)
    (F : CountSimplex3 q → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (countGraphDistance (N := q)) L F) :
    |mixedCountConditionalProjectionReal p q δ next hnext i F x -
      mixedCountConditionalProjectionReal p q δ next hnext i F y| ≤
        L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ) := by
  classical
  let X :
      Fin (q - countCoord i x + 1) → CountSimplex3 q :=
    fun t => linearCountFiberState q next hnext i x t
  let Y :
      Fin (q - countCoord i y + 1) → CountSimplex3 q :=
    fun u => linearCountFiberState q next hnext i y u
  let delta : ℝ := (natAbsDiff (countCoord i x) (countCoord i y) : ℝ)
  have hAvgX :
      mixedCountConditionalProjectionReal p q δ next hnext i F x =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t) := by
    unfold mixedCountConditionalProjectionReal
    change
      (∑ t : Fin (q - countCoord i x + 1),
        (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
          F (X t)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t)
    calc
      (∑ t : Fin (q - countCoord i x + 1),
        (mixedCompletionWeight p q δ next i (countCoord i x) t.1 : ℝ) *
          F (X t))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (∑ u : Fin (q - countCoord i y + 1), (C.weight t u : ℝ)) *
            F (X t) := by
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
            (C.weight t u : ℝ) * F (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
  have hAvgY :
      mixedCountConditionalProjectionReal p q δ next hnext i F y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (Y u) := by
    unfold mixedCountConditionalProjectionReal
    change
      (∑ u : Fin (q - countCoord i y + 1),
        (mixedCompletionWeight p q δ next i (countCoord i y) u.1 : ℝ) *
          F (Y u)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (Y u)
    calc
      (∑ u : Fin (q - countCoord i y + 1),
        (mixedCompletionWeight p q δ next i (countCoord i y) u.1 : ℝ) *
          F (Y u))
          =
        ∑ u : Fin (q - countCoord i y + 1),
          (∑ t : Fin (q - countCoord i x + 1), (C.weight t u : ℝ)) *
            F (Y u) := by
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
            (C.weight t u : ℝ) * F (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (Y u) := by
          rw [Finset.sum_comm]
  have hDiff :
      mixedCountConditionalProjectionReal p q δ next hnext i F x -
          mixedCountConditionalProjectionReal p q δ next hnext i F y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u)) := by
    rw [hAvgX, hAvgY]
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t)) -
          (∑ t : Fin (q - countCoord i x + 1),
            ∑ u : Fin (q - countCoord i y + 1),
              (C.weight t u : ℝ) * F (Y u))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          ((∑ u : Fin (q - countCoord i y + 1),
              (C.weight t u : ℝ) * F (X t)) -
            (∑ u : Fin (q - countCoord i y + 1),
              (C.weight t u : ℝ) * F (Y u))) := by
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            ((C.weight t u : ℝ) * F (X t) -
              (C.weight t u : ℝ) * F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro u _
          ring
  have hAbsSum :
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u))| ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |(C.weight t u : ℝ) * (F (X t) - F (Y u))| := by
    calc
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u))|
          ≤
        ∑ t : Fin (q - countCoord i x + 1),
          |∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |(C.weight t u : ℝ) * (F (X t) - F (Y u))| := by
          apply Finset.sum_le_sum
          intro t _
          exact Finset.abs_sum_le_sum_abs _ _
  have hTerm :
      ∀ t : Fin (q - countCoord i x + 1),
        ∀ u : Fin (q - countCoord i y + 1),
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
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |(C.weight t u : ℝ) * (F (X t) - F (Y u))|) ≤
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

theorem mixedCountConditionalProjectionReal_coordLipschitz_of_fiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCouplings : MixedCountFiberCouplings p q δ next hnext) :
    MixedCountConditionalProjectionCoordLipschitzReal p q δ next hnext := by
  intro i F L hL hF x y
  rcases hCouplings i x y with ⟨C⟩
  exact
    mixedCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      C F L hL hF

theorem mixedCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCond : MixedCountConditionalProjectionCoordLipschitzReal p q δ next hnext) :
    MixedCountHeatBathContractsReal p q δ next hnext ((2 : ℝ) / 3) := by
  intro F L hL hF x y
  have hAvg :
      |mixedCountHeatBathOperatorReal p q δ next hnext F x -
        mixedCountHeatBathOperatorReal p q δ next hnext F y| ≤
        (∑ i : Fin 3,
          |mixedCountConditionalProjectionReal p q δ next hnext i F x -
            mixedCountConditionalProjectionReal p q δ next hnext i F y|) / 3 := by
    rw [mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
        (p := p) (q := q) (δ := δ) (next := next) hnext F x,
      mixedCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
        (p := p) (q := q) (δ := δ) (next := next) hnext F y]
    have hDiff :
        (∑ i : Fin 3,
            mixedCountConditionalProjectionReal p q δ next hnext i F x) / 3 -
            (∑ i : Fin 3,
              mixedCountConditionalProjectionReal p q δ next hnext i F y) / 3 =
          (∑ i : Fin 3,
            (mixedCountConditionalProjectionReal p q δ next hnext i F x -
              mixedCountConditionalProjectionReal p q δ next hnext i F y)) / 3 := by
      have hSumSub :
          (∑ i : Fin 3,
            (mixedCountConditionalProjectionReal p q δ next hnext i F x -
              mixedCountConditionalProjectionReal p q δ next hnext i F y)) =
            (∑ i : Fin 3,
              mixedCountConditionalProjectionReal p q δ next hnext i F x) -
              (∑ i : Fin 3,
                mixedCountConditionalProjectionReal p q δ next hnext i F y) := by
        rw [Finset.sum_sub_distrib]
      rw [hSumSub]
      ring
    rw [hDiff]
    rw [abs_div]
    have hThree : |(3 : ℝ)| = 3 := by norm_num
    rw [hThree]
    exact div_le_div_of_nonneg_right
      (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  have hEach :
      (∑ i : Fin 3,
          |mixedCountConditionalProjectionReal p q δ next hnext i F x -
            mixedCountConditionalProjectionReal p q δ next hnext i F y|) ≤
        ∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact hCond i F L hL hF x y
  have hDiv :
      (∑ i : Fin 3,
          |mixedCountConditionalProjectionReal p q δ next hnext i F x -
            mixedCountConditionalProjectionReal p q δ next hnext i F y|) / 3 ≤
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

theorem mixedCountHeatBathContractsReal_of_fiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCouplings : MixedCountFiberCouplings p q δ next hnext) :
    MixedCountHeatBathContractsReal p q δ next hnext ((2 : ℝ) / 3) :=
  mixedCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    (mixedCountConditionalProjectionReal_coordLipschitz_of_fiberCouplings
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      hCouplings)

/-- One-dimensional adjacent completion coupling target for the mixed-sign
count chain.  Proving this from support-filtered CDF interlacing is the
remaining Sec. 5/6 scalar arithmetic task. -/
structure MixedAdjacentCompletionWeightCouplingData
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q) where
  weight :
    Fin (q - countCoord i (countSimplex3WithCoord (N := q) i a ha) + 1) →
      Fin (q - countCoord i
        (countSimplex3WithCoord (N := q) i (a + 1) ha1) + 1) → Rat
  weight_nonneg : ∀ t u, 0 ≤ weight t u
  left_marginal :
    ∀ t,
      (∑ u : Fin (q - countCoord i
          (countSimplex3WithCoord (N := q) i (a + 1) ha1) + 1),
        weight t u) =
        mixedCompletionWeight p q δ next i
          (countCoord i (countSimplex3WithCoord (N := q) i a ha)) t.1
  right_marginal :
    ∀ u,
      (∑ t : Fin (q - countCoord i
          (countSimplex3WithCoord (N := q) i a ha) + 1),
        weight t u) =
        mixedCompletionWeight p q δ next i
          (countCoord i
            (countSimplex3WithCoord (N := q) i (a + 1) ha1)) u.1
  support_adjacent :
    ∀ t u, weight t u ≠ 0 → t.1 = u.1 ∨ t.1 = u.1 + 1

def MixedAdjacentCompletionWeightCouplings
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3) : Prop :=
  ∀ i : Fin 3, ∀ a : Nat, ∀ (ha : a ≤ q), ∀ (ha1 : a + 1 ≤ q),
    Nonempty
      (MixedAdjacentCompletionWeightCouplingData p q δ next i ha ha1)

/-- Coordinate Lipschitz statement for the weighted linear conditional
projection. -/
def LinearCountConditionalProjectionCoordLipschitz
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ F : CountSimplex3 q → Rat, ∀ L : Rat,
    0 ≤ L →
      LipschitzWith (countGraphDistance (N := q)) L F →
        ∀ x y : CountSimplex3 q,
          |linearCountConditionalProjection p q d next hnext i F x -
            linearCountConditionalProjection p q d next hnext i F y| ≤
              L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat)

theorem linearCountConditionalProjection_coordLipschitz_of_fiberCoupling
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    {i : Fin 3} {x y : CountSimplex3 q}
    (C : LinearCountFiberCouplingData p q d next hnext i x y)
    (F : CountSimplex3 q → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hF : LipschitzWith (countGraphDistance (N := q)) L F) :
    |linearCountConditionalProjection p q d next hnext i F x -
      linearCountConditionalProjection p q d next hnext i F y| ≤
        L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat) := by
  classical
  let X :
      Fin (q - countCoord i x + 1) → CountSimplex3 q :=
    fun t => linearCountFiberState q next hnext i x t
  let Y :
      Fin (q - countCoord i y + 1) → CountSimplex3 q :=
    fun u => linearCountFiberState q next hnext i y u
  let delta : Rat := (natAbsDiff (countCoord i x) (countCoord i y) : Rat)
  have hAvgX :
      linearCountConditionalProjection p q d next hnext i F x =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (X t) := by
    rw [linearCountConditionalProjection_eq_sum_fiberState]
    change
      (∑ t : Fin (q - countCoord i x + 1),
        linearCompletionWeight p q d next i (countCoord i x) t.1 *
          F (X t)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (X t)
    calc
      (∑ t : Fin (q - countCoord i x + 1),
        linearCompletionWeight p q d next i (countCoord i x) t.1 *
          F (X t))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (∑ u : Fin (q - countCoord i y + 1), C.weight t u) *
            F (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [C.left_marginal t]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
  have hAvgY :
      linearCountConditionalProjection p q d next hnext i F y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (Y u) := by
    rw [linearCountConditionalProjection_eq_sum_fiberState]
    change
      (∑ u : Fin (q - countCoord i y + 1),
        linearCompletionWeight p q d next i (countCoord i y) u.1 *
          F (Y u)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (Y u)
    calc
      (∑ u : Fin (q - countCoord i y + 1),
        linearCompletionWeight p q d next i (countCoord i y) u.1 *
          F (Y u))
          =
        ∑ u : Fin (q - countCoord i y + 1),
          (∑ t : Fin (q - countCoord i x + 1), C.weight t u) *
            F (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [C.right_marginal u]
      _ =
        ∑ u : Fin (q - countCoord i y + 1),
          ∑ t : Fin (q - countCoord i x + 1),
            C.weight t u * F (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (Y u) := by
          rw [Finset.sum_comm]
  have hDiff :
      linearCountConditionalProjection p q d next hnext i F x -
          linearCountConditionalProjection p q d next hnext i F y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u)) := by
    rw [hAvgX, hAvgY]
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (X t)) -
          (∑ t : Fin (q - countCoord i x + 1),
            ∑ u : Fin (q - countCoord i y + 1),
              C.weight t u * F (Y u))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          ((∑ u : Fin (q - countCoord i y + 1),
              C.weight t u * F (X t)) -
            (∑ u : Fin (q - countCoord i y + 1),
              C.weight t u * F (Y u))) := by
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u * F (X t) -
              C.weight t u * F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro u _
          ring
  have hAbsSum :
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u))| ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |C.weight t u * (F (X t) - F (Y u))| := by
    calc
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u))|
          ≤
        ∑ t : Fin (q - countCoord i x + 1),
          |∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |C.weight t u * (F (X t) - F (Y u))| := by
          apply Finset.sum_le_sum
          intro t _
          exact Finset.abs_sum_le_sum_abs _ _
  have hTerm :
      ∀ t : Fin (q - countCoord i x + 1),
        ∀ u : Fin (q - countCoord i y + 1),
          |C.weight t u * (F (X t) - F (Y u))| ≤
            C.weight t u * (L * delta) := by
    intro t u
    have hwNonneg : 0 ≤ C.weight t u := C.weight_nonneg t u
    by_cases hwZero : C.weight t u = 0
    · simp [hwZero]
    · rw [abs_mul, abs_of_nonneg hwNonneg]
      have hfd : |F (X t) - F (Y u)| ≤
          L * countGraphDistance (X t) (Y u) :=
        hF (X t) (Y u)
      have hd : countGraphDistance (X t) (Y u) ≤ delta :=
        C.support_distance t u hwZero
      have hLd :
          L * countGraphDistance (X t) (Y u) ≤ L * delta :=
        mul_le_mul_of_nonneg_left hd hL
      exact mul_le_mul_of_nonneg_left (hfd.trans hLd) hwNonneg
  have hWeighted :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |C.weight t u * (F (X t) - F (Y u))|) ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (L * delta) := by
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro u _
    exact hTerm t u
  have hWeightTotal :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), C.weight t u) = 1 := by
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), C.weight t u)
          =
        ∑ t : Fin (q - countCoord i x + 1),
          linearCompletionWeight p q d next i (countCoord i x) t.1 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [C.left_marginal t]
      _ = 1 :=
          linearCountCompletionWeight_sum_eq_one
            (p := p) (q := q) (d := d) (next := next)
            hp hnext i x
  have hConst :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (L * delta)) =
        L * delta := by
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (L * delta))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (∑ u : Fin (q - countCoord i y + 1), C.weight t u) *
            (L * delta) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
      _ =
        (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), C.weight t u) *
            (L * delta) := by
          rw [Finset.sum_mul]
      _ = L * delta := by
          rw [hWeightTotal]
          ring
  rw [hDiff]
  exact hAbsSum.trans (hWeighted.trans (le_of_eq hConst))

theorem mixedCountConditionalProjection_coordLipschitz_of_fiberCoupling
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    {i : Fin 3} {x y : CountSimplex3 q}
    (C : MixedCountFiberCouplingData p q δ next hnext i x y)
    (F : CountSimplex3 q → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hF : LipschitzWith (countGraphDistance (N := q)) L F) :
    |mixedCountConditionalProjection p q δ next hnext i F x -
      mixedCountConditionalProjection p q δ next hnext i F y| ≤
        L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat) := by
  classical
  let X :
      Fin (q - countCoord i x + 1) → CountSimplex3 q :=
    fun t => linearCountFiberState q next hnext i x t
  let Y :
      Fin (q - countCoord i y + 1) → CountSimplex3 q :=
    fun u => linearCountFiberState q next hnext i y u
  let delta : Rat := (natAbsDiff (countCoord i x) (countCoord i y) : Rat)
  have hAvgX :
      mixedCountConditionalProjection p q δ next hnext i F x =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (X t) := by
    rw [mixedCountConditionalProjection_eq_sum_fiberState]
    change
      (∑ t : Fin (q - countCoord i x + 1),
        mixedCompletionWeight p q δ next i (countCoord i x) t.1 *
          F (X t)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (X t)
    calc
      (∑ t : Fin (q - countCoord i x + 1),
        mixedCompletionWeight p q δ next i (countCoord i x) t.1 *
          F (X t))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (∑ u : Fin (q - countCoord i y + 1), C.weight t u) *
            F (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [C.left_marginal t]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
  have hAvgY :
      mixedCountConditionalProjection p q δ next hnext i F y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (Y u) := by
    rw [mixedCountConditionalProjection_eq_sum_fiberState]
    change
      (∑ u : Fin (q - countCoord i y + 1),
        mixedCompletionWeight p q δ next i (countCoord i y) u.1 *
          F (Y u)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (Y u)
    calc
      (∑ u : Fin (q - countCoord i y + 1),
        mixedCompletionWeight p q δ next i (countCoord i y) u.1 *
          F (Y u))
          =
        ∑ u : Fin (q - countCoord i y + 1),
          (∑ t : Fin (q - countCoord i x + 1), C.weight t u) *
            F (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [C.right_marginal u]
      _ =
        ∑ u : Fin (q - countCoord i y + 1),
          ∑ t : Fin (q - countCoord i x + 1),
            C.weight t u * F (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (Y u) := by
          rw [Finset.sum_comm]
  have hDiff :
      mixedCountConditionalProjection p q δ next hnext i F x -
          mixedCountConditionalProjection p q δ next hnext i F y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u)) := by
    rw [hAvgX, hAvgY]
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * F (X t)) -
          (∑ t : Fin (q - countCoord i x + 1),
            ∑ u : Fin (q - countCoord i y + 1),
              C.weight t u * F (Y u))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          ((∑ u : Fin (q - countCoord i y + 1),
              C.weight t u * F (X t)) -
            (∑ u : Fin (q - countCoord i y + 1),
              C.weight t u * F (Y u))) := by
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u * F (X t) -
              C.weight t u * F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro u _
          ring
  have hAbsSum :
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u))| ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |C.weight t u * (F (X t) - F (Y u))| := by
    calc
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u))|
          ≤
        ∑ t : Fin (q - countCoord i x + 1),
          |∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (F (X t) - F (Y u))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |C.weight t u * (F (X t) - F (Y u))| := by
          apply Finset.sum_le_sum
          intro t _
          exact Finset.abs_sum_le_sum_abs _ _
  have hTerm :
      ∀ t : Fin (q - countCoord i x + 1),
        ∀ u : Fin (q - countCoord i y + 1),
          |C.weight t u * (F (X t) - F (Y u))| ≤
            C.weight t u * (L * delta) := by
    intro t u
    have hwNonneg : 0 ≤ C.weight t u := C.weight_nonneg t u
    by_cases hwZero : C.weight t u = 0
    · simp [hwZero]
    · rw [abs_mul, abs_of_nonneg hwNonneg]
      have hfd : |F (X t) - F (Y u)| ≤
          L * countGraphDistance (X t) (Y u) :=
        hF (X t) (Y u)
      have hd : countGraphDistance (X t) (Y u) ≤ delta :=
        C.support_distance t u hwZero
      have hLd :
          L * countGraphDistance (X t) (Y u) ≤ L * delta :=
        mul_le_mul_of_nonneg_left hd hL
      exact mul_le_mul_of_nonneg_left (hfd.trans hLd) hwNonneg
  have hWeighted :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |C.weight t u * (F (X t) - F (Y u))|) ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (L * delta) := by
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro u _
    exact hTerm t u
  have hWeightTotalLe :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), C.weight t u) ≤ 1 := by
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), C.weight t u)
          =
        ∑ t : Fin (q - countCoord i x + 1),
          mixedCompletionWeight p q δ next i (countCoord i x) t.1 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [C.left_marginal t]
      _ ≤ 1 :=
          mixedCountCompletionWeight_fin_sum_le_one
            (p := p) (q := q) (δ := δ) (next := next) i x
  have hDeltaNonneg : 0 ≤ delta := by
    dsimp [delta]
    exact_mod_cast Nat.zero_le (natAbsDiff (countCoord i x) (countCoord i y))
  have hLDNonneg : 0 ≤ L * delta := mul_nonneg hL hDeltaNonneg
  have hConstLe :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (L * delta)) ≤
        L * delta := by
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            C.weight t u * (L * delta))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (∑ u : Fin (q - countCoord i y + 1), C.weight t u) *
            (L * delta) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
      _ =
        (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), C.weight t u) *
            (L * delta) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (L * delta) :=
          mul_le_mul_of_nonneg_right hWeightTotalLe hLDNonneg
      _ = L * delta := by ring
  rw [hDiff]
  exact hAbsSum.trans (hWeighted.trans hConstLe)

theorem mixedCountConditionalProjection_coordLipschitz_of_fiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCouplings : MixedCountFiberCouplings p q δ next hnext) :
    MixedCountConditionalProjectionCoordLipschitz p q δ next hnext := by
  intro i F L hL hF x y
  rcases hCouplings i x y with ⟨C⟩
  exact
    mixedCountConditionalProjection_coordLipschitz_of_fiberCoupling
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      C F L hL hF

/-- If every mixed weighted conditional projection satisfies the sharp coordinate
Lipschitz estimate, then the average of the three projections is a `2/3`
contraction in the count graph metric. -/
theorem mixedCountHeatBathContracts_of_conditionalProjection_coordLipschitz
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCond : MixedCountConditionalProjectionCoordLipschitz p q δ next hnext) :
    MixedCountHeatBathContracts p q δ next hnext ((2 : Rat) / 3) := by
  intro F L hL hF x y
  have hAvg :
      |mixedCountHeatBathOperator p q δ next hnext F x -
        mixedCountHeatBathOperator p q δ next hnext F y| ≤
        (∑ i : Fin 3,
          |mixedCountConditionalProjection p q δ next hnext i F x -
            mixedCountConditionalProjection p q δ next hnext i F y|) / 3 := by
    unfold mixedCountHeatBathOperator
    have hDiff :
        (∑ i : Fin 3,
            mixedCountConditionalProjection p q δ next hnext i F x) / 3 -
            (∑ i : Fin 3,
              mixedCountConditionalProjection p q δ next hnext i F y) / 3 =
          (∑ i : Fin 3,
            (mixedCountConditionalProjection p q δ next hnext i F x -
              mixedCountConditionalProjection p q δ next hnext i F y)) / 3 := by
      have hSumSub :
          (∑ i : Fin 3,
            (mixedCountConditionalProjection p q δ next hnext i F x -
              mixedCountConditionalProjection p q δ next hnext i F y)) =
            (∑ i : Fin 3,
              mixedCountConditionalProjection p q δ next hnext i F x) -
              (∑ i : Fin 3,
                mixedCountConditionalProjection p q δ next hnext i F y) := by
        rw [Finset.sum_sub_distrib]
      rw [hSumSub]
      ring
    rw [hDiff]
    rw [abs_div]
    have hThree : |(3 : Rat)| = 3 := by norm_num
    rw [hThree]
    exact div_le_div_of_nonneg_right
      (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  have hEach :
      (∑ i : Fin 3,
          |mixedCountConditionalProjection p q δ next hnext i F x -
            mixedCountConditionalProjection p q δ next hnext i F y|) ≤
        ∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat) := by
    apply Finset.sum_le_sum
    intro i _
    exact hCond i F L hL hF x y
  have hDiv :
      (∑ i : Fin 3,
          |mixedCountConditionalProjection p q δ next hnext i F x -
            mixedCountConditionalProjection p q δ next hnext i F y|) / 3 ≤
        (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat)) / 3 := by
    exact div_le_div_of_nonneg_right hEach (by norm_num)
  have hTarget :
      (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat)) / 3 =
        (((2 : Rat) / 3) * L) * countGraphDistance x y := by
    unfold countGraphDistance countL1Distance
    rw [← Finset.mul_sum]
    norm_num
    ring
  exact le_trans hAvg (le_trans hDiv (le_of_eq hTarget))

theorem mixedCountHeatBathContracts_of_fiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCouplings : MixedCountFiberCouplings p q δ next hnext) :
    MixedCountHeatBathContracts p q δ next hnext ((2 : Rat) / 3) :=
  mixedCountHeatBathContracts_of_conditionalProjection_coordLipschitz
    (mixedCountConditionalProjection_coordLipschitz_of_fiberCouplings
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      hCouplings)

theorem linearCountConditionalProjection_coordLipschitz_of_fiberCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hCouplings : LinearCountFiberCouplings p q d next hnext) :
    LinearCountConditionalProjectionCoordLipschitz p q d next hnext := by
  intro i F L hL hF x y
  rcases hCouplings i x y with ⟨C⟩
  exact
    linearCountConditionalProjection_coordLipschitz_of_fiberCoupling
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp C F L hL hF

def LinearCountHeatBathContracts
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (c : Rat) : Prop :=
  OperatorLipschitzContraction
    (Ω := CountSimplex3 q)
    (linearCountHeatBathOperator p q d next hnext)
    (countGraphDistance (N := q)) c

/-- If every weighted conditional projection satisfies the sharp coordinate
Lipschitz estimate, then the average of the three weighted projections is a
`2/3` contraction in the count graph metric. -/
theorem linearCountHeatBathContracts_of_conditionalProjection_coordLipschitz
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCond : LinearCountConditionalProjectionCoordLipschitz p q d next hnext) :
    LinearCountHeatBathContracts p q d next hnext ((2 : Rat) / 3) := by
  intro F L hL hF x y
  have hAvg :
      |linearCountHeatBathOperator p q d next hnext F x -
        linearCountHeatBathOperator p q d next hnext F y| ≤
        (∑ i : Fin 3,
          |linearCountConditionalProjection p q d next hnext i F x -
            linearCountConditionalProjection p q d next hnext i F y|) / 3 := by
    unfold linearCountHeatBathOperator
    have hDiff :
        (∑ i : Fin 3,
            linearCountConditionalProjection p q d next hnext i F x) / 3 -
            (∑ i : Fin 3,
              linearCountConditionalProjection p q d next hnext i F y) / 3 =
          (∑ i : Fin 3,
            (linearCountConditionalProjection p q d next hnext i F x -
              linearCountConditionalProjection p q d next hnext i F y)) / 3 := by
      have hSumSub :
          (∑ i : Fin 3,
            (linearCountConditionalProjection p q d next hnext i F x -
              linearCountConditionalProjection p q d next hnext i F y)) =
            (∑ i : Fin 3,
              linearCountConditionalProjection p q d next hnext i F x) -
              (∑ i : Fin 3,
                linearCountConditionalProjection p q d next hnext i F y) := by
        rw [Finset.sum_sub_distrib]
      rw [hSumSub]
      ring
    rw [hDiff]
    rw [abs_div]
    have hThree : |(3 : Rat)| = 3 := by norm_num
    rw [hThree]
    exact div_le_div_of_nonneg_right
      (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  have hEach :
      (∑ i : Fin 3,
          |linearCountConditionalProjection p q d next hnext i F x -
            linearCountConditionalProjection p q d next hnext i F y|) ≤
        ∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat) := by
    apply Finset.sum_le_sum
    intro i _
    exact hCond i F L hL hF x y
  have hDiv :
      (∑ i : Fin 3,
          |linearCountConditionalProjection p q d next hnext i F x -
            linearCountConditionalProjection p q d next hnext i F y|) / 3 ≤
        (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat)) / 3 := by
    exact div_le_div_of_nonneg_right hEach (by norm_num)
  have hTarget :
      (∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat)) / 3 =
        (((2 : Rat) / 3) * L) * countGraphDistance x y := by
    unfold countGraphDistance countL1Distance
    rw [← Finset.mul_sum]
    norm_num
    ring
  exact le_trans hAvg (le_trans hDiv (le_of_eq hTarget))

theorem linearCountHeatBathContracts_of_fiberCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hCouplings : LinearCountFiberCouplings p q d next hnext) :
    LinearCountHeatBathContracts p q d next hnext ((2 : Rat) / 3) :=
  linearCountHeatBathContracts_of_conditionalProjection_coordLipschitz
    (linearCountConditionalProjection_coordLipschitz_of_fiberCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp hCouplings)

/-- Real-coordinate Lipschitz statement for the weighted linear conditional
projection.  This is the real-coefficient analogue of
`LinearCountConditionalProjectionCoordLipschitz`. -/
def LinearCountConditionalProjectionCoordLipschitzReal
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ F : CountSimplex3 q → ℝ, ∀ L : ℝ,
    0 ≤ L →
      LipschitzWithReal (countGraphDistance (N := q)) L F →
        ∀ x y : CountSimplex3 q,
          |linearCountConditionalProjectionReal p q d next hnext i F x -
            linearCountConditionalProjectionReal p q d next hnext i F y| ≤
              L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ)

theorem linearCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    {i : Fin 3} {x y : CountSimplex3 q}
    (C : LinearCountFiberCouplingData p q d next hnext i x y)
    (F : CountSimplex3 q → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (countGraphDistance (N := q)) L F) :
    |linearCountConditionalProjectionReal p q d next hnext i F x -
      linearCountConditionalProjectionReal p q d next hnext i F y| ≤
        L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ) := by
  classical
  let X :
      Fin (q - countCoord i x + 1) → CountSimplex3 q :=
    fun t => linearCountFiberState q next hnext i x t
  let Y :
      Fin (q - countCoord i y + 1) → CountSimplex3 q :=
    fun u => linearCountFiberState q next hnext i y u
  let delta : ℝ := (natAbsDiff (countCoord i x) (countCoord i y) : ℝ)
  have hAvgX :
      linearCountConditionalProjectionReal p q d next hnext i F x =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t) := by
    unfold linearCountConditionalProjectionReal
    change
      (∑ t : Fin (q - countCoord i x + 1),
        (linearCompletionWeight p q d next i (countCoord i x) t.1 : ℝ) *
          F (X t)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t)
    calc
      (∑ t : Fin (q - countCoord i x + 1),
        (linearCompletionWeight p q d next i (countCoord i x) t.1 : ℝ) *
          F (X t))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (∑ u : Fin (q - countCoord i y + 1), (C.weight t u : ℝ)) *
            F (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          have hleft :
              (∑ u : Fin (q - countCoord i y + 1),
                (C.weight t u : ℝ)) =
                (linearCompletionWeight p q d next i
                  (countCoord i x) t.1 : ℝ) := by
            exact_mod_cast C.left_marginal t
          rw [hleft]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
  have hAvgY :
      linearCountConditionalProjectionReal p q d next hnext i F y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (Y u) := by
    unfold linearCountConditionalProjectionReal
    change
      (∑ u : Fin (q - countCoord i y + 1),
        (linearCompletionWeight p q d next i (countCoord i y) u.1 : ℝ) *
          F (Y u)) =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (Y u)
    calc
      (∑ u : Fin (q - countCoord i y + 1),
        (linearCompletionWeight p q d next i (countCoord i y) u.1 : ℝ) *
          F (Y u))
          =
        ∑ u : Fin (q - countCoord i y + 1),
          (∑ t : Fin (q - countCoord i x + 1), (C.weight t u : ℝ)) *
            F (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          have hright :
              (∑ t : Fin (q - countCoord i x + 1),
                (C.weight t u : ℝ)) =
                (linearCompletionWeight p q d next i
                  (countCoord i y) u.1 : ℝ) := by
            exact_mod_cast C.right_marginal u
          rw [hright]
      _ =
        ∑ u : Fin (q - countCoord i y + 1),
          ∑ t : Fin (q - countCoord i x + 1),
            (C.weight t u : ℝ) * F (Y u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (Y u) := by
          rw [Finset.sum_comm]
  have hDiff :
      linearCountConditionalProjectionReal p q d next hnext i F x -
          linearCountConditionalProjectionReal p q d next hnext i F y =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u)) := by
    rw [hAvgX, hAvgY]
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * F (X t)) -
          (∑ t : Fin (q - countCoord i x + 1),
            ∑ u : Fin (q - countCoord i y + 1),
              (C.weight t u : ℝ) * F (Y u))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          ((∑ u : Fin (q - countCoord i y + 1),
              (C.weight t u : ℝ) * F (X t)) -
            (∑ u : Fin (q - countCoord i y + 1),
              (C.weight t u : ℝ) * F (Y u))) := by
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            ((C.weight t u : ℝ) * F (X t) -
              (C.weight t u : ℝ) * F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u)) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro u _
          ring
  have hAbsSum :
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u))| ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |(C.weight t u : ℝ) * (F (X t) - F (Y u))| := by
    calc
      |∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u))|
          ≤
        ∑ t : Fin (q - countCoord i x + 1),
          |∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (F (X t) - F (Y u))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |(C.weight t u : ℝ) * (F (X t) - F (Y u))| := by
          apply Finset.sum_le_sum
          intro t _
          exact Finset.abs_sum_le_sum_abs _ _
  have hTerm :
      ∀ t : Fin (q - countCoord i x + 1),
        ∀ u : Fin (q - countCoord i y + 1),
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
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            |(C.weight t u : ℝ) * (F (X t) - F (Y u))|) ≤
        ∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (L * delta) := by
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro u _
    exact hTerm t u
  have hWeightTotal :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), (C.weight t u : ℝ)) = 1 := by
    calc
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1), (C.weight t u : ℝ))
          =
        ∑ t : Fin (q - countCoord i x + 1),
          (linearCompletionWeight p q d next i (countCoord i x) t.1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro t _
          exact_mod_cast C.left_marginal t
      _ = 1 := by
          exact_mod_cast
            linearCountCompletionWeight_sum_eq_one
              (p := p) (q := q) (d := d) (next := next)
              hp hnext i x
  have hConst :
      (∑ t : Fin (q - countCoord i x + 1),
          ∑ u : Fin (q - countCoord i y + 1),
            (C.weight t u : ℝ) * (L * delta)) =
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
      _ = L * delta := by
          rw [hWeightTotal]
          ring
  rw [hDiff]
  exact hAbsSum.trans (hWeighted.trans (le_of_eq hConst))

theorem linearCountConditionalProjectionReal_coordLipschitz_of_fiberCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hCouplings : LinearCountFiberCouplings p q d next hnext) :
    LinearCountConditionalProjectionCoordLipschitzReal p q d next hnext := by
  intro i F L hL hF x y
  rcases hCouplings i x y with ⟨C⟩
  exact
    linearCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp C F L hL hF

theorem linearCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hCond : LinearCountConditionalProjectionCoordLipschitzReal p q d next hnext) :
    LinearCountHeatBathContractsReal p q d next hnext ((2 : ℝ) / 3) := by
  intro F L hL hF x y
  have hAvg :
      |linearCountHeatBathOperatorReal p q d next hnext F x -
        linearCountHeatBathOperatorReal p q d next hnext F y| ≤
        (∑ i : Fin 3,
          |linearCountConditionalProjectionReal p q d next hnext i F x -
            linearCountConditionalProjectionReal p q d next hnext i F y|) / 3 := by
    rw [linearCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
        (p := p) (q := q) (d := d) (next := next) hnext F x,
      linearCountHeatBathOperatorReal_eq_sum_conditionalProjectionReal
        (p := p) (q := q) (d := d) (next := next) hnext F y]
    have hDiff :
        (∑ i : Fin 3,
            linearCountConditionalProjectionReal p q d next hnext i F x) / 3 -
            (∑ i : Fin 3,
              linearCountConditionalProjectionReal p q d next hnext i F y) / 3 =
          (∑ i : Fin 3,
            (linearCountConditionalProjectionReal p q d next hnext i F x -
              linearCountConditionalProjectionReal p q d next hnext i F y)) / 3 := by
      have hSumSub :
          (∑ i : Fin 3,
            (linearCountConditionalProjectionReal p q d next hnext i F x -
              linearCountConditionalProjectionReal p q d next hnext i F y)) =
            (∑ i : Fin 3,
              linearCountConditionalProjectionReal p q d next hnext i F x) -
              (∑ i : Fin 3,
                linearCountConditionalProjectionReal p q d next hnext i F y) := by
        rw [Finset.sum_sub_distrib]
      rw [hSumSub]
      ring
    rw [hDiff]
    rw [abs_div]
    have hThree : |(3 : ℝ)| = 3 := by norm_num
    rw [hThree]
    exact div_le_div_of_nonneg_right
      (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  have hEach :
      (∑ i : Fin 3,
          |linearCountConditionalProjectionReal p q d next hnext i F x -
            linearCountConditionalProjectionReal p q d next hnext i F y|) ≤
        ∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact hCond i F L hL hF x y
  have hDiv :
      (∑ i : Fin 3,
          |linearCountConditionalProjectionReal p q d next hnext i F x -
            linearCountConditionalProjectionReal p q d next hnext i F y|) / 3 ≤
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

theorem linearCountHeatBathContractsReal_of_fiberCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hCouplings : LinearCountFiberCouplings p q d next hnext) :
    LinearCountHeatBathContractsReal p q d next hnext ((2 : ℝ) / 3) :=
  linearCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    (linearCountConditionalProjectionReal_coordLipschitz_of_fiberCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp hCouplings)

noncomputable def linearCountConditionalProjectionAtSource
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    (s : Nat) (hs : s ≤ q) : Rat :=
  ∑ t : Fin (q - s + 1),
    linearCompletionWeight p q d next i s t.1 *
      F (countSimplex3WithFrozenTarget
        (N := q) i (next i) s t.1 hs (hnext i)
        (Nat.le_of_lt_succ t.2))

theorem linearCountConditionalProjectionAtSource_congr_proof
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    {s : Nat} (hs hs' : s ≤ q) :
    linearCountConditionalProjectionAtSource p q d next hnext i F s hs =
      linearCountConditionalProjectionAtSource p q d next hnext i F s hs' := by
  unfold linearCountConditionalProjectionAtSource
  apply Finset.sum_congr rfl
  intro t _
  congr 1

theorem linearCountConditionalProjectionAtSource_congr
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    {s r : Nat} (hs : s ≤ q) (hr : r ≤ q) (hsr : s = r) :
    linearCountConditionalProjectionAtSource p q d next hnext i F s hs =
      linearCountConditionalProjectionAtSource p q d next hnext i F r hr := by
  subst r
  exact
    linearCountConditionalProjectionAtSource_congr_proof
      p q d next hnext i F hs hr

theorem linearCountConditionalProjection_eq_atSource
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    linearCountConditionalProjection p q d next hnext i F x =
      linearCountConditionalProjectionAtSource p q d next hnext i F
        (countCoord i x) (countCoord_le_total i x) := by
  rfl

theorem linearCountConditionalProjection_eq_of_countCoord_eq
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {i : Fin 3} {F : CountSimplex3 q → Rat} {x y : CountSimplex3 q}
    (hxy : countCoord i x = countCoord i y) :
    linearCountConditionalProjection p q d next hnext i F x =
      linearCountConditionalProjection p q d next hnext i F y := by
  rw [linearCountConditionalProjection_eq_atSource
      (p := p) (q := q) (d := d) (next := next) hnext i F x,
    linearCountConditionalProjection_eq_atSource
      (p := p) (q := q) (d := d) (next := next) hnext i F y]
  exact
    linearCountConditionalProjectionAtSource_congr
      p q d next hnext i F (countCoord_le_total i x)
      (countCoord_le_total i y) hxy

theorem linearCountConditionalProjection_eq_canonical
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    linearCountConditionalProjection p q d next hnext i F x =
      linearCountConditionalProjection p q d next hnext i F
        (countSimplex3WithCoord (N := q) i (countCoord i x)
          (countCoord_le_total i x)) := by
  apply linearCountConditionalProjection_eq_of_countCoord_eq
  simp

noncomputable def linearCountConditionalProjectionAtCoord
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    (a : Nat) (ha : a ≤ q) : Rat :=
  linearCountConditionalProjection p q d next hnext i F
    (countSimplex3WithCoord (N := q) i a ha)

theorem linearCountConditionalProjectionAtCoord_congr_proof
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    {a : Nat} (ha hb : a ≤ q) :
    linearCountConditionalProjectionAtCoord p q d next hnext i F a ha =
      linearCountConditionalProjectionAtCoord p q d next hnext i F a hb := by
  unfold linearCountConditionalProjectionAtCoord
  apply linearCountConditionalProjection_eq_of_countCoord_eq
  simp

noncomputable def mixedCountConditionalProjectionAtSource
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    (s : Nat) (hs : s ≤ q) : Rat :=
  ∑ t : Fin (q - s + 1),
    mixedCompletionWeight p q δ next i s t.1 *
      F (countSimplex3WithFrozenTarget
        (N := q) i (next i) s t.1 hs (hnext i)
        (Nat.le_of_lt_succ t.2))

theorem mixedCountConditionalProjectionAtSource_congr_proof
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    {s : Nat} (hs hs' : s ≤ q) :
    mixedCountConditionalProjectionAtSource p q δ next hnext i F s hs =
      mixedCountConditionalProjectionAtSource p q δ next hnext i F s hs' := by
  unfold mixedCountConditionalProjectionAtSource
  apply Finset.sum_congr rfl
  intro t _
  congr 1

theorem mixedCountConditionalProjectionAtSource_congr
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    {s r : Nat} (hs : s ≤ q) (hr : r ≤ q) (hsr : s = r) :
    mixedCountConditionalProjectionAtSource p q δ next hnext i F s hs =
      mixedCountConditionalProjectionAtSource p q δ next hnext i F r hr := by
  subst r
  exact
    mixedCountConditionalProjectionAtSource_congr_proof
      p q δ next hnext i F hs hr

theorem mixedCountConditionalProjection_eq_atSource
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    mixedCountConditionalProjection p q δ next hnext i F x =
      mixedCountConditionalProjectionAtSource p q δ next hnext i F
        (countCoord i x) (countCoord_le_total i x) := by
  rfl

theorem mixedCountConditionalProjection_eq_of_countCoord_eq
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {i : Fin 3} {F : CountSimplex3 q → Rat} {x y : CountSimplex3 q}
    (hxy : countCoord i x = countCoord i y) :
    mixedCountConditionalProjection p q δ next hnext i F x =
      mixedCountConditionalProjection p q δ next hnext i F y := by
  rw [mixedCountConditionalProjection_eq_atSource
      (p := p) (q := q) (δ := δ) (next := next) hnext i F x,
    mixedCountConditionalProjection_eq_atSource
      (p := p) (q := q) (δ := δ) (next := next) hnext i F y]
  exact
    mixedCountConditionalProjectionAtSource_congr
      p q δ next hnext i F (countCoord_le_total i x)
      (countCoord_le_total i y) hxy

theorem mixedCountConditionalProjection_eq_canonical
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    mixedCountConditionalProjection p q δ next hnext i F x =
      mixedCountConditionalProjection p q δ next hnext i F
        (countSimplex3WithCoord (N := q) i (countCoord i x)
          (countCoord_le_total i x)) := by
  apply mixedCountConditionalProjection_eq_of_countCoord_eq
  simp

noncomputable def mixedCountConditionalProjectionAtCoord
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    (a : Nat) (ha : a ≤ q) : Rat :=
  mixedCountConditionalProjection p q δ next hnext i F
    (countSimplex3WithCoord (N := q) i a ha)

theorem mixedCountConditionalProjectionAtCoord_congr_proof
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat)
    {a : Nat} (ha hb : a ≤ q) :
    mixedCountConditionalProjectionAtCoord p q δ next hnext i F a ha =
      mixedCountConditionalProjectionAtCoord p q δ next hnext i F a hb := by
  unfold mixedCountConditionalProjectionAtCoord
  apply mixedCountConditionalProjection_eq_of_countCoord_eq
  simp

noncomputable def mixedCountConditionalProjectionRealAtSource
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    (s : Nat) (hs : s ≤ q) : ℝ :=
  ∑ t : Fin (q - s + 1),
    (mixedCompletionWeight p q δ next i s t.1 : ℝ) *
      F (countSimplex3WithFrozenTarget
        (N := q) i (next i) s t.1 hs (hnext i)
        (Nat.le_of_lt_succ t.2))

theorem mixedCountConditionalProjectionRealAtSource_congr_proof
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    {s : Nat} (hs hs' : s ≤ q) :
    mixedCountConditionalProjectionRealAtSource p q δ next hnext i F s hs =
      mixedCountConditionalProjectionRealAtSource p q δ next hnext i F s hs' := by
  unfold mixedCountConditionalProjectionRealAtSource
  apply Finset.sum_congr rfl
  intro t _
  congr 1

theorem mixedCountConditionalProjectionRealAtSource_congr
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    {s r : Nat} (hs : s ≤ q) (hr : r ≤ q) (hsr : s = r) :
    mixedCountConditionalProjectionRealAtSource p q δ next hnext i F s hs =
      mixedCountConditionalProjectionRealAtSource p q δ next hnext i F r hr := by
  subst r
  exact
    mixedCountConditionalProjectionRealAtSource_congr_proof
      p q δ next hnext i F hs hr

theorem mixedCountConditionalProjectionReal_eq_atSource
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) :
    mixedCountConditionalProjectionReal p q δ next hnext i F x =
      mixedCountConditionalProjectionRealAtSource p q δ next hnext i F
        (countCoord i x) (countCoord_le_total i x) := by
  rfl

theorem mixedCountConditionalProjectionReal_eq_of_countCoord_eq
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {i : Fin 3} {F : CountSimplex3 q → ℝ} {x y : CountSimplex3 q}
    (hxy : countCoord i x = countCoord i y) :
    mixedCountConditionalProjectionReal p q δ next hnext i F x =
      mixedCountConditionalProjectionReal p q δ next hnext i F y := by
  rw [mixedCountConditionalProjectionReal_eq_atSource
      (p := p) (q := q) (δ := δ) (next := next) hnext i F x,
    mixedCountConditionalProjectionReal_eq_atSource
      (p := p) (q := q) (δ := δ) (next := next) hnext i F y]
  exact
    mixedCountConditionalProjectionRealAtSource_congr
      p q δ next hnext i F (countCoord_le_total i x)
      (countCoord_le_total i y) hxy

theorem mixedCountConditionalProjectionReal_eq_canonical
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) :
    mixedCountConditionalProjectionReal p q δ next hnext i F x =
      mixedCountConditionalProjectionReal p q δ next hnext i F
        (countSimplex3WithCoord (N := q) i (countCoord i x)
          (countCoord_le_total i x)) := by
  apply mixedCountConditionalProjectionReal_eq_of_countCoord_eq
  simp

noncomputable def mixedCountConditionalProjectionRealAtCoord
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    (a : Nat) (ha : a ≤ q) : ℝ :=
  mixedCountConditionalProjectionReal p q δ next hnext i F
    (countSimplex3WithCoord (N := q) i a ha)

theorem mixedCountConditionalProjectionRealAtCoord_congr_proof
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    {a : Nat} (ha hb : a ≤ q) :
    mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a ha =
      mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a hb := by
  unfold mixedCountConditionalProjectionRealAtCoord
  apply mixedCountConditionalProjectionReal_eq_of_countCoord_eq
  simp

noncomputable def linearCountConditionalProjectionRealAtSource
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    (s : Nat) (hs : s ≤ q) : ℝ :=
  ∑ t : Fin (q - s + 1),
    (linearCompletionWeight p q d next i s t.1 : ℝ) *
      F (countSimplex3WithFrozenTarget
        (N := q) i (next i) s t.1 hs (hnext i)
        (Nat.le_of_lt_succ t.2))

theorem linearCountConditionalProjectionRealAtSource_congr_proof
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    {s : Nat} (hs hs' : s ≤ q) :
    linearCountConditionalProjectionRealAtSource p q d next hnext i F s hs =
      linearCountConditionalProjectionRealAtSource p q d next hnext i F s hs' := by
  unfold linearCountConditionalProjectionRealAtSource
  apply Finset.sum_congr rfl
  intro t _
  congr 1

theorem linearCountConditionalProjectionRealAtSource_congr
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    {s r : Nat} (hs : s ≤ q) (hr : r ≤ q) (hsr : s = r) :
    linearCountConditionalProjectionRealAtSource p q d next hnext i F s hs =
      linearCountConditionalProjectionRealAtSource p q d next hnext i F r hr := by
  subst r
  exact
    linearCountConditionalProjectionRealAtSource_congr_proof
      p q d next hnext i F hs hr

theorem linearCountConditionalProjectionReal_eq_atSource
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) :
    linearCountConditionalProjectionReal p q d next hnext i F x =
      linearCountConditionalProjectionRealAtSource p q d next hnext i F
        (countCoord i x) (countCoord_le_total i x) := by
  rfl

theorem linearCountConditionalProjectionReal_eq_of_countCoord_eq
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {i : Fin 3} {F : CountSimplex3 q → ℝ} {x y : CountSimplex3 q}
    (hxy : countCoord i x = countCoord i y) :
    linearCountConditionalProjectionReal p q d next hnext i F x =
      linearCountConditionalProjectionReal p q d next hnext i F y := by
  rw [linearCountConditionalProjectionReal_eq_atSource
      (p := p) (q := q) (d := d) (next := next) hnext i F x,
    linearCountConditionalProjectionReal_eq_atSource
      (p := p) (q := q) (d := d) (next := next) hnext i F y]
  exact
    linearCountConditionalProjectionRealAtSource_congr
      p q d next hnext i F (countCoord_le_total i x)
      (countCoord_le_total i y) hxy

theorem linearCountConditionalProjectionReal_eq_canonical
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) :
    linearCountConditionalProjectionReal p q d next hnext i F x =
      linearCountConditionalProjectionReal p q d next hnext i F
        (countSimplex3WithCoord (N := q) i (countCoord i x)
          (countCoord_le_total i x)) := by
  apply linearCountConditionalProjectionReal_eq_of_countCoord_eq
  simp

noncomputable def linearCountConditionalProjectionRealAtCoord
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    (a : Nat) (ha : a ≤ q) : ℝ :=
  linearCountConditionalProjectionReal p q d next hnext i F
    (countSimplex3WithCoord (N := q) i a ha)

theorem linearCountConditionalProjectionRealAtCoord_congr_proof
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → ℝ)
    {a : Nat} (ha hb : a ≤ q) :
    linearCountConditionalProjectionRealAtCoord p q d next hnext i F a ha =
      linearCountConditionalProjectionRealAtCoord p q d next hnext i F a hb := by
  unfold linearCountConditionalProjectionRealAtCoord
  apply linearCountConditionalProjectionReal_eq_of_countCoord_eq
  simp


end SectorParams

end KTV.Johnson
