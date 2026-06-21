import KTV.Johnson.SectorParams.Mixed

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SectorParams

/-- The count-simplex state obtained by freezing row `i` at count `s`, putting
count `t` in a specified remaining row, and putting the forced complement in
the third row. -/
def countSimplex3WithFrozenTarget {N : Nat}
    (i target : Fin 3) (s t : Nat)
    (hs : s ≤ N) (htarget : target ∈ remainingRows i)
    (ht : t ≤ N - s) : CountSimplex3 N := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hji : j = i
    · exact ⟨s, Nat.lt_succ_of_le hs⟩
    · by_cases hjt : j = target
      · exact ⟨t, Nat.lt_succ_of_le (le_trans ht (Nat.sub_le N s))⟩
      · exact
          ⟨N - s - t,
            Nat.lt_succ_of_le
              (le_trans (Nat.sub_le (N - s) t) (Nat.sub_le N s))⟩
  · unfold boundedCountTotal
    fin_cases i <;> fin_cases target <;>
      simp [remainingRows, Fin.sum_univ_three] at htarget ⊢ <;>
      omega

@[simp]
theorem countSimplex3WithFrozenTarget_frozen {N : Nat}
    (i target : Fin 3) (s t : Nat)
    (hs : s ≤ N) (htarget : target ∈ remainingRows i)
    (ht : t ≤ N - s) :
    countCoord i
      (countSimplex3WithFrozenTarget
        (N := N) i target s t hs htarget ht) = s := by
  simp [countSimplex3WithFrozenTarget, countCoord]

@[simp]
theorem countSimplex3WithFrozenTarget_target {N : Nat}
    (i target : Fin 3) (s t : Nat)
    (hs : s ≤ N) (htarget : target ∈ remainingRows i)
    (ht : t ≤ N - s) :
    countCoord target
      (countSimplex3WithFrozenTarget
        (N := N) i target s t hs htarget ht) = t := by
  have hne : target ≠ i := ne_of_mem_remainingRows htarget
  simp [countSimplex3WithFrozenTarget, countCoord, hne]

@[simp]
theorem countSimplex3WithFrozenTarget_other {N : Nat}
    (i target : Fin 3) (s t : Nat)
    (hs : s ≤ N) (htarget : target ∈ remainingRows i)
    (ht : t ≤ N - s) :
    countCoord (otherRemainingRow i target)
      (countSimplex3WithFrozenTarget
        (N := N) i target s t hs htarget ht) = N - s - t := by
  have hne_i : otherRemainingRow i target ≠ i :=
    ne_of_mem_remainingRows (otherRemainingRow_mem htarget)
  have hne_target : otherRemainingRow i target ≠ target :=
    otherRemainingRow_ne_left htarget
  simp [countSimplex3WithFrozenTarget, countCoord, hne_i, hne_target]

theorem countSimplex3WithFrozenTarget_congr_proofs {N : Nat}
    (i target : Fin 3) (s t : Nat)
    (hs hs' : s ≤ N)
    (htarget htarget' : target ∈ remainingRows i)
    (ht ht' : t ≤ N - s) :
    countSimplex3WithFrozenTarget
        (N := N) i target s t hs htarget ht =
      countSimplex3WithFrozenTarget
        (N := N) i target s t hs' htarget' ht' := by
  apply Subtype.ext
  funext r
  apply Fin.ext
  simp [countSimplex3WithFrozenTarget]

theorem countGraphDistance_adjacent_frozenTarget_le_one {N : Nat}
    {i target : Fin 3} {a t u : Nat}
    (ha : a ≤ N) (ha1 : a + 1 ≤ N)
    (htarget : target ∈ remainingRows i)
    (ht : t ≤ N - a) (hu : u ≤ N - (a + 1))
    (hrel : t = u ∨ t = u + 1) :
    countGraphDistance
        (countSimplex3WithFrozenTarget
          (N := N) i target a t ha htarget ht)
        (countSimplex3WithFrozenTarget
          (N := N) i target (a + 1) u ha1 htarget hu) ≤
      1 := by
  have hL1eq :
      countL1Distance
          (countSimplex3WithFrozenTarget
            (N := N) i target a t ha htarget ht)
          (countSimplex3WithFrozenTarget
            (N := N) i target (a + 1) u ha1 htarget hu) =
        2 := by
    rcases hrel with hrel | hrel
    · subst t
      have hthird : N - a - u = N - (a + 1) - u + 1 := by
        omega
      unfold countL1Distance natAbsDiff
      fin_cases i <;> fin_cases target <;>
        simp [remainingRows, countSimplex3WithFrozenTarget, countCoord,
          Fin.sum_univ_three, hthird] at htarget ⊢
    · subst t
      have hthird : N - a - (u + 1) = N - (a + 1) - u := by
        omega
      have htargetNotLe : ¬ u + 1 ≤ u := by
        omega
      have htargetDiff : u + 1 - u = 1 := by
        omega
      unfold countL1Distance natAbsDiff
      fin_cases i <;> fin_cases target <;>
        simp [remainingRows, countSimplex3WithFrozenTarget, countCoord,
          Fin.sum_univ_three, hthird, htargetNotLe, htargetDiff] at htarget ⊢
  unfold countGraphDistance
  have hcast :
      ((countL1Distance
          (countSimplex3WithFrozenTarget
            (N := N) i target a t ha htarget ht)
          (countSimplex3WithFrozenTarget
            (N := N) i target (a + 1) u ha1 htarget hu) : Nat) :
        Rat) ≤ 2 := by
    rw [hL1eq]
    norm_num
  nlinarith

/-- For a feasible source `s ≤ q`, the three-row completion normalizer is
strictly positive.  The proof exhibits the completion with `next i` receiving
zero negative particles. -/
theorem linearCompletionNormalizer_pos_of_source_count_le
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i : Fin 3} {s : Nat}
    (hp : p = q + fin3Total d)
    (hnext : next i ∈ remainingRows i)
    (hsq : s ≤ q) :
    0 < linearCompletionNormalizer p q d next i s := by
  classical
  let term : Nat → Rat := fun t =>
    (Nat.choose (p - linearA d i s) (linearA d (next i) t) *
      Nat.choose (q - s) t : Rat)
  have h0mem : 0 ∈ Finset.range (q - s + 1) := by
    simp
  have htotal :
      fin3Total d =
        d i + d (next i) + d (otherRemainingRow i (next i)) :=
    fin3Total_eq_frozen_add_remaining d hnext
      (otherRemainingRow_mem hnext)
      ((otherRemainingRow_ne_left hnext).symm)
  have hChooseLe :
      linearA d (next i) 0 ≤ p - linearA d i s := by
    simp [linearA, hp, htotal]
    omega
  have hChooseNe :
      Nat.choose (p - linearA d i s) (linearA d (next i) 0) ≠ 0 :=
    Nat.choose_ne_zero hChooseLe
  have hTermPos : 0 < term 0 := by
    dsimp [term]
    have hChoosePos :
        0 < Nat.choose (p - linearA d i s) (linearA d (next i) 0) :=
      Nat.pos_of_ne_zero hChooseNe
    simpa using
      (show (0 : Rat) <
          (Nat.choose (p - linearA d i s) (linearA d (next i) 0) : Rat) by
        exact_mod_cast hChoosePos)
  have hNonneg : ∀ t ∈ Finset.range (q - s + 1), 0 ≤ term t := by
    intro t _
    dsimp [term]
    exact_mod_cast
      (Nat.zero_le
        (Nat.choose (p - linearA d i s) (linearA d (next i) t) *
          Nat.choose (q - s) t))
  have hSingleLe :
      term 0 ≤ ∑ t ∈ Finset.range (q - s + 1), term t :=
    Finset.single_le_sum hNonneg h0mem
  exact lt_of_lt_of_le hTermPos hSingleLe

theorem linearThreeRowParams_normalizer_ne_zero_of_source_count_le
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i : Fin 3} {s : Nat}
    (hp : p = q + fin3Total d)
    (hnext : next i ∈ remainingRows i)
    (hsq : s ≤ q) :
    (linearThreeRowParams p q d next).normalizer i s ≠ 0 := by
  have hpos :=
    linearCompletionNormalizer_pos_of_source_count_le
      (p := p) (q := q) (d := d) (next := next)
      (i := i) (s := s) hp hnext hsq
  exact ne_of_gt (by simpa [linearThreeRowParams] using hpos)

theorem linearCompletionWeight_sum_eq_one_of_normalizer_ne_zero
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat)
    (hN : linearCompletionNormalizer p q d next i s ≠ 0) :
    (∑ t ∈ Finset.range (q - s + 1),
      linearCompletionWeight p q d next i s t) = 1 := by
  unfold linearCompletionWeight linearCompletionNormalizer
  rw [← Finset.sum_div]
  exact div_self hN

/-- For fixed source row `i` and the designated target row `next i`, the
transition probabilities sum to one over the target count. -/
theorem linearThreeRowParams_transitionProb_sum_eq_one_of_next
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat)
    (hN : (linearThreeRowParams p q d next).normalizer i s ≠ 0) :
    (∑ t ∈ Finset.range (q - s + 1),
      (linearThreeRowParams p q d next).transitionProb i s (next i) t) = 1 := by
  have hN' : linearCompletionNormalizer p q d next i s ≠ 0 := by
    simpa [linearThreeRowParams] using hN
  calc
    (∑ t ∈ Finset.range (q - s + 1),
      (linearThreeRowParams p q d next).transitionProb i s (next i) t)
        =
      ∑ t ∈ Finset.range (q - s + 1),
        linearCompletionWeight p q d next i s t := by
        apply Finset.sum_congr rfl
        intro t _
        exact linearThreeRowParams_transitionProb_eq_linearCompletionWeight_of_next
          (p := p) (q := q) (d := d) (next := next)
          (i := i) (j := next i) (s := s) (t := t) rfl
    _ = 1 :=
      linearCompletionWeight_sum_eq_one_of_normalizer_ne_zero
        (p := p) (q := q) (d := d) (next := next)
        (i := i) (s := s) hN'

theorem linearThreeRowParams_transitionProb_sum_eq_one_of_next_source_count_le
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i : Fin 3} {s : Nat}
    (hp : p = q + fin3Total d)
    (hnext : next i ∈ remainingRows i)
    (hsq : s ≤ q) :
    (∑ t ∈ Finset.range (q - s + 1),
      (linearThreeRowParams p q d next).transitionProb i s (next i) t) = 1 :=
  linearThreeRowParams_transitionProb_sum_eq_one_of_next
    (p := p) (q := q) (d := d) (next := next)
    (i := i) (s := s)
    (linearThreeRowParams_normalizer_ne_zero_of_source_count_le
      (p := p) (q := q) (d := d) (next := next)
      (i := i) (s := s) hp hnext hsq)

/-- The count-chain conditional projection induced by freezing row `i` in the
linear three-row compatible model.  The target row is the designated `next i`;
the third row is forced by total count `q`. -/
noncomputable def linearCountConditionalProjection
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) : Rat :=
  ∑ t : Fin (q - countCoord i x + 1),
    linearCompletionWeight p q d next i (countCoord i x) t.1 *
      F (countSimplex3WithFrozenTarget
        (N := q) i (next i) (countCoord i x) t.1
        (countCoord_le_total i x) (hnext i) (Nat.le_of_lt_succ t.2))

noncomputable def linearCountHeatBathOperator
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) : Rat :=
  (∑ i : Fin 3,
      linearCountConditionalProjection p q d next hnext i F x) / 3

noncomputable def linearCountConditionalProjectionLinear
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) :
    (CountSimplex3 q → Rat) →ₗ[Rat] (CountSimplex3 q → Rat) where
  toFun F := linearCountConditionalProjection p q d next hnext i F
  map_add' F G := by
    funext x
    unfold linearCountConditionalProjection
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  map_smul' c F := by
    funext x
    unfold linearCountConditionalProjection
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

@[simp]
theorem linearCountConditionalProjectionLinear_apply
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    linearCountConditionalProjectionLinear p q d next hnext i F x =
      linearCountConditionalProjection p q d next hnext i F x := rfl

noncomputable def linearCountHeatBathOperatorLinear
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    (CountSimplex3 q → Rat) →ₗ[Rat] (CountSimplex3 q → Rat) :=
  ((1 : Rat) / 3) •
    (∑ i : Fin 3, linearCountConditionalProjectionLinear p q d next hnext i)

@[simp]
theorem linearCountHeatBathOperatorLinear_apply
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : CountSimplex3 q → Rat) (x : CountSimplex3 q) :
    linearCountHeatBathOperatorLinear p q d next hnext F x =
      linearCountHeatBathOperator p q d next hnext F x := by
  unfold linearCountHeatBathOperatorLinear linearCountHeatBathOperator
  simp [Finset.sum_apply, smul_eq_mul]
  ring

noncomputable def linearCountHeatBathOperatorReal
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    (CountSimplex3 q → ℝ) →ₗ[ℝ] (CountSimplex3 q → ℝ) :=
  ratLinearMapRealExtension
    (linearCountHeatBathOperatorLinear p q d next hnext)

@[simp]
theorem linearCountHeatBathOperatorReal_apply
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F : CountSimplex3 q → ℝ) (x : CountSimplex3 q) :
    linearCountHeatBathOperatorReal p q d next hnext F x =
      ratLinearMapRealExtension
        (linearCountHeatBathOperatorLinear p q d next hnext) F x := rfl

def LinearCountHeatBathContractsReal
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (c : ℝ) : Prop :=
  OperatorLipschitzContractionReal
    (Ω := CountSimplex3 q)
    (fun F : CountSimplex3 q → ℝ =>
      linearCountHeatBathOperatorReal p q d next hnext F)
    (countGraphDistance (N := q)) c

theorem linearCountCompletionWeight_nonneg
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) (t : Nat) :
    0 ≤ linearCompletionWeight p q d next i s t :=
  linearCompletionWeight_nonneg p q d next i s t

theorem linearCountCompletionWeight_sum_eq_one
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (x : CountSimplex3 q) :
    (∑ t : Fin (q - countCoord i x + 1),
      linearCompletionWeight p q d next i (countCoord i x) t.1) = 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact
    linearCompletionWeight_sum_eq_one_of_normalizer_ne_zero
      (p := p) (q := q) (d := d) (next := next)
      (i := i) (s := countCoord i x)
      (ne_of_gt
        (linearCompletionNormalizer_pos_of_source_count_le
          (p := p) (q := q) (d := d) (next := next)
          (i := i) (s := countCoord i x) hp (hnext i)
          (countCoord_le_total i x)))

@[simp]
theorem linearCountConditionalProjection_const
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) (c : Rat) (x : CountSimplex3 q) :
    linearCountConditionalProjection p q d next hnext i (fun _ => c) x = c := by
  unfold linearCountConditionalProjection
  calc
    (∑ t : Fin (q - countCoord i x + 1),
        linearCompletionWeight p q d next i (countCoord i x) t.1 * c)
        =
      (∑ t : Fin (q - countCoord i x + 1),
        linearCompletionWeight p q d next i (countCoord i x) t.1) * c := by
        rw [Finset.sum_mul]
    _ = c := by
        rw [linearCountCompletionWeight_sum_eq_one
          (p := p) (q := q) (d := d) (next := next)
          hp hnext i x]
        ring

@[simp]
theorem linearCountHeatBathOperator_const
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (c : Rat) (x : CountSimplex3 q) :
    linearCountHeatBathOperator p q d next hnext (fun _ => c) x = c := by
  unfold linearCountHeatBathOperator
  simp [linearCountConditionalProjection_const
    (p := p) (q := q) (d := d) (next := next) hp hnext]

@[simp]
theorem linearCountHeatBathOperatorReal_const
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (c : ℝ) :
    linearCountHeatBathOperatorReal p q d next hnext
        (fun _ : CountSimplex3 q => c) =
      fun _ : CountSimplex3 q => c := by
  apply ratLinearMapRealExtension_const_of_map_one
  funext x
  rw [linearCountHeatBathOperatorLinear_apply]
  exact linearCountHeatBathOperator_const
    (p := p) (q := q) (d := d) (next := next) hp hnext (1 : Rat) x

end SectorParams

end KTV.Johnson
