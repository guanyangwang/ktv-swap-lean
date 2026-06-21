import KTV.Johnson.SectorParams.Core

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SectorParams

def linearA (d : Fin 3 → Nat) (i : Fin 3) (s : Nat) : Nat :=
  s + d i

theorem fin3_d_le_of_eq_q_add_fin3Total
    {p q : Nat} {d : Fin 3 → Nat}
    (hp : p = q + fin3Total d) :
    ∀ i : Fin 3, d i ≤ p := by
  intro i
  fin_cases i <;> simp [fin3Total] at hp ⊢ <;> omega

theorem fin3Total_eq_frozen_add_remaining
    (d : Fin 3 → Nat) {i left right : Fin 3}
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right) :
    fin3Total d = d i + d left + d right := by
  fin_cases i <;> fin_cases left <;> fin_cases right <;>
    simp [remainingRows, fin3Total] at hleft hright hlr ⊢ <;>
    omega

/-- Shifted Vandermonde identity in the exact form used by the linear
three-row completion normalizer. -/
theorem shiftedVandermonde_choose_mul_choose (B d e : Nat) :
    (∑ t ∈ Finset.range (B + 1),
      Nat.choose (B + d + e) (t + d) * Nat.choose B t) =
      Nat.choose (2 * B + d + e) (B + d) := by
  have hV :=
    Nat.add_choose_eq (B + d + e) B (B + d)
  have hTop : B + d + e + B = 2 * B + d + e := by omega
  rw [← hTop]
  rw [hV]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hRange : (B + d).succ = d + (B + 1) := by omega
  rw [hRange]
  rw [Finset.sum_range_add
    (fun k => Nat.choose (B + d + e) k *
      Nat.choose B (B + d - k)) d (B + 1)]
  have hFirst :
      (∑ x ∈ Finset.range d,
        Nat.choose (B + d + e) x * Nat.choose B (B + d - x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxlt : x < d := Finset.mem_range.mp hx
    have hBlt : B < B + d - x := by omega
    rw [Nat.choose_eq_zero_of_lt hBlt]
    simp
  rw [hFirst, zero_add]
  apply Finset.sum_congr rfl
  intro t ht
  have htlt : t < B + 1 := Finset.mem_range.mp ht
  have hsub : B + d - (d + t) = B - t := by omega
  rw [hsub]
  have hsym : Nat.choose B (B - t) = Nat.choose B t := by
    exact Nat.choose_symm (Nat.le_of_lt_succ htlt)
  rw [hsym]
  ring_nf

/-- The one-dimensional hypergeometric completion weight obtained after the
shifted Vandermonde normalization.  `B` is the remaining negative-particle
count, and `α, β` are the two row-offsets. -/
noncomputable def shiftedHypergeomCompletionWeight
    (B α β t : Nat) : Rat :=
  ((Nat.choose (B + α + β) (t + α) * Nat.choose B t : Nat) : Rat) /
    (Nat.choose (2 * B + α + β) (B + α) : Rat)

def shiftedHypergeomNumerator
    (B α β t : Nat) : Nat :=
  Nat.choose (B + α + β) (t + α) * Nat.choose B t

def shiftedHypergeomNormalizer (B α β : Nat) : Nat :=
  Nat.choose (2 * B + α + β) (B + α)

theorem shiftedHypergeomNormalizer_pos (B α β : Nat) :
    0 < shiftedHypergeomNormalizer B α β := by
  unfold shiftedHypergeomNormalizer
  exact Nat.choose_pos (by omega)

/-- Same-level adjacent numerator ratio.  This is the two-binomial recurrence
obtained by applying `Nat.choose_succ_right_eq` in the shifted row and in the
unshifted row. -/
theorem shiftedHypergeomNumerator_succ_mul
    {B α β t : Nat} (ht : t < B) :
    shiftedHypergeomNumerator B α β (t + 1) *
        ((t + 1 + α) * (t + 1)) =
      shiftedHypergeomNumerator B α β t *
        ((B + β - t) * (B - t)) := by
  have hTopStep :
      Nat.choose (B + α + β) (t + 1 + α) * (t + 1 + α) =
        Nat.choose (B + α + β) (t + α) * (B + β - t) := by
    have h := Nat.choose_succ_right_eq (B + α + β) (t + α)
    simpa [show t + α + 1 = t + 1 + α by omega,
      show B + (α + β) - (α + t) = B + β - t by omega,
      add_comm, add_left_comm, add_assoc] using h
  have hBStep :
      Nat.choose B (t + 1) * (t + 1) =
        Nat.choose B t * (B - t) := by
    simpa using Nat.choose_succ_right_eq B t
  unfold shiftedHypergeomNumerator
  calc
    (Nat.choose (B + α + β) (t + 1 + α) * Nat.choose B (t + 1)) *
        ((t + 1 + α) * (t + 1))
        =
      (Nat.choose (B + α + β) (t + 1 + α) * (t + 1 + α)) *
        (Nat.choose B (t + 1) * (t + 1)) := by
          ring
    _ =
      (Nat.choose (B + α + β) (t + α) * (B + β - t)) *
        (Nat.choose B t * (B - t)) := by
          rw [hTopStep, hBStep]
    _ =
      (Nat.choose (B + α + β) (t + α) * Nat.choose B t) *
        ((B + β - t) * (B - t)) := by
          ring

/-- Adjacent-level numerator ratio between the `B` and `B-1` shifted
hypergeometric levels. -/
theorem shiftedHypergeomNumerator_pred_level_mul
    {B α β t : Nat} (hB : 0 < B) (ht : t < B) :
    shiftedHypergeomNumerator B α β t * ((B + β - t) * (B - t)) =
      shiftedHypergeomNumerator (B - 1) α β t *
        ((B + α + β) * B) := by
  have hTopDown :
      Nat.choose (B + α + β) (t + α) * (B + β - t) =
        Nat.choose (B - 1 + α + β) (t + α) * (B + α + β) := by
    have h := Nat.choose_mul_succ_eq (B - 1 + α + β) (t + α)
    have hSucc : B - 1 + α + β + 1 = B + α + β := by omega
    have hSucc' : α + (β + (1 + (B - 1))) = B + (α + β) := by omega
    have hDiff : α + (β + (1 + (B - 1))) - (α + t) = B + β - t := by omega
    have hDiff' : B + (α + β) - (α + t) = B + β - t := by omega
    simpa [hSucc, hSucc', hDiff, hDiff',
      add_comm, add_left_comm, add_assoc] using h.symm
  have hBDown :
      Nat.choose B t * (B - t) =
        Nat.choose (B - 1) t * B := by
    have h := Nat.choose_mul_succ_eq (B - 1) t
    have hSucc : B - 1 + 1 = B := by omega
    simpa [hSucc] using h.symm
  unfold shiftedHypergeomNumerator
  calc
    (Nat.choose (B + α + β) (t + α) * Nat.choose B t) *
        ((B + β - t) * (B - t))
        =
      (Nat.choose (B + α + β) (t + α) * (B + β - t)) *
        (Nat.choose B t * (B - t)) := by
          ring
    _ =
      (Nat.choose (B - 1 + α + β) (t + α) * (B + α + β)) *
        (Nat.choose (B - 1) t * B) := by
          rw [hTopDown, hBDown]
    _ =
      (Nat.choose (B - 1 + α + β) (t + α) *
          Nat.choose (B - 1) t) * ((B + α + β) * B) := by
          ring

/-- Adjacent-level normalizer ratio for the shifted hypergeometric
distribution. -/
theorem shiftedHypergeomNormalizer_pred_level_mul
    {B α β : Nat} (hB : 0 < B) :
    shiftedHypergeomNormalizer B α β * ((B + α) * (B + β)) =
      shiftedHypergeomNormalizer (B - 1) α β *
        ((2 * B + α + β) * (2 * B + α + β - 1)) := by
  let N : Nat := 2 * B + α + β
  let K : Nat := B + α
  have hKpos : 0 < K := by
    dsimp [K]
    omega
  have hNpos : 0 < N := by
    dsimp [N]
    omega
  have hN2 : 2 ≤ N := by
    dsimp [N]
    omega
  have hFirst :
      Nat.choose N K * K =
        Nat.choose (N - 1) (K - 1) * N := by
    have hA := Nat.choose_succ_right_eq N (K - 1)
    have hB' := Nat.choose_mul_succ_eq (N - 1) (K - 1)
    calc
      Nat.choose N K * K =
          Nat.choose N ((K - 1) + 1) * ((K - 1) + 1) := by
            have hKpred : K - 1 + 1 = K := by omega
            rw [hKpred]
      _ = Nat.choose N (K - 1) * (N - (K - 1)) := hA
      _ = Nat.choose (N - 1) (K - 1) * N := by
            have hNpred : N - 1 + 1 = N := by omega
            simpa [hNpred, mul_comm] using hB'.symm
  have hSecond :
      Nat.choose (N - 1) (K - 1) * (B + β) =
        Nat.choose (N - 2) (K - 1) * (N - 1) := by
    have h := Nat.choose_mul_succ_eq (N - 2) (K - 1)
    have hNpred : N - 2 + 1 = N - 1 := by omega
    have hDiff : N - 1 - (K - 1) = B + β := by
      dsimp [N, K]
      omega
    simpa [hNpred, hDiff] using h.symm
  have hTopOld : N - 2 = 2 * (B - 1) + α + β := by
    dsimp [N]
    omega
  have hKOld : K - 1 = B - 1 + α := by
    dsimp [K]
    omega
  have hNdef : N = 2 * B + α + β := rfl
  have hNpredDef : N - 1 = 2 * B + α + β - 1 := rfl
  unfold shiftedHypergeomNormalizer
  change Nat.choose N K * ((B + α) * (B + β)) =
    Nat.choose (2 * (B - 1) + α + β) (B - 1 + α) *
      ((2 * B + α + β) * (2 * B + α + β - 1))
  rw [← hTopOld, ← hKOld]
  calc
    Nat.choose N K * ((B + α) * (B + β))
        =
      (Nat.choose N K * K) * (B + β) := by
        dsimp [K]
        ring
    _ = (Nat.choose (N - 1) (K - 1) * N) * (B + β) := by
        rw [hFirst]
    _ = N * (Nat.choose (N - 1) (K - 1) * (B + β)) := by
        ring
    _ = N * (Nat.choose (N - 2) (K - 1) * (N - 1)) := by
        rw [hSecond]
    _ =
      Nat.choose (N - 2) (K - 1) *
        ((2 * B + α + β) * (2 * B + α + β - 1)) := by
        rw [hNdef, hNpredDef]
        ring

/-- The old adjacent level has no numerator mass at the new right endpoint. -/
theorem shiftedHypergeomNumerator_pred_level_endpoint_zero
    {B α β : Nat} (hB : 0 < B) :
    shiftedHypergeomNumerator (B - 1) α β B = 0 := by
  have hChoose : Nat.choose (B - 1) B = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  simp [shiftedHypergeomNumerator, hChoose]

/-- A shifted version of the adjacent-level numerator ratio. -/
theorem shiftedHypergeomNumerator_succ_pred_level_mul
    {B α β t : Nat} (hB : 0 < B) (ht : t < B) :
    shiftedHypergeomNumerator B α β (t + 1) *
        ((t + 1 + α) * (t + 1)) =
      shiftedHypergeomNumerator (B - 1) α β t *
        ((B + α + β) * B) := by
  rw [shiftedHypergeomNumerator_succ_mul
      (B := B) (α := α) (β := β) ht,
    shiftedHypergeomNumerator_pred_level_mul
      (B := B) (α := α) (β := β) hB ht]

/-- Cross-multiplied monotone likelihood ratio for the same-index comparison
between the `B` and `B-1` shifted hypergeometric numerators. -/
theorem shiftedHypergeomNumerator_level_pred_cross_le
    {B α β i j : Nat} (hB : 0 < B) (hi : i < B)
    (hij : i ≤ j) (hj : j ≤ B) :
    shiftedHypergeomNumerator B α β i *
        shiftedHypergeomNumerator (B - 1) α β j ≤
      shiftedHypergeomNumerator B α β j *
        shiftedHypergeomNumerator (B - 1) α β i := by
  by_cases hjlt : j < B
  · let Ai : Nat := (B + β - i) * (B - i)
    let Aj : Nat := (B + β - j) * (B - j)
    let C : Nat := (B + α + β) * B
    have hAjAi : Aj ≤ Ai := by
      dsimp [Aj, Ai]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hI :
        shiftedHypergeomNumerator B α β i * Ai =
          shiftedHypergeomNumerator (B - 1) α β i * C := by
      simpa [Ai, C] using
        shiftedHypergeomNumerator_pred_level_mul
          (B := B) (α := α) (β := β) (t := i) hB hi
    have hJ :
        shiftedHypergeomNumerator B α β j * Aj =
          shiftedHypergeomNumerator (B - 1) α β j * C := by
      simpa [Aj, C] using
        shiftedHypergeomNumerator_pred_level_mul
          (B := B) (α := α) (β := β) (t := j) hB hjlt
    have hCpos : 0 < C := by
      dsimp [C]
      exact Nat.mul_pos (by omega) hB
    apply Nat.le_of_mul_le_mul_right (c := C) ?_ hCpos
    calc
      (shiftedHypergeomNumerator B α β i *
          shiftedHypergeomNumerator (B - 1) α β j) * C
          =
        shiftedHypergeomNumerator B α β i *
          (shiftedHypergeomNumerator (B - 1) α β j * C) := by
            ring
      _ =
        shiftedHypergeomNumerator B α β i *
          (shiftedHypergeomNumerator B α β j * Aj) := by
            rw [← hJ]
      _ =
        (shiftedHypergeomNumerator B α β i *
          shiftedHypergeomNumerator B α β j) * Aj := by
            ring
      _ ≤
        (shiftedHypergeomNumerator B α β i *
          shiftedHypergeomNumerator B α β j) * Ai :=
            Nat.mul_le_mul_left
              (shiftedHypergeomNumerator B α β i *
                shiftedHypergeomNumerator B α β j) hAjAi
      _ =
        shiftedHypergeomNumerator B α β j *
          (shiftedHypergeomNumerator B α β i * Ai) := by
            ring
      _ =
        shiftedHypergeomNumerator B α β j *
          (shiftedHypergeomNumerator (B - 1) α β i * C) := by
            rw [hI]
      _ =
        (shiftedHypergeomNumerator B α β j *
          shiftedHypergeomNumerator (B - 1) α β i) * C := by
            ring
  · have hjEq : j = B := by omega
    subst j
    simp [shiftedHypergeomNumerator_pred_level_endpoint_zero
      (B := B) (α := α) (β := β) hB]

/-- Cross-multiplied monotone likelihood ratio for the shifted old level
against the new level. -/
theorem shiftedHypergeomNumerator_shifted_pred_cross_le
    {B α β i j : Nat} (hB : 0 < B) (hi0 : 0 < i)
    (hij : i ≤ j) (hj : j ≤ B) :
    shiftedHypergeomNumerator (B - 1) α β (i - 1) *
        shiftedHypergeomNumerator B α β j ≤
      shiftedHypergeomNumerator (B - 1) α β (j - 1) *
        shiftedHypergeomNumerator B α β i := by
  have hj0 : 0 < j := by omega
  let Di : Nat := (i + α) * i
  let Dj : Nat := (j + α) * j
  let C : Nat := (B + α + β) * B
  have hDiDj : Di ≤ Dj := by
    dsimp [Di, Dj]
    exact Nat.mul_le_mul (by omega) hij
  have hiPred : i - 1 < B := by omega
  have hjPred : j - 1 < B := by omega
  have hI :
      shiftedHypergeomNumerator B α β i * Di =
        shiftedHypergeomNumerator (B - 1) α β (i - 1) * C := by
    have h :=
      shiftedHypergeomNumerator_succ_pred_level_mul
        (B := B) (α := α) (β := β) (t := i - 1) hB hiPred
    simpa [Di, C, show i - 1 + 1 = i by omega,
      add_comm, add_left_comm, add_assoc] using h
  have hJ :
      shiftedHypergeomNumerator B α β j * Dj =
        shiftedHypergeomNumerator (B - 1) α β (j - 1) * C := by
    have h :=
      shiftedHypergeomNumerator_succ_pred_level_mul
        (B := B) (α := α) (β := β) (t := j - 1) hB hjPred
    simpa [Dj, C, show j - 1 + 1 = j by omega,
      add_comm, add_left_comm, add_assoc] using h
  have hCpos : 0 < C := by
    dsimp [C]
    exact Nat.mul_pos (by omega) hB
  apply Nat.le_of_mul_le_mul_right (c := C) ?_ hCpos
  calc
    (shiftedHypergeomNumerator (B - 1) α β (i - 1) *
        shiftedHypergeomNumerator B α β j) * C
        =
      shiftedHypergeomNumerator B α β j *
        (shiftedHypergeomNumerator (B - 1) α β (i - 1) * C) := by
          ring
    _ =
      shiftedHypergeomNumerator B α β j *
        (shiftedHypergeomNumerator B α β i * Di) := by
          rw [← hI]
    _ =
      (shiftedHypergeomNumerator B α β i *
        shiftedHypergeomNumerator B α β j) * Di := by
          ring
    _ ≤
      (shiftedHypergeomNumerator B α β i *
        shiftedHypergeomNumerator B α β j) * Dj :=
          Nat.mul_le_mul_left
            (shiftedHypergeomNumerator B α β i *
              shiftedHypergeomNumerator B α β j) hDiDj
    _ =
      shiftedHypergeomNumerator B α β i *
        (shiftedHypergeomNumerator B α β j * Dj) := by
          ring
    _ =
      shiftedHypergeomNumerator B α β i *
        (shiftedHypergeomNumerator (B - 1) α β (j - 1) * C) := by
          rw [hJ]
    _ =
      (shiftedHypergeomNumerator (B - 1) α β (j - 1) *
        shiftedHypergeomNumerator B α β i) * C := by
          ring

/-- Normalizing two numerator sequences by positive constants preserves a
cross-multiplied likelihood-ratio inequality. -/
theorem rat_cross_le_of_normalized_nat_cross
    {a b c d ZA ZB : Nat} (hZA : 0 < ZA) (hZB : 0 < ZB)
    (hcross : a * b ≤ c * d) :
    ((a : Rat) / (ZA : Rat)) * ((b : Rat) / (ZB : Rat)) ≤
      ((c : Rat) / (ZA : Rat)) * ((d : Rat) / (ZB : Rat)) := by
  have hZA' : 0 < (ZA : Rat) := by exact_mod_cast hZA
  have hZB' : 0 < (ZB : Rat) := by exact_mod_cast hZB
  have hden : 0 < (ZA : Rat) * (ZB : Rat) := mul_pos hZA' hZB'
  have hcross' : ((a * b : Nat) : Rat) ≤ ((c * d : Nat) : Rat) := by
    exact_mod_cast hcross
  have h1 :
      ((a : Rat) / (ZA : Rat)) * ((b : Rat) / (ZB : Rat)) =
        ((a * b : Nat) : Rat) / ((ZA : Rat) * (ZB : Rat)) := by
    field_simp [ne_of_gt hZA', ne_of_gt hZB']
    norm_num
  have h2 :
      ((c : Rat) / (ZA : Rat)) * ((d : Rat) / (ZB : Rat)) =
        ((c * d : Nat) : Rat) / ((ZA : Rat) * (ZB : Rat)) := by
    field_simp [ne_of_gt hZA', ne_of_gt hZB']
    norm_num
  rw [h1, h2]
  exact (div_le_div_iff_of_pos_right hden).mpr hcross'

/-- Same-index MLR comparison after normalization to probabilities. -/
theorem shiftedHypergeomCompletionWeight_level_pred_cross_le
    {B α β i j : Nat} (hB : 0 < B) (hi : i < B)
    (hij : i ≤ j) (hj : j ≤ B) :
    shiftedHypergeomCompletionWeight B α β i *
        shiftedHypergeomCompletionWeight (B - 1) α β j ≤
      shiftedHypergeomCompletionWeight B α β j *
        shiftedHypergeomCompletionWeight (B - 1) α β i := by
  change
    ((shiftedHypergeomNumerator B α β i : Rat) /
        (shiftedHypergeomNormalizer B α β : Rat)) *
      ((shiftedHypergeomNumerator (B - 1) α β j : Rat) /
        (shiftedHypergeomNormalizer (B - 1) α β : Rat)) ≤
    ((shiftedHypergeomNumerator B α β j : Rat) /
        (shiftedHypergeomNormalizer B α β : Rat)) *
      ((shiftedHypergeomNumerator (B - 1) α β i : Rat) /
        (shiftedHypergeomNormalizer (B - 1) α β : Rat))
  exact
    rat_cross_le_of_normalized_nat_cross
      (hZA := shiftedHypergeomNormalizer_pos B α β)
      (hZB := shiftedHypergeomNormalizer_pos (B - 1) α β)
      (shiftedHypergeomNumerator_level_pred_cross_le
        (B := B) (α := α) (β := β) (i := i) (j := j) hB hi hij hj)

/-- Shifted old-vs-new MLR comparison after normalization to probabilities. -/
theorem shiftedHypergeomCompletionWeight_shifted_pred_cross_le
    {B α β i j : Nat} (hB : 0 < B) (hi0 : 0 < i)
    (hij : i ≤ j) (hj : j ≤ B) :
    shiftedHypergeomCompletionWeight (B - 1) α β (i - 1) *
        shiftedHypergeomCompletionWeight B α β j ≤
      shiftedHypergeomCompletionWeight (B - 1) α β (j - 1) *
        shiftedHypergeomCompletionWeight B α β i := by
  change
    ((shiftedHypergeomNumerator (B - 1) α β (i - 1) : Rat) /
        (shiftedHypergeomNormalizer (B - 1) α β : Rat)) *
      ((shiftedHypergeomNumerator B α β j : Rat) /
        (shiftedHypergeomNormalizer B α β : Rat)) ≤
    ((shiftedHypergeomNumerator (B - 1) α β (j - 1) : Rat) /
        (shiftedHypergeomNormalizer (B - 1) α β : Rat)) *
      ((shiftedHypergeomNumerator B α β i : Rat) /
        (shiftedHypergeomNormalizer B α β : Rat))
  exact
    rat_cross_le_of_normalized_nat_cross
      (hZA := shiftedHypergeomNormalizer_pos (B - 1) α β)
      (hZB := shiftedHypergeomNormalizer_pos B α β)
      (shiftedHypergeomNumerator_shifted_pred_cross_le
        (B := B) (α := α) (β := β) (i := i) (j := j) hB hi0 hij hj)

/-- The old adjacent level has zero normalized mass at the new right endpoint. -/
theorem shiftedHypergeomCompletionWeight_pred_level_endpoint_zero
    {B α β : Nat} (hB : 0 < B) :
    shiftedHypergeomCompletionWeight (B - 1) α β B = 0 := by
  change
    ((shiftedHypergeomNumerator (B - 1) α β B : Rat) /
        (shiftedHypergeomNormalizer (B - 1) α β : Rat)) = 0
  rw [shiftedHypergeomNumerator_pred_level_endpoint_zero
    (B := B) (α := α) (β := β) hB]
  simp

/-- Local adjacent-level conservation for the shifted hypergeometric
numerators.  It is the binomial arithmetic core behind the Section 5.2 scalar-count
adjacent CDF interlacing: the two ways of entering an old count `u` from the
new level have the same combined mass as the corresponding old numerator,
up to the explicit factor `2 * (B + α + β) * B`. -/
theorem shiftedHypergeomNumerator_adjacent_local
    {B α β u : Nat} (hB : 0 < B) (hu : u < B) :
    shiftedHypergeomNumerator B α β u * ((B + β - u) * (B - u)) +
      shiftedHypergeomNumerator B α β (u + 1) *
        ((u + 1 + α) * (u + 1)) =
      2 * (shiftedHypergeomNumerator (B - 1) α β u *
        ((B + α + β) * B)) := by
  have hTermStep :
      shiftedHypergeomNumerator B α β (u + 1) *
          ((u + 1 + α) * (u + 1)) =
        shiftedHypergeomNumerator B α β u *
          ((B + β - u) * (B - u)) :=
    shiftedHypergeomNumerator_succ_mul (B := B) (α := α) (β := β) hu
  have hCommonDown :
      shiftedHypergeomNumerator B α β u * ((B + β - u) * (B - u)) =
        shiftedHypergeomNumerator (B - 1) α β u *
          ((B + α + β) * B) :=
    shiftedHypergeomNumerator_pred_level_mul
      (B := B) (α := α) (β := β) hB hu
  calc
    shiftedHypergeomNumerator B α β u * ((B + β - u) * (B - u)) +
        shiftedHypergeomNumerator B α β (u + 1) *
          ((u + 1 + α) * (u + 1))
        =
      shiftedHypergeomNumerator B α β u * ((B + β - u) * (B - u)) +
        shiftedHypergeomNumerator B α β u * ((B + β - u) * (B - u)) := by
          rw [hTermStep]
    _ =
      2 * (shiftedHypergeomNumerator B α β u *
        ((B + β - u) * (B - u))) := by
          ring
    _ =
      2 * (shiftedHypergeomNumerator (B - 1) α β u *
        ((B + α + β) * B)) := by
          rw [hCommonDown]

theorem shiftedHypergeomCompletionWeight_nonneg
    (B α β t : Nat) :
    0 ≤ shiftedHypergeomCompletionWeight B α β t := by
  unfold shiftedHypergeomCompletionWeight
  exact div_nonneg
    (by exact_mod_cast
      (Nat.zero_le
        (Nat.choose (B + α + β) (t + α) * Nat.choose B t)))
    (by exact_mod_cast
      (Nat.zero_le (Nat.choose (2 * B + α + β) (B + α))))

theorem shiftedHypergeomCompletionWeight_sum_eq_one
    (B α β : Nat) :
    (∑ t ∈ Finset.range (B + 1),
      shiftedHypergeomCompletionWeight B α β t) = 1 := by
  unfold shiftedHypergeomCompletionWeight
  rw [← Finset.sum_div]
  have hDenPos :
      0 < Nat.choose (2 * B + α + β) (B + α) := by
    exact Nat.choose_pos (by omega)
  have hDenNe :
      (Nat.choose (2 * B + α + β) (B + α) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hDenPos)
  have hNat := shiftedVandermonde_choose_mul_choose B α β
  have hRat :
      ((∑ t ∈ Finset.range (B + 1),
        Nat.choose (B + α + β) (t + α) * Nat.choose B t : Nat) : Rat) =
        (Nat.choose (2 * B + α + β) (B + α) : Rat) := by
    exact_mod_cast hNat
  have hSumCast :
      (∑ t ∈ Finset.range (B + 1),
        ((Nat.choose (B + α + β) (t + α) * Nat.choose B t : Nat) : Rat)) =
        ((∑ t ∈ Finset.range (B + 1),
          Nat.choose (B + α + β) (t + α) * Nat.choose B t : Nat) : Rat) := by
    rw [Nat.cast_sum]
  rw [hSumCast, hRat]
  exact div_self hDenNe

/-- Extending the `B-1` shifted hypergeometric distribution by the new endpoint
`B` does not change its total mass. -/
theorem shiftedHypergeomCompletionWeight_pred_level_sum_range_succ_eq_one
    {B α β : Nat} (hB : 0 < B) :
    (∑ t ∈ Finset.range (B + 1),
      shiftedHypergeomCompletionWeight (B - 1) α β t) = 1 := by
  have hsum :=
    shiftedHypergeomCompletionWeight_sum_eq_one (B - 1) α β
  have hend :
      shiftedHypergeomCompletionWeight (B - 1) α β B = 0 :=
    shiftedHypergeomCompletionWeight_pred_level_endpoint_zero
      (B := B) (α := α) (β := β) hB
  rw [Finset.sum_range_succ]
  simpa [show B - 1 + 1 = B by omega, hend] using hsum

noncomputable def linearCompletionNormalizer
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) : Rat :=
  ∑ t ∈ Finset.range (q - s + 1),
    (Nat.choose (p - linearA d i s) (linearA d (left i) t) *
      Nat.choose (q - s) t : Rat)

theorem linearCompletionNormalizer_eq_shiftedVandermonde_of_remaining
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {i right : Fin 3} {s : Nat}
    (hp : p = q + fin3Total d)
    (hnext : next i ∈ remainingRows i)
    (hright : right ∈ remainingRows i)
    (hne : next i ≠ right)
    (hsq : s ≤ q) :
    linearCompletionNormalizer p q d next i s =
      (Nat.choose
        (2 * (q - s) + d (next i) + d right)
        ((q - s) + d (next i)) : Rat) := by
  have htotal :
      fin3Total d =
        d i + d (next i) + d right :=
    fin3Total_eq_frozen_add_remaining d hnext hright hne
  have hP :
      p - linearA d i s =
        (q - s) + d (next i) + d right := by
    simp [linearA, hp, htotal]
    omega
  unfold linearCompletionNormalizer
  rw [hP]
  have hNat :=
    shiftedVandermonde_choose_mul_choose
      (q - s) (d (next i)) (d right)
  simpa [linearA, Nat.cast_sum, Nat.cast_mul] using
    (show
      ((∑ t ∈ Finset.range (q - s + 1),
        Nat.choose ((q - s) + d (next i) + d right)
          (t + d (next i)) *
          Nat.choose (q - s) t : Nat) : Rat) =
        (Nat.choose
          (2 * (q - s) + d (next i) + d right)
          ((q - s) + d (next i)) : Rat) by
        exact_mod_cast hNat)

noncomputable def linearCompletionWeight
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s t : Nat) : Rat :=
  (Nat.choose (p - linearA d i s) (linearA d (left i) t) *
      Nat.choose (q - s) t : Rat) /
    linearCompletionNormalizer p q d left i s

noncomputable def linearThreeRowParams
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3) :
    SectorParams where
  pCard := p
  qCard := q
  aSize := linearA d
  normalizer := linearCompletionNormalizer p q d left

theorem linearCompletionNormalizer_nonneg
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    0 ≤ linearCompletionNormalizer p q d left i s := by
  unfold linearCompletionNormalizer
  apply Finset.sum_nonneg
  intro t _
  exact_mod_cast
    (Nat.zero_le
      (Nat.choose (p - linearA d i s) (linearA d (left i) t) *
        Nat.choose (q - s) t))

theorem linearCompletionWeight_nonneg
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s t : Nat) :
    0 ≤ linearCompletionWeight p q d left i s t := by
  unfold linearCompletionWeight
  exact div_nonneg (by exact_mod_cast
    (Nat.zero_le
      (Nat.choose (p - linearA d i s) (linearA d (left i) t) *
        Nat.choose (q - s) t)))
    (linearCompletionNormalizer_nonneg p q d left i s)

theorem div_self_le_one_of_nonneg {a : Rat} (ha : 0 ≤ a) :
    a / a ≤ 1 := by
  by_cases hzero : a = 0
  · simp [hzero]
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
    field_simp [hzero]
    exact le_rfl

theorem linearCompletionWeight_sum_le_one
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    (∑ t ∈ Finset.range (q - s + 1),
      linearCompletionWeight p q d left i s t) ≤ 1 := by
  unfold linearCompletionWeight linearCompletionNormalizer
  rw [← Finset.sum_div]
  exact div_self_le_one_of_nonneg (by
    apply Finset.sum_nonneg
    intro t _
    exact_mod_cast
      (Nat.zero_le
        (Nat.choose (p - linearA d i s) (linearA d (left i) t) *
          Nat.choose (q - s) t)))

theorem linearThreeRowParams_normalizer_nonneg
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    (row : Fin 3 × Nat) :
    0 ≤ (linearThreeRowParams p q d left).normalizer row.1 row.2 :=
  linearCompletionNormalizer_nonneg p q d left row.1 row.2

end SectorParams

end KTV.Johnson
