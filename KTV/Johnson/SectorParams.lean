import KTV.Johnson.SectorParams.CountCouplings

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SectorParams

/-- Inclusive prefix sum `F(0)+...+F(n)` for one-dimensional rational
distributions. -/
noncomputable def ratPrefixInclusive (F : Nat → Rat) (n : Nat) : Rat :=
  ∑ k ∈ Finset.range (n + 1), F k

/-- Strict prefix sum `F(0)+...+F(n-1)`. -/
noncomputable def ratPrefixStrict (F : Nat → Rat) (n : Nat) : Rat :=
  ∑ k ∈ Finset.range n, F k

theorem ratPrefixInclusive_eq_strict_add
    (F : Nat → Rat) (n : Nat) :
    ratPrefixInclusive F n = ratPrefixStrict F n + F n := by
  unfold ratPrefixInclusive ratPrefixStrict
  rw [Finset.sum_range_succ]

@[simp]
theorem ratPrefixStrict_zero (F : Nat → Rat) :
    ratPrefixStrict F 0 = 0 := by
  simp [ratPrefixStrict]

theorem ratPrefixStrict_succ_eq_inclusive
    (F : Nat → Rat) (n : Nat) :
    ratPrefixStrict F (n + 1) = ratPrefixInclusive F n := by
  rfl

/-- Reindex a strict prefix as an inclusive prefix of the sequence shifted one
step to the right with zero mass inserted at the origin. -/
theorem ratPrefixStrict_eq_shifted_inclusive
    (F : Nat → Rat) (n : Nat) :
    ratPrefixStrict F n =
      ratPrefixInclusive (fun i => if i = 0 then 0 else F (i - 1)) n := by
  induction n with
  | zero =>
      simp [ratPrefixStrict, ratPrefixInclusive]
  | succ n ih =>
      unfold ratPrefixStrict ratPrefixInclusive at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [← ih]
      simp [show n + 1 - 1 = n by omega]

/-- A finite monotone-likelihood-ratio prefix comparison, stated in the exact
cross-multiplied form needed for the shifted-hypergeometric CDF proof.  If the
mass in the prefix has smaller likelihood ratio than the mass in the tail, then
the prefix mass of `p` is at most the prefix mass of `q`, provided the total
masses agree and are positive. -/
theorem rat_prefix_le_of_cross_range
    (p q : Nat → Rat) {n k : Nat} (hk : k ≤ n)
    (hTotal :
      (∑ i ∈ Finset.range (n + 1), p i) =
        ∑ i ∈ Finset.range (n + 1), q i)
    (hTotalPos : 0 < ∑ i ∈ Finset.range (n + 1), q i)
    (hCross :
      ∀ i ∈ Finset.range (k + 1),
        ∀ j ∈ (Finset.range (n + 1) \ Finset.range (k + 1)),
          p i * q j ≤ p j * q i) :
    (∑ i ∈ Finset.range (k + 1), p i) ≤
      ∑ i ∈ Finset.range (k + 1), q i := by
  classical
  let A : Finset Nat := Finset.range (k + 1)
  let U : Finset Nat := Finset.range (n + 1)
  let B : Finset Nat := U \ A
  let PA : Rat := ∑ i ∈ A, p i
  let QA : Rat := ∑ i ∈ A, q i
  let PB : Rat := ∑ i ∈ B, p i
  let QB : Rat := ∑ i ∈ B, q i
  let T : Rat := ∑ i ∈ U, q i
  have hAU : A ⊆ U := by
    intro i hi
    have hi' : i < k + 1 := by
      simpa [A] using hi
    simp [U]
    omega
  have hPair :
      PA * QB ≤ PB * QA := by
    have hLeft :
        PA * QB = ∑ i ∈ A, ∑ j ∈ B, p i * q j := by
      dsimp [PA, QB]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    have hRight :
        PB * QA = ∑ i ∈ A, ∑ j ∈ B, p j * q i := by
      have hRightBA :
          PB * QA = ∑ j ∈ B, ∑ i ∈ A, p j * q i := by
        dsimp [PB, QA]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
      calc
        PB * QA = ∑ j ∈ B, ∑ i ∈ A, p j * q i := hRightBA
        _ = ∑ i ∈ A, ∑ j ∈ B, p j * q i := by
          rw [Finset.sum_comm]
    calc
      PA * QB = ∑ i ∈ A, ∑ j ∈ B, p i * q j := hLeft
      _ ≤ ∑ i ∈ A, ∑ j ∈ B, p j * q i := by
            apply Finset.sum_le_sum
            intro i hi
            apply Finset.sum_le_sum
            intro j hj
            exact hCross i hi j hj
      _ = PB * QA := hRight.symm
  have hPsplit :
      PA + PB = ∑ i ∈ U, p i := by
    dsimp [PA, PB, B]
    rw [add_comm]
    exact Finset.sum_sdiff hAU
  have hQsplit :
      QA + QB = T := by
    dsimp [QA, QB, B, T]
    rw [add_comm]
    exact Finset.sum_sdiff hAU
  have hPtotal : PA + PB = T := by
    rw [hPsplit, hTotal]
  have hTpos : 0 < T := by
    simpa [T, U] using hTotalPos
  have hPAleQA : PA ≤ QA := by
    have hPB : PB = T - PA := by linarith
    have hQB : QB = T - QA := by linarith
    have hPair' : PA * (T - QA) ≤ (T - PA) * QA := by
      simpa [hPB, hQB] using hPair
    have hMul : PA * T ≤ QA * T := by
      nlinarith [hPair']
    exact le_of_mul_le_mul_right hMul hTpos
  simpa [PA, QA, A] using hPAleQA

noncomputable def adjacentCdfDiagonalMass
    (L R : Nat → Rat) (u : Nat) : Rat :=
  ratPrefixInclusive L u - ratPrefixStrict R u

noncomputable def adjacentCdfSubdiagonalMass
    (L R : Nat → Rat) (u : Nat) : Rat :=
  ratPrefixInclusive R u - ratPrefixInclusive L u

/-- The canonical nearest-neighbour coupling matrix obtained from interlacing
CDFs.  Rows are indexed by `t`, columns by `u`; the only possible nonzero
entries are `t=u` and `t=u+1`. -/
noncomputable def adjacentCdfCouplingWeight
    (L R : Nat → Rat) (t u : Nat) : Rat :=
  (if t = u then adjacentCdfDiagonalMass L R u else 0) +
    if t = u + 1 then adjacentCdfSubdiagonalMass L R u else 0

theorem adjacentCdfCouplingWeight_support
    {L R : Nat → Rat} {t u : Nat}
    (h : adjacentCdfCouplingWeight L R t u ≠ 0) :
    t = u ∨ t = u + 1 := by
  unfold adjacentCdfCouplingWeight at h
  by_cases htu : t = u
  · exact Or.inl htu
  · by_cases hsucc : t = u + 1
    · exact Or.inr hsucc
    · simp [htu, hsucc] at h

theorem adjacentCdfCouplingWeight_nonneg
    {L R : Nat → Rat}
    (hDiag : ∀ u : Nat, ratPrefixStrict R u ≤ ratPrefixInclusive L u)
    (hSub : ∀ u : Nat, ratPrefixInclusive L u ≤ ratPrefixInclusive R u)
    (t u : Nat) :
    0 ≤ adjacentCdfCouplingWeight L R t u := by
  unfold adjacentCdfCouplingWeight
  apply add_nonneg
  · by_cases htu : t = u
    · simp [htu, adjacentCdfDiagonalMass, sub_nonneg.mpr (hDiag u)]
    · simp [htu]
  · by_cases hsucc : t = u + 1
    · simp [hsucc, adjacentCdfSubdiagonalMass, sub_nonneg.mpr (hSub u)]
    · simp [hsucc]

theorem adjacentCdfCouplingWeight_nonneg_at
    {L R : Nat → Rat} {t u : Nat}
    (hDiag : ratPrefixStrict R u ≤ ratPrefixInclusive L u)
    (hSub : ratPrefixInclusive L u ≤ ratPrefixInclusive R u) :
    0 ≤ adjacentCdfCouplingWeight L R t u := by
  unfold adjacentCdfCouplingWeight
  apply add_nonneg
  · by_cases htu : t = u
    · simp [htu, adjacentCdfDiagonalMass, sub_nonneg.mpr hDiag]
    · simp [htu]
  · by_cases hsucc : t = u + 1
    · simp [hsucc, adjacentCdfSubdiagonalMass, sub_nonneg.mpr hSub]
    · simp [hsucc]

theorem adjacentCdfCouplingWeight_col_marginal
    {M : Nat} {L R : Nat → Rat} (u : Fin M) :
    (∑ t : Fin (M + 1), adjacentCdfCouplingWeight L R t.1 u.1) =
      R u.1 := by
  classical
  let tDiag : Fin (M + 1) :=
    ⟨u.1, Nat.lt_trans u.2 (Nat.lt_succ_self M)⟩
  let tSub : Fin (M + 1) := ⟨u.1 + 1, Nat.succ_lt_succ u.2⟩
  have hDiagSum :
      (∑ t : Fin (M + 1),
        (if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0)) =
        adjacentCdfDiagonalMass L R u.1 := by
    have hsingle :
        (∑ t : Fin (M + 1),
          (if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0)) =
          (if tDiag.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0) := by
      refine
        Finset.sum_eq_single
          (s := (Finset.univ : Finset (Fin (M + 1))))
          (f := fun t : Fin (M + 1) =>
            if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0)
          tDiag ?_ ?_
      · intro t _ ht
        have htval : t.1 ≠ u.1 := by
          intro hval
          apply ht
          exact Fin.ext hval
        simp [htval]
      · intro hnot
        exact (hnot (Finset.mem_univ tDiag)).elim
    simpa [tDiag] using hsingle
  have hSubSum :
      (∑ t : Fin (M + 1),
        (if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0)) =
        adjacentCdfSubdiagonalMass L R u.1 := by
    have hsingle :
        (∑ t : Fin (M + 1),
          (if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0)) =
          (if tSub.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0) := by
      refine
        Finset.sum_eq_single
          (s := (Finset.univ : Finset (Fin (M + 1))))
          (f := fun t : Fin (M + 1) =>
            if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0)
          tSub ?_ ?_
      · intro t _ ht
        have htval : t.1 ≠ u.1 + 1 := by
          intro hval
          apply ht
          exact Fin.ext hval
        simp [htval]
      · intro hnot
        exact (hnot (Finset.mem_univ tSub)).elim
    simpa [tSub] using hsingle
  calc
    (∑ t : Fin (M + 1), adjacentCdfCouplingWeight L R t.1 u.1)
        =
      (∑ t : Fin (M + 1),
        (if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0)) +
      (∑ t : Fin (M + 1),
        (if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0)) := by
        simp [adjacentCdfCouplingWeight, Finset.sum_add_distrib]
    _ = adjacentCdfDiagonalMass L R u.1 +
        adjacentCdfSubdiagonalMass L R u.1 := by
        rw [hDiagSum, hSubSum]
    _ = R u.1 := by
        unfold adjacentCdfDiagonalMass adjacentCdfSubdiagonalMass
        rw [ratPrefixInclusive_eq_strict_add R u.1]
        ring

theorem adjacentCdfCouplingWeight_row_marginal
    {M : Nat} (hM : 0 < M) {L R : Nat → Rat}
    (hTotal : ratPrefixInclusive L M = ratPrefixStrict R M)
    (t : Fin (M + 1)) :
    (∑ u : Fin M, adjacentCdfCouplingWeight L R t.1 u.1) =
      L t.1 := by
  classical
  have htLe : t.1 ≤ M := Nat.le_of_lt_succ t.2
  have hDiagSum :
      (∑ u : Fin M,
        (if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0)) =
        if t.1 < M then adjacentCdfDiagonalMass L R t.1 else 0 := by
    by_cases htlt : t.1 < M
    · let uDiag : Fin M := ⟨t.1, htlt⟩
      have hsingle :
          (∑ u : Fin M,
            (if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0)) =
            (if t.1 = uDiag.1 then adjacentCdfDiagonalMass L R uDiag.1 else 0) := by
        refine
          Finset.sum_eq_single
            (s := (Finset.univ : Finset (Fin M)))
            (f := fun u : Fin M =>
              if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0)
            uDiag ?_ ?_
        · intro u _ hu
          have hne : t.1 ≠ u.1 := by
            intro hEq
            apply hu
            exact Fin.ext hEq.symm
          simp [hne]
        · intro hnot
          exact (hnot (Finset.mem_univ uDiag)).elim
      simpa [htlt, uDiag] using hsingle
    · have hzero :
          ∀ u : Fin M,
            (if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0) = 0 := by
        intro u
        have hne : t.1 ≠ u.1 := by
          intro hEq
          have : t.1 < M := by
            rw [hEq]
            exact u.2
          exact htlt this
        simp [hne]
      have hsum :
          (∑ u : Fin M,
            (if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        exact hzero u
      simp [htlt, hsum]
  have hSubSum :
      (∑ u : Fin M,
        (if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0)) =
        if 0 < t.1 then adjacentCdfSubdiagonalMass L R (t.1 - 1) else 0 := by
    by_cases hpos : 0 < t.1
    · let uSub : Fin M := ⟨t.1 - 1, by omega⟩
      have hsingle :
          (∑ u : Fin M,
            (if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0)) =
            (if t.1 = uSub.1 + 1 then adjacentCdfSubdiagonalMass L R uSub.1 else 0) := by
        refine
          Finset.sum_eq_single
            (s := (Finset.univ : Finset (Fin M)))
            (f := fun u : Fin M =>
              if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0)
            uSub ?_ ?_
        · intro u _ hu
          have hne : t.1 ≠ u.1 + 1 := by
            intro hEq
            apply hu
            apply Fin.ext
            dsimp [uSub]
            omega
          simp [hne]
        · intro hnot
          exact (hnot (Finset.mem_univ uSub)).elim
      have hpred : t.1 - 1 + 1 = t.1 := by omega
      simpa [hpos, uSub, hpred] using hsingle
    · have hzero :
          ∀ u : Fin M,
            (if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0) = 0 := by
        intro u
        have hne : t.1 ≠ u.1 + 1 := by omega
        simp [hne]
      have hsum :
          (∑ u : Fin M,
            (if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        exact hzero u
      simp [hpos, hsum]
  calc
    (∑ u : Fin M, adjacentCdfCouplingWeight L R t.1 u.1)
        =
      (∑ u : Fin M,
        (if t.1 = u.1 then adjacentCdfDiagonalMass L R u.1 else 0)) +
      (∑ u : Fin M,
        (if t.1 = u.1 + 1 then adjacentCdfSubdiagonalMass L R u.1 else 0)) := by
        simp [adjacentCdfCouplingWeight, Finset.sum_add_distrib]
    _ = L t.1 := by
        by_cases htlt : t.1 < M
        · by_cases hpos : 0 < t.1
          · have hStrictR :
                ratPrefixStrict R t.1 = ratPrefixInclusive R (t.1 - 1) := by
              have h := ratPrefixStrict_succ_eq_inclusive R (t.1 - 1)
              simpa [show t.1 - 1 + 1 = t.1 by omega] using h
            have hStrictL :
                ratPrefixStrict L t.1 = ratPrefixInclusive L (t.1 - 1) := by
              have h := ratPrefixStrict_succ_eq_inclusive L (t.1 - 1)
              simpa [show t.1 - 1 + 1 = t.1 by omega] using h
            have hInclL :
                ratPrefixInclusive L t.1 =
                  ratPrefixStrict L t.1 + L t.1 :=
              ratPrefixInclusive_eq_strict_add L t.1
            rw [hDiagSum, hSubSum]
            simp [htlt, hpos, adjacentCdfDiagonalMass,
              adjacentCdfSubdiagonalMass]
            rw [hStrictR, hInclL, hStrictL]
            ring
          · have htzero : t.1 = 0 := by omega
            have hMne : M ≠ 0 := Nat.ne_of_gt hM
            rw [hDiagSum, hSubSum]
            simp [htzero, hMne, adjacentCdfDiagonalMass,
              ratPrefixInclusive_eq_strict_add]
        · have htEq : t.1 = M := by omega
          have hpos : 0 < t.1 := by omega
          have hStrictR :
              ratPrefixStrict R M = ratPrefixInclusive R (M - 1) := by
            have h := ratPrefixStrict_succ_eq_inclusive R (M - 1)
            simpa [show M - 1 + 1 = M by omega] using h
          have hStrictL :
              ratPrefixStrict L M = ratPrefixInclusive L (M - 1) := by
            have h := ratPrefixStrict_succ_eq_inclusive L (M - 1)
            simpa [show M - 1 + 1 = M by omega] using h
          have hInclL :
              ratPrefixInclusive L M = ratPrefixStrict L M + L M :=
            ratPrefixInclusive_eq_strict_add L M
          rw [hDiagSum, hSubSum]
          simp [htEq, hM, adjacentCdfSubdiagonalMass]
          have hEq :
              ratPrefixInclusive R (M - 1) =
                ratPrefixInclusive L (M - 1) + L M := by
            linarith
          rw [hEq]
          ring

/-- Finite CDF interlacing input for the canonical adjacent coupling between
a distribution on `{0,...,M}` and one on `{0,...,M-1}`.  The two inequalities
are exactly nonnegativity of the diagonal and subdiagonal masses; the total
identity is exactly the endpoint row marginal. -/
structure AdjacentCdfInterlacing
    (M : Nat) (L R : Nat → Rat) where
  diagonal_prefix :
    ∀ u : Fin M, ratPrefixStrict R u.1 ≤ ratPrefixInclusive L u.1
  subdiagonal_prefix :
    ∀ u : Fin M, ratPrefixInclusive L u.1 ≤ ratPrefixInclusive R u.1
  total :
    ratPrefixInclusive L M = ratPrefixStrict R M

theorem adjacentCdfCouplingWeight_nonneg_of_interlacing
    {M : Nat} {L R : Nat → Rat}
    (I : AdjacentCdfInterlacing M L R)
    (t : Fin (M + 1)) (u : Fin M) :
    0 ≤ adjacentCdfCouplingWeight L R t.1 u.1 :=
  adjacentCdfCouplingWeight_nonneg_at
    (I.diagonal_prefix u) (I.subdiagonal_prefix u)

/-- Adjacent-count version of the weighted fiber-coupling input.  Together
with the canonical-count reduction below, this is enough to prove the full
coordinate Lipschitz statement. -/
def LinearCountAdjacentFiberCouplings
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ a : Nat, ∀ (ha : a ≤ q), ∀ (ha1 : a + 1 ≤ q),
    Nonempty
      (LinearCountFiberCouplingData p q d next hnext i
        (countSimplex3WithCoord (N := q) i a ha)
        (countSimplex3WithCoord (N := q) i (a + 1) ha1))

/-- Adjacent-count version of the weighted fiber-coupling input for the
mixed-sign count chain. -/
def MixedCountAdjacentFiberCouplings
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) : Prop :=
  ∀ i : Fin 3, ∀ a : Nat, ∀ (ha : a ≤ q), ∀ (ha1 : a + 1 ≤ q),
    Nonempty
      (MixedCountFiberCouplingData p q δ next hnext i
        (countSimplex3WithCoord (N := q) i a ha)
        (countSimplex3WithCoord (N := q) i (a + 1) ha1))

/-- The one-dimensional arithmetic form of the adjacent completion coupling.
It couples only the completion count `t` for source count `a` to the completion
count `u` for source count `a+1`.  The support condition is exactly the
interlacing relation needed to move back to the three-row count geometry. -/
structure LinearAdjacentCompletionWeightCouplingData
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q) where
  weight :
    Fin (q - countCoord i (countSimplex3WithCoord (N := q) i a ha) + 1) →
      Fin (q - countCoord i
        (countSimplex3WithCoord (N := q) i (a + 1) ha1) + 1) → Rat
  weight_nonneg :
    ∀ t u, 0 ≤ weight t u
  left_marginal :
    ∀ t,
      (∑ u : Fin (q - countCoord i
          (countSimplex3WithCoord (N := q) i (a + 1) ha1) + 1),
        weight t u) =
        linearCompletionWeight p q d next i
          (countCoord i (countSimplex3WithCoord (N := q) i a ha)) t.1
  right_marginal :
    ∀ u,
      (∑ t : Fin (q - countCoord i
          (countSimplex3WithCoord (N := q) i a ha) + 1),
        weight t u) =
        linearCompletionWeight p q d next i
          (countCoord i
            (countSimplex3WithCoord (N := q) i (a + 1) ha1)) u.1
  support_adjacent :
    ∀ t u, weight t u ≠ 0 → t.1 = u.1 ∨ t.1 = u.1 + 1

def LinearCountAdjacentCompletionWeightCouplings
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) : Prop :=
  ∀ i : Fin 3, ∀ a : Nat, ∀ (ha : a ≤ q), ∀ (ha1 : a + 1 ≤ q),
    Nonempty
      (LinearAdjacentCompletionWeightCouplingData p q d next i ha ha1)

/-- The endpoint identity for adjacent completion distributions.  Both sides
are total masses: the source-`a` distribution has support size `q-a+1`, while
the source-`a+1` distribution has support size `q-a`. -/
theorem linearAdjacentCompletionWeight_prefix_total
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q) :
    ratPrefixInclusive
        (fun t => linearCompletionWeight p q d next i a t) (q - a) =
      ratPrefixStrict
        (fun u => linearCompletionWeight p q d next i (a + 1) u) (q - a) := by
  have hNLeft :
      linearCompletionNormalizer p q d next i a ≠ 0 :=
    ne_of_gt
      (linearCompletionNormalizer_pos_of_source_count_le
        (p := p) (q := q) (d := d) (next := next)
        (i := i) (s := a) hp (hnext i) ha)
  have hNRight :
      linearCompletionNormalizer p q d next i (a + 1) ≠ 0 :=
    ne_of_gt
      (linearCompletionNormalizer_pos_of_source_count_le
        (p := p) (q := q) (d := d) (next := next)
        (i := i) (s := a + 1) hp (hnext i) ha1)
  have hLeft :
      ratPrefixInclusive
          (fun t => linearCompletionWeight p q d next i a t) (q - a) = 1 := by
    simpa [ratPrefixInclusive] using
      (linearCompletionWeight_sum_eq_one_of_normalizer_ne_zero
        (p := p) (q := q) (d := d) (next := next)
        (i := i) (s := a) hNLeft)
  have hRight :
      ratPrefixStrict
          (fun u => linearCompletionWeight p q d next i (a + 1) u)
          (q - a) = 1 := by
    have hSize : q - (a + 1) + 1 = q - a := by omega
    simpa [ratPrefixStrict, hSize] using
      (linearCompletionWeight_sum_eq_one_of_normalizer_ne_zero
        (p := p) (q := q) (d := d) (next := next)
        (i := i) (s := a + 1) hNRight)
  rw [hLeft, hRight]

noncomputable def linearAdjacentCompletionWeightCouplingData_of_cdfInterlacing
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q)
    (I : AdjacentCdfInterlacing (q - a)
      (fun t => linearCompletionWeight p q d next i a t)
      (fun u => linearCompletionWeight p q d next i (a + 1) u)) :
    LinearAdjacentCompletionWeightCouplingData p q d next i ha ha1 where
  weight := fun t u =>
    adjacentCdfCouplingWeight
      (fun r => linearCompletionWeight p q d next i a r)
      (fun r => linearCompletionWeight p q d next i (a + 1) r)
      t.1 u.1
  weight_nonneg := by
    intro t u
    have huBound : u.1 < q - a := by
      have hu := u.2
      simp at hu
      omega
    let u' : Fin (q - a) := ⟨u.1, huBound⟩
    exact
      adjacentCdfCouplingWeight_nonneg_at
        (L := fun r => linearCompletionWeight p q d next i a r)
        (R := fun r => linearCompletionWeight p q d next i (a + 1) r)
        (t := t.1) (u := u.1)
        (I.diagonal_prefix u') (I.subdiagonal_prefix u')
  left_marginal := by
    intro t
    rcases t with ⟨t, ht⟩
    have hM : 0 < q - a := by omega
    have htBound : t < q - a + 1 := by
      simp at ht
      omega
    let t' : Fin (q - a + 1) := ⟨t, htBound⟩
    have h :=
      adjacentCdfCouplingWeight_row_marginal
        (M := q - a) hM
        (L := fun r => linearCompletionWeight p q d next i a r)
        (R := fun r => linearCompletionWeight p q d next i (a + 1) r)
        I.total t'
    have hRange := h
    rw [Fin.sum_univ_eq_sum_range
      (fun u : Nat =>
        adjacentCdfCouplingWeight
          (fun r => linearCompletionWeight p q d next i a r)
          (fun r => linearCompletionWeight p q d next i (a + 1) r)
          t u)] at hRange
    have hCountL :
        countCoord i (countSimplex3WithCoord (N := q) i a ha) = a := by
      simp
    rw [Fin.sum_univ_eq_sum_range
      (fun u : Nat =>
        adjacentCdfCouplingWeight
          (fun r => linearCompletionWeight p q d next i a r)
          (fun r => linearCompletionWeight p q d next i (a + 1) r)
          t u)]
    simpa [t', hCountL, countSimplex3WithCoord_coord,
      show q - (a + 1) + 1 = q - a by omega] using hRange
  right_marginal := by
    intro u
    rcases u with ⟨u, hu⟩
    have huBound : u < q - a := by
      simp at hu
      omega
    let u' : Fin (q - a) := ⟨u, huBound⟩
    have h :=
      adjacentCdfCouplingWeight_col_marginal
        (M := q - a)
        (L := fun r => linearCompletionWeight p q d next i a r)
        (R := fun r => linearCompletionWeight p q d next i (a + 1) r)
        u'
    have hRange := h
    rw [Fin.sum_univ_eq_sum_range
      (fun t : Nat =>
        adjacentCdfCouplingWeight
          (fun r => linearCompletionWeight p q d next i a r)
          (fun r => linearCompletionWeight p q d next i (a + 1) r)
          t u)] at hRange
    have hCountR :
        countCoord i (countSimplex3WithCoord (N := q) i (a + 1) ha1) =
          a + 1 := by
      simp
    rw [Fin.sum_univ_eq_sum_range
      (fun t : Nat =>
        adjacentCdfCouplingWeight
          (fun r => linearCompletionWeight p q d next i a r)
          (fun r => linearCompletionWeight p q d next i (a + 1) r)
          t u)]
    simpa [u', hCountR, countSimplex3WithCoord_coord] using hRange
  support_adjacent := by
    intro t u hweight
    exact adjacentCdfCouplingWeight_support hweight

def LinearAdjacentCompletionWeightCdfInterlacings
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) : Prop :=
  ∀ i : Fin 3, ∀ a : Nat, ∀ (_ha : a ≤ q), ∀ (_ha1 : a + 1 ≤ q),
    AdjacentCdfInterlacing (q - a)
      (fun t => linearCompletionWeight p q d next i a t)
      (fun u => linearCompletionWeight p q d next i (a + 1) u)

noncomputable def linearCountAdjacentCompletionWeightCouplings_of_cdfInterlacings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    (I : LinearAdjacentCompletionWeightCdfInterlacings p q d next) :
    LinearCountAdjacentCompletionWeightCouplings p q d next := by
  intro i a ha ha1
  exact
    ⟨linearAdjacentCompletionWeightCouplingData_of_cdfInterlacing
      (p := p) (q := q) (d := d) (next := next)
      i ha ha1 (I i a ha ha1)⟩

def LinearAdjacentCompletionWeightCdfInequalities
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) : Prop :=
  ∀ i : Fin 3, ∀ a : Nat, ∀ (_ha : a ≤ q), ∀ (_ha1 : a + 1 ≤ q),
    (∀ u : Fin (q - a),
      ratPrefixStrict
          (fun r => linearCompletionWeight p q d next i (a + 1) r) u.1 ≤
        ratPrefixInclusive
          (fun r => linearCompletionWeight p q d next i a r) u.1) ∧
    (∀ u : Fin (q - a),
      ratPrefixInclusive
          (fun r => linearCompletionWeight p q d next i a r) u.1 ≤
        ratPrefixInclusive
          (fun r => linearCompletionWeight p q d next i (a + 1) r) u.1)

/-- Pure hypergeometric adjacent-CDF interlacing.  This is the remaining
one-dimensional Section 5.2 scalar-count arithmetic after the linear three-row completion
weights have been rewritten by shifted Vandermonde. -/
def ShiftedHypergeomAdjacentCdfInequalities
    (B α β : Nat) : Prop :=
  (∀ u : Fin B,
    ratPrefixStrict
        (fun r => shiftedHypergeomCompletionWeight (B - 1) α β r) u.1 ≤
      ratPrefixInclusive
        (fun r => shiftedHypergeomCompletionWeight B α β r) u.1) ∧
  (∀ u : Fin B,
    ratPrefixInclusive
        (fun r => shiftedHypergeomCompletionWeight B α β r) u.1 ≤
      ratPrefixInclusive
        (fun r => shiftedHypergeomCompletionWeight (B - 1) α β r) u.1)

def LinearAdjacentCompletionWeightHypergeomCdfInequalities
    (q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) : Prop :=
  ∀ i : Fin 3, ∀ a : Nat, ∀ (_ha : a ≤ q), ∀ (_ha1 : a + 1 ≤ q),
    ShiftedHypergeomAdjacentCdfInequalities
      (q - a) (d (next i)) (d (otherRemainingRow i (next i)))

theorem shiftedHypergeomAdjacentCdfInequalities_zero
    (α β : Nat) :
    ShiftedHypergeomAdjacentCdfInequalities 0 α β := by
  constructor <;> intro u <;> exact Fin.elim0 u

theorem shiftedHypergeomAdjacentCdfInequalities_one
    (α β : Nat) :
    ShiftedHypergeomAdjacentCdfInequalities 1 α β := by
  constructor
  · intro u
    have hu : u = ⟨0, by omega⟩ := by
      ext
      omega
    subst u
    simpa [ratPrefixStrict, ratPrefixInclusive] using
      shiftedHypergeomCompletionWeight_nonneg 1 α β 0
  · intro u
    have hu : u = ⟨0, by omega⟩ := by
      ext
      omega
    subst u
    have hTotalOne :=
      shiftedHypergeomCompletionWeight_sum_eq_one 1 α β
    have hTotalZero :=
      shiftedHypergeomCompletionWeight_sum_eq_one 0 α β
    have hRight :
        shiftedHypergeomCompletionWeight 0 α β 0 = 1 := by
      simpa using hTotalZero
    have hSplit :
        shiftedHypergeomCompletionWeight 1 α β 0 +
          shiftedHypergeomCompletionWeight 1 α β 1 = 1 := by
      rw [Finset.sum_range_succ] at hTotalOne
      rw [Finset.sum_range_succ] at hTotalOne
      simpa [add_comm, add_left_comm, add_assoc] using hTotalOne
    have hLastNonneg :
        0 ≤ shiftedHypergeomCompletionWeight 1 α β 1 :=
      shiftedHypergeomCompletionWeight_nonneg 1 α β 1
    have hFirstLe :
        shiftedHypergeomCompletionWeight 1 α β 0 ≤ 1 := by
      linarith
    simpa [ratPrefixInclusive, hRight] using hFirstLe

theorem shiftedHypergeomAdjacentCdfInequalities_all
    (B α β : Nat) :
    ShiftedHypergeomAdjacentCdfInequalities B α β := by
  by_cases hBzero : B = 0
  · subst B
    exact shiftedHypergeomAdjacentCdfInequalities_zero α β
  have hB : 0 < B := Nat.pos_of_ne_zero hBzero
  constructor
  · intro u
    let old : Nat → Rat :=
      fun r => shiftedHypergeomCompletionWeight (B - 1) α β r
    let new : Nat → Rat :=
      fun r => shiftedHypergeomCompletionWeight B α β r
    let shiftedOld : Nat → Rat :=
      fun r => if r = 0 then 0 else old (r - 1)
    have hk : u.1 ≤ B := Nat.le_of_lt u.2
    have hShiftTotal :
        (∑ i ∈ Finset.range (B + 1), shiftedOld i) = 1 := by
      have hReindex := ratPrefixStrict_eq_shifted_inclusive old B
      have hOld :
          ratPrefixStrict old B = 1 := by
        have hsum :=
          shiftedHypergeomCompletionWeight_sum_eq_one (B - 1) α β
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
        shiftedHypergeomCompletionWeight_sum_eq_one B α β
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
      have hiLeU : i ≤ u.1 := by omega
      have huLtB : u.1 < B := u.2
      have huLtJ : u.1 < j := by omega
      have hij : i ≤ j := by omega
      have hjLeB : j ≤ B := by omega
      by_cases hi0 : i = 0
      · have hj0 : j ≠ 0 := by omega
        have hShiftNonneg : 0 ≤ shiftedOld j := by
          simp [shiftedOld, old, hj0,
            shiftedHypergeomCompletionWeight_nonneg]
        have hNewNonneg : 0 ≤ new i := by
          simp [new, shiftedHypergeomCompletionWeight_nonneg]
        have hNonneg : 0 ≤ shiftedOld j * new i :=
          mul_nonneg hShiftNonneg hNewNonneg
        simpa [shiftedOld, hi0] using hNonneg
      · have hRat :=
          shiftedHypergeomCompletionWeight_shifted_pred_cross_le
            (B := B) (α := α) (β := β) (i := i) (j := j)
            hB (by omega) hij hjLeB
        have hj0 : j ≠ 0 := by omega
        simpa [shiftedOld, old, new, hi0, hj0] using hRat
    have hPrefix :=
      rat_prefix_le_of_cross_range shiftedOld new
        (n := B) (k := u.1) hk hTotal hTotalPos hCross
    change ratPrefixStrict old u.1 ≤ ratPrefixInclusive new u.1
    rw [ratPrefixStrict_eq_shifted_inclusive old u.1]
    simpa [shiftedOld, ratPrefixInclusive] using hPrefix
  · intro u
    let old : Nat → Rat :=
      fun r => shiftedHypergeomCompletionWeight (B - 1) α β r
    let new : Nat → Rat :=
      fun r => shiftedHypergeomCompletionWeight B α β r
    have hk : u.1 ≤ B := Nat.le_of_lt u.2
    have hNewTotal :
        (∑ i ∈ Finset.range (B + 1), new i) = 1 := by
      simpa [new] using
        shiftedHypergeomCompletionWeight_sum_eq_one B α β
    have hOldTotal :
        (∑ i ∈ Finset.range (B + 1), old i) = 1 := by
      simpa [old] using
        shiftedHypergeomCompletionWeight_pred_level_sum_range_succ_eq_one
          (B := B) (α := α) (β := β) hB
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
      have hiLeU : i ≤ u.1 := by omega
      have huLtB : u.1 < B := u.2
      have huLtJ : u.1 < j := by omega
      have hij : i ≤ j := by omega
      have hjLeB : j ≤ B := by omega
      have hiLtB : i < B := by omega
      simpa [old, new] using
        shiftedHypergeomCompletionWeight_level_pred_cross_le
          (B := B) (α := α) (β := β) (i := i) (j := j)
          hB hiLtB hij hjLeB
    have hPrefix :=
      rat_prefix_le_of_cross_range new old
        (n := B) (k := u.1) hk hTotal hTotalPos hCross
    change ratPrefixInclusive new u.1 ≤ ratPrefixInclusive old u.1
    simpa [ratPrefixInclusive] using hPrefix

theorem linearAdjacentCompletionWeightHypergeomCdfInequalities_of_shifted
    {q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    (H :
      ∀ B α β : Nat, ShiftedHypergeomAdjacentCdfInequalities B α β) :
    LinearAdjacentCompletionWeightHypergeomCdfInequalities q d next := by
  intro i a _ha _ha1
  exact H (q - a) (d (next i)) (d (otherRemainingRow i (next i)))

theorem linearAdjacentCompletionWeightCdfInequalities_of_hypergeom
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (H :
      LinearAdjacentCompletionWeightHypergeomCdfInequalities q d next) :
    LinearAdjacentCompletionWeightCdfInequalities p q d next := by
  intro i a ha ha1
  let α : Nat := d (next i)
  let β : Nat := d (otherRemainingRow i (next i))
  have hLeftFun :
      (fun r => linearCompletionWeight p q d next i a r) =
        fun r => shiftedHypergeomCompletionWeight (q - a) α β r := by
    funext r
    simpa [α, β] using
      (linearCompletionWeight_eq_shiftedVandermonde
        (p := p) (q := q) (d := d) (next := next)
        (i := i) (s := a) (t := r) hp (hnext i) ha)
  have hRightFun :
      (fun r => linearCompletionWeight p q d next i (a + 1) r) =
        fun r => shiftedHypergeomCompletionWeight (q - a - 1) α β r := by
    funext r
    have hB : q - (a + 1) = q - a - 1 := by omega
    rw [linearCompletionWeight_eq_shiftedVandermonde
        (p := p) (q := q) (d := d) (next := next)
        (i := i) (s := a + 1) (t := r) hp (hnext i) ha1]
    simp [α, β, hB]
  rcases H i a ha ha1 with ⟨hStrict, hIncl⟩
  constructor
  · intro u
    simpa [hLeftFun, hRightFun] using hStrict u
  · intro u
    simpa [hLeftFun, hRightFun] using hIncl u

noncomputable def linearAdjacentCompletionWeightCdfInterlacings_of_inequalities
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (H : LinearAdjacentCompletionWeightCdfInequalities p q d next) :
    LinearAdjacentCompletionWeightCdfInterlacings p q d next := by
  intro i a ha ha1
  refine
    { diagonal_prefix := ?_
      subdiagonal_prefix := ?_
      total := ?_ }
  · exact (H i a ha ha1).1
  · exact (H i a ha ha1).2
  · exact linearAdjacentCompletionWeight_prefix_total
      (p := p) (q := q) (d := d) (next := next)
      hp hnext i ha ha1

noncomputable def linearCountAdjacentCompletionWeightCouplings_of_cdfInequalities
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (H : LinearAdjacentCompletionWeightCdfInequalities p q d next) :
    LinearCountAdjacentCompletionWeightCouplings p q d next :=
  linearCountAdjacentCompletionWeightCouplings_of_cdfInterlacings
    (p := p) (q := q) (d := d) (next := next)
    (linearAdjacentCompletionWeightCdfInterlacings_of_inequalities
      (p := p) (q := q) (d := d) (next := next) hp hnext H)

noncomputable def linearCountAdjacentCompletionWeightCouplings_of_hypergeomCdfInequalities
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (H : LinearAdjacentCompletionWeightHypergeomCdfInequalities q d next) :
    LinearCountAdjacentCompletionWeightCouplings p q d next :=
  linearCountAdjacentCompletionWeightCouplings_of_cdfInequalities
    (p := p) (q := q) (d := d) (next := next) hp hnext
    (linearAdjacentCompletionWeightCdfInequalities_of_hypergeom
      (p := p) (q := q) (d := d) (next := next) hp hnext H)

/-- Closed adjacent completion-weight coupling package from the proved
shifted-hypergeometric CDF interlacing theorem.  This is the direct
Lemma 6.1-style entry point for the one-dimensional coupling construction. -/
noncomputable def linearCountAdjacentCompletionWeightCouplings_of_shiftedHypergeomCdfInequalities_all
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    LinearCountAdjacentCompletionWeightCouplings p q d next :=
  linearCountAdjacentCompletionWeightCouplings_of_hypergeomCdfInequalities
    (p := p) (q := q) (d := d) (next := next) hp hnext
    (linearAdjacentCompletionWeightHypergeomCdfInequalities_of_shifted
      (q := q) (d := d) (next := next)
      shiftedHypergeomAdjacentCdfInequalities_all)

noncomputable def linearCountAdjacentFiberCouplingData_of_completionWeightCoupling
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q)
    (C : LinearAdjacentCompletionWeightCouplingData p q d next i ha ha1) :
    LinearCountFiberCouplingData p q d next hnext i
      (countSimplex3WithCoord (N := q) i a ha)
      (countSimplex3WithCoord (N := q) i (a + 1) ha1) where
  weight := C.weight
  weight_nonneg := C.weight_nonneg
  left_marginal := by
    intro t
    exact C.left_marginal t
  right_marginal := by
    intro u
    exact C.right_marginal u
  support_distance := by
    intro t u hweight
    have ht : t.1 ≤ q - a := by
      have ht' : t.1 ≤
          q - countCoord i (countSimplex3WithCoord (N := q) i a ha) :=
        Nat.le_of_lt_succ t.2
      simpa using ht'
    have hu : u.1 ≤ q - (a + 1) := by
      have hu' : u.1 ≤
          q - countCoord i
            (countSimplex3WithCoord (N := q) i (a + 1) ha1) :=
        Nat.le_of_lt_succ u.2
      simpa using hu'
    have hdist :
        countGraphDistance
            (countSimplex3WithFrozenTarget
              (N := q) i (next i) a t.1 ha (hnext i) ht)
            (countSimplex3WithFrozenTarget
              (N := q) i (next i) (a + 1) u.1 ha1 (hnext i) hu) ≤
          1 :=
      countGraphDistance_adjacent_frozenTarget_le_one
        (N := q) (i := i) (target := next i)
        ha ha1 (hnext i) ht hu (C.support_adjacent t u hweight)
    have hDeltaNat : natAbsDiff a (a + 1) = 1 := by
      simp [natAbsDiff]
    simpa [linearCountFiberState, hDeltaNat] using hdist

theorem linearCountAdjacentFiberCouplings_of_completionWeightCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hWeight : LinearCountAdjacentCompletionWeightCouplings p q d next) :
    LinearCountAdjacentFiberCouplings p q d next hnext := by
  intro i a ha ha1
  rcases hWeight i a ha ha1 with ⟨C⟩
  exact ⟨linearCountAdjacentFiberCouplingData_of_completionWeightCoupling
    (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
    i ha ha1 C⟩

noncomputable def mixedCountAdjacentFiberCouplingData_of_completionWeightCoupling
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q)
    (C : MixedAdjacentCompletionWeightCouplingData p q δ next i ha ha1) :
    MixedCountFiberCouplingData p q δ next hnext i
      (countSimplex3WithCoord (N := q) i a ha)
      (countSimplex3WithCoord (N := q) i (a + 1) ha1) where
  weight := C.weight
  weight_nonneg := C.weight_nonneg
  left_marginal := by
    intro t
    exact C.left_marginal t
  right_marginal := by
    intro u
    exact C.right_marginal u
  support_distance := by
    intro t u hweight
    have ht : t.1 ≤ q - a := by
      have ht' : t.1 ≤
          q - countCoord i (countSimplex3WithCoord (N := q) i a ha) :=
        Nat.le_of_lt_succ t.2
      simpa using ht'
    have hu : u.1 ≤ q - (a + 1) := by
      have hu' : u.1 ≤
          q - countCoord i
            (countSimplex3WithCoord (N := q) i (a + 1) ha1) :=
        Nat.le_of_lt_succ u.2
      simpa using hu'
    have hdist :
        countGraphDistance
            (countSimplex3WithFrozenTarget
              (N := q) i (next i) a t.1 ha (hnext i) ht)
            (countSimplex3WithFrozenTarget
              (N := q) i (next i) (a + 1) u.1 ha1 (hnext i) hu) ≤
          1 :=
      countGraphDistance_adjacent_frozenTarget_le_one
        (N := q) (i := i) (target := next i)
        ha ha1 (hnext i) ht hu (C.support_adjacent t u hweight)
    have hDeltaNat : natAbsDiff a (a + 1) = 1 := by
      simp [natAbsDiff]
    simpa [linearCountFiberState, hDeltaNat] using hdist

theorem mixedCountAdjacentFiberCouplings_of_completionWeightCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hWeight : MixedAdjacentCompletionWeightCouplings p q δ next) :
    MixedCountAdjacentFiberCouplings p q δ next hnext := by
  intro i a ha ha1
  rcases hWeight i a ha ha1 with ⟨C⟩
  exact ⟨mixedCountAdjacentFiberCouplingData_of_completionWeightCoupling
    (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
    i ha ha1 C⟩

/-- Closed adjacent fiber-coupling package from the proved shifted-
hypergeometric CDF interlacing theorem.  This removes the apparent coupling
existence input from the Section 5.2 scalar-count count-chain route. -/
theorem linearCountAdjacentFiberCouplings_of_shiftedHypergeomCdfInequalities_all
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d) :
    LinearCountAdjacentFiberCouplings p q d next hnext :=
  linearCountAdjacentFiberCouplings_of_completionWeightCouplings
    (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
    (linearCountAdjacentCompletionWeightCouplings_of_shiftedHypergeomCdfInequalities_all
      (p := p) (q := q) (d := d) (next := next) hp hnext)

theorem linearCountConditionalProjectionReal_adjacentCoordLipschitz_of_coupling
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q)
    (C : LinearCountFiberCouplingData p q d next hnext i
      (countSimplex3WithCoord (N := q) i a ha)
      (countSimplex3WithCoord (N := q) i (a + 1) ha1))
    (F : CountSimplex3 q → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (countGraphDistance (N := q)) L F) :
    |linearCountConditionalProjectionReal p q d next hnext i F
        (countSimplex3WithCoord (N := q) i a ha) -
      linearCountConditionalProjectionReal p q d next hnext i F
        (countSimplex3WithCoord (N := q) i (a + 1) ha1)| ≤ L := by
  have h :=
    linearCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp C F L hL hF
  have hDeltaNat :
      natAbsDiff a (a + 1) = 1 := by
    simp [natAbsDiff]
  simpa [hDeltaNat] using h

theorem linearCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hAdj : LinearCountAdjacentFiberCouplings p q d next hnext)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (countGraphDistance (N := q)) L F) :
    ∀ (r a : Nat) (har : a + r ≤ q),
      |linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
          ((Nat.le_add_right a r).trans har) -
        linearCountConditionalProjectionRealAtCoord p q d next hnext i F
          (a + r) har| ≤
        L * (r : ℝ)
  | 0, a, har => by
      simp
  | r + 1, a, har => by
      have harMid : a + r ≤ q := by omega
      have harStep : (a + r) + 1 ≤ q := by omega
      have hIH :=
        linearCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
          (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
          hp hAdj i F L hL hF r a harMid
      rcases hAdj i (a + r) harMid harStep with ⟨C⟩
      have hStep :
          |linearCountConditionalProjectionRealAtCoord p q d next hnext i F
              (a + r) harMid -
            linearCountConditionalProjectionRealAtCoord p q d next hnext i F
              ((a + r) + 1) harStep| ≤
            L := by
        simpa [linearCountConditionalProjectionRealAtCoord] using
          linearCountConditionalProjectionReal_adjacentCoordLipschitz_of_coupling
            (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
            hp i harMid harStep C F L hL hF
      have hEnd :
          linearCountConditionalProjectionRealAtCoord p q d next hnext i F
              (a + (r + 1)) har =
            linearCountConditionalProjectionRealAtCoord p q d next hnext i F
              ((a + r) + 1) harStep := by
        apply linearCountConditionalProjectionRealAtCoord_congr_proof
      have hTri :
          |linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
              ((Nat.le_add_right a (r + 1)).trans har) -
            linearCountConditionalProjectionRealAtCoord p q d next hnext i F
              (a + (r + 1)) har| ≤
            |linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
                ((Nat.le_add_right a r).trans harMid) -
              linearCountConditionalProjectionRealAtCoord p q d next hnext i F
                (a + r) harMid| +
            |linearCountConditionalProjectionRealAtCoord p q d next hnext i F
                (a + r) harMid -
              linearCountConditionalProjectionRealAtCoord p q d next hnext i F
                ((a + r) + 1) harStep| := by
        rw [hEnd]
        have hStart :
            linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
                ((Nat.le_add_right a (r + 1)).trans har) =
              linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
                ((Nat.le_add_right a r).trans harMid) :=
          linearCountConditionalProjectionRealAtCoord_congr_proof
            p q d next hnext i F _ _
        rw [hStart]
        have hdecomp :
            linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
                ((Nat.le_add_right a r).trans harMid) -
              linearCountConditionalProjectionRealAtCoord p q d next hnext i F
                ((a + r) + 1) harStep =
              (linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
                  ((Nat.le_add_right a r).trans harMid) -
                linearCountConditionalProjectionRealAtCoord p q d next hnext i F
                  (a + r) harMid) +
              (linearCountConditionalProjectionRealAtCoord p q d next hnext i F
                  (a + r) harMid -
                linearCountConditionalProjectionRealAtCoord p q d next hnext i F
                  ((a + r) + 1) harStep) := by
          ring
        rw [hdecomp]
        exact abs_add_le _ _
      calc
        |linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
            ((Nat.le_add_right a (r + 1)).trans har) -
          linearCountConditionalProjectionRealAtCoord p q d next hnext i F
            (a + (r + 1)) har|
            ≤
          |linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
              ((Nat.le_add_right a r).trans harMid) -
            linearCountConditionalProjectionRealAtCoord p q d next hnext i F
              (a + r) harMid| +
          |linearCountConditionalProjectionRealAtCoord p q d next hnext i F
              (a + r) harMid -
            linearCountConditionalProjectionRealAtCoord p q d next hnext i F
              ((a + r) + 1) harStep| := hTri
        _ ≤ L * (r : ℝ) + L := add_le_add hIH hStep
        _ = L * ((r + 1 : Nat) : ℝ) := by
          norm_num
          ring

theorem linearCountConditionalProjectionRealAtCoord_lipschitz_of_adjacentCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hAdj : LinearCountAdjacentFiberCouplings p q d next hnext)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (countGraphDistance (N := q)) L F)
    {a b : Nat} (ha : a ≤ q) (hb : b ≤ q) :
    |linearCountConditionalProjectionRealAtCoord p q d next hnext i F a ha -
      linearCountConditionalProjectionRealAtCoord p q d next hnext i F b hb| ≤
      L * (natAbsDiff a b : ℝ) := by
  by_cases hab : a ≤ b
  · have har : a + (b - a) ≤ q := by omega
    have hfwd :=
      linearCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
        hp hAdj i F L hL hF (b - a) a har
    have hStart :
        linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) =
          linearCountConditionalProjectionRealAtCoord p q d next hnext i F a ha :=
      linearCountConditionalProjectionRealAtCoord_congr_proof
        p q d next hnext i F _ _
    have hEnd :
        linearCountConditionalProjectionRealAtCoord p q d next hnext i F
            (a + (b - a)) har =
          linearCountConditionalProjectionRealAtCoord p q d next hnext i F b hb := by
      unfold linearCountConditionalProjectionRealAtCoord
      apply linearCountConditionalProjectionReal_eq_of_countCoord_eq
      simp
      omega
    calc
      |linearCountConditionalProjectionRealAtCoord p q d next hnext i F a ha -
        linearCountConditionalProjectionRealAtCoord p q d next hnext i F b hb|
          =
        |linearCountConditionalProjectionRealAtCoord p q d next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) -
          linearCountConditionalProjectionRealAtCoord p q d next hnext i F
            (a + (b - a)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((b - a : Nat) : ℝ) := hfwd
      _ = L * (natAbsDiff a b : ℝ) := by
          simp [natAbsDiff, hab]
  · have hba : b ≤ a := by omega
    have har : b + (a - b) ≤ q := by omega
    have hfwd :=
      linearCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
        hp hAdj i F L hL hF (a - b) b har
    have hStart :
        linearCountConditionalProjectionRealAtCoord p q d next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) =
          linearCountConditionalProjectionRealAtCoord p q d next hnext i F b hb :=
      linearCountConditionalProjectionRealAtCoord_congr_proof
        p q d next hnext i F _ _
    have hEnd :
        linearCountConditionalProjectionRealAtCoord p q d next hnext i F
            (b + (a - b)) har =
          linearCountConditionalProjectionRealAtCoord p q d next hnext i F a ha := by
      unfold linearCountConditionalProjectionRealAtCoord
      apply linearCountConditionalProjectionReal_eq_of_countCoord_eq
      simp
      omega
    calc
      |linearCountConditionalProjectionRealAtCoord p q d next hnext i F a ha -
        linearCountConditionalProjectionRealAtCoord p q d next hnext i F b hb|
          =
        |linearCountConditionalProjectionRealAtCoord p q d next hnext i F b hb -
          linearCountConditionalProjectionRealAtCoord p q d next hnext i F a ha| := by
          rw [abs_sub_comm]
      _ =
        |linearCountConditionalProjectionRealAtCoord p q d next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) -
          linearCountConditionalProjectionRealAtCoord p q d next hnext i F
            (b + (a - b)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((a - b : Nat) : ℝ) := hfwd
      _ = L * (natAbsDiff a b : ℝ) := by
          simp [natAbsDiff, hab]

theorem linearCountConditionalProjectionReal_coordLipschitz_of_adjacentFiberCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hAdj : LinearCountAdjacentFiberCouplings p q d next hnext) :
    LinearCountConditionalProjectionCoordLipschitzReal p q d next hnext := by
  intro i F L hL hF x y
  rw [linearCountConditionalProjectionReal_eq_canonical
      (p := p) (q := q) (d := d) (next := next) hnext i F x,
    linearCountConditionalProjectionReal_eq_canonical
      (p := p) (q := q) (d := d) (next := next) hnext i F y]
  exact
    linearCountConditionalProjectionRealAtCoord_lipschitz_of_adjacentCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp hAdj i F L hL hF
      (countCoord_le_total i x) (countCoord_le_total i y)

theorem linearCountHeatBathContractsReal_of_adjacentFiberCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hAdj : LinearCountAdjacentFiberCouplings p q d next hnext) :
    LinearCountHeatBathContractsReal p q d next hnext ((2 : ℝ) / 3) :=
  linearCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    (linearCountConditionalProjectionReal_coordLipschitz_of_adjacentFiberCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp hAdj)

theorem linearCountHeatBathContractsReal_of_adjacentCompletionWeightCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hWeight : LinearCountAdjacentCompletionWeightCouplings p q d next) :
    LinearCountHeatBathContractsReal p q d next hnext ((2 : ℝ) / 3) :=
  linearCountHeatBathContractsReal_of_adjacentFiberCouplings
    (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
    hp
    (linearCountAdjacentFiberCouplings_of_completionWeightCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hWeight)

theorem mixedCountConditionalProjectionReal_adjacentCoordLipschitz_of_coupling
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q)
    (C : MixedCountFiberCouplingData p q δ next hnext i
      (countSimplex3WithCoord (N := q) i a ha)
      (countSimplex3WithCoord (N := q) i (a + 1) ha1))
    (F : CountSimplex3 q → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (countGraphDistance (N := q)) L F) :
    |mixedCountConditionalProjectionReal p q δ next hnext i F
        (countSimplex3WithCoord (N := q) i a ha) -
      mixedCountConditionalProjectionReal p q δ next hnext i F
        (countSimplex3WithCoord (N := q) i (a + 1) ha1)| ≤ L := by
  have h :=
    mixedCountConditionalProjectionReal_coordLipschitz_of_fiberCoupling
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      C F L hL hF
  have hDeltaNat :
      natAbsDiff a (a + 1) = 1 := by
    simp [natAbsDiff]
  simpa [hDeltaNat] using h

theorem mixedCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedCountAdjacentFiberCouplings p q δ next hnext)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (countGraphDistance (N := q)) L F) :
    ∀ (r a : Nat) (har : a + r ≤ q),
      |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
          ((Nat.le_add_right a r).trans har) -
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
          (a + r) har| ≤
        L * (r : ℝ)
  | 0, a, har => by
      simp
  | r + 1, a, har => by
      have harMid : a + r ≤ q := by omega
      have harStep : (a + r) + 1 ≤ q := by omega
      have hIH :=
        mixedCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
          (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
          hAdj i F L hL hF r a harMid
      rcases hAdj i (a + r) harMid harStep with ⟨C⟩
      have hStep :
          |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
              (a + r) harMid -
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
              ((a + r) + 1) harStep| ≤
            L := by
        simpa [mixedCountConditionalProjectionRealAtCoord] using
          mixedCountConditionalProjectionReal_adjacentCoordLipschitz_of_coupling
            (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
            i harMid harStep C F L hL hF
      have hEnd :
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
              (a + (r + 1)) har =
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
              ((a + r) + 1) harStep := by
        apply mixedCountConditionalProjectionRealAtCoord_congr_proof
      have hTri :
          |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
              ((Nat.le_add_right a (r + 1)).trans har) -
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
              (a + (r + 1)) har| ≤
            |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
                ((Nat.le_add_right a r).trans harMid) -
              mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
                (a + r) harMid| +
            |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
                (a + r) harMid -
              mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
                ((a + r) + 1) harStep| := by
        rw [hEnd]
        have hStart :
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
                ((Nat.le_add_right a (r + 1)).trans har) =
              mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
                ((Nat.le_add_right a r).trans harMid) :=
          mixedCountConditionalProjectionRealAtCoord_congr_proof
            p q δ next hnext i F _ _
        rw [hStart]
        have hdecomp :
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
                ((Nat.le_add_right a r).trans harMid) -
              mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
                ((a + r) + 1) harStep =
              (mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
                  ((Nat.le_add_right a r).trans harMid) -
                mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
                  (a + r) harMid) +
              (mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
                  (a + r) harMid -
                mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
                  ((a + r) + 1) harStep) := by
          ring
        rw [hdecomp]
        exact abs_add_le _ _
      calc
        |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
            ((Nat.le_add_right a (r + 1)).trans har) -
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
            (a + (r + 1)) har|
            ≤
          |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
              ((Nat.le_add_right a r).trans harMid) -
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
              (a + r) harMid| +
          |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
              (a + r) harMid -
            mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
              ((a + r) + 1) harStep| := hTri
        _ ≤ L * (r : ℝ) + L := add_le_add hIH hStep
        _ = L * ((r + 1 : Nat) : ℝ) := by
          norm_num
          ring

theorem mixedCountConditionalProjectionRealAtCoord_lipschitz_of_adjacentCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedCountAdjacentFiberCouplings p q δ next hnext)
    (i : Fin 3) (F : CountSimplex3 q → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hF : LipschitzWithReal (countGraphDistance (N := q)) L F)
    {a b : Nat} (ha : a ≤ q) (hb : b ≤ q) :
    |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a ha -
      mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F b hb| ≤
      L * (natAbsDiff a b : ℝ) := by
  by_cases hab : a ≤ b
  · have har : a + (b - a) ≤ q := by omega
    have hfwd :=
      mixedCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
        hAdj i F L hL hF (b - a) a har
    have hStart :
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) =
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a ha :=
      mixedCountConditionalProjectionRealAtCoord_congr_proof
        p q δ next hnext i F _ _
    have hEnd :
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
            (a + (b - a)) har =
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F b hb := by
      unfold mixedCountConditionalProjectionRealAtCoord
      apply mixedCountConditionalProjectionReal_eq_of_countCoord_eq
      simp
      omega
    calc
      |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a ha -
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F b hb|
          =
        |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) -
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
            (a + (b - a)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((b - a : Nat) : ℝ) := hfwd
      _ = L * (natAbsDiff a b : ℝ) := by
          simp [natAbsDiff, hab]
  · have hba : b ≤ a := by omega
    have har : b + (a - b) ≤ q := by omega
    have hfwd :=
      mixedCountConditionalProjectionRealAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
        hAdj i F L hL hF (a - b) b har
    have hStart :
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) =
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F b hb :=
      mixedCountConditionalProjectionRealAtCoord_congr_proof
        p q δ next hnext i F _ _
    have hEnd :
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
            (b + (a - b)) har =
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a ha := by
      unfold mixedCountConditionalProjectionRealAtCoord
      apply mixedCountConditionalProjectionReal_eq_of_countCoord_eq
      simp
      omega
    calc
      |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a ha -
        mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F b hb|
          =
        |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F b hb -
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F a ha| := by
          rw [abs_sub_comm]
      _ =
        |mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) -
          mixedCountConditionalProjectionRealAtCoord p q δ next hnext i F
            (b + (a - b)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((a - b : Nat) : ℝ) := hfwd
      _ = L * (natAbsDiff a b : ℝ) := by
          simp [natAbsDiff, hab]

theorem mixedCountConditionalProjectionReal_coordLipschitz_of_adjacentFiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedCountAdjacentFiberCouplings p q δ next hnext) :
    MixedCountConditionalProjectionCoordLipschitzReal p q δ next hnext := by
  intro i F L hL hF x y
  rw [mixedCountConditionalProjectionReal_eq_canonical
      (p := p) (q := q) (δ := δ) (next := next) hnext i F x,
    mixedCountConditionalProjectionReal_eq_canonical
      (p := p) (q := q) (δ := δ) (next := next) hnext i F y]
  exact
    mixedCountConditionalProjectionRealAtCoord_lipschitz_of_adjacentCouplings
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      hAdj i F L hL hF
      (countCoord_le_total i x) (countCoord_le_total i y)

theorem mixedCountHeatBathContractsReal_of_adjacentFiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedCountAdjacentFiberCouplings p q δ next hnext) :
    MixedCountHeatBathContractsReal p q δ next hnext ((2 : ℝ) / 3) :=
  mixedCountHeatBathContractsReal_of_conditionalProjection_coordLipschitzReal
    (mixedCountConditionalProjectionReal_coordLipschitz_of_adjacentFiberCouplings
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      hAdj)

theorem mixedCountHeatBathContractsReal_of_adjacentCompletionWeightCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hWeight : MixedAdjacentCompletionWeightCouplings p q δ next) :
    MixedCountHeatBathContractsReal p q δ next hnext ((2 : ℝ) / 3) :=
  mixedCountHeatBathContractsReal_of_adjacentFiberCouplings
    (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
    (mixedCountAdjacentFiberCouplings_of_completionWeightCouplings
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      hWeight)

theorem linearCountConditionalProjection_adjacentCoordLipschitz_of_coupling
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q)
    (C : LinearCountFiberCouplingData p q d next hnext i
      (countSimplex3WithCoord (N := q) i a ha)
      (countSimplex3WithCoord (N := q) i (a + 1) ha1))
    (F : CountSimplex3 q → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hF : LipschitzWith (countGraphDistance (N := q)) L F) :
    |linearCountConditionalProjection p q d next hnext i F
        (countSimplex3WithCoord (N := q) i a ha) -
      linearCountConditionalProjection p q d next hnext i F
        (countSimplex3WithCoord (N := q) i (a + 1) ha1)| ≤ L := by
  have h :=
    linearCountConditionalProjection_coordLipschitz_of_fiberCoupling
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp C F L hL hF
  have hDeltaNat :
      natAbsDiff a (a + 1) = 1 := by
    simp [natAbsDiff]
  simpa [hDeltaNat] using h

theorem linearCountConditionalProjectionAtCoord_forwardLipschitz_of_adjacentCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hAdj : LinearCountAdjacentFiberCouplings p q d next hnext)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hF : LipschitzWith (countGraphDistance (N := q)) L F) :
    ∀ (r a : Nat) (har : a + r ≤ q),
      |linearCountConditionalProjectionAtCoord p q d next hnext i F a
          ((Nat.le_add_right a r).trans har) -
        linearCountConditionalProjectionAtCoord p q d next hnext i F (a + r)
          har| ≤
        L * (r : Rat)
  | 0, a, har => by
      simp
  | r + 1, a, har => by
      have harMid : a + r ≤ q := by omega
      have harStep : (a + r) + 1 ≤ q := by omega
      have hIH :=
        linearCountConditionalProjectionAtCoord_forwardLipschitz_of_adjacentCouplings
          (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
          hp hAdj i F L hL hF r a harMid
      rcases hAdj i (a + r) harMid harStep with ⟨C⟩
      have hStep :
          |linearCountConditionalProjectionAtCoord p q d next hnext i F
              (a + r) harMid -
            linearCountConditionalProjectionAtCoord p q d next hnext i F
              ((a + r) + 1) harStep| ≤
            L := by
        simpa [linearCountConditionalProjectionAtCoord] using
          linearCountConditionalProjection_adjacentCoordLipschitz_of_coupling
            (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
            hp i harMid harStep C F L hL hF
      have hEnd :
          linearCountConditionalProjectionAtCoord p q d next hnext i F
              (a + (r + 1)) har =
            linearCountConditionalProjectionAtCoord p q d next hnext i F
              ((a + r) + 1) harStep := by
        apply linearCountConditionalProjectionAtCoord_congr_proof
      have hTri :
          |linearCountConditionalProjectionAtCoord p q d next hnext i F a
              ((Nat.le_add_right a (r + 1)).trans har) -
            linearCountConditionalProjectionAtCoord p q d next hnext i F
              (a + (r + 1)) har| ≤
            |linearCountConditionalProjectionAtCoord p q d next hnext i F a
                ((Nat.le_add_right a r).trans harMid) -
              linearCountConditionalProjectionAtCoord p q d next hnext i F
                (a + r) harMid| +
            |linearCountConditionalProjectionAtCoord p q d next hnext i F
                (a + r) harMid -
              linearCountConditionalProjectionAtCoord p q d next hnext i F
                ((a + r) + 1) harStep| := by
        rw [hEnd]
        have hStart :
            linearCountConditionalProjectionAtCoord p q d next hnext i F a
                ((Nat.le_add_right a (r + 1)).trans har) =
              linearCountConditionalProjectionAtCoord p q d next hnext i F a
                ((Nat.le_add_right a r).trans harMid) :=
          linearCountConditionalProjectionAtCoord_congr_proof
            p q d next hnext i F _ _
        rw [hStart]
        have hdecomp :
            linearCountConditionalProjectionAtCoord p q d next hnext i F a
                ((Nat.le_add_right a r).trans harMid) -
              linearCountConditionalProjectionAtCoord p q d next hnext i F
                ((a + r) + 1) harStep =
              (linearCountConditionalProjectionAtCoord p q d next hnext i F a
                  ((Nat.le_add_right a r).trans harMid) -
                linearCountConditionalProjectionAtCoord p q d next hnext i F
                  (a + r) harMid) +
              (linearCountConditionalProjectionAtCoord p q d next hnext i F
                  (a + r) harMid -
                linearCountConditionalProjectionAtCoord p q d next hnext i F
                  ((a + r) + 1) harStep) := by
          ring
        rw [hdecomp]
        exact abs_add_le _ _
      calc
        |linearCountConditionalProjectionAtCoord p q d next hnext i F a
            ((Nat.le_add_right a (r + 1)).trans har) -
          linearCountConditionalProjectionAtCoord p q d next hnext i F
            (a + (r + 1)) har|
            ≤
          |linearCountConditionalProjectionAtCoord p q d next hnext i F a
              ((Nat.le_add_right a r).trans harMid) -
            linearCountConditionalProjectionAtCoord p q d next hnext i F
              (a + r) harMid| +
          |linearCountConditionalProjectionAtCoord p q d next hnext i F
              (a + r) harMid -
            linearCountConditionalProjectionAtCoord p q d next hnext i F
              ((a + r) + 1) harStep| := hTri
        _ ≤ L * (r : Rat) + L := add_le_add hIH hStep
        _ = L * ((r + 1 : Nat) : Rat) := by
          norm_num
          ring

theorem linearCountConditionalProjectionAtCoord_lipschitz_of_adjacentCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hAdj : LinearCountAdjacentFiberCouplings p q d next hnext)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hF : LipschitzWith (countGraphDistance (N := q)) L F)
    {a b : Nat} (ha : a ≤ q) (hb : b ≤ q) :
    |linearCountConditionalProjectionAtCoord p q d next hnext i F a ha -
      linearCountConditionalProjectionAtCoord p q d next hnext i F b hb| ≤
      L * (natAbsDiff a b : Rat) := by
  by_cases hab : a ≤ b
  · have har : a + (b - a) ≤ q := by omega
    have hfwd :=
      linearCountConditionalProjectionAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
        hp hAdj i F L hL hF (b - a) a har
    have hStart :
        linearCountConditionalProjectionAtCoord p q d next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) =
          linearCountConditionalProjectionAtCoord p q d next hnext i F a ha :=
      linearCountConditionalProjectionAtCoord_congr_proof
        p q d next hnext i F _ _
    have hEnd :
        linearCountConditionalProjectionAtCoord p q d next hnext i F
            (a + (b - a)) har =
          linearCountConditionalProjectionAtCoord p q d next hnext i F b hb := by
      unfold linearCountConditionalProjectionAtCoord
      apply linearCountConditionalProjection_eq_of_countCoord_eq
      simp
      omega
    calc
      |linearCountConditionalProjectionAtCoord p q d next hnext i F a ha -
        linearCountConditionalProjectionAtCoord p q d next hnext i F b hb|
          =
        |linearCountConditionalProjectionAtCoord p q d next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) -
          linearCountConditionalProjectionAtCoord p q d next hnext i F
            (a + (b - a)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((b - a : Nat) : Rat) := hfwd
      _ = L * (natAbsDiff a b : Rat) := by
          simp [natAbsDiff, hab]
  · have hba : b ≤ a := by omega
    have har : b + (a - b) ≤ q := by omega
    have hfwd :=
      linearCountConditionalProjectionAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
        hp hAdj i F L hL hF (a - b) b har
    have hStart :
        linearCountConditionalProjectionAtCoord p q d next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) =
          linearCountConditionalProjectionAtCoord p q d next hnext i F b hb :=
      linearCountConditionalProjectionAtCoord_congr_proof
        p q d next hnext i F _ _
    have hEnd :
        linearCountConditionalProjectionAtCoord p q d next hnext i F
            (b + (a - b)) har =
          linearCountConditionalProjectionAtCoord p q d next hnext i F a ha := by
      unfold linearCountConditionalProjectionAtCoord
      apply linearCountConditionalProjection_eq_of_countCoord_eq
      simp
      omega
    calc
      |linearCountConditionalProjectionAtCoord p q d next hnext i F a ha -
        linearCountConditionalProjectionAtCoord p q d next hnext i F b hb|
          =
        |linearCountConditionalProjectionAtCoord p q d next hnext i F b hb -
          linearCountConditionalProjectionAtCoord p q d next hnext i F a ha| := by
          rw [abs_sub_comm]
      _ =
        |linearCountConditionalProjectionAtCoord p q d next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) -
          linearCountConditionalProjectionAtCoord p q d next hnext i F
            (b + (a - b)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((a - b : Nat) : Rat) := hfwd
      _ = L * (natAbsDiff a b : Rat) := by
          simp [natAbsDiff, hab]

theorem linearCountConditionalProjection_coordLipschitz_of_adjacentFiberCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hAdj : LinearCountAdjacentFiberCouplings p q d next hnext) :
    LinearCountConditionalProjectionCoordLipschitz p q d next hnext := by
  intro i F L hL hF x y
  rw [linearCountConditionalProjection_eq_canonical
      (p := p) (q := q) (d := d) (next := next) hnext i F x,
    linearCountConditionalProjection_eq_canonical
      (p := p) (q := q) (d := d) (next := next) hnext i F y]
  exact
    linearCountConditionalProjectionAtCoord_lipschitz_of_adjacentCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp hAdj i F L hL hF
      (countCoord_le_total i x) (countCoord_le_total i y)

theorem linearCountHeatBathContracts_of_adjacentFiberCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hAdj : LinearCountAdjacentFiberCouplings p q d next hnext) :
    LinearCountHeatBathContracts p q d next hnext ((2 : Rat) / 3) :=
  linearCountHeatBathContracts_of_conditionalProjection_coordLipschitz
    (linearCountConditionalProjection_coordLipschitz_of_adjacentFiberCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp hAdj)

theorem linearCountHeatBath_eigenvalueUpper_of_contraction
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hContract :
      LinearCountHeatBathContracts p q d next hnext ((2 : Rat) / 3)) :
    EigenvalueUpperOnMeanZero
      (Ω := CountSimplex3 q)
      (linearCountHeatBathOperator p q d next hnext)
      ((2 : Rat) / 3) :=
  eigenvalueUpperOnMeanZero_of_finite_lipschitz_contraction hContract
    (countGraphDistance_nonnegative (N := q))
    (countGraphDistance_separates (N := q))

theorem linearCountHeatBath_gap_ge_one_third_of_contraction
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hContract :
      LinearCountHeatBathContracts p q d next hnext ((2 : Rat) / 3)) :
    SpectralGapCertificate
      (Ω := CountSimplex3 q)
      (linearCountHeatBathOperator p q d next hnext)
      ((1 : Rat) / 3) := by
  have hEig :=
    linearCountHeatBath_eigenvalueUpper_of_contraction
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hContract
  intro μ F hF0 hFnz hEigF
  have hμ := hEig μ F hF0 hFnz hEigF
  norm_num
  exact hμ

theorem linearCountHeatBath_gap_ge_one_third_of_adjacentFiberCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hAdj : LinearCountAdjacentFiberCouplings p q d next hnext) :
    SpectralGapCertificate
      (Ω := CountSimplex3 q)
      (linearCountHeatBathOperator p q d next hnext)
      ((1 : Rat) / 3) :=
  linearCountHeatBath_gap_ge_one_third_of_contraction
    (linearCountHeatBathContracts_of_adjacentFiberCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp hAdj)

theorem linearCountHeatBathContracts_of_adjacentCompletionWeightCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hWeight : LinearCountAdjacentCompletionWeightCouplings p q d next) :
    LinearCountHeatBathContracts p q d next hnext ((2 : Rat) / 3) :=
  linearCountHeatBathContracts_of_adjacentFiberCouplings
    (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
    hp
    (linearCountAdjacentFiberCouplings_of_completionWeightCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hWeight)

theorem linearCountHeatBath_gap_ge_one_third_of_adjacentCompletionWeightCouplings
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hp : p = q + fin3Total d)
    (hWeight : LinearCountAdjacentCompletionWeightCouplings p q d next) :
    SpectralGapCertificate
      (Ω := CountSimplex3 q)
      (linearCountHeatBathOperator p q d next hnext)
      ((1 : Rat) / 3) :=
  linearCountHeatBath_gap_ge_one_third_of_contraction
    (linearCountHeatBathContracts_of_adjacentCompletionWeightCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp hWeight)

theorem mixedCountConditionalProjection_adjacentCoordLipschitz_of_coupling
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (i : Fin 3) {a : Nat} (ha : a ≤ q) (ha1 : a + 1 ≤ q)
    (C : MixedCountFiberCouplingData p q δ next hnext i
      (countSimplex3WithCoord (N := q) i a ha)
      (countSimplex3WithCoord (N := q) i (a + 1) ha1))
    (F : CountSimplex3 q → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hF : LipschitzWith (countGraphDistance (N := q)) L F) :
    |mixedCountConditionalProjection p q δ next hnext i F
        (countSimplex3WithCoord (N := q) i a ha) -
      mixedCountConditionalProjection p q δ next hnext i F
        (countSimplex3WithCoord (N := q) i (a + 1) ha1)| ≤ L := by
  have h :=
    mixedCountConditionalProjection_coordLipschitz_of_fiberCoupling
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      C F L hL hF
  have hDeltaNat :
      natAbsDiff a (a + 1) = 1 := by
    simp [natAbsDiff]
  simpa [hDeltaNat] using h

theorem mixedCountConditionalProjectionAtCoord_forwardLipschitz_of_adjacentCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedCountAdjacentFiberCouplings p q δ next hnext)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hF : LipschitzWith (countGraphDistance (N := q)) L F) :
    ∀ (r a : Nat) (har : a + r ≤ q),
      |mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
          ((Nat.le_add_right a r).trans har) -
        mixedCountConditionalProjectionAtCoord p q δ next hnext i F (a + r)
          har| ≤
        L * (r : Rat)
  | 0, a, har => by
      simp
  | r + 1, a, har => by
      have harMid : a + r ≤ q := by omega
      have harStep : (a + r) + 1 ≤ q := by omega
      have hIH :=
        mixedCountConditionalProjectionAtCoord_forwardLipschitz_of_adjacentCouplings
          (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
          hAdj i F L hL hF r a harMid
      rcases hAdj i (a + r) harMid harStep with ⟨C⟩
      have hStep :
          |mixedCountConditionalProjectionAtCoord p q δ next hnext i F
              (a + r) harMid -
            mixedCountConditionalProjectionAtCoord p q δ next hnext i F
              ((a + r) + 1) harStep| ≤
            L := by
        simpa [mixedCountConditionalProjectionAtCoord] using
          mixedCountConditionalProjection_adjacentCoordLipschitz_of_coupling
            (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
            i harMid harStep C F L hL hF
      have hEnd :
          mixedCountConditionalProjectionAtCoord p q δ next hnext i F
              (a + (r + 1)) har =
            mixedCountConditionalProjectionAtCoord p q δ next hnext i F
              ((a + r) + 1) harStep := by
        apply mixedCountConditionalProjectionAtCoord_congr_proof
      have hTri :
          |mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
              ((Nat.le_add_right a (r + 1)).trans har) -
            mixedCountConditionalProjectionAtCoord p q δ next hnext i F
              (a + (r + 1)) har| ≤
            |mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
                ((Nat.le_add_right a r).trans harMid) -
              mixedCountConditionalProjectionAtCoord p q δ next hnext i F
                (a + r) harMid| +
            |mixedCountConditionalProjectionAtCoord p q δ next hnext i F
                (a + r) harMid -
              mixedCountConditionalProjectionAtCoord p q δ next hnext i F
                ((a + r) + 1) harStep| := by
        rw [hEnd]
        have hStart :
            mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
                ((Nat.le_add_right a (r + 1)).trans har) =
              mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
                ((Nat.le_add_right a r).trans harMid) :=
          mixedCountConditionalProjectionAtCoord_congr_proof
            p q δ next hnext i F _ _
        rw [hStart]
        have hdecomp :
            mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
                ((Nat.le_add_right a r).trans harMid) -
              mixedCountConditionalProjectionAtCoord p q δ next hnext i F
                ((a + r) + 1) harStep =
              (mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
                  ((Nat.le_add_right a r).trans harMid) -
                mixedCountConditionalProjectionAtCoord p q δ next hnext i F
                  (a + r) harMid) +
              (mixedCountConditionalProjectionAtCoord p q δ next hnext i F
                  (a + r) harMid -
                mixedCountConditionalProjectionAtCoord p q δ next hnext i F
                  ((a + r) + 1) harStep) := by
          ring
        rw [hdecomp]
        exact abs_add_le _ _
      calc
        |mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
            ((Nat.le_add_right a (r + 1)).trans har) -
          mixedCountConditionalProjectionAtCoord p q δ next hnext i F
            (a + (r + 1)) har|
            ≤
          |mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
              ((Nat.le_add_right a r).trans harMid) -
            mixedCountConditionalProjectionAtCoord p q δ next hnext i F
              (a + r) harMid| +
          |mixedCountConditionalProjectionAtCoord p q δ next hnext i F
              (a + r) harMid -
            mixedCountConditionalProjectionAtCoord p q δ next hnext i F
              ((a + r) + 1) harStep| := hTri
        _ ≤ L * (r : Rat) + L := add_le_add hIH hStep
        _ = L * ((r + 1 : Nat) : Rat) := by
          norm_num
          ring

theorem mixedCountConditionalProjectionAtCoord_lipschitz_of_adjacentCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedCountAdjacentFiberCouplings p q δ next hnext)
    (i : Fin 3) (F : CountSimplex3 q → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hF : LipschitzWith (countGraphDistance (N := q)) L F)
    {a b : Nat} (ha : a ≤ q) (hb : b ≤ q) :
    |mixedCountConditionalProjectionAtCoord p q δ next hnext i F a ha -
      mixedCountConditionalProjectionAtCoord p q δ next hnext i F b hb| ≤
      L * (natAbsDiff a b : Rat) := by
  by_cases hab : a ≤ b
  · have har : a + (b - a) ≤ q := by omega
    have hfwd :=
      mixedCountConditionalProjectionAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
        hAdj i F L hL hF (b - a) a har
    have hStart :
        mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) =
          mixedCountConditionalProjectionAtCoord p q δ next hnext i F a ha :=
      mixedCountConditionalProjectionAtCoord_congr_proof
        p q δ next hnext i F _ _
    have hEnd :
        mixedCountConditionalProjectionAtCoord p q δ next hnext i F
            (a + (b - a)) har =
          mixedCountConditionalProjectionAtCoord p q δ next hnext i F b hb := by
      unfold mixedCountConditionalProjectionAtCoord
      apply mixedCountConditionalProjection_eq_of_countCoord_eq
      simp
      omega
    calc
      |mixedCountConditionalProjectionAtCoord p q δ next hnext i F a ha -
        mixedCountConditionalProjectionAtCoord p q δ next hnext i F b hb|
          =
        |mixedCountConditionalProjectionAtCoord p q δ next hnext i F a
            ((Nat.le_add_right a (b - a)).trans har) -
          mixedCountConditionalProjectionAtCoord p q δ next hnext i F
            (a + (b - a)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((b - a : Nat) : Rat) := hfwd
      _ = L * (natAbsDiff a b : Rat) := by
          simp [natAbsDiff, hab]
  · have hba : b ≤ a := by omega
    have har : b + (a - b) ≤ q := by omega
    have hfwd :=
      mixedCountConditionalProjectionAtCoord_forwardLipschitz_of_adjacentCouplings
        (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
        hAdj i F L hL hF (a - b) b har
    have hStart :
        mixedCountConditionalProjectionAtCoord p q δ next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) =
          mixedCountConditionalProjectionAtCoord p q δ next hnext i F b hb :=
      mixedCountConditionalProjectionAtCoord_congr_proof
        p q δ next hnext i F _ _
    have hEnd :
        mixedCountConditionalProjectionAtCoord p q δ next hnext i F
            (b + (a - b)) har =
          mixedCountConditionalProjectionAtCoord p q δ next hnext i F a ha := by
      unfold mixedCountConditionalProjectionAtCoord
      apply mixedCountConditionalProjection_eq_of_countCoord_eq
      simp
      omega
    calc
      |mixedCountConditionalProjectionAtCoord p q δ next hnext i F a ha -
        mixedCountConditionalProjectionAtCoord p q δ next hnext i F b hb|
          =
        |mixedCountConditionalProjectionAtCoord p q δ next hnext i F b hb -
          mixedCountConditionalProjectionAtCoord p q δ next hnext i F a ha| := by
          rw [abs_sub_comm]
      _ =
        |mixedCountConditionalProjectionAtCoord p q δ next hnext i F b
            ((Nat.le_add_right b (a - b)).trans har) -
          mixedCountConditionalProjectionAtCoord p q δ next hnext i F
            (b + (a - b)) har| := by
          rw [hStart, hEnd]
      _ ≤ L * ((a - b : Nat) : Rat) := hfwd
      _ = L * (natAbsDiff a b : Rat) := by
          simp [natAbsDiff, hab]

theorem mixedCountConditionalProjection_coordLipschitz_of_adjacentFiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedCountAdjacentFiberCouplings p q δ next hnext) :
    MixedCountConditionalProjectionCoordLipschitz p q δ next hnext := by
  intro i F L hL hF x y
  rw [mixedCountConditionalProjection_eq_canonical
      (p := p) (q := q) (δ := δ) (next := next) hnext i F x,
    mixedCountConditionalProjection_eq_canonical
      (p := p) (q := q) (δ := δ) (next := next) hnext i F y]
  exact
    mixedCountConditionalProjectionAtCoord_lipschitz_of_adjacentCouplings
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      hAdj i F L hL hF
      (countCoord_le_total i x) (countCoord_le_total i y)

theorem mixedCountHeatBathContracts_of_adjacentFiberCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hAdj : MixedCountAdjacentFiberCouplings p q δ next hnext) :
    MixedCountHeatBathContracts p q δ next hnext ((2 : Rat) / 3) :=
  mixedCountHeatBathContracts_of_conditionalProjection_coordLipschitz
    (mixedCountConditionalProjection_coordLipschitz_of_adjacentFiberCouplings
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      hAdj)

theorem mixedCountHeatBathContracts_of_adjacentCompletionWeightCouplings
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    (hWeight : MixedAdjacentCompletionWeightCouplings p q δ next) :
    MixedCountHeatBathContracts p q δ next hnext ((2 : Rat) / 3) :=
  mixedCountHeatBathContracts_of_adjacentFiberCouplings
    (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
    (mixedCountAdjacentFiberCouplings_of_completionWeightCouplings
      (p := p) (q := q) (δ := δ) (next := next) (hnext := hnext)
      hWeight)

/-- Linear three-row data with the arithmetic completion constraints already
spelled out.  The remaining count is forced to be `q - s - t`; the two
conservation laws in `TwoRemainingRowsDominationData` are proved from
`p = q + d₀ + d₁ + d₂`. -/
structure LinearTwoRemainingRowsDominationData
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (ell m : Nat) (i : Fin 3) (s : Nat) where
  p_eq : p = q + fin3Total d
  s_le_q : s ≤ q
  counts : Finset Nat
  leftRow : Fin 3
  rightRow : Fin 3
  weight : Nat → Rat
  left_mem_remaining : leftRow ∈ remainingRows i
  right_mem_remaining : rightRow ∈ remainingRows i
  left_ne_right : leftRow ≠ rightRow
  count_le : ∀ t ∈ counts, t ≤ q - s
  weight_nonneg : ∀ t ∈ counts, 0 ≤ weight t
  weight_sum_le_one : (∑ t ∈ counts, weight t) ≤ 1
  left_row_dominated :
    (∑ t ∈ (linearThreeRowParams p q d next).activeCounts ell m leftRow,
      (linearThreeRowParams p q d next).sectorCoeff ell m i s leftRow t) ≤
      ∑ t ∈ counts,
        weight t * (linearThreeRowParams p q d next).sectorRatio ell m i s leftRow t
  right_row_dominated :
    (∑ u ∈ (linearThreeRowParams p q d next).activeCounts ell m rightRow,
      (linearThreeRowParams p q d next).sectorCoeff ell m i s rightRow u) ≤
      ∑ t ∈ counts,
        weight t *
          (linearThreeRowParams p q d next).sectorRatio ell m i s rightRow (q - s - t)

/-- Linear completion domination with the canonical completion distribution.
Only the two real comparison inequalities remain as fields. -/
structure LinearCompletionDominationData
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (ell m : Nat) (i : Fin 3) (s : Nat) where
  p_eq : p = q + fin3Total d
  s_le_q : s ≤ q
  leftRow : Fin 3
  rightRow : Fin 3
  left_mem_remaining : leftRow ∈ remainingRows i
  right_mem_remaining : rightRow ∈ remainingRows i
  left_ne_right : leftRow ≠ rightRow
  left_row_dominated :
    (∑ t ∈ (linearThreeRowParams p q d next).activeCounts ell m leftRow,
      (linearThreeRowParams p q d next).sectorCoeff ell m i s leftRow t) ≤
      ∑ t ∈ Finset.range (q - s + 1),
        linearCompletionWeight p q d next i s t *
          (linearThreeRowParams p q d next).sectorRatio ell m i s leftRow t
  right_row_dominated :
    (∑ u ∈ (linearThreeRowParams p q d next).activeCounts ell m rightRow,
      (linearThreeRowParams p q d next).sectorCoeff ell m i s rightRow u) ≤
      ∑ t ∈ Finset.range (q - s + 1),
        linearCompletionWeight p q d next i s t *
          (linearThreeRowParams p q d next).sectorRatio ell m i s rightRow (q - s - t)

noncomputable def linearCompletionDominationData_of_next_remaining
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (hp : p = q + fin3Total d) (hsq : s ≤ q)
    (hnext : next i ∈ remainingRows i) :
    LinearCompletionDominationData p q d next ell m i s where
  p_eq := hp
  s_le_q := hsq
  leftRow := next i
  rightRow := otherRemainingRow i (next i)
  left_mem_remaining := hnext
  right_mem_remaining := otherRemainingRow_mem hnext
  left_ne_right := by
    exact (otherRemainingRow_ne_left hnext).symm
  left_row_dominated := by
    exact linearCompletion_left_row_dominated_of_next
      (p := p) (q := q) (d := d) (next := next)
      (ell := ell) (m := m) (i := i) (leftRow := next i) (s := s) rfl
  right_row_dominated := by
    exact linearCompletion_right_row_dominated_of_next
      (p := p) (q := q) (d := d) (next := next)
      (ell := ell) (m := m) (i := i) (leftRow := next i)
      (rightRow := otherRemainingRow i (next i)) (s := s)
      hp hsq rfl hnext (otherRemainingRow_mem hnext)
      ((otherRemainingRow_ne_left hnext).symm)

def HasLinearTwoRemainingRowsDomination
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (ell m : Nat) : Type :=
  ∀ i : Fin 3, ∀ s : Nat,
    s ∈ (linearThreeRowParams p q d next).activeCounts ell m i →
      LinearTwoRemainingRowsDominationData p q d next ell m i s

noncomputable def linearTwoRemainingRowsDominationData_of_completion
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (D : LinearCompletionDominationData p q d next ell m i s) :
    LinearTwoRemainingRowsDominationData p q d next ell m i s where
  p_eq := D.p_eq
  s_le_q := D.s_le_q
  counts := Finset.range (q - s + 1)
  leftRow := D.leftRow
  rightRow := D.rightRow
  weight := linearCompletionWeight p q d next i s
  left_mem_remaining := D.left_mem_remaining
  right_mem_remaining := D.right_mem_remaining
  left_ne_right := D.left_ne_right
  count_le := by
    intro t ht
    exact Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  weight_nonneg := by
    intro t _
    exact linearCompletionWeight_nonneg p q d next i s t
  weight_sum_le_one :=
    linearCompletionWeight_sum_le_one p q d next i s
  left_row_dominated := D.left_row_dominated
  right_row_dominated := D.right_row_dominated

def HasLinearCompletionDomination
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (ell m : Nat) : Type :=
  ∀ i : Fin 3, ∀ s : Nat,
    s ∈ (linearThreeRowParams p q d next).activeCounts ell m i →
      LinearCompletionDominationData p q d next ell m i s

noncomputable def hasLinearCompletionDomination_of_next_remaining
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    HasLinearCompletionDomination p q d next ell m := by
  intro i s hs
  have hfeas :
      (linearThreeRowParams p q d next).feasible i s :=
    active_feasible_of_mem_activeCounts
      (θ := linearThreeRowParams p q d next)
      (ell := ell) (m := m) (i := i) (s := s) hs
  have hsq : s ≤ q := by
    simpa [linearThreeRowParams] using hfeas.2
  exact linearCompletionDominationData_of_next_remaining
    (p := p) (q := q) (d := d) (next := next)
    (ell := ell) (m := m) (i := i) (s := s)
    hp hsq (hnext i)

noncomputable def hasLinearTwoRemainingRowsDomination_of_completion
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hDom : HasLinearCompletionDomination p q d next ell m) :
    HasLinearTwoRemainingRowsDomination p q d next ell m := by
  intro i s hs
  exact linearTwoRemainingRowsDominationData_of_completion
    p q d next (hDom i s hs)

noncomputable def twoRemainingRowsDominationData_of_linear
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (D : LinearTwoRemainingRowsDominationData p q d next ell m i s) :
    TwoRemainingRowsDominationData (linearThreeRowParams p q d next) ell m i s where
  counts := D.counts
  left := D.leftRow
  right := D.rightRow
  otherCount := fun t => q - s - t
  weight := D.weight
  left_mem_remaining := D.left_mem_remaining
  right_mem_remaining := D.right_mem_remaining
  left_ne_right := D.left_ne_right
  weight_nonneg := D.weight_nonneg
  weight_sum_le_one := D.weight_sum_le_one
  plus_sum := by
    intro t ht
    have hsq : s ≤ q := D.s_le_q
    have htle : t ≤ q - s := D.count_le t ht
    have htotal :=
      fin3Total_eq_frozen_add_remaining d
        D.left_mem_remaining D.right_mem_remaining D.left_ne_right
    have hp' : p = q + (d i + d D.leftRow + d D.rightRow) := by
      calc
        p = q + fin3Total d := D.p_eq
        _ = q + (d i + d D.leftRow + d D.rightRow) := by rw [htotal]
    have hpSub : p - (s + d i) = q - s + d D.leftRow + d D.rightRow := by
      omega
    simp [linearThreeRowParams, linearA]
    rw [hpSub]
    omega
  minus_sum := by
    intro t ht
    have hsq : s ≤ q := D.s_le_q
    have htle : t ≤ q - s := D.count_le t ht
    simp [linearThreeRowParams]
    omega
  left_row_dominated := D.left_row_dominated
  right_row_dominated := D.right_row_dominated

noncomputable def linearThreeRowParams_hasTwoRemainingRowsDomination_of_linear
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hDom : HasLinearTwoRemainingRowsDomination p q d next ell m) :
    HasTwoRemainingRowsDomination (linearThreeRowParams p q d next) ell m := by
  intro i s hs
  exact twoRemainingRowsDominationData_of_linear p q d next (hDom i s hs)

noncomputable def linearThreeRowParams_hasCountPairDomination_of_linear
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hDom : HasLinearTwoRemainingRowsDomination p q d next ell m) :
    (linearThreeRowParams p q d next).HasCountPairDomination ell m :=
  hasCountPairDomination_of_twoRemainingRows
    (θ := linearThreeRowParams p q d next)
    (linearThreeRowParams_hasTwoRemainingRowsDomination_of_linear
      p q d next hDom)

noncomputable def linearThreeRowParams_hasCountPairDomination_of_concreteThreeRow
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hDom :
      HasConcreteThreeRowCountPairDomination
        (linearThreeRowParams p q d left) ell m) :
    (linearThreeRowParams p q d left).HasCountPairDomination ell m :=
  hasCountPairDomination_of_concreteThreeRow
    (θ := linearThreeRowParams p q d left) hDom

noncomputable def linearThreeRowParams_hasCountPairDomination_of_twoRemainingRows
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hDom :
      HasTwoRemainingRowsDomination
        (linearThreeRowParams p q d left) ell m) :
    (linearThreeRowParams p q d left).HasCountPairDomination ell m :=
  hasCountPairDomination_of_twoRemainingRows
    (θ := linearThreeRowParams p q d left) hDom

theorem offDiagonalRowSubstochastic_of_rowPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasRowPairDomination ell m) :
    θ.offDiagonalRowSubstochastic ell m := by
  intro i s hs
  exact offDiagonalRowSum_le_one_of_rowPairDominationData (θ := θ)
    (ell := ell) (m := m) (i := i) (s := s) hs hNonScalar (hDom i s hs)

theorem coeffMatrixRowSubstochastic_of_rowPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasRowPairDomination ell m) :
    θ.coeffMatrixRowSubstochastic ell m := by
  rw [coeffMatrixRowSubstochastic_iff_offDiagonalRowSubstochastic]
  exact offDiagonalRowSubstochastic_of_rowPairDomination (θ := θ) hNonScalar hDom

theorem offDiagonalRowSubstochastic_of_countPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasCountPairDomination ell m) :
    θ.offDiagonalRowSubstochastic ell m :=
  offDiagonalRowSubstochastic_of_rowPairDomination (θ := θ) hNonScalar
    (hasRowPairDomination_of_countPairDomination (θ := θ) hDom)

theorem coeffMatrixRowSubstochastic_of_countPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasCountPairDomination ell m) :
    θ.coeffMatrixRowSubstochastic ell m :=
  coeffMatrixRowSubstochastic_of_rowPairDomination (θ := θ) hNonScalar
    (hasRowPairDomination_of_countPairDomination (θ := θ) hDom)

theorem offDiagonalRowSubstochastic_of_twoRemainingRows
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasTwoRemainingRowsDomination θ ell m) :
    θ.offDiagonalRowSubstochastic ell m :=
  offDiagonalRowSubstochastic_of_countPairDomination (θ := θ) hNonScalar
    (hasCountPairDomination_of_twoRemainingRows (θ := θ) hDom)

theorem coeffMatrixRowSubstochastic_of_twoRemainingRows
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasTwoRemainingRowsDomination θ ell m) :
    θ.coeffMatrixRowSubstochastic ell m :=
  coeffMatrixRowSubstochastic_of_countPairDomination (θ := θ) hNonScalar
    (hasCountPairDomination_of_twoRemainingRows (θ := θ) hDom)

/-- A nonnegative row-substochastic coefficient matrix has no eigenvalue with
absolute value larger than one, whenever the eigenvector maximum is attained on
an active row.  This is the matrix-norm closure used at the end of Section 5.3.2 coefficient-matrix step. -/
theorem coeffMatrix_eigenvalue_abs_le_one
    (θ : SectorParams) {ell m : Nat}
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    (hRow : θ.coeffMatrixRowSubstochastic ell m)
    {v : Fin 3 × Nat → Rat} {mu M : Rat} {row0 : Fin 3 × Nat}
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M) :
    |mu| ≤ 1 := by
  have hEntryNonneg :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        0 ≤ θ.coeffMatrixEntry ell m row0 (j, t) := by
    intro j t ht
    exact coeffMatrixEntry_nonneg (θ := θ) (ell := ell) (m := m)
      (row := row0) (col := (j, t)) (hNonnegNorm row0 hrow0)
  have hAbsEig : |mu * v row0| ≤ M := by
    calc
      |mu * v row0| =
          |∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)| := by
        rw [← hEig]
      _ ≤ ∑ j : Fin 3,
          |∑ t ∈ θ.activeCounts ell m j,
            θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          |θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)| := by
        apply Finset.sum_le_sum
        intro j _
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          θ.coeffMatrixEntry ell m row0 (j, t) * |v (j, t)| := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro t ht
        rw [abs_mul, abs_of_nonneg (hEntryNonneg j t ht)]
      _ ≤ ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          θ.coeffMatrixEntry ell m row0 (j, t) * M := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro t ht
        exact mul_le_mul_of_nonneg_left (hMax j t ht) (hEntryNonneg j t ht)
      _ = θ.coeffMatrixRowSum ell m row0 * M := by
        unfold coeffMatrixRowSum
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
      _ ≤ 1 * M := by
        exact mul_le_mul_of_nonneg_right (hRow row0 hrow0) (le_of_lt hMpos)
      _ = M := by ring
  have hAbsMul : |mu| * M ≤ 1 * M := by
    rw [abs_mul, hAt] at hAbsEig
    simpa using hAbsEig
  exact (mul_le_mul_iff_of_pos_right hMpos).mp (by simpa using hAbsMul)

theorem coeffMatrix_eigenvalue_abs_le_one_of_rowPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasRowPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → Rat} {mu M : Rat} {row0 : Fin 3 × Nat}
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M) :
    |mu| ≤ 1 :=
  coeffMatrix_eigenvalue_abs_le_one (θ := θ)
    hNonnegNorm
    (coeffMatrixRowSubstochastic_of_rowPairDomination (θ := θ)
      hNonScalar hDom)
    hrow0 hEig hMax hAt hMpos

/-- The arithmetic closure in Lemma 5.9: if the coefficient eigenvalue has
absolute value at most one, then every affine eigenvalue `1 ± mu` is at most
two. -/
theorem affineEigenvalue_le_two_of_abs_le_one
    {epsilon mu lambda : Rat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hMu : |mu| ≤ 1)
    (hLambda : lambda = 1 + epsilon * mu) :
    lambda ≤ 2 := by
  have hBounds := abs_le.mp hMu
  rcases hBounds with ⟨hLower, hUpper⟩
  rcases hEpsilon with hPos | hNeg
  · subst epsilon
    subst lambda
    linarith
  · subst epsilon
    subst lambda
    linarith

theorem neg_one_pow_eq_one_or_neg_one (n : Nat) :
    ((-1 : Rat) ^ n = 1) ∨ ((-1 : Rat) ^ n = -1) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rcases ih with h | h
      · right
        rw [pow_succ, h]
        ring
      · left
        rw [pow_succ, h]
        ring

theorem sectorAffineEigenvalue_le_two_of_coeffMatrix
    (θ : SectorParams) {ell m : Nat}
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    (hRow : θ.coeffMatrixRowSubstochastic ell m)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambda : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambda : lambda = 1 + epsilon * mu) :
    lambda ≤ 2 :=
  affineEigenvalue_le_two_of_abs_le_one hEpsilon
    (coeffMatrix_eigenvalue_abs_le_one (θ := θ)
      hNonnegNorm hRow hrow0 hEig hMax hAt hMpos)
    hLambda

theorem sectorAffineEigenvalue_le_two_of_rowPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasRowPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambda : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambda : lambda = 1 + epsilon * mu) :
    lambda ≤ 2 :=
  sectorAffineEigenvalue_le_two_of_coeffMatrix (θ := θ)
    hNonnegNorm
    (coeffMatrixRowSubstochastic_of_rowPairDomination (θ := θ)
      hNonScalar hDom)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambda

theorem k3Eigenvalue_le_two_thirds_of_sEigenvalue_le_two
    {lambdaS lambdaK : Rat}
    (hK : lambdaK = lambdaS / 3)
    (hS : lambdaS ≤ 2) :
    lambdaK ≤ (2 : Rat) / 3 := by
  subst lambdaK
  linarith

theorem k3Eigenvalue_le_two_thirds_of_rowPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasRowPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  k3Eigenvalue_le_two_thirds_of_sEigenvalue_le_two hLambdaK
    (sectorAffineEigenvalue_le_two_of_rowPairDomination (θ := θ)
      hNonScalar hDom hNonnegNorm hEpsilon hrow0 hEig hMax hAt hMpos
      hLambdaS)

/-- A compact certificate for the non-scalar sector bound in Proposition 7.6:
the sector is non-scalar, its coefficient rows carry the Section 5.3.2 coefficient-matrix step domination
data, and the active normalizers are nonnegative. -/
structure NonScalarSectorCertificate (θ : SectorParams) (ell m : Nat) where
  nonScalar : ell ≠ 0 ∨ m ≠ 0
  rowDomination : θ.HasRowPairDomination ell m
  normalizer_nonneg :
    ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2

theorem k3Eigenvalue_le_two_thirds_of_certificate
    (θ : SectorParams) {ell m : Nat}
    (cert : NonScalarSectorCertificate θ ell m)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  k3Eigenvalue_le_two_thirds_of_rowPairDomination (θ := θ)
    cert.nonScalar cert.rowDomination cert.normalizer_nonneg hEpsilon hrow0
    hEig hMax hAt hMpos hLambdaS hLambdaK

theorem k3Eigenvalue_le_two_thirds_of_countPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasCountPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  k3Eigenvalue_le_two_thirds_of_rowPairDomination (θ := θ)
    hNonScalar (hasRowPairDomination_of_countPairDomination (θ := θ) hDom)
    hNonnegNorm hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem k3Eigenvalue_le_two_thirds_of_twoRemainingRows
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasTwoRemainingRowsDomination θ ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.coeffMatrixEntry ell m row0 (j, t) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  k3Eigenvalue_le_two_thirds_of_countPairDomination (θ := θ)
    hNonScalar (hasCountPairDomination_of_twoRemainingRows (θ := θ) hDom)
    hNonnegNorm hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

/-- Real version of the coefficient-matrix max-norm closure.  This is the
same Section 5.3.2 coefficient-matrix step endpoint as `coeffMatrix_eigenvalue_abs_le_one`, but stated for
real coefficient eigenvectors so it can feed an honest real spectral theorem. -/
theorem coeffMatrix_real_eigenvalue_abs_le_one
    (θ : SectorParams) {ell m : Nat}
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    (hRow : θ.coeffMatrixRowSubstochastic ell m)
    {v : Fin 3 × Nat → ℝ} {mu M : ℝ} {row0 : Fin 3 × Nat}
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M) :
    |mu| ≤ 1 := by
  have hEntryNonneg :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        0 ≤ (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) := by
    intro j t ht
    exact_mod_cast coeffMatrixEntry_nonneg (θ := θ) (ell := ell) (m := m)
      (row := row0) (col := (j, t)) (hNonnegNorm row0 hrow0)
  have hRowReal : (θ.coeffMatrixRowSum ell m row0 : ℝ) ≤ 1 := by
    exact_mod_cast hRow row0 hrow0
  have hAbsEig : |mu * v row0| ≤ M := by
    calc
      |mu * v row0| =
          |∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)| := by
        rw [← hEig]
      _ ≤ ∑ j : Fin 3,
          |∑ t ∈ θ.activeCounts ell m j,
            (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          |(θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)| := by
        apply Finset.sum_le_sum
        intro j _
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * |v (j, t)| := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro t ht
        rw [abs_mul, abs_of_nonneg (hEntryNonneg j t ht)]
      _ ≤ ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * M := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro t ht
        exact mul_le_mul_of_nonneg_left (hMax j t ht) (hEntryNonneg j t ht)
      _ =
          (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ)) * M := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
      _ = (θ.coeffMatrixRowSum ell m row0 : ℝ) * M := by
        simp [coeffMatrixRowSum]
      _ ≤ 1 * M := by
        exact mul_le_mul_of_nonneg_right hRowReal (le_of_lt hMpos)
      _ = M := by ring
  have hAbsMul : |mu| * M ≤ 1 * M := by
    rw [abs_mul, hAt] at hAbsEig
    simpa using hAbsEig
  exact (mul_le_mul_iff_of_pos_right hMpos).mp (by simpa using hAbsMul)

theorem coeffMatrix_real_eigenvalue_abs_le_one_of_rowPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasRowPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → ℝ} {mu M : ℝ} {row0 : Fin 3 × Nat}
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M) :
    |mu| ≤ 1 :=
  coeffMatrix_real_eigenvalue_abs_le_one (θ := θ)
    hNonnegNorm
    (coeffMatrixRowSubstochastic_of_rowPairDomination (θ := θ)
      hNonScalar hDom)
    hrow0 hEig hMax hAt hMpos

theorem affineRealEigenvalue_le_two_of_abs_le_one
    {epsilon mu lambda : ℝ}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hMu : |mu| ≤ 1)
    (hLambda : lambda = 1 + epsilon * mu) :
    lambda ≤ 2 := by
  have hBounds := abs_le.mp hMu
  rcases hBounds with ⟨hLower, hUpper⟩
  rcases hEpsilon with hPos | hNeg
  · subst epsilon
    subst lambda
    linarith
  · subst epsilon
    subst lambda
    linarith

theorem neg_one_pow_real_eq_one_or_neg_one (n : Nat) :
    ((-1 : ℝ) ^ n = 1) ∨ ((-1 : ℝ) ^ n = -1) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rcases ih with h | h
      · right
        rw [pow_succ, h]
        ring
      · left
        rw [pow_succ, h]
        ring

theorem sectorAffineRealEigenvalue_le_two_of_coeffMatrix
    (θ : SectorParams) {ell m : Nat}
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    (hRow : θ.coeffMatrixRowSubstochastic ell m)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambda : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambda : lambda = 1 + epsilon * mu) :
    lambda ≤ 2 :=
  affineRealEigenvalue_le_two_of_abs_le_one hEpsilon
    (coeffMatrix_real_eigenvalue_abs_le_one (θ := θ)
      hNonnegNorm hRow hrow0 hEig hMax hAt hMpos)
    hLambda

theorem sectorAffineRealEigenvalue_le_two_of_rowPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasRowPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambda : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambda : lambda = 1 + epsilon * mu) :
    lambda ≤ 2 :=
  sectorAffineRealEigenvalue_le_two_of_coeffMatrix (θ := θ)
    hNonnegNorm
    (coeffMatrixRowSubstochastic_of_rowPairDomination (θ := θ)
      hNonScalar hDom)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambda

theorem k3RealEigenvalue_le_two_thirds_of_sEigenvalue_le_two
    {lambdaS lambdaK : ℝ}
    (hK : lambdaK = lambdaS / 3)
    (hS : lambdaS ≤ 2) :
    lambdaK ≤ (2 : ℝ) / 3 := by
  subst lambdaK
  linarith

theorem k3RealEigenvalue_le_two_thirds_of_rowPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasRowPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  k3RealEigenvalue_le_two_thirds_of_sEigenvalue_le_two hLambdaK
    (sectorAffineRealEigenvalue_le_two_of_rowPairDomination (θ := θ)
      hNonScalar hDom hNonnegNorm hEpsilon hrow0 hEig hMax hAt hMpos
      hLambdaS)

theorem k3RealEigenvalue_le_two_thirds_of_countPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : θ.HasCountPairDomination ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  k3RealEigenvalue_le_two_thirds_of_rowPairDomination (θ := θ)
    hNonScalar (hasRowPairDomination_of_countPairDomination (θ := θ) hDom)
    hNonnegNorm hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem k3RealEigenvalue_le_two_thirds_of_twoRemainingRows
    (θ : SectorParams) {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasTwoRemainingRowsDomination θ ell m)
    (hNonnegNorm :
      ∀ row ∈ θ.activeIndexFinset ell m, 0 ≤ θ.normalizer row.1 row.2)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ θ.activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (θ.coeffMatrixEntry ell m row0 (j, t) : ℝ) * v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j, |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  k3RealEigenvalue_le_two_thirds_of_countPairDomination (θ := θ)
    hNonScalar (hasCountPairDomination_of_twoRemainingRows (θ := θ) hDom)
    hNonnegNorm hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem mixedThreeRowParams_k3Eigenvalue_le_two_thirds_of_twoRemainingRows
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasMixedTwoRemainingRowsDomination p q δ left ell m)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (mixedThreeRowParams p q δ left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (mixedThreeRowParams p q δ left).activeCounts ell m j,
        (mixedThreeRowParams p q δ left).coeffMatrixEntry ell m row0 (j, t) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (mixedThreeRowParams p q δ left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  k3Eigenvalue_le_two_thirds_of_twoRemainingRows
    (θ := mixedThreeRowParams p q δ left) hNonScalar hDom
    (fun row _ => mixedThreeRowParams_normalizer_nonneg p q δ left row)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem mixedThreeRowParams_k3Eigenvalue_le_two_thirds_of_completion
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasMixedCompletionDomination p q δ left ell m)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (mixedThreeRowParams p q δ left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (mixedThreeRowParams p q δ left).activeCounts ell m j,
        (mixedThreeRowParams p q δ left).coeffMatrixEntry ell m row0 (j, t) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (mixedThreeRowParams p q δ left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  mixedThreeRowParams_k3Eigenvalue_le_two_thirds_of_twoRemainingRows
    p q δ left hNonScalar
    (hasMixedTwoRemainingRowsDomination_of_completion p q δ left hDom)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem mixedThreeRowParams_k3Eigenvalue_le_two_thirds_of_left_remaining
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : ∀ i : Fin 3, left i ∈ remainingRows i)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (mixedThreeRowParams p q δ left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (mixedThreeRowParams p q δ left).activeCounts ell m j,
        (mixedThreeRowParams p q δ left).coeffMatrixEntry ell m row0 (j, t) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (mixedThreeRowParams p q δ left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  mixedThreeRowParams_k3Eigenvalue_le_two_thirds_of_completion
    p q δ left hNonScalar
    (hasMixedCompletionDomination_of_left_remaining
      p q δ left hp hleft)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem mixedThreeRowParams_k3RealEigenvalue_le_two_thirds_of_twoRemainingRows
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasMixedTwoRemainingRowsDomination p q δ left ell m)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (mixedThreeRowParams p q δ left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (mixedThreeRowParams p q δ left).activeCounts ell m j,
        ((mixedThreeRowParams p q δ left).coeffMatrixEntry ell m row0 (j, t) : ℝ) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (mixedThreeRowParams p q δ left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  k3RealEigenvalue_le_two_thirds_of_twoRemainingRows
    (θ := mixedThreeRowParams p q δ left) hNonScalar hDom
    (fun row _ => mixedThreeRowParams_normalizer_nonneg p q δ left row)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem mixedThreeRowParams_k3RealEigenvalue_le_two_thirds_of_completion
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasMixedCompletionDomination p q δ left ell m)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (mixedThreeRowParams p q δ left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (mixedThreeRowParams p q δ left).activeCounts ell m j,
        ((mixedThreeRowParams p q δ left).coeffMatrixEntry ell m row0 (j, t) : ℝ) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (mixedThreeRowParams p q δ left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  mixedThreeRowParams_k3RealEigenvalue_le_two_thirds_of_twoRemainingRows
    p q δ left hNonScalar
    (hasMixedTwoRemainingRowsDomination_of_completion p q δ left hDom)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem mixedThreeRowParams_k3RealEigenvalue_le_two_thirds_of_left_remaining
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : ∀ i : Fin 3, left i ∈ remainingRows i)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (mixedThreeRowParams p q δ left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (mixedThreeRowParams p q δ left).activeCounts ell m j,
        ((mixedThreeRowParams p q δ left).coeffMatrixEntry ell m row0 (j, t) : ℝ) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (mixedThreeRowParams p q δ left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  mixedThreeRowParams_k3RealEigenvalue_le_two_thirds_of_completion
    p q δ left hNonScalar
    (hasMixedCompletionDomination_of_left_remaining
      p q δ left hp hleft)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3Eigenvalue_le_two_thirds_of_countPairDomination
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : (linearThreeRowParams p q d left).HasCountPairDomination ell m)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d left).activeCounts ell m j,
        (linearThreeRowParams p q d left).coeffMatrixEntry ell m row0 (j, t) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  k3Eigenvalue_le_two_thirds_of_countPairDomination
    (θ := linearThreeRowParams p q d left) hNonScalar hDom
    (fun row _ => linearThreeRowParams_normalizer_nonneg p q d left row)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3Eigenvalue_le_two_thirds_of_twoRemainingRows
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasTwoRemainingRowsDomination
      (linearThreeRowParams p q d left) ell m)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d left).activeCounts ell m j,
        (linearThreeRowParams p q d left).coeffMatrixEntry ell m row0 (j, t) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  k3Eigenvalue_le_two_thirds_of_twoRemainingRows
    (θ := linearThreeRowParams p q d left) hNonScalar hDom
    (fun row _ => linearThreeRowParams_normalizer_nonneg p q d left row)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3Eigenvalue_le_two_thirds_of_linear
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasLinearTwoRemainingRowsDomination p q d next ell m)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d next).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
        (linearThreeRowParams p q d next).coeffMatrixEntry ell m row0 (j, t) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  linearThreeRowParams_k3Eigenvalue_le_two_thirds_of_twoRemainingRows
    p q d next hNonScalar
    (linearThreeRowParams_hasTwoRemainingRowsDomination_of_linear
      p q d next hDom)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3Eigenvalue_le_two_thirds_of_completion
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasLinearCompletionDomination p q d next ell m)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d next).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
        (linearThreeRowParams p q d next).coeffMatrixEntry ell m row0 (j, t) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  linearThreeRowParams_k3Eigenvalue_le_two_thirds_of_linear
    p q d next hNonScalar
    (hasLinearTwoRemainingRowsDomination_of_completion p q d next hDom)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3Eigenvalue_le_two_thirds_of_next_remaining
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {v : Fin 3 × Nat → Rat} {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d next).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
        (linearThreeRowParams p q d next).coeffMatrixEntry ell m row0 (j, t) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 :=
  linearThreeRowParams_k3Eigenvalue_le_two_thirds_of_completion
    p q d next hNonScalar
    (hasLinearCompletionDomination_of_next_remaining
      p q d next hp hnext)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3RealEigenvalue_le_two_thirds_of_countPairDomination
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : (linearThreeRowParams p q d left).HasCountPairDomination ell m)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d left).activeCounts ell m j,
        ((linearThreeRowParams p q d left).coeffMatrixEntry ell m row0 (j, t) : ℝ) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  k3RealEigenvalue_le_two_thirds_of_countPairDomination
    (θ := linearThreeRowParams p q d left) hNonScalar hDom
    (fun row _ => linearThreeRowParams_normalizer_nonneg p q d left row)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3RealEigenvalue_le_two_thirds_of_twoRemainingRows
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasTwoRemainingRowsDomination
      (linearThreeRowParams p q d left) ell m)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d left).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d left).activeCounts ell m j,
        ((linearThreeRowParams p q d left).coeffMatrixEntry ell m row0 (j, t) : ℝ) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d left).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  k3RealEigenvalue_le_two_thirds_of_twoRemainingRows
    (θ := linearThreeRowParams p q d left) hNonScalar hDom
    (fun row _ => linearThreeRowParams_normalizer_nonneg p q d left row)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3RealEigenvalue_le_two_thirds_of_linear
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasLinearTwoRemainingRowsDomination p q d next ell m)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d next).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
        ((linearThreeRowParams p q d next).coeffMatrixEntry ell m row0 (j, t) : ℝ) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  linearThreeRowParams_k3RealEigenvalue_le_two_thirds_of_twoRemainingRows
    p q d next hNonScalar
    (linearThreeRowParams_hasTwoRemainingRowsDomination_of_linear
      p q d next hDom)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3RealEigenvalue_le_two_thirds_of_completion
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hDom : HasLinearCompletionDomination p q d next ell m)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d next).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
        ((linearThreeRowParams p q d next).coeffMatrixEntry ell m row0 (j, t) : ℝ) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  linearThreeRowParams_k3RealEigenvalue_le_two_thirds_of_linear
    p q d next hNonScalar
    (hasLinearTwoRemainingRowsDomination_of_completion p q d next hDom)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_k3RealEigenvalue_le_two_thirds_of_next_remaining
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {v : Fin 3 × Nat → ℝ} {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d next).activeIndexFinset ell m)
    (hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
        ((linearThreeRowParams p q d next).coeffMatrixEntry ell m row0 (j, t) : ℝ) *
          v (j, t)) =
          mu * v row0)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |v (j, t)| ≤ M)
    (hAt : |v row0| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 :=
  linearThreeRowParams_k3RealEigenvalue_le_two_thirds_of_completion
    p q d next hNonScalar
    (hasLinearCompletionDomination_of_next_remaining
      p q d next hp hnext)
    hEpsilon hrow0 hEig hMax hAt hMpos hLambdaS hLambdaK

theorem canTransition_availability
    {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams} {i j : Fin 3} {s t : Nat} {A : Finset P} {B : Finset Q}
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hAcard : A.card = θ.aSize i s) (hBcard : B.card = s)
    (hTrans : θ.canTransition i s j t) :
    θ.aSize j t ≤ Aᶜ.card ∧ t ≤ Bᶜ.card := by
  constructor
  · rw [Finset.card_compl, hCardP, hAcard]
    exact hTrans.1
  · rw [Finset.card_compl, hCardQ, hBcard]
    exact hTrans.2

theorem transitionProb_mul_productAverage_lift_compl_eq_signedProjectionCoeff
    {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {s t : Nat}
    {h : Slice P ell → Rat} (hh : LowerShadowZero (E := P) ell h)
    {g : Slice Q m → Rat} (hg : LowerShadowZero (E := Q) m g)
    (A : Finset P) (B : Finset Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hAcard : A.card = θ.aSize i s) (hBcard : B.card = s)
    (hEll : ell ≤ θ.aSize j t) (hM : m ≤ t)
    (hAvailA : θ.aSize j t ≤ Aᶜ.card) (hAvailB : t ≤ Bᶜ.card) :
    θ.transitionProb i s j t *
        productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t Aᶜ Bᶜ
          (fun A' B' => lift ell h A' * lift m g B') =
      θ.signedProjectionCoeff ell m i s j t *
        (lift ell h A * lift m g B) := by
  rw [productPowersetCardAverage_lift_compl_eq_descFactorial_ratio
    (P := P) (Q := Q) (ell := ell) (m := m)
    (a := θ.aSize j t) (b := t) hEll hM
    (h := h) hh (g := g) hg A B hAvailA hAvailB]
  unfold signedProjectionCoeff sectorCoeff
  rw [Finset.card_compl, Finset.card_compl]
  rw [hCardP, hCardQ, hAcard, hBcard]
  ring

theorem transitionProb_mul_productAverage_lift_compl_eq_signedProjectionCoeff_of_canTransition
    {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {s t : Nat}
    {h : Slice P ell → Rat} (hh : LowerShadowZero (E := P) ell h)
    {g : Slice Q m → Rat} (hg : LowerShadowZero (E := Q) m g)
    (A : Finset P) (B : Finset Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hAcard : A.card = θ.aSize i s) (hBcard : B.card = s)
    (hEll : ell ≤ θ.aSize j t) (hM : m ≤ t)
    (hTrans : θ.canTransition i s j t) :
    θ.transitionProb i s j t *
        productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t Aᶜ Bᶜ
          (fun A' B' => lift ell h A' * lift m g B') =
      θ.signedProjectionCoeff ell m i s j t *
        (lift ell h A * lift m g B) := by
  have hAvail :=
    canTransition_availability (P := P) (Q := Q)
      hCardP hCardQ hAcard hBcard hTrans
  exact transitionProb_mul_productAverage_lift_compl_eq_signedProjectionCoeff
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (s := s) (t := t) (h := h) hh (g := g) hg A B hCardP hCardQ
    hAcard hBcard hEll hM hAvail.1 hAvail.2

theorem sum_transitionProb_mul_productAverage_lift_compl_eq_sum_signedProjectionCoeff
    {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {t : Nat}
    {h : Slice P ell → Rat} (hh : LowerShadowZero (E := P) ell h)
    {g : Slice Q m → Rat} (hg : LowerShadowZero (E := Q) m g)
    (AOf : Nat → Finset P) (BOf : Nat → Finset Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hAcard : ∀ s ∈ θ.activeCounts ell m i, (AOf s).card = θ.aSize i s)
    (hBcard : ∀ s ∈ θ.activeCounts ell m i, (BOf s).card = s)
    (hEll : ell ≤ θ.aSize j t) (hM : m ≤ t)
    (hAvailA : ∀ s ∈ θ.activeCounts ell m i, θ.aSize j t ≤ (AOf s)ᶜ.card)
    (hAvailB : ∀ s ∈ θ.activeCounts ell m i, t ≤ (BOf s)ᶜ.card) :
    (∑ s ∈ θ.activeCounts ell m i,
      θ.transitionProb i s j t *
        productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t
          (AOf s)ᶜ (BOf s)ᶜ
          (fun A' B' => lift ell h A' * lift m g B')) =
      ∑ s ∈ θ.activeCounts ell m i,
        θ.signedProjectionCoeff ell m i s j t *
          (lift ell h (AOf s) * lift m g (BOf s)) := by
  apply Finset.sum_congr rfl
  intro s hs
  exact transitionProb_mul_productAverage_lift_compl_eq_signedProjectionCoeff
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (s := s) (t := t) (h := h) hh (g := g) hg (AOf s) (BOf s)
    hCardP hCardQ (hAcard s hs) (hBcard s hs) hEll hM
    (hAvailA s hs) (hAvailB s hs)

end SectorParams

end KTV.Johnson
