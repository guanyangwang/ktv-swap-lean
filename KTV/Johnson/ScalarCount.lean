import KTV.Johnson.BinaryMatrix

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

/-!
## Scalar count sector

This section supplies the finite count-state objects used in Sections 5 and 6.
The contraction/path-coupling step is exposed as a finite Lipschitz contraction
statement, which then produces the required eigenvalue bound inside Lean.
-/

section ScalarCountSector

abbrev CountVector3 := Fin 3 → Nat

def countTotal (x : CountVector3) : Nat :=
  ∑ i : Fin 3, x i

abbrev BoundedCountVector3 (N : Nat) := Fin 3 → Fin (N + 1)

def boundedCountTotal {N : Nat} (x : BoundedCountVector3 N) : Nat :=
  ∑ i : Fin 3, (x i).val

abbrev CountSimplex3 (N : Nat) :=
  {x : BoundedCountVector3 N // boundedCountTotal x = N}

def countCoord {N : Nat} (i : Fin 3) (x : CountSimplex3 N) : Nat :=
  (x.1 i).val

theorem countCoord_le_total {N : Nat} (i : Fin 3) (x : CountSimplex3 N) :
    countCoord i x ≤ N :=
  Nat.le_of_lt_succ (x.1 i).isLt

theorem countCoord_zero_add_one_add_two {N : Nat} (x : CountSimplex3 N) :
    countCoord (0 : Fin 3) x + countCoord (1 : Fin 3) x +
        countCoord (2 : Fin 3) x = N := by
  have htotal := x.2
  unfold boundedCountTotal at htotal
  simpa [countCoord, Fin.sum_univ_three] using htotal

theorem countCoord_one_le_sub_zero {N : Nat} (x : CountSimplex3 N) :
    countCoord (1 : Fin 3) x ≤ N - countCoord (0 : Fin 3) x := by
  have htotal := countCoord_zero_add_one_add_two (N := N) x
  omega

def countSimplex3WithCoord {N : Nat} (i : Fin 3) (c : Nat) (hc : c ≤ N) :
    CountSimplex3 N := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hji : j = i
    · exact ⟨c, Nat.lt_succ_of_le hc⟩
    · refine
        ⟨if j = (if i = 0 then (1 : Fin 3) else 0) then N - c else 0,
          ?_⟩
      by_cases hj : j = (if i = 0 then (1 : Fin 3) else 0)
      · simp [hj, Nat.lt_succ_of_le (Nat.sub_le N c)]
      · simp [hj, Nat.succ_pos N]
  · unfold boundedCountTotal
    fin_cases i <;> simp [Fin.sum_univ_three] <;> omega

@[simp]
theorem countSimplex3WithCoord_coord {N : Nat} (i : Fin 3) (c : Nat)
    (hc : c ≤ N) :
    countCoord i (countSimplex3WithCoord (N := N) i c hc) = c := by
  simp [countSimplex3WithCoord, countCoord]

noncomputable def besselWeight (delta : Fin 3 → Nat) (x : CountVector3) : Rat :=
  ∏ i : Fin 3,
    (1 : Rat) /
      (((x i).factorial * ((x i + delta i).factorial) : Nat) : Rat)

theorem besselWeight_nonneg (delta : Fin 3 → Nat) (x : CountVector3) :
    0 ≤ besselWeight delta x := by
  unfold besselWeight
  apply Finset.prod_nonneg
  intro i _
  exact one_div_nonneg.mpr (Nat.cast_nonneg _)

theorem besselWeight_pos (delta : Fin 3 → Nat) (x : CountVector3) :
    0 < besselWeight delta x := by
  unfold besselWeight
  apply Finset.prod_pos
  intro i _
  apply one_div_pos.mpr
  exact_mod_cast
    Nat.mul_pos (Nat.factorial_pos (x i))
      (Nat.factorial_pos (x i + delta i))

theorem choose_two_stage_cast_eq_factorial_div
    {n a0 a1 a2 : Nat} (h : n = a0 + a1 + a2) :
    ((Nat.choose n a0 * Nat.choose (n - a0) a1 : Nat) : Rat) =
      (Nat.factorial n : Rat) /
        ((Nat.factorial a0 : Rat) * (Nat.factorial a1 : Rat) *
          (Nat.factorial a2 : Rat)) := by
  have ha0 : a0 ≤ n := by omega
  have ha1 : a1 ≤ n - a0 := by omega
  have hrem : n - a0 - a1 = a2 := by omega
  have hstage0 :
      ((Nat.choose n a0 : Nat) : Rat) *
          ((Nat.factorial a0 : Nat) : Rat) *
          ((Nat.factorial (n - a0) : Nat) : Rat) =
        ((Nat.factorial n : Nat) : Rat) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial ha0)
  have hstage1 :
      ((Nat.choose (n - a0) a1 : Nat) : Rat) *
          ((Nat.factorial a1 : Nat) : Rat) *
          ((Nat.factorial a2 : Nat) : Rat) =
        ((Nat.factorial (n - a0) : Nat) : Rat) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial ha1
    simpa [hrem] using
      (show (((n - a0).choose a1 * a1.factorial *
              ((n - a0) - a1).factorial : Nat) : Rat) =
              ((n - a0).factorial : Rat) by
        exact_mod_cast hnat)
  have hmul :
      ((Nat.choose n a0 * Nat.choose (n - a0) a1 : Nat) : Rat) *
          (((Nat.factorial a0 : Nat) : Rat) *
            ((Nat.factorial a1 : Nat) : Rat) *
            ((Nat.factorial a2 : Nat) : Rat)) =
        ((Nat.factorial n : Nat) : Rat) := by
    rw [Nat.cast_mul]
    calc
      ((Nat.choose n a0 : Rat) * (Nat.choose (n - a0) a1 : Rat)) *
          ((Nat.factorial a0 : Rat) * (Nat.factorial a1 : Rat) *
            (Nat.factorial a2 : Rat))
          =
        (Nat.choose n a0 : Rat) *
          (((Nat.choose (n - a0) a1 : Rat) *
            (Nat.factorial a1 : Rat) * (Nat.factorial a2 : Rat)) *
              (Nat.factorial a0 : Rat)) := by
          ring
      _ = (Nat.choose n a0 : Rat) *
          ((Nat.factorial (n - a0) : Rat) * (Nat.factorial a0 : Rat)) := by
          rw [hstage1]
      _ = (Nat.factorial n : Rat) := by
          rw [← hstage0]
          ring
  have hfac0 : ((Nat.factorial a0 : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero a0)
  have hfac1 : ((Nat.factorial a1 : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero a1)
  have hfac2 : ((Nat.factorial a2 : Nat) : Rat) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero a2)
  have hden :
      ((Nat.factorial a0 : Nat) : Rat) *
            ((Nat.factorial a1 : Nat) : Rat) *
            ((Nat.factorial a2 : Nat) : Rat) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hfac0 hfac1) hfac2
  field_simp [hden]
  simpa [mul_assoc] using hmul

noncomputable def countConditionalProjection {N : Nat}
    (i : Fin 3) (f : CountSimplex3 N → Rat) (x : CountSimplex3 N) : Rat :=
  finiteCondExp (countCoord i) f x

theorem countConditionalProjection_eq_of_countCoord_eq {N : Nat}
    {i : Fin 3} {f : CountSimplex3 N → Rat} {x y : CountSimplex3 N}
    (hxy : countCoord i x = countCoord i y) :
    countConditionalProjection i f x = countConditionalProjection i f y := by
  unfold countConditionalProjection finiteCondExp
  rw [hxy]

theorem countConditionalProjection_eq_canonical {N : Nat}
    (i : Fin 3) (f : CountSimplex3 N → Rat) (x : CountSimplex3 N) :
    countConditionalProjection i f x =
      countConditionalProjection i f
        (countSimplex3WithCoord (N := N) i (countCoord i x)
          (countCoord_le_total i x)) := by
  apply countConditionalProjection_eq_of_countCoord_eq
  simp

noncomputable def countCoordFiber {N : Nat}
    (i : Fin 3) (a : Nat) : Finset (CountSimplex3 N) :=
  fiberFinset (countCoord i) a

theorem countCoordFiber_nonempty_of_le {N : Nat} (i : Fin 3)
    {a : Nat} (ha : a ≤ N) :
    (countCoordFiber (N := N) i a).Nonempty := by
  refine ⟨countSimplex3WithCoord (N := N) i a ha, ?_⟩
  exact
    (mem_fiberFinset
      (key := countCoord (N := N) i) (b := a)
      (x := countSimplex3WithCoord (N := N) i a ha)).mpr
      (by simp)

def countFiberLeftRow (i : Fin 3) : Fin 3 :=
  if i = 0 then 1 else 0

theorem countFiberLeftRow_ne (i : Fin 3) :
    countFiberLeftRow i ≠ i := by
  fin_cases i <;> simp [countFiberLeftRow]

def countSimplex3WithCoordAndLeft {N : Nat} (i : Fin 3)
    (a t : Nat) (ha : a ≤ N) (ht : t ≤ N - a) : CountSimplex3 N := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hji : j = i
    · exact ⟨a, Nat.lt_succ_of_le ha⟩
    · by_cases hjl : j = countFiberLeftRow i
      · exact
          ⟨t, Nat.lt_succ_of_le (le_trans ht (Nat.sub_le N a))⟩
      · exact
          ⟨N - a - t,
            Nat.lt_succ_of_le
              (le_trans (Nat.sub_le (N - a) t) (Nat.sub_le N a))⟩
  · unfold boundedCountTotal
    fin_cases i <;> simp [countFiberLeftRow, Fin.sum_univ_three] <;> omega

@[simp]
theorem countSimplex3WithCoordAndLeft_coord {N : Nat} (i : Fin 3)
    (a t : Nat) (ha : a ≤ N) (ht : t ≤ N - a) :
    countCoord i
      (countSimplex3WithCoordAndLeft (N := N) i a t ha ht) = a := by
  simp [countSimplex3WithCoordAndLeft, countCoord]

@[simp]
theorem countSimplex3WithCoordAndLeft_left {N : Nat} (i : Fin 3)
    (a t : Nat) (ha : a ≤ N) (ht : t ≤ N - a) :
    countCoord (countFiberLeftRow i)
      (countSimplex3WithCoordAndLeft (N := N) i a t ha ht) = t := by
  have hne : countFiberLeftRow i ≠ i := countFiberLeftRow_ne i
  simp [countSimplex3WithCoordAndLeft, countCoord, hne]

theorem countSimplex3WithCoordAndLeft_mem_fiber {N : Nat} (i : Fin 3)
    {a t : Nat} (ha : a ≤ N) (ht : t ≤ N - a) :
    countSimplex3WithCoordAndLeft (N := N) i a t ha ht ∈
      countCoordFiber (N := N) i a := by
  exact
    (mem_fiberFinset
      (key := countCoord (N := N) i) (b := a)
      (x := countSimplex3WithCoordAndLeft (N := N) i a t ha ht)).mpr
      (by simp)

theorem countFiberLeftCoord_le_of_mem {N : Nat} {i : Fin 3}
    {a : Nat} {x : CountSimplex3 N}
    (hx : x ∈ countCoordFiber (N := N) i a) :
    countCoord (countFiberLeftRow i) x ≤ N - a := by
  have hcoord :
      countCoord i x = a :=
    (mem_fiberFinset
      (key := countCoord (N := N) i) (b := a) (x := x)).mp hx
  have htotal := x.2
  unfold boundedCountTotal at htotal
  fin_cases i <;>
    simp [countCoord, countFiberLeftRow, Fin.sum_univ_three] at hcoord htotal ⊢ <;>
    omega

theorem countSimplex3_eq_of_mem_fiber_and_left_eq {N : Nat}
    {i : Fin 3} {a : Nat} {x y : CountSimplex3 N}
    (hx : x ∈ countCoordFiber (N := N) i a)
    (hy : y ∈ countCoordFiber (N := N) i a)
    (hleft :
      countCoord (countFiberLeftRow i) x =
        countCoord (countFiberLeftRow i) y) :
    x = y := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  have hxi :
      countCoord i x = a :=
    (mem_fiberFinset
      (key := countCoord (N := N) i) (b := a) (x := x)).mp hx
  have hyi :
      countCoord i y = a :=
    (mem_fiberFinset
      (key := countCoord (N := N) i) (b := a) (x := y)).mp hy
  have hxtotal := x.2
  have hytotal := y.2
  unfold boundedCountTotal at hxtotal hytotal
  fin_cases i <;> fin_cases j <;>
    simp [countCoord, countFiberLeftRow, Fin.sum_univ_three] at hxi hyi hleft hxtotal hytotal ⊢ <;>
    omega

noncomputable def countCoordFiberParamEquiv {N : Nat}
    (i : Fin 3) (a : Nat) (ha : a ≤ N) :
    {x // x ∈ countCoordFiber (N := N) i a} ≃ Fin (N - a + 1) where
  toFun x :=
    ⟨countCoord (countFiberLeftRow i) x.1,
      Nat.lt_succ_of_le (countFiberLeftCoord_le_of_mem x.2)⟩
  invFun t :=
    ⟨countSimplex3WithCoordAndLeft (N := N) i a t.1 ha
        (Nat.le_of_lt_succ t.2),
      countSimplex3WithCoordAndLeft_mem_fiber (N := N) i ha
        (Nat.le_of_lt_succ t.2)⟩
  left_inv x := by
    apply Subtype.ext
    refine (countSimplex3_eq_of_mem_fiber_and_left_eq x.2 ?_ ?_).symm
    · exact countSimplex3WithCoordAndLeft_mem_fiber (N := N) i ha
        (Nat.le_of_lt_succ
          (Nat.lt_succ_of_le (countFiberLeftCoord_le_of_mem x.2)))
    · simp
  right_inv t := by
    apply Fin.ext
    simp

theorem countCoordFiber_card_of_le {N : Nat} (i : Fin 3)
    {a : Nat} (ha : a ≤ N) :
    (countCoordFiber (N := N) i a).card = N - a + 1 := by
  have h :=
    Fintype.card_congr
      (countCoordFiberParamEquiv (N := N) i a ha)
  rw [Fintype.card_coe, Fintype.card_fin] at h
  exact h

theorem sum_countCoordFiber_eq_sum_fin {N : Nat} (i : Fin 3)
    {a : Nat} (ha : a ≤ N) (F : CountSimplex3 N → Rat) :
    (∑ x ∈ countCoordFiber (N := N) i a, F x) =
      ∑ t : Fin (N - a + 1),
        F (countSimplex3WithCoordAndLeft
          (N := N) i a t.1 ha (Nat.le_of_lt_succ t.2)) := by
  classical
  let S : Finset (CountSimplex3 N) := countCoordFiber (N := N) i a
  let e := countCoordFiberParamEquiv (N := N) i a ha
  let eqMem :
      {x : CountSimplex3 N // countCoord i x = a} ≃
        {x : CountSimplex3 N // x ∈ S} :=
    { toFun := fun x =>
        ⟨x.1,
          by
            dsimp [S]
            exact
              (mem_fiberFinset
                (key := countCoord (N := N) i) (b := a)
                (x := x.1)).mpr x.2⟩
      invFun := fun x =>
        ⟨x.1,
          by
            have hxmem : x.1 ∈ countCoordFiber (N := N) i a := by
              exact x.2
            exact
              (mem_fiberFinset
                (key := countCoord (N := N) i) (b := a)
                (x := x.1)).mp hxmem⟩
      left_inv := by
        intro x
        exact Subtype.ext rfl
      right_inv := by
        intro x
        exact Subtype.ext rfl }
  have hEqSubtype :
      (∑ x ∈ countCoordFiber (N := N) i a, F x) =
        ∑ x : {x : CountSimplex3 N // countCoord i x = a}, F x.1 :=
    sum_fiberFinset_eq_subtype
      (Ω := CountSimplex3 N) (key := countCoord (N := N) i) a F
  have hMemSubtype :
      (∑ x : {x : CountSimplex3 N // countCoord i x = a}, F x.1) =
        ∑ x : {x : CountSimplex3 N // x ∈ S}, F x.1 := by
    exact Equiv.sum_comp eqMem (fun x : {x : CountSimplex3 N // x ∈ S} => F x.1)
  have hFin :
      (∑ x : {x : CountSimplex3 N // x ∈ S}, F x.1) =
        ∑ t : Fin (N - a + 1), F ((e.symm t).1) := by
    symm
    exact Equiv.sum_comp e.symm
      (fun x : {x : CountSimplex3 N // x ∈ S} => F x.1)
  calc
    (∑ x ∈ countCoordFiber (N := N) i a, F x)
        = ∑ x : {x : CountSimplex3 N // countCoord i x = a}, F x.1 := hEqSubtype
    _ = ∑ x : {x : CountSimplex3 N // x ∈ S}, F x.1 := hMemSubtype
    _ = ∑ t : Fin (N - a + 1), F ((e.symm t).1) := hFin
    _ =
      ∑ t : Fin (N - a + 1),
        F (countSimplex3WithCoordAndLeft
          (N := N) i a t.1 ha (Nat.le_of_lt_succ t.2)) := by
        rfl

noncomputable def adjacentIntervalCouplingWeight
    (M t u : Nat) : Rat :=
  (if t = u then
      ((M - u : Nat) : Rat) / ((M : Rat) * ((M + 1 : Nat) : Rat))
    else 0) +
    (if t = u + 1 then
      (((u + 1 : Nat) : Rat) / ((M : Rat) * ((M + 1 : Nat) : Rat)))
    else 0)

theorem adjacentIntervalCouplingWeight_nonneg
    (M t u : Nat) :
    0 ≤ adjacentIntervalCouplingWeight M t u := by
  unfold adjacentIntervalCouplingWeight
  apply add_nonneg
  · by_cases h : t = u
    · simp [h]
      positivity
    · simp [h]
  · by_cases h : t = u + 1
    · simp [h]
      positivity
    · simp [h]

theorem adjacentIntervalCouplingWeight_support
    {M t u : Nat}
    (h : adjacentIntervalCouplingWeight M t u ≠ 0) :
    t = u ∨ t = u + 1 := by
  unfold adjacentIntervalCouplingWeight at h
  by_cases htu : t = u
  · exact Or.inl htu
  · by_cases htus : t = u + 1
    · exact Or.inr htus
    · simp [htu, htus] at h

theorem adjacentIntervalCouplingWeight_col_marginal
    {M u : Nat} (hM : 0 < M) (hu : u < M) :
    (∑ t ∈ Finset.range (M + 1),
      adjacentIntervalCouplingWeight M t u) =
      (1 : Rat) / (M : Rat) := by
  unfold adjacentIntervalCouplingWeight
  rw [Finset.sum_add_distrib]
  have huMem : u ∈ Finset.range (M + 1) := by
    simp
    omega
  have husMem : u + 1 ∈ Finset.range (M + 1) := by
    simp
    omega
  rw [Finset.sum_ite_eq' (Finset.range (M + 1)) u
      (fun _ => ((M - u : Nat) : Rat) / ((M : Rat) * ((M + 1 : Nat) : Rat)))]
  rw [Finset.sum_ite_eq' (Finset.range (M + 1)) (u + 1)
      (fun _ => (((u + 1 : Nat) : Rat) / ((M : Rat) * ((M + 1 : Nat) : Rat))))]
  simp [huMem, husMem]
  have hMrat : (M : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hM)
  have hM1rat : (((M + 1 : Nat) : Rat)) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero M)
  have hnumNat : M - u + (u + 1) = M + 1 := by
    omega
  field_simp [hMrat, hM1rat]
  exact_mod_cast hnumNat

theorem adjacentIntervalCouplingWeight_col_marginal_fin
    {M u : Nat} (hM : 0 < M) (hu : u < M) :
    (∑ t : Fin (M + 1),
      adjacentIntervalCouplingWeight M t.1 u) =
      (1 : Rat) / (M : Rat) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun t : Nat => adjacentIntervalCouplingWeight M t u)]
  exact adjacentIntervalCouplingWeight_col_marginal (M := M) (u := u) hM hu

theorem adjacentIntervalCouplingWeight_subdiag_sum
    {M t : Nat} :
    (∑ u ∈ Finset.range M,
      (if t = u + 1 then
        (((u + 1 : Nat) : Rat) /
          ((M : Rat) * ((M + 1 : Nat) : Rat)))
      else 0)) =
      if 0 < t ∧ t ≤ M then
        ((t : Rat) / ((M : Rat) * ((M + 1 : Nat) : Rat)))
      else 0 := by
  by_cases htpos : 0 < t
  · have hterm :
        ∀ u : Nat,
          (if t = u + 1 then
            (((u + 1 : Nat) : Rat) /
              ((M : Rat) * ((M + 1 : Nat) : Rat)))
          else 0) =
          (if u = t - 1 then
            ((t : Rat) / ((M : Rat) * ((M + 1 : Nat) : Rat)))
          else 0) := by
      intro u
      by_cases htu : t = u + 1
      · have hu : u = t - 1 := by omega
        have hu1 : u + 1 = t := by omega
        rw [if_pos htu, if_pos hu, hu1]
      · have hune : u ≠ t - 1 := by
          intro hu
          apply htu
          omega
        simp [htu, hune]
    calc
      (∑ u ∈ Finset.range M,
        (if t = u + 1 then
          (((u + 1 : Nat) : Rat) /
            ((M : Rat) * ((M + 1 : Nat) : Rat)))
        else 0))
          =
        ∑ u ∈ Finset.range M,
          (if u = t - 1 then
            ((t : Rat) / ((M : Rat) * ((M + 1 : Nat) : Rat)))
          else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          exact hterm u
      _ =
        if 0 < t ∧ t ≤ M then
          ((t : Rat) / ((M : Rat) * ((M + 1 : Nat) : Rat)))
        else 0 := by
          rw [Finset.sum_ite_eq' (Finset.range M) (t - 1)
            (fun _ =>
              ((t : Rat) / ((M : Rat) * ((M + 1 : Nat) : Rat))))]
          by_cases htle : t ≤ M
          · have hmem : t - 1 ∈ Finset.range M := by
              simp
              omega
            simp [htpos, htle, hmem]
          · have hmem : t - 1 ∉ Finset.range M := by
              simp
              omega
            simp [htpos, htle, hmem]
  · have htzero : t = 0 := by omega
    have hzero :
        ∀ u ∈ Finset.range M,
          (if t = u + 1 then
            (((u + 1 : Nat) : Rat) /
              ((M : Rat) * ((M + 1 : Nat) : Rat)))
          else 0) = 0 := by
      intro u _
      simp [htzero]
    rw [Finset.sum_eq_zero hzero]
    simp [htpos]

theorem adjacentIntervalCouplingWeight_row_marginal
    {M t : Nat} (hM : 0 < M) (ht : t ≤ M) :
    (∑ u ∈ Finset.range M,
      adjacentIntervalCouplingWeight M t u) =
      (1 : Rat) / (((M + 1 : Nat) : Rat)) := by
  unfold adjacentIntervalCouplingWeight
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq (Finset.range M) t
    (fun u =>
      ((M - u : Nat) : Rat) /
        ((M : Rat) * ((M + 1 : Nat) : Rat)))]
  rw [adjacentIntervalCouplingWeight_subdiag_sum (M := M) (t := t)]
  have hMrat : (M : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hM)
  have hM1rat : (((M + 1 : Nat) : Rat)) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero M)
  by_cases htlt : t < M
  · by_cases htpos : 0 < t
    · have htcond : 0 < t ∧ t ≤ M := ⟨htpos, ht⟩
      simp [htlt, htcond]
      have hnumNat : M - t + t = M := by omega
      field_simp [hMrat, hM1rat]
      exact_mod_cast hnumNat
    · have htzero : t = 0 := by omega
      simp [htzero]
      have hnumNat : M - 0 = M := by omega
      field_simp [hMrat, hM1rat]
      simp [hM]
      have hden : (1 + (M : Rat)) ≠ 0 := by positivity
      field_simp [hden]
  · have htEq : t = M := by omega
    simp [htEq]
    field_simp [hMrat, hM1rat]
    simp [hM]
    have hden : (1 + (M : Rat)) ≠ 0 := by positivity
    field_simp [hden]

noncomputable def countHeatBathOperator {N : Nat}
    (f : CountSimplex3 N → Rat) (x : CountSimplex3 N) : Rat :=
  (∑ i : Fin 3, countConditionalProjection i f x) / 3

theorem countHeatBathOperator_eq_threeProjectionAverage {N : Nat}
    (f : CountSimplex3 N → Rat) :
    countHeatBathOperator f =
      threeProjectionAverage (fun i => countCoord (N := N) i) f := by
  rfl

def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

@[simp]
theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by
  simp [natAbsDiff]

theorem natAbsDiff_eq_zero_iff {a b : Nat} :
    natAbsDiff a b = 0 ↔ a = b := by
  unfold natAbsDiff
  by_cases h : a ≤ b
  · simp [h]
    omega
  · simp [h]
    omega

theorem natAbsDiff_pos_of_ne {a b : Nat} (h : a ≠ b) :
    0 < natAbsDiff a b := by
  exact Nat.pos_of_ne_zero (fun hzero => h (natAbsDiff_eq_zero_iff.mp hzero))

def countL1Distance {N : Nat} (x y : CountSimplex3 N) : Nat :=
  ∑ i : Fin 3, natAbsDiff (countCoord i x) (countCoord i y)

@[simp]
theorem countL1Distance_self {N : Nat} (x : CountSimplex3 N) :
    countL1Distance x x = 0 := by
  simp [countL1Distance]

theorem countL1Distance_eq_zero_iff {N : Nat} {x y : CountSimplex3 N} :
    countL1Distance x y = 0 ↔ x = y := by
  constructor
  · intro hzero
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hle :
        natAbsDiff (countCoord i x) (countCoord i y) ≤
          countL1Distance x y := by
      unfold countL1Distance
      exact Finset.single_le_sum
        (fun j _ => Nat.zero_le (natAbsDiff (countCoord j x) (countCoord j y)))
        (Finset.mem_univ i)
    have hterm : natAbsDiff (countCoord i x) (countCoord i y) = 0 := by
      omega
    exact natAbsDiff_eq_zero_iff.mp hterm
  · intro hxy
    rw [hxy]
    simp

noncomputable def countGraphDistance {N : Nat}
    (x y : CountSimplex3 N) : Rat :=
  (countL1Distance x y : Rat) / 2

@[simp]
theorem countGraphDistance_self {N : Nat} (x : CountSimplex3 N) :
    countGraphDistance x x = 0 := by
  simp [countGraphDistance]

theorem countGraphDistance_eq_zero_iff {N : Nat} {x y : CountSimplex3 N} :
    countGraphDistance x y = 0 ↔ x = y := by
  constructor
  · intro hzero
    have hcast : (countL1Distance x y : Rat) = 0 := by
      unfold countGraphDistance at hzero
      nlinarith
    have hnat : countL1Distance x y = 0 := by
      exact_mod_cast hcast
    exact countL1Distance_eq_zero_iff.mp hnat
  · intro hxy
    rw [hxy]
    simp

theorem countGraphDistance_pos_of_ne {N : Nat} {x y : CountSimplex3 N}
    (hxy : x ≠ y) :
    0 < countGraphDistance x y := by
  have hne : countL1Distance x y ≠ 0 := by
    intro hzero
    exact hxy (countL1Distance_eq_zero_iff.mp hzero)
  have hposNat : 0 < countL1Distance x y := Nat.pos_of_ne_zero hne
  unfold countGraphDistance
  exact div_pos (by exact_mod_cast hposNat) (by norm_num)

theorem countGraphDistance_nonnegative {N : Nat} :
    DistanceNonnegative (Ω := CountSimplex3 N) (countGraphDistance (N := N)) := by
  intro x y
  unfold countGraphDistance
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem countGraphDistance_separates {N : Nat} :
    DistanceSeparates (Ω := CountSimplex3 N) (countGraphDistance (N := N)) := by
  intro x y hxy
  exact countGraphDistance_eq_zero_iff.mp hxy

theorem countGraphDistance_adjacent_coord_canonical_le_one {N : Nat}
    {i : Fin 3} {a t s : Nat}
    (ha : a ≤ N) (ha1 : a + 1 ≤ N)
    (ht : t ≤ N - a) (hs : s ≤ N - (a + 1))
    (hleft : t = s ∨ t = s + 1) :
    countGraphDistance
        (countSimplex3WithCoordAndLeft (N := N) i a t ha ht)
        (countSimplex3WithCoordAndLeft (N := N) i (a + 1) s ha1 hs) ≤
      1 := by
  have hL1eq :
      countL1Distance
          (countSimplex3WithCoordAndLeft (N := N) i a t ha ht)
          (countSimplex3WithCoordAndLeft (N := N) i (a + 1) s ha1 hs) =
        2 := by
    rcases hleft with hleft | hleft
    · subst t
      have hthird : N - a - s = N - (a + 1) - s + 1 := by
        omega
      unfold countL1Distance natAbsDiff
      fin_cases i <;>
        simp [countSimplex3WithCoordAndLeft, countCoord, countFiberLeftRow,
          Fin.sum_univ_three, hthird]
    · subst t
      have hthird : N - a - (s + 1) = N - (a + 1) - s := by
        omega
      have hleftNotLe : ¬ s + 1 ≤ s := by
        omega
      have hleftDiff : s + 1 - s = 1 := by
        omega
      unfold countL1Distance natAbsDiff
      fin_cases i <;>
        simp [countSimplex3WithCoordAndLeft, countCoord, countFiberLeftRow,
          Fin.sum_univ_three, hthird, hleftNotLe, hleftDiff]
  unfold countGraphDistance
  have hcast :
      ((countL1Distance
          (countSimplex3WithCoordAndLeft (N := N) i a t ha ht)
          (countSimplex3WithCoordAndLeft (N := N) i (a + 1) s ha1 hs) : Nat) :
        Rat) ≤ 2 := by
    rw [hL1eq]
    norm_num
  nlinarith

def CountHeatBathContracts (N : Nat) (c : Rat) : Prop :=
  OperatorLipschitzContraction
    (Ω := CountSimplex3 N) (@countHeatBathOperator N)
    (countGraphDistance (N := N)) c

/-- The fiber-coupling statement needed for the three-coordinate count chain:
averaging over a fiber with coordinate `i` fixed changes by at most the
Lipschitz constant times the displacement of that coordinate. -/
def CountConditionalProjectionCoordLipschitz (N : Nat) : Prop :=
  ∀ i : Fin 3, ∀ f : CountSimplex3 N → Rat, ∀ L : Rat,
    0 ≤ L →
      LipschitzWith (countGraphDistance (N := N)) L f →
        ∀ x y : CountSimplex3 N,
          |countConditionalProjection i f x -
            countConditionalProjection i f y| ≤
              L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat)

/-- A concrete finite coupling between the two fibers of one count coordinate.
The marginal equations say that `weight` couples the two uniform fiber
measures; the support bound is the exact transport estimate needed for the
Section 5.2 scalar-count count-chain contraction. -/
structure CountCoordFiberCouplingData (N : Nat)
    (i : Fin 3) (x y : CountSimplex3 N) where
  weight : CountSimplex3 N → CountSimplex3 N → Rat
  weight_nonneg :
    ∀ u ∈ countCoordFiber (N := N) i (countCoord i x),
      ∀ v ∈ countCoordFiber (N := N) i (countCoord i y), 0 ≤ weight u v
  left_marginal :
    ∀ u ∈ countCoordFiber (N := N) i (countCoord i x),
      (∑ v ∈ countCoordFiber (N := N) i (countCoord i y), weight u v) =
        (1 : Rat) /
          ((countCoordFiber (N := N) i (countCoord i x)).card : Rat)
  right_marginal :
    ∀ v ∈ countCoordFiber (N := N) i (countCoord i y),
      (∑ u ∈ countCoordFiber (N := N) i (countCoord i x), weight u v) =
        (1 : Rat) /
          ((countCoordFiber (N := N) i (countCoord i y)).card : Rat)
  support_distance :
    ∀ u ∈ countCoordFiber (N := N) i (countCoord i x),
      ∀ v ∈ countCoordFiber (N := N) i (countCoord i y),
        weight u v ≠ 0 →
          countGraphDistance (N := N) u v ≤
            (natAbsDiff (countCoord i x) (countCoord i y) : Rat)

def CountCoordFiberCouplings (N : Nat) : Prop :=
  ∀ i : Fin 3, ∀ x y : CountSimplex3 N,
    Nonempty (CountCoordFiberCouplingData N i x y)

noncomputable def countAdjacentCoordFiberCouplingData {N : Nat}
    (i : Fin 3) {a : Nat} (ha : a ≤ N) (ha1 : a + 1 ≤ N) :
    CountCoordFiberCouplingData N i
      (countSimplex3WithCoord (N := N) i a ha)
      (countSimplex3WithCoord (N := N) i (a + 1) ha1) where
  weight u v :=
    adjacentIntervalCouplingWeight (N - a)
      (countCoord (countFiberLeftRow i) u)
      (countCoord (countFiberLeftRow i) v)
  weight_nonneg := by
    intro u _ v _
    exact adjacentIntervalCouplingWeight_nonneg _ _ _
  left_marginal := by
    intro u hu
    have huA : u ∈ countCoordFiber (N := N) i a := by
      simpa using hu
    let M : Nat := N - a
    have hM : 0 < M := by
      dsimp [M]
      omega
    have hSize : N - (a + 1) + 1 = M := by
      dsimp [M]
      omega
    have ht : countCoord (countFiberLeftRow i) u ≤ M := by
      dsimp [M]
      exact countFiberLeftCoord_le_of_mem huA
    have hmain :
        (∑ v ∈ countCoordFiber (N := N) i (a + 1),
          adjacentIntervalCouplingWeight M
            (countCoord (countFiberLeftRow i) u)
            (countCoord (countFiberLeftRow i) v)) =
          (1 : Rat) / ((countCoordFiber (N := N) i a).card : Rat) := by
      have hsum :=
        sum_countCoordFiber_eq_sum_fin (N := N) i (a := a + 1) ha1
          (fun v : CountSimplex3 N =>
            adjacentIntervalCouplingWeight M
              (countCoord (countFiberLeftRow i) u)
              (countCoord (countFiberLeftRow i) v))
      rw [hsum]
      have hcard :
          ((countCoordFiber (N := N) i a).card : Rat) =
            ((M + 1 : Nat) : Rat) := by
        have hcardNat :
            (countCoordFiber (N := N) i a).card = M + 1 := by
          simpa [M] using countCoordFiber_card_of_le (N := N) i ha
        exact_mod_cast hcardNat
      rw [hcard]
      simpa [M, hSize, Fin.sum_univ_eq_sum_range] using
        adjacentIntervalCouplingWeight_row_marginal
          (M := M) (t := countCoord (countFiberLeftRow i) u) hM ht
    simpa [M] using hmain
  right_marginal := by
    intro v hv
    have hvA1 : v ∈ countCoordFiber (N := N) i (a + 1) := by
      simpa using hv
    let M : Nat := N - a
    have hM : 0 < M := by
      dsimp [M]
      omega
    have hSizeLeft : N - a + 1 = M + 1 := by
      rfl
    have hSizeRight : N - (a + 1) + 1 = M := by
      dsimp [M]
      omega
    have huBound :
        countCoord (countFiberLeftRow i) v < M := by
      have hvle :
          countCoord (countFiberLeftRow i) v ≤ N - (a + 1) :=
        countFiberLeftCoord_le_of_mem hvA1
      dsimp [M]
      omega
    have hmain :
        (∑ u ∈ countCoordFiber (N := N) i a,
          adjacentIntervalCouplingWeight M
            (countCoord (countFiberLeftRow i) u)
            (countCoord (countFiberLeftRow i) v)) =
          (1 : Rat) / ((countCoordFiber (N := N) i (a + 1)).card : Rat) := by
      have hsum :=
        sum_countCoordFiber_eq_sum_fin (N := N) i (a := a) ha
          (fun u : CountSimplex3 N =>
            adjacentIntervalCouplingWeight M
              (countCoord (countFiberLeftRow i) u)
              (countCoord (countFiberLeftRow i) v))
      rw [hsum]
      have hcard :
          ((countCoordFiber (N := N) i (a + 1)).card : Rat) =
            (M : Rat) := by
        have hcardNat :
            (countCoordFiber (N := N) i (a + 1)).card = M := by
          simpa [M, hSizeRight] using countCoordFiber_card_of_le (N := N) i ha1
        exact_mod_cast hcardNat
      rw [hcard]
      simpa [M, hSizeLeft] using
        adjacentIntervalCouplingWeight_col_marginal_fin
          (M := M) (u := countCoord (countFiberLeftRow i) v) hM huBound
    simpa [M] using hmain
  support_distance := by
    intro u hu v hv hweight
    change
      adjacentIntervalCouplingWeight (N - a)
        (countCoord (countFiberLeftRow i) u)
        (countCoord (countFiberLeftRow i) v) ≠ 0 at hweight
    have huA : u ∈ countCoordFiber (N := N) i a := by
      simpa using hu
    have hvA1 : v ∈ countCoordFiber (N := N) i (a + 1) := by
      simpa using hv
    let M : Nat := N - a
    have hSupport :
        countCoord (countFiberLeftRow i) u =
            countCoord (countFiberLeftRow i) v ∨
          countCoord (countFiberLeftRow i) u =
            countCoord (countFiberLeftRow i) v + 1 :=
      adjacentIntervalCouplingWeight_support (M := M) (by simpa [M] using hweight)
    have huLeftLe :
        countCoord (countFiberLeftRow i) u ≤ N - a :=
      countFiberLeftCoord_le_of_mem huA
    have hvLeftLe :
        countCoord (countFiberLeftRow i) v ≤ N - (a + 1) :=
      countFiberLeftCoord_le_of_mem hvA1
    have huEq :
        u =
          countSimplex3WithCoordAndLeft (N := N) i a
            (countCoord (countFiberLeftRow i) u) ha huLeftLe := by
      apply countSimplex3_eq_of_mem_fiber_and_left_eq huA
      · exact countSimplex3WithCoordAndLeft_mem_fiber (N := N) i ha huLeftLe
      · simp
    have hvEq :
        v =
          countSimplex3WithCoordAndLeft (N := N) i (a + 1)
            (countCoord (countFiberLeftRow i) v) ha1 hvLeftLe := by
      apply countSimplex3_eq_of_mem_fiber_and_left_eq hvA1
      · exact countSimplex3WithCoordAndLeft_mem_fiber (N := N) i ha1 hvLeftLe
      · simp
    have hdist :
        countGraphDistance
            (countSimplex3WithCoordAndLeft (N := N) i a
              (countCoord (countFiberLeftRow i) u) ha huLeftLe)
            (countSimplex3WithCoordAndLeft (N := N) i (a + 1)
              (countCoord (countFiberLeftRow i) v) ha1 hvLeftLe) ≤
          1 :=
      countGraphDistance_adjacent_coord_canonical_le_one
        (N := N) (i := i) ha ha1 huLeftLe hvLeftLe hSupport
    rw [huEq, hvEq]
    have hDeltaNat : natAbsDiff a (a + 1) = 1 := by
      simp [natAbsDiff]
    simpa [hDeltaNat] using hdist

theorem countConditionalProjection_coordLipschitz_of_fiberCoupling {N : Nat}
    {i : Fin 3} {x y : CountSimplex3 N}
    (C : CountCoordFiberCouplingData N i x y)
    (f : CountSimplex3 N → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hf : LipschitzWith (countGraphDistance (N := N)) L f) :
    |countConditionalProjection i f x -
      countConditionalProjection i f y| ≤
        L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat) := by
  classical
  let SX : Finset (CountSimplex3 N) := countCoordFiber i (countCoord i x)
  let SY : Finset (CountSimplex3 N) := countCoordFiber i (countCoord i y)
  let delta : Rat := (natAbsDiff (countCoord i x) (countCoord i y) : Rat)
  have hSXNonempty : SX.Nonempty := by
    refine ⟨x, ?_⟩
    exact
      (mem_fiberFinset
        (key := countCoord (N := N) i)
        (b := countCoord i x) (x := x)).mpr rfl
  have hSYNonempty : SY.Nonempty := by
    refine ⟨y, ?_⟩
    exact
      (mem_fiberFinset
        (key := countCoord (N := N) i)
        (b := countCoord i y) (x := y)).mpr rfl
  have hSXCardNe : (SX.card : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hSXNonempty))
  have hSYCardNe : (SY.card : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hSYNonempty))
  have hAvgX :
      countConditionalProjection i f x =
        ∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * f u := by
    unfold countConditionalProjection finiteCondExp finsetAverage
    change (∑ u ∈ SX, f u) / (SX.card : Rat) =
      ∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * f u
    calc
      (∑ u ∈ SX, f u) / (SX.card : Rat)
          =
        ∑ u ∈ SX, ((1 : Rat) / (SX.card : Rat)) * f u := by
          rw [← Finset.mul_sum]
          ring
      _ =
        ∑ u ∈ SX, (∑ v ∈ SY, C.weight u v) * f u := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [C.left_marginal u (by simpa [SX] using hu)]
      _ =
        ∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * f u := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul]
  have hAvgY :
      countConditionalProjection i f y =
        ∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * f v := by
    unfold countConditionalProjection finiteCondExp finsetAverage
    change (∑ v ∈ SY, f v) / (SY.card : Rat) =
      ∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * f v
    calc
      (∑ v ∈ SY, f v) / (SY.card : Rat)
          =
        ∑ v ∈ SY, ((1 : Rat) / (SY.card : Rat)) * f v := by
          rw [← Finset.mul_sum]
          ring
      _ =
        ∑ v ∈ SY, (∑ u ∈ SX, C.weight u v) * f v := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [C.right_marginal v (by simpa [SY] using hv)]
      _ =
        ∑ v ∈ SY, ∑ u ∈ SX, C.weight u v * f v := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_mul]
      _ =
        ∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * f v := by
          rw [Finset.sum_comm]
  have hDiff :
      countConditionalProjection i f x -
          countConditionalProjection i f y =
        ∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * (f u - f v) := by
    rw [hAvgX, hAvgY]
    calc
      (∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * f u) -
          (∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * f v)
          =
        ∑ u ∈ SX,
          ((∑ v ∈ SY, C.weight u v * f u) -
            (∑ v ∈ SY, C.weight u v * f v)) := by
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ u ∈ SX, ∑ v ∈ SY,
          (C.weight u v * f u - C.weight u v * f v) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_sub_distrib]
      _ =
        ∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * (f u - f v) := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          ring
  have hAbsSum :
      |∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * (f u - f v)| ≤
        ∑ u ∈ SX, ∑ v ∈ SY, |C.weight u v * (f u - f v)| := by
    calc
      |∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * (f u - f v)| ≤
          ∑ u ∈ SX, |∑ v ∈ SY, C.weight u v * (f u - f v)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ SX, ∑ v ∈ SY,
            |C.weight u v * (f u - f v)| := by
            apply Finset.sum_le_sum
            intro u _
            exact Finset.abs_sum_le_sum_abs _ _
  have hTerm :
      ∀ u ∈ SX, ∀ v ∈ SY,
        |C.weight u v * (f u - f v)| ≤ C.weight u v * (L * delta) := by
    intro u hu v hv
    have hu' : u ∈ countCoordFiber i (countCoord i x) := by
      simpa [SX] using hu
    have hv' : v ∈ countCoordFiber i (countCoord i y) := by
      simpa [SY] using hv
    have hwNonneg : 0 ≤ C.weight u v := C.weight_nonneg u hu' v hv'
    by_cases hwZero : C.weight u v = 0
    · simp [hwZero]
    · rw [abs_mul, abs_of_nonneg hwNonneg]
      have hfd : |f u - f v| ≤ L * countGraphDistance u v := hf u v
      have hd : countGraphDistance u v ≤ delta :=
        C.support_distance u hu' v hv' hwZero
      have hLd : L * countGraphDistance u v ≤ L * delta :=
        mul_le_mul_of_nonneg_left hd hL
      exact mul_le_mul_of_nonneg_left (hfd.trans hLd) hwNonneg
  have hWeighted :
      (∑ u ∈ SX, ∑ v ∈ SY, |C.weight u v * (f u - f v)|) ≤
        ∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * (L * delta) := by
    apply Finset.sum_le_sum
    intro u hu
    apply Finset.sum_le_sum
    intro v hv
    exact hTerm u hu v hv
  have hWeightTotal :
      (∑ u ∈ SX, ∑ v ∈ SY, C.weight u v) = 1 := by
    calc
      (∑ u ∈ SX, ∑ v ∈ SY, C.weight u v)
          = ∑ u ∈ SX, (1 : Rat) / (SX.card : Rat) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [C.left_marginal u (by simpa [SX] using hu)]
      _ = (SX.card : Rat) * ((1 : Rat) / (SX.card : Rat)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
          field_simp [hSXCardNe]
  have hConst :
      (∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * (L * delta)) =
        L * delta := by
    calc
      (∑ u ∈ SX, ∑ v ∈ SY, C.weight u v * (L * delta))
          =
        ∑ u ∈ SX, (∑ v ∈ SY, C.weight u v) * (L * delta) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul]
      _ =
        (∑ u ∈ SX, ∑ v ∈ SY, C.weight u v) * (L * delta) := by
          rw [Finset.sum_mul]
      _ = L * delta := by
          rw [hWeightTotal]
          ring
  rw [hDiff]
  exact hAbsSum.trans (hWeighted.trans (le_of_eq hConst))

theorem countConditionalProjection_coordLipschitz_of_fiberCouplings {N : Nat}
    (hCouplings : CountCoordFiberCouplings N) :
    CountConditionalProjectionCoordLipschitz N := by
  intro i f L hL hf x y
  rcases hCouplings i x y with ⟨C⟩
  exact countConditionalProjection_coordLipschitz_of_fiberCoupling C f L hL hf

noncomputable def countConditionalProjectionAtCoord {N : Nat}
    (i : Fin 3) (f : CountSimplex3 N → Rat)
    (a : Nat) (ha : a ≤ N) : Rat :=
  countConditionalProjection i f (countSimplex3WithCoord (N := N) i a ha)

theorem countConditionalProjectionAtCoord_congr_proof {N : Nat}
    (i : Fin 3) (f : CountSimplex3 N → Rat)
    {a : Nat} (ha hb : a ≤ N) :
    countConditionalProjectionAtCoord (N := N) i f a ha =
      countConditionalProjectionAtCoord (N := N) i f a hb := by
  unfold countConditionalProjectionAtCoord
  apply countConditionalProjection_eq_of_countCoord_eq
  simp

theorem countConditionalProjection_adjacentCoordLipschitz {N : Nat}
    (i : Fin 3) {a : Nat} (ha : a ≤ N) (ha1 : a + 1 ≤ N)
    (f : CountSimplex3 N → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hf : LipschitzWith (countGraphDistance (N := N)) L f) :
    |countConditionalProjection i f
        (countSimplex3WithCoord (N := N) i a ha) -
      countConditionalProjection i f
        (countSimplex3WithCoord (N := N) i (a + 1) ha1)| ≤ L := by
  have h :=
    countConditionalProjection_coordLipschitz_of_fiberCoupling
      (countAdjacentCoordFiberCouplingData (N := N) i ha ha1)
      f L hL hf
  have hDeltaNat : natAbsDiff a (a + 1) = 1 := by
    simp [natAbsDiff]
  simpa [hDeltaNat] using h

theorem countConditionalProjectionAtCoord_forwardLipschitz {N : Nat}
    (i : Fin 3) (f : CountSimplex3 N → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hf : LipschitzWith (countGraphDistance (N := N)) L f) :
    ∀ (d a : Nat) (had : a + d ≤ N),
      |countConditionalProjectionAtCoord (N := N) i f a
          ((Nat.le_add_right a d).trans had) -
        countConditionalProjectionAtCoord (N := N) i f (a + d) had| ≤
        L * (d : Rat)
  | 0, a, had => by
      simp
  | d + 1, a, had => by
      have hadMid : a + d ≤ N := by omega
      have hadStep : (a + d) + 1 ≤ N := by omega
      have hIH :=
        countConditionalProjectionAtCoord_forwardLipschitz
          (N := N) i f L hL hf d a hadMid
      have hStep :
          |countConditionalProjectionAtCoord (N := N) i f (a + d) hadMid -
            countConditionalProjectionAtCoord (N := N) i f ((a + d) + 1) hadStep| ≤
            L := by
        simpa [countConditionalProjectionAtCoord] using
          countConditionalProjection_adjacentCoordLipschitz
            (N := N) i hadMid hadStep f L hL hf
      have hEnd :
          countConditionalProjectionAtCoord (N := N) i f (a + (d + 1)) had =
            countConditionalProjectionAtCoord (N := N) i f ((a + d) + 1) hadStep := by
        apply countConditionalProjectionAtCoord_congr_proof
      have hTri :
          |countConditionalProjectionAtCoord (N := N) i f a
              ((Nat.le_add_right a (d + 1)).trans had) -
            countConditionalProjectionAtCoord (N := N) i f (a + (d + 1)) had| ≤
            |countConditionalProjectionAtCoord (N := N) i f a
                ((Nat.le_add_right a d).trans hadMid) -
              countConditionalProjectionAtCoord (N := N) i f (a + d) hadMid| +
            |countConditionalProjectionAtCoord (N := N) i f (a + d) hadMid -
              countConditionalProjectionAtCoord (N := N) i f ((a + d) + 1) hadStep| := by
        rw [hEnd]
        have hStart :
            countConditionalProjectionAtCoord (N := N) i f a
                ((Nat.le_add_right a (d + 1)).trans had) =
              countConditionalProjectionAtCoord (N := N) i f a
                ((Nat.le_add_right a d).trans hadMid) :=
          countConditionalProjectionAtCoord_congr_proof
            (N := N) i f _ _
        rw [hStart]
        have hdecomp :
            countConditionalProjectionAtCoord (N := N) i f a
                ((Nat.le_add_right a d).trans hadMid) -
              countConditionalProjectionAtCoord (N := N) i f ((a + d) + 1) hadStep =
              (countConditionalProjectionAtCoord (N := N) i f a
                  ((Nat.le_add_right a d).trans hadMid) -
                countConditionalProjectionAtCoord (N := N) i f (a + d) hadMid) +
              (countConditionalProjectionAtCoord (N := N) i f (a + d) hadMid -
                countConditionalProjectionAtCoord (N := N) i f ((a + d) + 1) hadStep) := by
          ring
        rw [hdecomp]
        exact abs_add_le _ _
      calc
        |countConditionalProjectionAtCoord (N := N) i f a
            ((Nat.le_add_right a (d + 1)).trans had) -
          countConditionalProjectionAtCoord (N := N) i f (a + (d + 1)) had|
            ≤
          |countConditionalProjectionAtCoord (N := N) i f a
              ((Nat.le_add_right a d).trans hadMid) -
            countConditionalProjectionAtCoord (N := N) i f (a + d) hadMid| +
          |countConditionalProjectionAtCoord (N := N) i f (a + d) hadMid -
            countConditionalProjectionAtCoord (N := N) i f ((a + d) + 1) hadStep| := hTri
        _ ≤ L * (d : Rat) + L := add_le_add hIH hStep
        _ = L * ((d + 1 : Nat) : Rat) := by
          norm_num
          ring

theorem countConditionalProjectionAtCoord_lipschitz {N : Nat}
    (i : Fin 3) (f : CountSimplex3 N → Rat) (L : Rat)
    (hL : 0 ≤ L)
    (hf : LipschitzWith (countGraphDistance (N := N)) L f)
    {a b : Nat} (ha : a ≤ N) (hb : b ≤ N) :
    |countConditionalProjectionAtCoord (N := N) i f a ha -
      countConditionalProjectionAtCoord (N := N) i f b hb| ≤
      L * (natAbsDiff a b : Rat) := by
  by_cases hab : a ≤ b
  · have had : a + (b - a) ≤ N := by omega
    have hfwd :=
      countConditionalProjectionAtCoord_forwardLipschitz
        (N := N) i f L hL hf (b - a) a had
    have hStart :
        countConditionalProjectionAtCoord (N := N) i f a
            ((Nat.le_add_right a (b - a)).trans had) =
          countConditionalProjectionAtCoord (N := N) i f a ha :=
      countConditionalProjectionAtCoord_congr_proof (N := N) i f _ _
    have hEnd :
        countConditionalProjectionAtCoord (N := N) i f (a + (b - a)) had =
          countConditionalProjectionAtCoord (N := N) i f b hb := by
      unfold countConditionalProjectionAtCoord
      apply countConditionalProjection_eq_of_countCoord_eq
      simp
      omega
    calc
      |countConditionalProjectionAtCoord (N := N) i f a ha -
        countConditionalProjectionAtCoord (N := N) i f b hb|
          =
        |countConditionalProjectionAtCoord (N := N) i f a
            ((Nat.le_add_right a (b - a)).trans had) -
          countConditionalProjectionAtCoord (N := N) i f (a + (b - a)) had| := by
          rw [hStart, hEnd]
      _ ≤ L * ((b - a : Nat) : Rat) := hfwd
      _ = L * (natAbsDiff a b : Rat) := by
          simp [natAbsDiff, hab]
  · have hba : b ≤ a := by omega
    have had : b + (a - b) ≤ N := by omega
    have hfwd :=
      countConditionalProjectionAtCoord_forwardLipschitz
        (N := N) i f L hL hf (a - b) b had
    have hStart :
        countConditionalProjectionAtCoord (N := N) i f b
            ((Nat.le_add_right b (a - b)).trans had) =
          countConditionalProjectionAtCoord (N := N) i f b hb :=
      countConditionalProjectionAtCoord_congr_proof (N := N) i f _ _
    have hEnd :
        countConditionalProjectionAtCoord (N := N) i f (b + (a - b)) had =
          countConditionalProjectionAtCoord (N := N) i f a ha := by
      unfold countConditionalProjectionAtCoord
      apply countConditionalProjection_eq_of_countCoord_eq
      simp
      omega
    calc
      |countConditionalProjectionAtCoord (N := N) i f a ha -
        countConditionalProjectionAtCoord (N := N) i f b hb|
          =
        |countConditionalProjectionAtCoord (N := N) i f b hb -
          countConditionalProjectionAtCoord (N := N) i f a ha| := by
          rw [abs_sub_comm]
      _ =
        |countConditionalProjectionAtCoord (N := N) i f b
            ((Nat.le_add_right b (a - b)).trans had) -
          countConditionalProjectionAtCoord (N := N) i f (b + (a - b)) had| := by
          rw [hStart, hEnd]
      _ ≤ L * ((a - b : Nat) : Rat) := hfwd
      _ = L * (natAbsDiff a b : Rat) := by
          simp [natAbsDiff, hab]

theorem countConditionalProjection_coordLipschitz_concrete {N : Nat} :
    CountConditionalProjectionCoordLipschitz N := by
  intro i f L hL hf x y
  rw [countConditionalProjection_eq_canonical i f x,
    countConditionalProjection_eq_canonical i f y]
  exact
    countConditionalProjectionAtCoord_lipschitz
      (N := N) i f L hL hf
      (countCoord_le_total i x) (countCoord_le_total i y)

/-- Once each one-coordinate conditional expectation satisfies the sharp
fiber-coupling Lipschitz bound, the average of the three projections contracts
the count graph metric by `2/3`. -/
theorem countHeatBathContracts_of_conditionalProjection_coordLipschitz {N : Nat}
    (hCond : CountConditionalProjectionCoordLipschitz N) :
    CountHeatBathContracts N ((2 : Rat) / 3) := by
  intro f L hL hf x y
  have hAvg :
      |countHeatBathOperator f x - countHeatBathOperator f y| ≤
        (∑ i : Fin 3,
          |countConditionalProjection i f x -
            countConditionalProjection i f y|) / 3 := by
    unfold countHeatBathOperator
    have hDiff :
        (∑ i : Fin 3, countConditionalProjection i f x) / 3 -
            (∑ i : Fin 3, countConditionalProjection i f y) / 3 =
          (∑ i : Fin 3,
            (countConditionalProjection i f x -
              countConditionalProjection i f y)) / 3 := by
      have hSumSub :
          (∑ i : Fin 3,
            (countConditionalProjection i f x -
              countConditionalProjection i f y)) =
            (∑ i : Fin 3, countConditionalProjection i f x) -
              (∑ i : Fin 3, countConditionalProjection i f y) := by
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
          |countConditionalProjection i f x -
            countConditionalProjection i f y|) ≤
        ∑ i : Fin 3,
          L * (natAbsDiff (countCoord i x) (countCoord i y) : Rat) := by
    apply Finset.sum_le_sum
    intro i _
    exact hCond i f L hL hf x y
  have hDiv :
      (∑ i : Fin 3,
          |countConditionalProjection i f x -
            countConditionalProjection i f y|) / 3 ≤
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

theorem countHeatBathContracts_of_fiberCouplings {N : Nat}
    (hCouplings : CountCoordFiberCouplings N) :
    CountHeatBathContracts N ((2 : Rat) / 3) :=
  countHeatBathContracts_of_conditionalProjection_coordLipschitz
    (countConditionalProjection_coordLipschitz_of_fiberCouplings hCouplings)

theorem countHeatBathContracts_concrete {N : Nat} :
    CountHeatBathContracts N ((2 : Rat) / 3) :=
  countHeatBathContracts_of_conditionalProjection_coordLipschitz
    (countConditionalProjection_coordLipschitz_concrete (N := N))

def CountHeatBathExactWitnesses (N : Nat) : Prop :=
  EigenfunctionExactLipschitzWitnesses
    (Ω := CountSimplex3 N) (@countHeatBathOperator N)
    (countGraphDistance (N := N))

theorem countHeatBathExactWitnesses {N : Nat} :
    CountHeatBathExactWitnesses N := by
  intro _μ f hf0 hfnz _hEig
  exact exactLipschitzWitness_of_nonconstant
    (countGraphDistance_nonnegative (N := N))
    (countGraphDistance_separates (N := N))
    (functionNonconstant_of_meanZero_ne_zero hf0 hfnz)

theorem scalarCountSector_eigenvalueUpper_of_contraction {N : Nat}
    (hContract : CountHeatBathContracts N ((2 : Rat) / 3)) :
    EigenvalueUpperOnMeanZero
      (Ω := CountSimplex3 N) countHeatBathOperator ((2 : Rat) / 3) :=
  eigenvalueUpperOnMeanZero_of_finite_lipschitz_contraction hContract
    (countGraphDistance_nonnegative (N := N))
    (countGraphDistance_separates (N := N))

theorem scalarCountSector_gap_ge_one_third {N : Nat}
    (hEig :
      EigenvalueUpperOnMeanZero
        (Ω := CountSimplex3 N) countHeatBathOperator ((2 : Rat) / 3)) :
    SpectralGapCertificate
      (Ω := CountSimplex3 N) countHeatBathOperator ((1 : Rat) / 3) := by
  change SpectralGapCertificate
    (threeProjectionAverage (fun i => countCoord (N := N) i)) ((1 : Rat) / 3)
  apply threeProjectionGap_ge_one_third_of_eigenvalue_bound
  have hOp :
      (@countHeatBathOperator N) =
        threeProjectionAverage (fun i => countCoord (N := N) i) := rfl
  simpa [hOp] using hEig

theorem scalarCountSector_gap_ge_one_third_of_contraction {N : Nat}
    (hContract : CountHeatBathContracts N ((2 : Rat) / 3)) :
    SpectralGapCertificate
      (Ω := CountSimplex3 N) countHeatBathOperator ((1 : Rat) / 3) :=
  scalarCountSector_gap_ge_one_third
    (scalarCountSector_eigenvalueUpper_of_contraction hContract)

theorem scalarCountSector_gap_ge_one_third_concrete {N : Nat} :
    SpectralGapCertificate
      (Ω := CountSimplex3 N) countHeatBathOperator ((1 : Rat) / 3) :=
  scalarCountSector_gap_ge_one_third_of_contraction
    (countHeatBathContracts_concrete (N := N))

end ScalarCountSector

end KTV.Johnson
