import KTV.Johnson.Basic.FiniteProbability

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

/-!
## Finite Markov kernels, Dirichlet forms, and spectral-gap assembly
-/

section FiniteProbability

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]


/-- A finite Markov kernel with rational transition weights. -/
structure FiniteMarkovKernel (Ω : Type*) [Fintype Ω] where
  prob : Ω → Ω → Rat
  nonneg : ∀ x y, 0 ≤ prob x y
  row_sum : ∀ x, (∑ y : Ω, prob x y) = 1

namespace FiniteMarkovKernel

variable (K : FiniteMarkovKernel Ω)

noncomputable def apply (f : Ω → Rat) (x : Ω) : Rat :=
  ∑ y : Ω, K.prob x y * f y

noncomputable def toLinearMap : (Ω → Rat) →ₗ[Rat] (Ω → Rat) where
  toFun f := K.apply f
  map_add' f g := by
    funext x
    unfold apply
    calc
      (∑ y : Ω, K.prob x y * (f y + g y)) =
          ∑ y : Ω, (K.prob x y * f y + K.prob x y * g y) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = (∑ y : Ω, K.prob x y * f y) +
          ∑ y : Ω, K.prob x y * g y := by
        rw [Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    unfold apply
    calc
      (∑ y : Ω, K.prob x y * (c * f y)) =
          ∑ y : Ω, c * (K.prob x y * f y) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = c * (∑ y : Ω, K.prob x y * f y) := by
        rw [Finset.mul_sum]

def IsDoublyStochastic : Prop :=
  ∀ y, (∑ x : Ω, K.prob x y) = 1

def IsReversibleUniform : Prop :=
  ∀ x y, K.prob x y = K.prob y x

noncomputable def dirichlet (f : Ω → Rat) : Rat :=
  finiteInner f f - finiteInner f (K.apply f)

def HasEigenpair (mu : Rat) (v : Ω → Rat) : Prop :=
  K.apply v = fun x => mu * v x

omit [DecidableEq Ω] in
theorem apply_const_one (x : Ω) :
    K.apply (fun _ => (1 : Rat)) x = 1 := by
  unfold apply
  simpa using K.row_sum x

end FiniteMarkovKernel

noncomputable def uniformFiberKernel {β : Type*} [DecidableEq β]
    (key : Ω → β) : FiniteMarkovKernel Ω where
  prob x y :=
    if key y = key x then
      (1 : Rat) / ((fiberFinset key (key x)).card : Rat)
    else
      0
  nonneg := by
    intro x y
    by_cases h : key y = key x
    · rw [if_pos h]
      exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · rw [if_neg h]
  row_sum := by
    intro x
    let S := fiberFinset key (key x)
    have hS : S.Nonempty := fiberFinset_nonempty_at key x
    have hCardPosNat : 0 < S.card := Finset.card_pos.mpr hS
    have hCardNe : (S.card : Rat) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hCardPosNat)
    have hSum :
        (∑ y : Ω, (if key y = key x then
          (1 : Rat) / (S.card : Rat) else 0)) =
          ∑ y ∈ S, (1 : Rat) / (S.card : Rat) := by
      unfold S
      rw [← Finset.sum_filter]
      rfl
    rw [hSum]
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hCardNe]

omit [DecidableEq Ω] in
theorem uniformFiberKernel_apply_eq_finiteCondExp
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → Rat) :
    (uniformFiberKernel key).apply f = finiteCondExp key f := by
  funext x
  unfold FiniteMarkovKernel.apply uniformFiberKernel finiteCondExp finsetAverage
  let S := fiberFinset key (key x)
  have hSum :
      (∑ y : Ω,
        (if key y = key x then (1 : Rat) / (S.card : Rat) else 0) * f y) =
        ∑ y ∈ S, ((1 : Rat) / (S.card : Rat)) * f y := by
    calc
      (∑ y : Ω,
          (if key y = key x then (1 : Rat) / (S.card : Rat) else 0) * f y)
          =
        ∑ y : Ω,
          if key y = key x then ((1 : Rat) / (S.card : Rat)) * f y else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : key y = key x <;> simp [h]
      _ = ∑ y ∈ S, ((1 : Rat) / (S.card : Rat)) * f y := by
          dsimp [S, fiberFinset]
          rw [← Finset.sum_filter]
  rw [hSum]
  rw [← Finset.mul_sum]
  ring

theorem uniformFiberKernel_apply_piSingle
    {β : Type*} [DecidableEq β] (key : Ω → β) (x y : Ω) :
    (uniformFiberKernel key).apply (piSingleRat (Ω := Ω) y) x =
      (uniformFiberKernel key).prob x y := by
  unfold FiniteMarkovKernel.apply piSingleRat
  calc
    (∑ z : Ω,
        (uniformFiberKernel key).prob x z * if z = y then 1 else 0) =
        (uniformFiberKernel key).prob x y * (if y = y then 1 else 0) := by
          apply Finset.sum_eq_single y
          · intro z _ hzy
            have hzy' : z ≠ y := hzy
            simp [hzy']
          · intro hy
            exact (hy (Finset.mem_univ y)).elim
    _ = (uniformFiberKernel key).prob x y := by simp

theorem ratLinearMapRealExtension_finiteCondExpLinear
    {β : Type*} [DecidableEq β] (key : Ω → β) :
    ratLinearMapRealExtension (finiteCondExpLinear key) =
      finiteCondExpRealLinear key := by
  apply LinearMap.ext
  intro F
  funext x
  unfold ratLinearMapRealExtension finiteCondExpRealLinear finiteCondExpReal finsetAverageReal
  let S := fiberFinset key (key x)
  have hCoeff :
      ∀ y : Ω,
        ((finiteCondExpLinear key (piSingleRat (Ω := Ω) y) x : Rat) : ℝ) =
          if key y = key x then (1 : ℝ) / (S.card : ℝ) else 0 := by
    intro y
    have hApply :=
      congrFun (uniformFiberKernel_apply_eq_finiteCondExp
        (Ω := Ω) key (piSingleRat (Ω := Ω) y)) x
    have hSingle :=
      uniformFiberKernel_apply_piSingle key x y
    have hRat :
        finiteCondExpLinear key (piSingleRat (Ω := Ω) y) x =
          (uniformFiberKernel key).prob x y := by
      change finiteCondExp key (piSingleRat (Ω := Ω) y) x =
        (uniformFiberKernel key).prob x y
      rw [← hApply]
      exact hSingle
    rw [hRat]
    unfold uniformFiberKernel
    by_cases hy : key y = key x <;> simp [hy, S]
  calc
    (∑ y : Ω,
        ((finiteCondExpLinear key (piSingleRat (Ω := Ω) y) x : Rat) : ℝ) *
          F y) =
        ∑ y : Ω, (if key y = key x then (1 : ℝ) / (S.card : ℝ) else 0) * F y := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hCoeff y]
    _ = ∑ y ∈ S, ((1 : ℝ) / (S.card : ℝ)) * F y := by
          calc
            (∑ y : Ω,
                (if key y = key x then (1 : ℝ) / (S.card : ℝ) else 0) * F y) =
                ∑ y : Ω,
                  if key y = key x then ((1 : ℝ) / (S.card : ℝ)) * F y else 0 := by
                  apply Finset.sum_congr rfl
                  intro y _
                  by_cases hy : key y = key x <;> simp [hy]
            _ = ∑ y ∈ S, ((1 : ℝ) / (S.card : ℝ)) * F y := by
                  dsimp [S, fiberFinset]
                  rw [← Finset.sum_filter]
    _ = (∑ y ∈ S, F y) / (S.card : ℝ) := by
          rw [← Finset.mul_sum]
          ring

theorem finiteCondExpReal_eq_zero_mem_ratSubmoduleRealSpan_ker
    {β : Type*} [DecidableEq β] (key : Ω → β)
    {F : Ω → ℝ} (hF : finiteCondExpReal key F = 0) :
    F ∈ ratSubmoduleRealSpan
      (Ω := Ω) (LinearMap.ker (finiteCondExpLinear key)) := by
  classical
  let P : (Ω → Rat) →ₗ[Rat] (Ω → Rat) := finiteCondExpLinear key
  let U : Submodule Rat (Ω → Rat) := LinearMap.ker P
  let d : Ω → Ω → Rat := fun x => piSingleRat (Ω := Ω) x - P (piSingleRat (Ω := Ω) x)
  have hd : ∀ x : Ω, d x ∈ U := by
    intro x
    change P (piSingleRat (Ω := Ω) x - P (piSingleRat (Ω := Ω) x)) = 0
    rw [map_sub]
    ext y
    change
      finiteCondExp key (piSingleRat (Ω := Ω) x) y -
          finiteCondExp key
            (finiteCondExp key (piSingleRat (Ω := Ω) x)) y =
        0
    rw [finiteCondExp_idempotent]
    ring
  have hPzero : ratLinearMapRealExtension P F = 0 := by
    have hCast :=
      congrArg (fun L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) => L F)
        (ratLinearMapRealExtension_finiteCondExpLinear (Ω := Ω) key)
    rw [hCast]
    change finiteCondExpReal key F = 0
    exact hF
  have hExpand :
      F = ∑ x : Ω, F x • ratFunctionToReal (Ω := Ω) (d x) := by
    funext y
    rw [Finset.sum_apply]
    have hPzero_y : ratLinearMapRealExtension P F y = 0 := by
      simpa using congrFun hPzero y
    calc
      F y =
          (∑ x : Ω,
              F x * ((piSingleRat (Ω := Ω) x y : Rat) : ℝ)) -
            ratLinearMapRealExtension P F y := by
            have hSingle :
                (∑ x : Ω,
                    F x * ((piSingleRat (Ω := Ω) x y : Rat) : ℝ)) =
                  F y := by
              unfold piSingleRat
              rw [Finset.sum_eq_single y]
              · simp
              · intro x _ hxy
                have hyx : y ≠ x := fun h => hxy h.symm
                simp [hyx]
              · intro hy
                exact (hy (Finset.mem_univ y)).elim
            rw [hSingle, hPzero_y]
            ring
      _ =
          (∑ x : Ω,
              F x * ((piSingleRat (Ω := Ω) x y : Rat) : ℝ)) -
            (∑ x : Ω,
              F x * ((P (piSingleRat (Ω := Ω) x) y : Rat) : ℝ)) := by
            congr 1
            unfold ratLinearMapRealExtension
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ =
          ∑ x : Ω,
            F x *
              (((piSingleRat (Ω := Ω) x y -
                P (piSingleRat (Ω := Ω) x) y : Rat) : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro x _
            rw [Rat.cast_sub]
            ring
      _ =
          (∑ x : Ω,
            (F x • ratFunctionToReal (Ω := Ω) (d x)) y) := by
            apply Finset.sum_congr rfl
            intro x _
            simp [d, ratFunctionToReal]
  rw [hExpand]
  exact
    Submodule.sum_mem
      (ratSubmoduleRealSpan (Ω := Ω) (LinearMap.ker (finiteCondExpLinear key)))
      fun x _ =>
        Submodule.smul_mem
          (ratSubmoduleRealSpan
            (Ω := Ω) (LinearMap.ker (finiteCondExpLinear key)))
          (F x)
          (ratFunctionToReal_mem_ratSubmoduleRealSpan
            (Ω := Ω) (LinearMap.ker (finiteCondExpLinear key))
            (f := d x) (by simpa [P, U] using hd x))

/-- Markov kernel obtained by choosing a proposal index uniformly and applying
the deterministic update `step i`.  This is the finite-kernel shape used by the
global swap chain and by row/column proposal averages. -/
noncomputable def deterministicProposalKernel
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (step : ι → Ω → Ω) : FiniteMarkovKernel Ω where
  prob x y :=
    (∑ i : ι, if step i x = y then (1 : Rat) else 0) /
      (Fintype.card ι : Rat)
  nonneg := by
    intro x y
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro i _
      by_cases h : step i x = y <;> simp [h]
    · exact Nat.cast_nonneg _
  row_sum := by
    intro x
    let n : Rat := (Fintype.card ι : Rat)
    have hn_pos : 0 < n := by
      dsimp [n]
      exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι))
    have hn_ne : n ≠ 0 := ne_of_gt hn_pos
    have hFiber :
        ∀ i : ι,
          (∑ y : Ω, if step i x = y then (1 : Rat) else 0) = 1 := by
      intro i
      rw [Finset.sum_eq_single (step i x)]
      · simp
      · intro y _ hy
        rw [if_neg (fun h : step i x = y => hy h.symm)]
      · intro hnot
        exact (hnot (Finset.mem_univ (step i x))).elim
    calc
      (∑ y : Ω,
        (∑ i : ι, if step i x = y then (1 : Rat) else 0) /
          (Fintype.card ι : Rat)) =
          (∑ y : Ω,
            ∑ i : ι, if step i x = y then (1 : Rat) else 0) / n := by
          dsimp [n]
          rw [Finset.sum_div]
      _ = (∑ i : ι,
            ∑ y : Ω, if step i x = y then (1 : Rat) else 0) / n := by
          rw [Finset.sum_comm]
      _ = (∑ _i : ι, (1 : Rat)) / n := by
          apply congrArg (fun z => z / n)
          apply Finset.sum_congr rfl
          intro i _
          exact hFiber i
      _ = 1 := by
          dsimp [n]
          rw [Finset.sum_const, Finset.card_univ]
          simp [nsmul_eq_mul]

theorem deterministicProposalKernel_reversible_of_involutive
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (step : ι → Ω → Ω)
    (hInv : ∀ i : ι, ∀ x : Ω, step i (step i x) = x) :
    (deterministicProposalKernel step).IsReversibleUniform := by
  intro x y
  unfold deterministicProposalKernel
  change
    ((∑ i : ι, if step i x = y then (1 : Rat) else 0) /
        (Fintype.card ι : Rat)) =
      ((∑ i : ι, if step i y = x then (1 : Rat) else 0) /
        (Fintype.card ι : Rat))
  apply congrArg (fun z => z / (Fintype.card ι : Rat))
  apply Finset.sum_congr rfl
  intro i _
  by_cases hxy : step i x = y
  · have hyx : step i y = x := by
      rw [← hxy, hInv]
    simp [hxy, hyx]
  · have hyx : step i y ≠ x := by
      intro hyx
      have hback : y = step i x := by
        calc
          y = step i (step i y) := (hInv i y).symm
          _ = step i x := by rw [hyx]
      exact hxy hback.symm
    simp [hxy, hyx]

end FiniteProbability

end KTV.Johnson
