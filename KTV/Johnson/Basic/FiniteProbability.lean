import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

/-!
Concrete mathlib-dependent definitions for the Johnson harmonic layer of
`ktv_binary_swap_proof_updated.md`.

This file is intended to be checked inside a Lake project with mathlib
available, for example:

```
lake env lean KtvJohnsonMathlib.lean
```

It formalizes the finite-set objects used in Section 5.3/5.4 harmonic-sector:
* the `ell`-slice of subsets of a finite ground set,
* the lower-shadow vanishing condition defining Johnson harmonics,
* the lifted function `h^(a)(A) = sum_{L subset A, |L| = ell} h(L)`,
* elementary consequences needed by the representation-theoretic argument.
-/

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

/-!
## Finite-state probability and Markov-chain infrastructure

The global parts of the proof are finite-state statements.  We keep them in a
lightweight `Finset`/`Rat` API instead of importing the full measure-theoretic
probability stack.
-/

section FiniteProbability

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Uniform finite sum inner product, without normalization.  Normalizing by
`|Ω|` would only multiply all inequalities by the same positive constant. -/
noncomputable def finiteInner (f g : Ω → Rat) : Rat :=
  ∑ x : Ω, f x * g x

noncomputable def finiteMean (f : Ω → Rat) : Rat :=
  (∑ x : Ω, f x) / (Fintype.card Ω : Rat)

def finiteMeanZero (f : Ω → Rat) : Prop :=
  ∑ x : Ω, f x = 0

def finiteMeanZeroSubmodule : Submodule Rat (Ω → Rat) where
  carrier := {f | finiteMeanZero f}
  zero_mem' := by
    unfold finiteMeanZero
    simp
  add_mem' := by
    intro f g hf hg
    have hf0 : ∑ x : Ω, f x = 0 := hf
    have hg0 : ∑ x : Ω, g x = 0 := hg
    unfold finiteMeanZero at *
    change ∑ x : Ω, (f x + g x) = 0
    rw [Finset.sum_add_distrib, hf0, hg0]
    ring
  smul_mem' := by
    intro c f hf
    have hf0 : ∑ x : Ω, f x = 0 := hf
    unfold finiteMeanZero at *
    change ∑ x : Ω, c * f x = 0
    rw [← Finset.mul_sum, hf0]
    ring

/-- The submodule of constant functions. -/
def constantFunctionSubmodule (Ω : Type*) : Submodule Rat (Ω → Rat) where
  carrier := {f | ∀ x y : Ω, f x = f y}
  zero_mem' := by
    intro x y
    rfl
  add_mem' := by
    intro f g hf hg x y
    change f x + g x = f y + g y
    rw [hf x y, hg x y]
  smul_mem' := by
    intro c f hf x y
    change c * f x = c * f y
    rw [hf x y]

theorem mem_constantFunctionSubmodule_iff {Ω : Type*} {f : Ω → Rat} :
    f ∈ constantFunctionSubmodule Ω ↔ ∀ x y : Ω, f x = f y :=
  Iff.rfl

theorem constantFunctionSubmodule_eq_span_one
    {Ω : Type*} [Nonempty Ω] :
    constantFunctionSubmodule Ω =
      Rat ∙ (fun _ : Ω => (1 : Rat)) := by
  classical
  apply le_antisymm
  · intro f hf
    let x0 : Ω := Classical.choice (inferInstance : Nonempty Ω)
    rw [Submodule.mem_span_singleton]
    refine ⟨f x0, ?_⟩
    funext x
    change f x0 * 1 = f x
    rw [mul_one]
    exact (hf x x0).symm
  · refine Submodule.span_le.mpr ?_
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    intro x y
    rfl

theorem finrank_constantFunctionSubmodule
    {Ω : Type*} [Nonempty Ω] :
    Module.finrank Rat (constantFunctionSubmodule Ω) = 1 := by
  classical
  rw [constantFunctionSubmodule_eq_span_one]
  refine finrank_span_singleton ?_
  intro hzero
  let x0 : Ω := Classical.choice (inferInstance : Nonempty Ω)
  have hx := congrFun hzero x0
  norm_num at hx

noncomputable def finiteInnerReal (f g : Ω → ℝ) : ℝ :=
  ∑ x : Ω, f x * g x

def finiteMeanZeroReal (f : Ω → ℝ) : Prop :=
  ∑ x : Ω, f x = 0

def ratFunctionToReal (f : Ω → Rat) : Ω → ℝ :=
  fun x => (f x : ℝ)

def piSingleRat (y : Ω) : Ω → Rat :=
  fun x => if x = y then 1 else 0

def functionToEuclidean (f : Ω → ℝ) : EuclideanSpace ℝ Ω :=
  WithLp.toLp 2 f

def euclideanToFunction (f : EuclideanSpace ℝ Ω) : Ω → ℝ :=
  fun x => f x

noncomputable def finiteInnerEuclidean
    (f g : EuclideanSpace ℝ Ω) : ℝ :=
  ∑ x : Ω, f x * g x

def finiteMeanZeroEuclidean (f : EuclideanSpace ℝ Ω) : Prop :=
  ∑ x : Ω, f x = 0

def finiteMeanZeroRealSubmodule : Submodule ℝ (Ω → ℝ) where
  carrier := {f | finiteMeanZeroReal f}
  zero_mem' := by
    unfold finiteMeanZeroReal
    simp
  add_mem' := by
    intro f g hf hg
    have hf0 : ∑ x : Ω, f x = 0 := hf
    have hg0 : ∑ x : Ω, g x = 0 := hg
    unfold finiteMeanZeroReal at *
    change ∑ x : Ω, (f x + g x) = 0
    rw [Finset.sum_add_distrib, hf0, hg0]
    ring
  smul_mem' := by
    intro c f hf
    have hf0 : ∑ x : Ω, f x = 0 := hf
    unfold finiteMeanZeroReal at *
    change ∑ x : Ω, c * f x = 0
    rw [← Finset.mul_sum, hf0]
    ring

def finiteMeanZeroEuclideanSubmodule :
    Submodule ℝ (EuclideanSpace ℝ Ω) where
  carrier := {f | finiteMeanZeroEuclidean f}
  zero_mem' := by
    unfold finiteMeanZeroEuclidean
    simp
  add_mem' := by
    intro f g hf hg
    have hf0 : ∑ x : Ω, f x = 0 := hf
    have hg0 : ∑ x : Ω, g x = 0 := hg
    unfold finiteMeanZeroEuclidean at *
    change ∑ x : Ω, (f + g) x = 0
    simp only [PiLp.add_apply]
    rw [Finset.sum_add_distrib, hf0, hg0]
    ring
  smul_mem' := by
    intro c f hf
    have hf0 : ∑ x : Ω, f x = 0 := hf
    unfold finiteMeanZeroEuclidean at *
    change ∑ x : Ω, (c • f) x = 0
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hf0]
    ring

omit [DecidableEq Ω] in
theorem finiteInnerEuclidean_eq_inner
    (f g : EuclideanSpace ℝ Ω) :
    finiteInnerEuclidean f g = inner ℝ f g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold finiteInnerEuclidean dotProduct
  simp [mul_comm]

omit [DecidableEq Ω] in
theorem finiteInnerEuclidean_functionToEuclidean
    (f g : Ω → ℝ) :
    finiteInnerEuclidean (functionToEuclidean f) (functionToEuclidean g) =
      finiteInnerReal f g := by
  unfold finiteInnerEuclidean finiteInnerReal functionToEuclidean
  simp

omit [DecidableEq Ω] in
theorem finiteMeanZeroEuclidean_functionToEuclidean
    {f : Ω → ℝ} (hf : finiteMeanZeroReal f) :
    finiteMeanZeroEuclidean (functionToEuclidean f) := by
  unfold finiteMeanZeroEuclidean finiteMeanZeroReal functionToEuclidean at *
  simpa using hf

omit [DecidableEq Ω] in
theorem finiteMeanZeroReal_euclideanToFunction
    {F : EuclideanSpace ℝ Ω} (hF : finiteMeanZeroEuclidean F) :
    finiteMeanZeroReal (euclideanToFunction F) := by
  unfold finiteMeanZeroReal finiteMeanZeroEuclidean euclideanToFunction at *
  exact hF

noncomputable def ratLinearMapEuclideanExtension
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) :
    EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω where
  toFun F :=
    functionToEuclidean fun x : Ω =>
      ∑ y : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ) * F y
  map_add' F G := by
    ext x
    unfold functionToEuclidean
    simp only [PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  map_smul' c F := by
    ext x
    unfold functionToEuclidean
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [RingHom.id_apply]
    ring

theorem ratFunction_expand_piSingle
    (f : Ω → Rat) :
    (∑ y : Ω, f y • piSingleRat (Ω := Ω) y) = f := by
  funext x
  rw [Finset.sum_apply]
  unfold piSingleRat
  calc
    (∑ y : Ω, (f y • fun z : Ω => if z = y then 1 else 0) x)
        =
      ∑ y : Ω, if x = y then f y else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hxy : x = y
        · simp [hxy]
        · simp [hxy]
    _ = f x := by
        calc
          (∑ y : Ω, if x = y then f y else 0) =
              (if x = x then f x else 0) := by
                apply Finset.sum_eq_single x
                · intro y _ hyx
                  have hxy : x ≠ y := fun h => hyx h.symm
                  simp [hxy]
                · intro hxnot
                  exact (hxnot (Finset.mem_univ x)).elim
          _ = f x := by simp

theorem linearMap_finiteMeanZero_of_piSingle
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (L : (α → Rat) →ₗ[Rat] (β → Rat))
    (hBasis : ∀ a : α, finiteMeanZero (L (piSingleRat (Ω := α) a)))
    (f : α → Rat) :
    finiteMeanZero (L f) := by
  have hExpand : L f = ∑ a : α, f a • L (piSingleRat (Ω := α) a) := by
    calc
      L f = L (∑ a : α, f a • piSingleRat (Ω := α) a) := by
        rw [ratFunction_expand_piSingle (Ω := α) f]
      _ = ∑ a : α, L (f a • piSingleRat (Ω := α) a) := by
        rw [map_sum]
      _ = ∑ a : α, f a • L (piSingleRat (Ω := α) a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [map_smul]
  rw [hExpand]
  exact
      Submodule.sum_mem (finiteMeanZeroSubmodule (Ω := β)) fun a _ =>
      Submodule.smul_mem (finiteMeanZeroSubmodule (Ω := β))
        (f a) (hBasis a)

theorem linearMap_mem_submodule_of_piSingle
    {α β : Type*} [Fintype α] [DecidableEq α]
    (L : (α → Rat) →ₗ[Rat] (β → Rat))
    (U : Submodule Rat (β → Rat))
    (hBasis : ∀ a : α, L (piSingleRat (Ω := α) a) ∈ U)
    (f : α → Rat) :
    L f ∈ U := by
  have hExpand : L f = ∑ a : α, f a • L (piSingleRat (Ω := α) a) := by
    calc
      L f = L (∑ a : α, f a • piSingleRat (Ω := α) a) := by
        rw [ratFunction_expand_piSingle (Ω := α) f]
      _ = ∑ a : α, L (f a • piSingleRat (Ω := α) a) := by
        rw [map_sum]
      _ = ∑ a : α, f a • L (piSingleRat (Ω := α) a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [map_smul]
  rw [hExpand]
  exact
    Submodule.sum_mem U fun a _ =>
      Submodule.smul_mem U (f a) (hBasis a)

theorem ratLinearMapEuclideanExtension_cast
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (f : Ω → Rat) :
    ratLinearMapEuclideanExtension (Ω := Ω) T
        (functionToEuclidean (ratFunctionToReal f)) =
      functionToEuclidean (ratFunctionToReal (T f)) := by
  ext x
  unfold ratLinearMapEuclideanExtension functionToEuclidean ratFunctionToReal
  simp only
  have hExpand : T f = ∑ y : Ω, f y • T (piSingleRat (Ω := Ω) y) := by
    calc
      T f = T (∑ y : Ω, f y • piSingleRat (Ω := Ω) y) := by
        rw [ratFunction_expand_piSingle (Ω := Ω) f]
      _ = ∑ y : Ω, T (f y • piSingleRat (Ω := Ω) y) := by
        rw [map_sum]
      _ = ∑ y : Ω, f y • T (piSingleRat (Ω := Ω) y) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [map_smul]
  have hx : T f x = ∑ y : Ω, f y * T (piSingleRat (Ω := Ω) y) x := by
    have hx0 := congrFun hExpand x
    simpa [Finset.sum_apply] using hx0
  rw [hx]
  norm_num
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Rectangular realification of a finite rational linear map.  Unlike
`ratLinearMapEuclideanExtension`, the source and target finite sets may differ;
this is used for coefficient-to-function combination maps and coefficient-action
maps in the real sector bridge. -/
noncomputable def ratLinearMapRealExtension
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (T : (α → Rat) →ₗ[Rat] (β → Rat)) :
    (α → ℝ) →ₗ[ℝ] (β → ℝ) where
  toFun F := fun y : β =>
    ∑ x : α, (T (piSingleRat (Ω := α) x) y : ℝ) * F x
  map_add' F G := by
    funext y
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring_nf
  map_smul' c F := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [RingHom.id_apply]
    ring_nf

theorem ratLinearMapRealExtension_cast
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (T : (α → Rat) →ₗ[Rat] (β → Rat))
    (f : α → Rat) :
    ratLinearMapRealExtension T (ratFunctionToReal (Ω := α) f) =
      ratFunctionToReal (Ω := β) (T f) := by
  funext y
  unfold ratLinearMapRealExtension ratFunctionToReal
  have hExpand : T f = ∑ x : α, f x • T (piSingleRat (Ω := α) x) := by
    calc
      T f = T (∑ x : α, f x • piSingleRat (Ω := α) x) := by
        rw [ratFunction_expand_piSingle (Ω := α) f]
      _ = ∑ x : α, T (f x • piSingleRat (Ω := α) x) := by
        rw [map_sum]
      _ = ∑ x : α, f x • T (piSingleRat (Ω := α) x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [map_smul]
  have hy : T f y =
      ∑ x : α, f x * T (piSingleRat (Ω := α) x) y := by
    have hy0 := congrFun hExpand y
    simpa [Finset.sum_apply] using hy0
  rw [hy]
  norm_num
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- If a rational finite operator preserves the constant-one function, then its
realification preserves every real constant function. -/
theorem ratLinearMapRealExtension_const_of_map_one
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (T : (α → Rat) →ₗ[Rat] (β → Rat))
    (hTOne : T (fun _ : α => (1 : Rat)) = fun _ : β => (1 : Rat))
    (c : ℝ) :
    ratLinearMapRealExtension T (fun _ : α => c) = fun _ : β => c := by
  funext y
  unfold ratLinearMapRealExtension
  have hBasis :
      (∑ x : α, piSingleRat (Ω := α) x) =
        fun _ : α => (1 : Rat) := by
    simpa using
      (ratFunction_expand_piSingle (Ω := α) (fun _ : α => (1 : Rat)))
  have hSumFun :
      (∑ x : α, T (piSingleRat (Ω := α) x)) =
        fun _ : β => (1 : Rat) := by
    calc
      (∑ x : α, T (piSingleRat (Ω := α) x))
          = T (∑ x : α, piSingleRat (Ω := α) x) := by
            rw [map_sum]
      _ = T (fun _ : α => (1 : Rat)) := by
            rw [hBasis]
      _ = fun _ : β => (1 : Rat) := hTOne
  have hSumRat :
      (∑ x : α, T (piSingleRat (Ω := α) x) y) = (1 : Rat) := by
    simpa [Finset.sum_apply] using congrFun hSumFun y
  have hSumReal :
      (∑ x : α, (T (piSingleRat (Ω := α) x) y : ℝ)) = (1 : ℝ) := by
    exact_mod_cast hSumRat
  calc
    (∑ x : α, (T (piSingleRat (Ω := α) x) y : ℝ) * c)
        = (∑ x : α, (T (piSingleRat (Ω := α) x) y : ℝ)) * c := by
          rw [Finset.sum_mul]
    _ = c := by
          rw [hSumReal]
          ring

theorem ratLinearMapRealExtension_eq_sum_basis
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (T : (α → Rat) →ₗ[Rat] (β → Rat))
    (F : α → ℝ) :
    ratLinearMapRealExtension T F =
      ∑ x : α,
        F x • ratFunctionToReal (Ω := β) (T (piSingleRat (Ω := α) x)) := by
  funext y
  unfold ratLinearMapRealExtension ratFunctionToReal
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem ratLinearMapRealExtension_smul
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (c : Rat) (T : (α → Rat) →ₗ[Rat] (β → Rat)) :
    ratLinearMapRealExtension (c • T) =
      (c : ℝ) • ratLinearMapRealExtension T := by
  apply LinearMap.ext
  intro F
  funext y
  unfold ratLinearMapRealExtension
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  change
    (∑ x : α, ((c * T (piSingleRat (Ω := α) x) y : Rat) : ℝ) * F x) =
      (c : ℝ) *
        (∑ x : α, (T (piSingleRat (Ω := α) x) y : ℝ) * F x)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Rat.cast_mul]
  ring

theorem ratLinearMapRealExtension_id
    {α : Type*} [Fintype α] [DecidableEq α] :
    ratLinearMapRealExtension (LinearMap.id : (α → Rat) →ₗ[Rat] (α → Rat)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro F
  funext y
  unfold ratLinearMapRealExtension piSingleRat
  calc
    (∑ x : α,
        (((LinearMap.id : (α → Rat) →ₗ[Rat] (α → Rat))
          (fun z : α => if z = x then 1 else 0) y : Rat) : ℝ) * F x) =
        ∑ x : α, (if y = x then (1 : ℝ) else 0) * F x := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hyx : y = x <;> simp [hyx]
    _ = F y := by
          calc
            (∑ x : α, (if y = x then (1 : ℝ) else 0) * F x) =
                (if y = y then (1 : ℝ) else 0) * F y := by
                  apply Finset.sum_eq_single y
                  · intro x _ hxy
                    have hyx : y ≠ x := fun h => hxy h.symm
                    simp [hyx]
                  · intro hy
                    exact (hy (Finset.mem_univ y)).elim
            _ = F y := by simp

theorem ratLinearMapRealExtension_sub
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (S T : (α → Rat) →ₗ[Rat] (β → Rat)) :
    ratLinearMapRealExtension (S - T) =
      ratLinearMapRealExtension S - ratLinearMapRealExtension T := by
  apply LinearMap.ext
  intro F
  funext y
  unfold ratLinearMapRealExtension
  simp only [LinearMap.sub_apply, Pi.sub_apply]
  change
    (∑ x : α,
        ((S (piSingleRat (Ω := α) x) y -
          T (piSingleRat (Ω := α) x) y : Rat) : ℝ) * F x) =
      (∑ x : α, (S (piSingleRat (Ω := α) x) y : ℝ) * F x) -
        ∑ x : α, (T (piSingleRat (Ω := α) x) y : ℝ) * F x
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Rat.cast_sub]
  ring

theorem ratLinearMapEuclideanExtension_smul
    {α : Type*} [Fintype α] [DecidableEq α]
    (c : Rat) (T : (α → Rat) →ₗ[Rat] (α → Rat)) :
    ratLinearMapEuclideanExtension (Ω := α) (c • T) =
      (c : ℝ) • ratLinearMapEuclideanExtension (Ω := α) T := by
  apply LinearMap.ext
  intro F
  ext y
  unfold ratLinearMapEuclideanExtension functionToEuclidean
  simp only [LinearMap.smul_apply, PiLp.smul_apply,
    smul_eq_mul]
  change
    (∑ x : α, ((c * T (piSingleRat (Ω := α) x) y : Rat) : ℝ) * F x) =
      (c : ℝ) *
        (∑ x : α, (T (piSingleRat (Ω := α) x) y : ℝ) * F x)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Rat.cast_mul]
  ring

theorem ratLinearMapEuclideanExtension_id
    {α : Type*} [Fintype α] [DecidableEq α] :
    ratLinearMapEuclideanExtension
        (Ω := α)
        (LinearMap.id : (α → Rat) →ₗ[Rat] (α → Rat)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro F
  ext y
  unfold ratLinearMapEuclideanExtension functionToEuclidean piSingleRat
  simp only [LinearMap.id_apply]
  calc
    (∑ x : α,
        (((if y = x then (1 : Rat) else 0) : Rat) : ℝ) * F x) =
        ∑ x : α, (if y = x then (1 : ℝ) else 0) * F x := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hyx : y = x <;> simp [hyx]
    _ =
        (if y = y then (1 : ℝ) else 0) * F y := by
          apply Finset.sum_eq_single y
          · intro x _ hxy
            have hyx : y ≠ x := fun h => hxy h.symm
            simp [hyx]
          · intro hy
            exact (hy (Finset.mem_univ y)).elim
    _ = F y := by simp

theorem ratLinearMapEuclideanExtension_sub
    {α : Type*} [Fintype α] [DecidableEq α]
    (S T : (α → Rat) →ₗ[Rat] (α → Rat)) :
    ratLinearMapEuclideanExtension (Ω := α) (S - T) =
      ratLinearMapEuclideanExtension (Ω := α) S -
        ratLinearMapEuclideanExtension (Ω := α) T := by
  apply LinearMap.ext
  intro F
  ext y
  unfold ratLinearMapEuclideanExtension functionToEuclidean
  simp only [LinearMap.sub_apply, PiLp.sub_apply]
  change
    (∑ x : α,
        ((S (piSingleRat (Ω := α) x) y -
          T (piSingleRat (Ω := α) x) y : Rat) : ℝ) * F x) =
      (∑ x : α, (S (piSingleRat (Ω := α) x) y : ℝ) * F x) -
        ∑ x : α, (T (piSingleRat (Ω := α) x) y : ℝ) * F x
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Rat.cast_sub]
  ring

theorem ratLinearMapRealExtension_sum
    {ι α β : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] [Fintype β]
    (T : ι → (α → Rat) →ₗ[Rat] (β → Rat)) :
    ratLinearMapRealExtension (∑ i : ι, T i) =
      ∑ i : ι, ratLinearMapRealExtension (T i) := by
  apply LinearMap.ext
  intro F
  funext y
  unfold ratLinearMapRealExtension
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    Finset.sum_apply]
  calc
    (∑ x : α, ((∑ i : ι,
          T i (piSingleRat (Ω := α) x) y : Rat) : ℝ) *
        F x)
        =
      ∑ x : α, (∑ i : ι,
          (T i (piSingleRat (Ω := α) x) y : ℝ)) * F x := by
        apply Finset.sum_congr rfl
        intro x _
        norm_num
    _ =
      ∑ x : α, ∑ i : ι,
          (T i (piSingleRat (Ω := α) x) y : ℝ) * F x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_mul]
    _ =
      ∑ i : ι, ∑ x : α,
          (T i (piSingleRat (Ω := α) x) y : ℝ) * F x := by
        rw [Finset.sum_comm]

theorem ratLinearMapRealExtension_comp
    {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ]
    (S : (β → Rat) →ₗ[Rat] (γ → Rat))
    (T : (α → Rat) →ₗ[Rat] (β → Rat)) :
    ratLinearMapRealExtension (S.comp T) =
      (ratLinearMapRealExtension S).comp (ratLinearMapRealExtension T) := by
  apply LinearMap.ext
  intro F
  funext z
  unfold ratLinearMapRealExtension
  simp only [LinearMap.coe_comp, Function.comp_apply]
  have hCoeff :
      ∀ x : α,
        ((S (T (piSingleRat (Ω := α) x)) z : Rat) : ℝ) =
          ∑ y : β,
            (T (piSingleRat (Ω := α) x) y : ℝ) *
              (S (piSingleRat (Ω := β) y) z : ℝ) := by
    intro x
    have hExpand :
        S (T (piSingleRat (Ω := α) x)) =
          ∑ y : β,
            T (piSingleRat (Ω := α) x) y •
              S (piSingleRat (Ω := β) y) := by
      calc
        S (T (piSingleRat (Ω := α) x)) =
            S (∑ y : β,
              T (piSingleRat (Ω := α) x) y •
                piSingleRat (Ω := β) y) := by
              rw [ratFunction_expand_piSingle
                (Ω := β) (T (piSingleRat (Ω := α) x))]
        _ = ∑ y : β,
            S (T (piSingleRat (Ω := α) x) y •
              piSingleRat (Ω := β) y) := by
              rw [map_sum]
        _ = ∑ y : β,
            T (piSingleRat (Ω := α) x) y •
              S (piSingleRat (Ω := β) y) := by
              apply Finset.sum_congr rfl
              intro y _
              rw [map_smul]
    have hz := congrFun hExpand z
    rw [hz]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  calc
    (∑ x : α, (S (T (piSingleRat (Ω := α) x)) z : ℝ) * F x) =
        ∑ x : α,
          (∑ y : β,
            (T (piSingleRat (Ω := α) x) y : ℝ) *
              (S (piSingleRat (Ω := β) y) z : ℝ)) * F x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hCoeff x]
    _ =
        ∑ x : α, ∑ y : β,
          ((S (piSingleRat (Ω := β) y) z : ℝ) *
            ((T (piSingleRat (Ω := α) x) y : ℝ) * F x)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ =
        ∑ y : β, ∑ x : α,
          ((S (piSingleRat (Ω := β) y) z : ℝ) *
            ((T (piSingleRat (Ω := α) x) y : ℝ) * F x)) := by
          rw [Finset.sum_comm]
    _ =
        ∑ y : β,
          (S (piSingleRat (Ω := β) y) z : ℝ) *
            (∑ x : α, (T (piSingleRat (Ω := α) x) y : ℝ) * F x) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
    _ =
        (ratLinearMapRealExtension S (ratLinearMapRealExtension T F)) z := by
          rfl

/-- Pull a rational function back along a finite map. -/
noncomputable def pullbackLinearRat
    {α β : Type*} (key : β → α) :
    (α → Rat) →ₗ[Rat] (β → Rat) where
  toFun F := fun y => F (key y)
  map_add' F G := by
    rfl
  map_smul' c F := by
    rfl

/-- Pull a real function back along a finite map. -/
noncomputable def pullbackLinearReal
    {α β : Type*} (key : β → α) :
    (α → ℝ) →ₗ[ℝ] (β → ℝ) where
  toFun F := fun y => F (key y)
  map_add' F G := by
    rfl
  map_smul' c F := by
    rfl

@[simp]
theorem pullbackLinearRat_apply
    {α β : Type*} (key : β → α) (F : α → Rat) (y : β) :
    pullbackLinearRat key F y = F (key y) := rfl

@[simp]
theorem pullbackLinearReal_apply
    {α β : Type*} (key : β → α) (F : α → ℝ) (y : β) :
    pullbackLinearReal key F y = F (key y) := rfl

theorem ratLinearMapRealExtension_pullbackLinearRat
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (key : β → α) :
    ratLinearMapRealExtension (pullbackLinearRat key) =
      pullbackLinearReal key := by
  apply LinearMap.ext
  intro F
  funext y
  unfold ratLinearMapRealExtension pullbackLinearRat pullbackLinearReal
  calc
    (∑ x : α,
        ((piSingleRat (Ω := α) x (key y) : Rat) : ℝ) * F x)
        = ∑ x : α, if key y = x then F x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hxy : key y = x
          · simp [piSingleRat, hxy]
          · have hyx : x ≠ key y := fun h => hxy h.symm
            simp [piSingleRat, hxy]
    _ = F (key y) := by
          rw [Fintype.sum_eq_single (key y)]
          · simp
          · intro x hx
            have hne : key y ≠ x := fun h => hx h.symm
            simp [hne]

theorem ratLinearMapRealExtension_intertwines_pullback
    {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (key : β → α)
    (S : (α → Rat) →ₗ[Rat] (α → Rat))
    (T : (β → Rat) →ₗ[Rat] (β → Rat))
    (hIntertwine :
      ∀ F : α → Rat, T (pullbackLinearRat key F) =
        pullbackLinearRat key (S F))
    (F : α → ℝ) :
    ratLinearMapRealExtension T (pullbackLinearReal key F) =
      pullbackLinearReal key (ratLinearMapRealExtension S F) := by
  have hComp :
      T.comp (pullbackLinearRat key) = (pullbackLinearRat key).comp S := by
    apply LinearMap.ext
    intro F
    exact hIntertwine F
  calc
    ratLinearMapRealExtension T (pullbackLinearReal key F)
        =
      ratLinearMapRealExtension T
        (ratLinearMapRealExtension (pullbackLinearRat key) F) := by
        rw [ratLinearMapRealExtension_pullbackLinearRat]
    _ =
      ratLinearMapRealExtension (T.comp (pullbackLinearRat key)) F := by
        exact
          (congrArg (fun A => A F)
            (ratLinearMapRealExtension_comp T (pullbackLinearRat key))).symm
    _ =
      ratLinearMapRealExtension ((pullbackLinearRat key).comp S) F := by
        rw [hComp]
    _ =
      ratLinearMapRealExtension (pullbackLinearRat key)
        (ratLinearMapRealExtension S F) := by
        exact
          congrArg (fun A => A F)
            (ratLinearMapRealExtension_comp (pullbackLinearRat key) S)
    _ =
      pullbackLinearReal key (ratLinearMapRealExtension S F) := by
        rw [ratLinearMapRealExtension_pullbackLinearRat]

/-- The real span of a rational function subspace after coefficient extension
`Rat -> ℝ`. -/
noncomputable def ratSubmoduleRealSpan
    (U : Submodule Rat (Ω → Rat)) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ
    (Set.range fun f : U => ratFunctionToReal (Ω := Ω) f.1)

omit [Fintype Ω] [DecidableEq Ω] in
theorem ratFunctionToReal_mem_ratSubmoduleRealSpan
    (U : Submodule Rat (Ω → Rat)) {f : Ω → Rat} (hf : f ∈ U) :
    ratFunctionToReal (Ω := Ω) f ∈ ratSubmoduleRealSpan (Ω := Ω) U := by
  exact Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩

theorem ratSubmoduleRealSpan_top (F : Ω → ℝ) :
    F ∈ ratSubmoduleRealSpan (Ω := Ω) ⊤ := by
  classical
  have hExpand :
      (∑ x : Ω, F x • ratFunctionToReal (Ω := Ω)
        (piSingleRat (Ω := Ω) x)) = F := by
    funext y
    rw [Finset.sum_apply]
    unfold ratFunctionToReal piSingleRat
    calc
      (∑ x : Ω, (F x • fun z : Ω => ((if z = x then 1 else 0 : Rat) : ℝ)) y)
          = ∑ x : Ω, if y = x then F x else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hyx : y = x
            · simp [hyx]
            · simp [hyx]
      _ = F y := by
            calc
              (∑ x : Ω, if y = x then F x else 0) =
                  (if y = y then F y else 0) := by
                    apply Finset.sum_eq_single y
                    · intro x _ hxy
                      have hyx : y ≠ x := fun h => hxy h.symm
                      simp [hyx]
                    · intro hynot
                      exact (hynot (Finset.mem_univ y)).elim
              _ = F y := by simp
  rw [← hExpand]
  exact
    Submodule.sum_mem (ratSubmoduleRealSpan (Ω := Ω) ⊤) fun x _ =>
      Submodule.smul_mem (ratSubmoduleRealSpan (Ω := Ω) ⊤) (F x)
        (ratFunctionToReal_mem_ratSubmoduleRealSpan
          (Ω := Ω) ⊤ (f := piSingleRat (Ω := Ω) x) trivial)

theorem realFunction_eq_sum_ratBasis
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι Rat (Ω → Rat)) (F : Ω → ℝ) :
    F =
      ∑ i : ι,
        (∑ x : Ω,
          F x * ((b.repr (piSingleRat (Ω := Ω) x) i : Rat) : ℝ)) •
          ratFunctionToReal (Ω := Ω) (b i) := by
    classical
    funext y
    rw [Finset.sum_apply]
    symm
    calc
        (∑ i : ι,
        ((∑ x : Ω,
          F x * ((b.repr (piSingleRat (Ω := Ω) x) i : Rat) : ℝ)) •
          ratFunctionToReal (Ω := Ω) (b i)) y) =
        ∑ i : ι,
          (∑ x : Ω,
            F x * ((b.repr (piSingleRat (Ω := Ω) x) i : Rat) : ℝ)) *
            ((b i y : Rat) : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          simp [ratFunctionToReal]
        _ = ∑ i : ι, ∑ x : Ω,
          F x * (((b.repr (piSingleRat (Ω := Ω) x) i : Rat) : ℝ) *
            ((b i y : Rat) : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = ∑ x : Ω, ∑ i : ι,
          F x * (((b.repr (piSingleRat (Ω := Ω) x) i : Rat) : ℝ) *
            ((b i y : Rat) : ℝ)) := by
          rw [Finset.sum_comm]
        _ = ∑ x : Ω,
          F x *
            (∑ i : ι,
              ((b.repr (piSingleRat (Ω := Ω) x) i : Rat) : ℝ) *
                ((b i y : Rat) : ℝ)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
        _ = ∑ x : Ω, F x * ((piSingleRat (Ω := Ω) x y : Rat) : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _
          have hRat :
              (∑ i : ι,
                b.repr (piSingleRat (Ω := Ω) x) i * b i y) =
                piSingleRat (Ω := Ω) x y := by
            have h := congrFun (b.sum_repr (piSingleRat (Ω := Ω) x)) y
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
          have hReal :
              (∑ i : ι,
                ((b.repr (piSingleRat (Ω := Ω) x) i : Rat) : ℝ) *
                  ((b i y : Rat) : ℝ)) =
                ((piSingleRat (Ω := Ω) x y : Rat) : ℝ) := by
            exact_mod_cast hRat
          rw [hReal]
        _ = F y := by
          unfold piSingleRat
          calc
            (∑ x : Ω, F x * (((if y = x then 1 else 0 : Rat) : ℝ))) =
                ∑ x : Ω, if y = x then F x else 0 := by
                  apply Finset.sum_congr rfl
                  intro x _
                  by_cases hyx : y = x <;> simp [hyx]
            _ = F y := by
                  calc
                    (∑ x : Ω, if y = x then F x else 0) =
                        (if y = y then F y else 0) := by
                          apply Finset.sum_eq_single y
                          · intro x _ hxy
                            have hyx : y ≠ x := fun h => hxy h.symm
                            simp [hyx]
                          · intro hy
                            exact (hy (Finset.mem_univ y)).elim
                    _ = F y := by simp

omit [Fintype Ω] [DecidableEq Ω] in
theorem realFunction_mem_ratSubmoduleRealSpan_basis_sum
    {U : Submodule Rat (Ω → Rat)}
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι Rat U)
    {F : Ω → ℝ}
      (hF : F ∈ ratSubmoduleRealSpan (Ω := Ω) U) :
      ∃ a : ι → ℝ,
        F =
          ∑ i : ι,
            a i • ratFunctionToReal (Ω := Ω) (((b i : U) : Ω → Rat)) := by
    classical
    refine Submodule.span_induction ?base ?zero ?add ?smul hF
    · rintro _ ⟨f, rfl⟩
      refine ⟨fun i : ι => ((b.repr f i : Rat) : ℝ), ?_⟩
      have hsumU : (∑ i : ι, b.repr f i • b i) = f := by
        exact b.sum_repr f
      have hsumAmbient :
          (∑ i : ι,
              b.repr f i • (((b i : U) : Ω → Rat))) =
            ((f : U) : Ω → Rat) := by
        simp_rw [← Submodule.coe_smul_of_tower]
        rw [← Submodule.coe_sum U
          (fun i : ι => b.repr f i • b i) Finset.univ]
        exact congrArg (fun u : U => ((u : Ω → Rat))) hsumU
      funext x
      have hxRat :
          ((f : U) : Ω → Rat) x =
            ∑ i : ι,
              b.repr f i * (((b i : U) : Ω → Rat) x) := by
        have hx := congrFun hsumAmbient x
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx.symm
      have hxReal := congrArg (fun r : Rat => (r : ℝ)) hxRat
      simpa [ratFunctionToReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using hxReal
    · refine ⟨fun _i : ι => 0, ?_⟩
      simp
    · intro F G _hFmem _hGmem hF hG
      rcases hF with ⟨a, ha⟩
      rcases hG with ⟨bcoef, hb⟩
      refine ⟨fun i : ι => a i + bcoef i, ?_⟩
      rw [ha, hb]
      funext x
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ratFunctionToReal]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · intro c F _hFmem hF
      rcases hF with ⟨a, ha⟩
      refine ⟨fun i : ι => c * a i, ?_⟩
      rw [ha]
      funext x
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        ratFunctionToReal]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem ratLinearMapRealExtension_mem_ratSubmoduleRealSpan
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {U : Submodule Rat (α → Rat)} {V : Submodule Rat (β → Rat)}
    (T : (α → Rat) →ₗ[Rat] (β → Rat))
    (hT : ∀ f : α → Rat, f ∈ U → T f ∈ V)
    {F : α → ℝ}
    (hF : F ∈ ratSubmoduleRealSpan (Ω := α) U) :
    ratLinearMapRealExtension T F ∈ ratSubmoduleRealSpan (Ω := β) V := by
  classical
  let W : Submodule ℝ (α → ℝ) :=
    Submodule.comap (ratLinearMapRealExtension T)
      (ratSubmoduleRealSpan (Ω := β) V)
  have hSpan : ratSubmoduleRealSpan (Ω := α) U ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    change
      ratLinearMapRealExtension T (ratFunctionToReal (Ω := α) f.1) ∈
        ratSubmoduleRealSpan (Ω := β) V
    rw [ratLinearMapRealExtension_cast]
    exact ratFunctionToReal_mem_ratSubmoduleRealSpan
      (Ω := β) V (f := T f.1) (hT f.1 f.2)
  exact hSpan hF

theorem ratLinearMapRealExtension_eq_on_ratSubmoduleRealSpan
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {U : Submodule Rat (α → Rat)}
    (S T : (α → Rat) →ₗ[Rat] (β → Rat))
    (hEq : ∀ f : α → Rat, f ∈ U → S f = T f)
    {F : α → ℝ}
    (hF : F ∈ ratSubmoduleRealSpan (Ω := α) U) :
    ratLinearMapRealExtension S F = ratLinearMapRealExtension T F := by
  classical
  let K : Submodule ℝ (α → ℝ) :=
    LinearMap.ker (ratLinearMapRealExtension S - ratLinearMapRealExtension T)
  have hSpan : ratSubmoduleRealSpan (Ω := α) U ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro F ⟨f, rfl⟩
    change
      (ratLinearMapRealExtension S - ratLinearMapRealExtension T)
        (ratFunctionToReal (Ω := α) f.1) = 0
    rw [LinearMap.sub_apply, ratLinearMapRealExtension_cast,
      ratLinearMapRealExtension_cast, hEq f.1 f.2]
    simp
  have hKernel : F ∈ K := hSpan hF
  change
    (ratLinearMapRealExtension S - ratLinearMapRealExtension T) F = 0
      at hKernel
  rw [LinearMap.sub_apply] at hKernel
  exact sub_eq_zero.mp hKernel

omit [DecidableEq Ω] in
theorem ratSubmoduleRealSpan_meanZero_mem_inter
    {U : Submodule Rat (Ω → Rat)} {F : Ω → ℝ}
    (hFrow : F ∈ ratSubmoduleRealSpan (Ω := Ω) U)
    (hF0 : finiteMeanZeroReal F) :
    F ∈ ratSubmoduleRealSpan (Ω := Ω)
      (U ⊓ finiteMeanZeroSubmodule (Ω := Ω)) := by
  classical
  by_cases hAll :
      ∀ f : Ω → Rat, f ∈ U → finiteMeanZero f
  · have hle :
        ratSubmoduleRealSpan (Ω := Ω) U ≤
          ratSubmoduleRealSpan (Ω := Ω)
            (U ⊓ finiteMeanZeroSubmodule (Ω := Ω)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, rfl⟩
      exact
        ratFunctionToReal_mem_ratSubmoduleRealSpan
          (Ω := Ω) (U ⊓ finiteMeanZeroSubmodule (Ω := Ω))
          (f := f.1) ⟨f.2, hAll f.1 f.2⟩
    exact hle hFrow
  · push Not at hAll
    rcases hAll with ⟨f0, hf0U, hf0not⟩
    have hs0Rat : (∑ x : Ω, f0 x) ≠ 0 := by
      intro hsum
      exact hf0not hsum
    let s0 : ℝ := ((∑ x : Ω, f0 x : Rat) : ℝ)
    let g0 : Ω → ℝ := ratFunctionToReal (Ω := Ω) f0
    have hs0 : s0 ≠ 0 := by
      dsimp [s0]
      exact_mod_cast hs0Rat
    let W := ratSubmoduleRealSpan (Ω := Ω)
      (U ⊓ finiteMeanZeroSubmodule (Ω := Ω))
    have hMain :
        ∀ G : Ω → ℝ,
          G ∈ ratSubmoduleRealSpan (Ω := Ω) U →
            G - (((∑ x : Ω, G x) / s0) • g0) ∈ W := by
      intro G hG
      refine Submodule.span_induction ?base ?zero ?add ?smul hG
      · rintro _ ⟨f, rfl⟩
        let c : Rat := (∑ x : Ω, f.1 x) / (∑ x : Ω, f0 x)
        let fz : Ω → Rat := f.1 - c • f0
        have hfzU : fz ∈ U := by
          exact U.sub_mem f.2 (U.smul_mem c hf0U)
        have hfz0 : finiteMeanZero fz := by
          unfold finiteMeanZero
          dsimp [fz, c]
          change
            (∑ x : Ω,
              (f.1 x - ((∑ y : Ω, f.1 y) / (∑ y : Ω, f0 y)) * f0 x)) =
              0
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          field_simp [hs0Rat]
          ring
        have hCoeff :
            (∑ x : Ω, ratFunctionToReal (Ω := Ω) f.1 x) / s0 =
              ((c : Rat) : ℝ) := by
          dsimp [c, s0, ratFunctionToReal]
          norm_num
        have hEq :
            ratFunctionToReal (Ω := Ω) f.1 -
                (((∑ x : Ω, ratFunctionToReal (Ω := Ω) f.1 x) / s0) • g0) =
              ratFunctionToReal (Ω := Ω) fz := by
          rw [hCoeff]
          funext x
          simp [fz, g0, ratFunctionToReal]
        rw [hEq]
        exact
          ratFunctionToReal_mem_ratSubmoduleRealSpan
            (Ω := Ω) (U ⊓ finiteMeanZeroSubmodule (Ω := Ω))
            (f := fz) ⟨hfzU, hfz0⟩
      · simp [W]
      · intro G H _ _ hG hH
        have hEq :
            (G + H) - (((∑ x : Ω, (G + H) x) / s0) • g0) =
              (G - (((∑ x : Ω, G x) / s0) • g0)) +
                (H - (((∑ x : Ω, H x) / s0) • g0)) := by
          funext x
          simp [Finset.sum_add_distrib]
          ring
        rw [hEq]
        exact W.add_mem hG hH
      · intro c G _ hG
        have hEq :
            c • G - (((∑ x : Ω, (c • G) x) / s0) • g0) =
              c • (G - (((∑ x : Ω, G x) / s0) • g0)) := by
          funext x
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [← Finset.mul_sum]
          ring
        rw [hEq]
        exact W.smul_mem c hG
    have hFG : F - (((∑ x : Ω, F x) / s0) • g0) ∈ W :=
      hMain F hFrow
    have hCoeffZero : (∑ x : Ω, F x) / s0 = 0 := by
      unfold finiteMeanZeroReal at hF0
      rw [hF0]
      simp
    simpa [W, hCoeffZero] using hFG

theorem ratLinearMapRealExtension_preserves_finiteMeanZeroReal_on_ratSubmoduleRealSpan
    {U : Submodule Rat (Ω → Rat)}
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hT :
      ∀ f : Ω → Rat,
        f ∈ U → finiteMeanZero f → finiteMeanZero (T f))
    (F : Ω → ℝ)
    (hFrow : F ∈ ratSubmoduleRealSpan (Ω := Ω) U)
    (hF0 : finiteMeanZeroReal F) :
    finiteMeanZeroReal (ratLinearMapRealExtension T F) := by
  classical
  have hFinter :
      F ∈ ratSubmoduleRealSpan (Ω := Ω)
        (U ⊓ finiteMeanZeroSubmodule (Ω := Ω)) :=
    ratSubmoduleRealSpan_meanZero_mem_inter
      (Ω := Ω) (U := U) hFrow hF0
  let W : Submodule ℝ (Ω → ℝ) :=
    Submodule.comap (ratLinearMapRealExtension T)
      (finiteMeanZeroRealSubmodule (Ω := Ω))
  have hSpan :
      ratSubmoduleRealSpan (Ω := Ω)
        (U ⊓ finiteMeanZeroSubmodule (Ω := Ω)) ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    change
      finiteMeanZeroReal
        (ratLinearMapRealExtension T
          (ratFunctionToReal (Ω := Ω) f.1))
    rw [ratLinearMapRealExtension_cast]
    unfold finiteMeanZeroReal ratFunctionToReal finiteMeanZero at *
    exact_mod_cast hT f.1 f.2.1 f.2.2
  exact hSpan hFinter

theorem euclideanToFunction_ratLinearMapEuclideanExtension
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (F : EuclideanSpace ℝ Ω) :
    euclideanToFunction (ratLinearMapEuclideanExtension (Ω := Ω) T F) =
      ratLinearMapRealExtension T (euclideanToFunction F) := by
  funext x
  unfold euclideanToFunction ratLinearMapEuclideanExtension
    ratLinearMapRealExtension functionToEuclidean
  simp [PiLp.toLp_apply]

theorem ratLinearMapEuclideanExtension_comp
    (S T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) :
    ratLinearMapEuclideanExtension (Ω := Ω) (S.comp T) =
      (ratLinearMapEuclideanExtension (Ω := Ω) S).comp
        (ratLinearMapEuclideanExtension (Ω := Ω) T) := by
  apply LinearMap.ext
  intro F
  ext x
  change
    euclideanToFunction
        (ratLinearMapEuclideanExtension (Ω := Ω) (S.comp T) F) x =
      euclideanToFunction
        (ratLinearMapEuclideanExtension (Ω := Ω) S
          (ratLinearMapEuclideanExtension (Ω := Ω) T F)) x
  rw [euclideanToFunction_ratLinearMapEuclideanExtension]
  rw [euclideanToFunction_ratLinearMapEuclideanExtension]
  rw [euclideanToFunction_ratLinearMapEuclideanExtension]
  rw [ratLinearMapRealExtension_comp]
  rfl

theorem finiteInner_piSingle_left
    (x : Ω) (f : Ω → Rat) :
    finiteInner (piSingleRat (Ω := Ω) x) f = f x := by
  unfold finiteInner piSingleRat
  calc
    (∑ y : Ω, (if y = x then 1 else 0) * f y) =
        (if x = x then 1 else 0) * f x := by
          apply Finset.sum_eq_single x
          · intro y _ hyx
            have hyx' : y ≠ x := hyx
            simp [hyx']
          · intro hxnot
            exact (hxnot (Finset.mem_univ x)).elim
    _ = f x := by simp

theorem finiteInner_piSingle_right
    (x : Ω) (f : Ω → Rat) :
    finiteInner f (piSingleRat (Ω := Ω) x) = f x := by
  unfold finiteInner piSingleRat
  calc
    (∑ y : Ω, f y * if y = x then 1 else 0) =
        f x * (if x = x then 1 else 0) := by
          apply Finset.sum_eq_single x
          · intro y _ hyx
            have hyx' : y ≠ x := hyx
            simp [hyx']
          · intro hxnot
            exact (hxnot (Finset.mem_univ x)).elim
    _ = f x := by simp

theorem sum_piSingleRat (x : Ω) :
    (∑ y : Ω, piSingleRat (Ω := Ω) x y) = 1 := by
  unfold piSingleRat
  calc
    (∑ y : Ω, if y = x then (1 : Rat) else 0) =
        (if x = x then (1 : Rat) else 0) := by
          apply Finset.sum_eq_single x
          · intro y _ hyx
            have hyx' : y ≠ x := hyx
            simp [hyx']
          · intro hxnot
            exact (hxnot (Finset.mem_univ x)).elim
    _ = 1 := by simp

theorem ratLinearMapRealExtension_preserves_finiteMeanZeroReal_of_preserves_finiteMeanZero
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hT : ∀ f : Ω → Rat, finiteMeanZero f → finiteMeanZero (T f))
    (F : Ω → ℝ) :
    finiteMeanZeroReal F →
      finiteMeanZeroReal (ratLinearMapRealExtension T F) := by
  intro hF
  classical
  unfold finiteMeanZeroReal at *
  by_cases hΩ : Nonempty Ω
  · rcases hΩ with ⟨x0⟩
    let c : ℝ := ((∑ y : Ω, T (piSingleRat (Ω := Ω) x0) y : Rat) : ℝ)
    have hColumn :
        ∀ x : Ω,
          (∑ y : Ω, (T (piSingleRat (Ω := Ω) x) y : ℝ)) = c := by
      intro x
      have hMean :
          finiteMeanZero
            (piSingleRat (Ω := Ω) x - piSingleRat (Ω := Ω) x0) := by
        unfold finiteMeanZero
        change
          (∑ y : Ω,
            (piSingleRat (Ω := Ω) x y -
              piSingleRat (Ω := Ω) x0 y)) = 0
        rw [Finset.sum_sub_distrib,
          sum_piSingleRat (Ω := Ω) x,
          sum_piSingleRat (Ω := Ω) x0]
        ring
      have hProj := hT
        (piSingleRat (Ω := Ω) x - piSingleRat (Ω := Ω) x0) hMean
      unfold finiteMeanZero at hProj
      rw [map_sub] at hProj
      change
        (∑ y : Ω,
          (T (piSingleRat (Ω := Ω) x) y -
            T (piSingleRat (Ω := Ω) x0) y)) = 0 at hProj
      rw [Finset.sum_sub_distrib] at hProj
      have hRat :
          (∑ y : Ω, T (piSingleRat (Ω := Ω) x) y) =
            ∑ y : Ω, T (piSingleRat (Ω := Ω) x0) y := by
        linarith
      dsimp [c]
      exact_mod_cast hRat
    unfold ratLinearMapRealExtension
    change
      (∑ y : Ω,
        ∑ x : Ω, (T (piSingleRat (Ω := Ω) x) y : ℝ) * F x) = 0
    calc
      (∑ y : Ω,
        ∑ x : Ω, (T (piSingleRat (Ω := Ω) x) y : ℝ) * F x)
          =
        ∑ x : Ω,
          ∑ y : Ω, (T (piSingleRat (Ω := Ω) x) y : ℝ) * F x := by
            rw [Finset.sum_comm]
      _ =
        ∑ x : Ω,
          (∑ y : Ω, (T (piSingleRat (Ω := Ω) x) y : ℝ)) * F x := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_mul]
      _ = ∑ x : Ω, c * F x := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hColumn x]
      _ = c * ∑ x : Ω, F x := by
            rw [Finset.mul_sum]
      _ = 0 := by
            rw [hF]
            ring
  · unfold ratLinearMapRealExtension
    simp [not_nonempty_iff.mp hΩ]

theorem ratLinearMapEuclideanExtension_preserves_finiteMeanZeroEuclidean_of_preserves_finiteMeanZero
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hT : ∀ f : Ω → Rat, finiteMeanZero f → finiteMeanZero (T f)) :
    ∀ F : EuclideanSpace ℝ Ω,
      finiteMeanZeroEuclidean F →
        finiteMeanZeroEuclidean (ratLinearMapEuclideanExtension (Ω := Ω) T F) := by
  intro F hF
  have hReal :
      finiteMeanZeroReal
        (ratLinearMapRealExtension T (euclideanToFunction F)) :=
    ratLinearMapRealExtension_preserves_finiteMeanZeroReal_of_preserves_finiteMeanZero
      (Ω := Ω) T hT (euclideanToFunction F)
      (finiteMeanZeroReal_euclideanToFunction (Ω := Ω) hF)
  have hReal' := hReal
  unfold finiteMeanZeroReal at hReal'
  rw [← euclideanToFunction_ratLinearMapEuclideanExtension (Ω := Ω) T F] at hReal'
  unfold finiteMeanZeroEuclidean
  simpa [euclideanToFunction] using hReal'

theorem ratLinearMapRealExtension_sum_eq_of_sum_eq
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hSum : ∀ f : Ω → Rat, (∑ x : Ω, T f x) = ∑ x : Ω, f x)
    (F : Ω → ℝ) :
    (∑ x : Ω, ratLinearMapRealExtension T F x) = ∑ x : Ω, F x := by
  classical
  unfold ratLinearMapRealExtension
  calc
    (∑ x : Ω,
        ∑ y : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ) * F y)
        =
        ∑ y : Ω,
          ∑ x : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ) * F y := by
          rw [Finset.sum_comm]
    _ =
        ∑ y : Ω,
          (∑ x : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ)) * F y := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_mul]
    _ = ∑ y : Ω, (1 : ℝ) * F y := by
          apply Finset.sum_congr rfl
          intro y _
          have hColRat :
              (∑ x : Ω, T (piSingleRat (Ω := Ω) y) x) = 1 := by
            simpa [sum_piSingleRat (Ω := Ω) y] using
              hSum (piSingleRat (Ω := Ω) y)
          have hColReal :
              (∑ x : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ)) =
                (1 : ℝ) := by
            exact_mod_cast hColRat
          rw [hColReal]
    _ = ∑ y : Ω, F y := by
          simp

theorem ratLinearMapEuclideanExtension_sum_eq_of_sum_eq
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hSum : ∀ f : Ω → Rat, (∑ x : Ω, T f x) = ∑ x : Ω, f x)
    (F : EuclideanSpace ℝ Ω) :
    (∑ x : Ω,
      ratLinearMapEuclideanExtension (Ω := Ω) T F x) =
      ∑ x : Ω, F x := by
  have hReal :=
    ratLinearMapRealExtension_sum_eq_of_sum_eq
      (Ω := Ω) T hSum (euclideanToFunction F)
  change
    (∑ x : Ω,
      euclideanToFunction
        (ratLinearMapEuclideanExtension (Ω := Ω) T F) x) =
      ∑ x : Ω, euclideanToFunction F x
  rw [euclideanToFunction_ratLinearMapEuclideanExtension]
  exact hReal

theorem finiteMeanZeroEuclidean_of_ratLinearMapEuclideanExtension_eq_zero_of_sum_eq
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hSum : ∀ f : Ω → Rat, (∑ x : Ω, T f x) = ∑ x : Ω, f x)
    {F : EuclideanSpace ℝ Ω}
    (hTF : ratLinearMapEuclideanExtension (Ω := Ω) T F = 0) :
    finiteMeanZeroEuclidean F := by
  have hSumExt :=
    ratLinearMapEuclideanExtension_sum_eq_of_sum_eq
      (Ω := Ω) T hSum F
  unfold finiteMeanZeroEuclidean
  rw [← hSumExt, hTF]
  simp

theorem ratLinearMapEuclideanExtension_matrix_entry_symm
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (x y : Ω) :
    (T (piSingleRat (Ω := Ω) y) x : ℝ) =
      (T (piSingleRat (Ω := Ω) x) y : ℝ) := by
  have h :=
    hSelf (piSingleRat (Ω := Ω) x) (piSingleRat (Ω := Ω) y)
  rw [finiteInner_piSingle_left, finiteInner_piSingle_right] at h
  exact_mod_cast h

theorem ratLinearMapEuclideanExtension_finiteInnerEuclidean_selfAdjoint
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (F G : EuclideanSpace ℝ Ω) :
    finiteInnerEuclidean (ratLinearMapEuclideanExtension (Ω := Ω) T F) G =
      finiteInnerEuclidean F (ratLinearMapEuclideanExtension (Ω := Ω) T G) := by
  unfold finiteInnerEuclidean ratLinearMapEuclideanExtension functionToEuclidean
  simp only
  calc
    (∑ x : Ω,
        (∑ y : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ) * F y) * G x) =
        ∑ x : Ω, ∑ y : Ω,
          ((T (piSingleRat (Ω := Ω) y) x : ℝ) * F y) * G x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
    _ = ∑ y : Ω, ∑ x : Ω,
          ((T (piSingleRat (Ω := Ω) y) x : ℝ) * F y) * G x := by
          rw [Finset.sum_comm]
    _ = ∑ y : Ω, ∑ x : Ω,
          F y * ((T (piSingleRat (Ω := Ω) x) y : ℝ) * G x) := by
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro x _
          rw [ratLinearMapEuclideanExtension_matrix_entry_symm
            (Ω := Ω) T hSelf x y]
          ring
    _ = ∑ x : Ω, ∑ y : Ω,
          F x * ((T (piSingleRat (Ω := Ω) y) x : ℝ) * G y) := by
          rw [Finset.sum_comm]
    _ = ∑ x : Ω,
          F x * (∑ y : Ω,
            (T (piSingleRat (Ω := Ω) y) x : ℝ) * G y) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]

theorem ratLinearMapEuclideanExtension_isSymmetric
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g) :
    (ratLinearMapEuclideanExtension (Ω := Ω) T).IsSymmetric := by
  intro F G
  rw [← finiteInnerEuclidean_eq_inner
      (Ω := Ω) (ratLinearMapEuclideanExtension (Ω := Ω) T F) G,
    ← finiteInnerEuclidean_eq_inner
      (Ω := Ω) F (ratLinearMapEuclideanExtension (Ω := Ω) T G)]
  exact ratLinearMapEuclideanExtension_finiteInnerEuclidean_selfAdjoint
    (Ω := Ω) T hSelf F G

theorem ratLinearMapEuclideanExtension_preserves_finiteMeanZeroEuclidean_of_sum_eq
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hSum : ∀ f : Ω → Rat, (∑ x : Ω, T f x) = ∑ x : Ω, f x) :
    ∀ F : EuclideanSpace ℝ Ω,
      finiteMeanZeroEuclidean F →
        finiteMeanZeroEuclidean (ratLinearMapEuclideanExtension (Ω := Ω) T F) := by
  intro F hF
  unfold finiteMeanZeroEuclidean ratLinearMapEuclideanExtension functionToEuclidean at *
  simp only
  calc
    (∑ x : Ω, ∑ y : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ) * F y) =
        ∑ y : Ω, ∑ x : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ) * F y := by
          rw [Finset.sum_comm]
    _ = ∑ y : Ω, F y *
          (∑ x : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ)) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = ∑ y : Ω, F y := by
          apply Finset.sum_congr rfl
          intro y _
          have hColRat :
              (∑ x : Ω, T (piSingleRat (Ω := Ω) y) x) = 1 := by
            simpa [sum_piSingleRat (Ω := Ω) y] using
              hSum (piSingleRat (Ω := Ω) y)
          have hColReal :
              (∑ x : Ω, (T (piSingleRat (Ω := Ω) y) x : ℝ)) = 1 := by
            exact_mod_cast hColRat
          rw [hColReal]
          ring
    _ = 0 := hF

omit [DecidableEq Ω] in
theorem finiteInnerReal_ratFunctionToReal
    (f g : Ω → Rat) :
    finiteInnerReal (ratFunctionToReal f) (ratFunctionToReal g) =
      (finiteInner f g : ℝ) := by
  unfold finiteInnerReal ratFunctionToReal finiteInner
  norm_num

theorem ratLinearMapRealExtension_selfAdjoint
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hT :
      ∀ f g : Ω → Rat,
        finiteInner f (T g) = finiteInner (T f) g)
    (F G : Ω → ℝ) :
    finiteInnerReal F (ratLinearMapRealExtension T G) =
      finiteInnerReal (ratLinearMapRealExtension T F) G := by
  classical
  have hEntry :
      ∀ x y : Ω,
        ((T (piSingleRat (Ω := Ω) x) y : Rat) : ℝ) =
          ((T (piSingleRat (Ω := Ω) y) x : Rat) : ℝ) := by
    intro x y
    have hRat :
        T (piSingleRat (Ω := Ω) x) y =
          T (piSingleRat (Ω := Ω) y) x := by
      have h :=
        hT (piSingleRat (Ω := Ω) y) (piSingleRat (Ω := Ω) x)
      simpa [finiteInner_piSingle_left, finiteInner_piSingle_right] using h
    exact_mod_cast hRat
  unfold finiteInnerReal ratLinearMapRealExtension
  calc
    (∑ y : Ω, F y *
        (∑ x : Ω,
          (T (piSingleRat (Ω := Ω) x) y : ℝ) * G x))
        =
      ∑ y : Ω, ∑ x : Ω,
        F y * ((T (piSingleRat (Ω := Ω) x) y : ℝ) * G x) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.mul_sum]
    _ =
      ∑ x : Ω, ∑ y : Ω,
        F y * ((T (piSingleRat (Ω := Ω) x) y : ℝ) * G x) := by
        rw [Finset.sum_comm]
    _ =
      ∑ x : Ω, ∑ y : Ω,
        ((T (piSingleRat (Ω := Ω) y) x : ℝ) * F y) * G x := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [hEntry x y]
        ring
    _ =
      ∑ x : Ω,
        (∑ y : Ω,
          (T (piSingleRat (Ω := Ω) y) x : ℝ) * F y) * G x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_mul]

omit [DecidableEq Ω] in
theorem finiteMeanZeroReal_ratFunctionToReal
    {f : Ω → Rat} (hf : finiteMeanZero f) :
    finiteMeanZeroReal (ratFunctionToReal f) := by
  unfold finiteMeanZeroReal ratFunctionToReal finiteMeanZero at *
  exact_mod_cast hf

noncomputable def finiteUniformHeatBath (f : Ω → Rat) (_x : Ω) : Rat :=
  finiteMean f

omit [DecidableEq Ω] in
theorem finiteUniformHeatBath_kills_meanZero
    (f : Ω → Rat) (hf0 : finiteMeanZero f) :
    finiteUniformHeatBath f = 0 := by
  funext x
  unfold finiteUniformHeatBath finiteMean finiteMeanZero at *
  rw [hf0]
  simp

noncomputable def finiteVariance (f : Ω → Rat) : Rat :=
  ∑ x : Ω, (f x - finiteMean f) ^ 2

def constantOn (S : Finset Ω) (f : Ω → Rat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x = f y

noncomputable def finsetAverage (S : Finset Ω) (f : Ω → Rat) : Rat :=
  (∑ x ∈ S, f x) / (S.card : Rat)

noncomputable def finsetAverageReal (S : Finset Ω) (f : Ω → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / (S.card : ℝ)

omit [Fintype Ω] [DecidableEq Ω] in
theorem finsetAverage_eq_of_constantOn {S : Finset Ω} {f : Ω → Rat}
    {c : Rat} (hS : S.Nonempty) (hf : ∀ x ∈ S, f x = c) :
    finsetAverage S f = c := by
  unfold finsetAverage
  have hSum : (∑ x ∈ S, f x) = S.card * c := by
    calc
      (∑ x ∈ S, f x) = ∑ x ∈ S, c := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hf x hx
      _ = S.card * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hCardPosNat : 0 < S.card := Finset.card_pos.mpr hS
  have hCardNe : (S.card : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hCardPosNat)
  rw [hSum]
  field_simp [hCardNe]

omit [Fintype Ω] [DecidableEq Ω] in
theorem finsetAverageReal_eq_of_constantOn {S : Finset Ω} {f : Ω → ℝ}
    {c : ℝ} (hS : S.Nonempty) (hf : ∀ x ∈ S, f x = c) :
    finsetAverageReal S f = c := by
  unfold finsetAverageReal
  have hSum : (∑ x ∈ S, f x) = S.card * c := by
    calc
      (∑ x ∈ S, f x) = ∑ x ∈ S, c := by
        apply Finset.sum_congr rfl
        intro x hx
        exact hf x hx
      _ = S.card * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hCardPosNat : 0 < S.card := Finset.card_pos.mpr hS
  have hCardNe : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hCardPosNat)
  rw [hSum]
  field_simp [hCardNe]

noncomputable def fiberFinset {β : Type*} [DecidableEq β]
    (key : Ω → β) (b : β) : Finset Ω :=
  Finset.univ.filter fun x => key x = b

omit [DecidableEq Ω] in
theorem mem_fiberFinset {β : Type*} [DecidableEq β]
    {key : Ω → β} {b : β} {x : Ω} :
    x ∈ fiberFinset key b ↔ key x = b := by
  unfold fiberFinset
  simp

omit [DecidableEq Ω] in
theorem sum_fiberFinset_eq_subtype
    {β : Type*} [DecidableEq β]
    (key : Ω → β) (b : β) (F : Ω → Rat) :
    (∑ x ∈ fiberFinset key b, F x) =
      ∑ x : {x : Ω // key x = b}, F x.1 := by
  unfold fiberFinset
  simpa using
    (Finset.sum_subtype
      (s := (Finset.univ.filter fun x : Ω => key x = b))
      (h := by intro x; simp)
      (f := F))

omit [DecidableEq Ω] in
theorem fiberFinset_nonempty_at {β : Type*} [DecidableEq β]
    (key : Ω → β) (x : Ω) :
    (fiberFinset key (key x)).Nonempty := by
  exact ⟨x, (mem_fiberFinset (key := key) (b := key x) (x := x)).mpr rfl⟩

/-- Conditional expectation onto the finite partition generated by `key`, under
the uniform measure on `Ω`. -/
noncomputable def finiteCondExp {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → Rat) (x : Ω) : Rat :=
  finsetAverage (fiberFinset key (key x)) f

noncomputable def finiteCondExpReal {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → ℝ) (x : Ω) : ℝ :=
  finsetAverageReal (fiberFinset key (key x)) f

noncomputable def finiteCondExpRealLinear {β : Type*} [DecidableEq β]
    (key : Ω → β) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f := finiteCondExpReal key f
  map_add' F G := by
    funext x
    unfold finiteCondExpReal finsetAverageReal
    let S := fiberFinset key (key x)
    change (∑ y ∈ S, (F y + G y)) / (S.card : ℝ) =
      (∑ y ∈ S, F y) / (S.card : ℝ) +
        (∑ y ∈ S, G y) / (S.card : ℝ)
    rw [Finset.sum_add_distrib]
    ring
  map_smul' c F := by
    funext x
    unfold finiteCondExpReal finsetAverageReal
    let S := fiberFinset key (key x)
    change (∑ y ∈ S, c * F y) / (S.card : ℝ) =
      c * ((∑ y ∈ S, F y) / (S.card : ℝ))
    rw [← Finset.mul_sum]
    ring

noncomputable def finiteCondExpResidualReal {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → ℝ) : Ω → ℝ :=
  f - finiteCondExpReal key f

noncomputable def finiteCondExpResidualRealLinear {β : Type*} [DecidableEq β]
    (key : Ω → β) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
  LinearMap.id - finiteCondExpRealLinear key

omit [DecidableEq Ω] in
theorem finiteCondExpResidualReal_eq_zero_constant_on_fiber
    {β : Type*} [DecidableEq β] {key : Ω → β} {f : Ω → ℝ}
    (hResidual : finiteCondExpResidualReal key f = 0)
    {x y : Ω} (hxy : key x = key y) :
    f x = f y := by
  have hx := congrFun hResidual x
  have hy := congrFun hResidual y
  unfold finiteCondExpResidualReal at hx hy
  have hxAvg : f x = finiteCondExpReal key f x := sub_eq_zero.mp hx
  have hyAvg : f y = finiteCondExpReal key f y := sub_eq_zero.mp hy
  rw [hxAvg, hyAvg]
  unfold finiteCondExpReal
  have hSet :
      fiberFinset key (key x) = fiberFinset key (key y) := by
    rw [hxy]
  rw [hSet]

omit [DecidableEq Ω] in
theorem finiteCondExp_const_eq_finiteUniformHeatBath
    (f : Ω → Rat) :
    finiteCondExp (fun _x : Ω => PUnit.unit) f =
      finiteUniformHeatBath f := by
  funext x
  unfold finiteCondExp finiteUniformHeatBath finiteMean finsetAverage fiberFinset
  simp

noncomputable def finiteCondExpLinear {β : Type*} [DecidableEq β]
    (key : Ω → β) : (Ω → Rat) →ₗ[Rat] (Ω → Rat) where
  toFun f := finiteCondExp key f
  map_add' f g := by
    funext x
    unfold finiteCondExp finsetAverage
    let S := fiberFinset key (key x)
    change (∑ y ∈ S, (f y + g y)) / (S.card : Rat) =
      (∑ y ∈ S, f y) / (S.card : Rat) + (∑ y ∈ S, g y) / (S.card : Rat)
    rw [Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    funext x
    unfold finiteCondExp finsetAverage
    let S := fiberFinset key (key x)
    change (∑ y ∈ S, c * f y) / (S.card : Rat) =
      c * ((∑ y ∈ S, f y) / (S.card : Rat))
    rw [← Finset.mul_sum]
    ring

omit [DecidableEq Ω] in
@[simp]
theorem finiteCondExpLinear_apply {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → Rat) (x : Ω) :
    finiteCondExpLinear key f x = finiteCondExp key f x := rfl

omit [DecidableEq Ω] in
theorem finiteCondExp_eq_of_factors {β : Type*} [DecidableEq β]
    {key : Ω → β} {f : Ω → Rat} {F : β → Rat}
    (hf : ∀ x, f x = F (key x)) :
    finiteCondExp key f = f := by
  funext x
  unfold finiteCondExp
  have hAvg :
      finsetAverage (fiberFinset key (key x)) f = F (key x) :=
    finsetAverage_eq_of_constantOn
      (fiberFinset_nonempty_at key x)
      (fun y hy => by
        rw [hf y]
        have hy' : key y = key x :=
          (mem_fiberFinset (key := key) (b := key x) (x := y)).mp hy
        rw [hy'])
  rw [hAvg, hf x]

omit [DecidableEq Ω] in
theorem finiteCondExp_eq_of_key_eq {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → Rat) {x y : Ω}
    (hxy : key y = key x) :
    finiteCondExp key f y = finiteCondExp key f x := by
  unfold finiteCondExp
  rw [hxy]

omit [DecidableEq Ω] in
theorem finiteCondExp_eq_of_constantOn_fibers {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → Rat)
    (hConst : ∀ x y : Ω, key y = key x → f y = f x) :
    finiteCondExp key f = f := by
  funext x
  unfold finiteCondExp
  exact
    finsetAverage_eq_of_constantOn
      (fiberFinset_nonempty_at key x)
      (by
        intro y hy
        exact hConst x y
          ((mem_fiberFinset (key := key) (b := key x) (x := y)).mp hy))

omit [DecidableEq Ω] in
theorem finiteCondExp_eq_of_same_fibers
    {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (key₁ : Ω → β) (key₂ : Ω → γ)
    (hFib : ∀ x y : Ω, key₁ y = key₁ x ↔ key₂ y = key₂ x)
    (f : Ω → Rat) :
    finiteCondExp key₁ f = finiteCondExp key₂ f := by
  funext x
  unfold finiteCondExp
  have hSet :
      fiberFinset key₁ (key₁ x) = fiberFinset key₂ (key₂ x) := by
    ext y
    simp [mem_fiberFinset, hFib x y]
  rw [hSet]

omit [DecidableEq Ω] in
theorem finiteCondExp_idempotent {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → Rat) :
    finiteCondExp key (finiteCondExp key f) = finiteCondExp key f := by
  apply finiteCondExp_eq_of_factors
    (F := fun b => finsetAverage (fiberFinset key b) f)
  intro x
  rfl

omit [DecidableEq Ω] in
theorem finiteCondExp_eq_zero_iff_fiber_sum_eq_zero
    {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → Rat) :
    finiteCondExp key f = 0 ↔
      ∀ x : Ω, (∑ y ∈ fiberFinset key (key x), f y) = 0 := by
  constructor
  · intro h x
    have hx := congrFun h x
    unfold finiteCondExp finsetAverage at hx
    have hCardPosNat : 0 < (fiberFinset key (key x)).card :=
      Finset.card_pos.mpr (fiberFinset_nonempty_at key x)
    have hCardNe : ((fiberFinset key (key x)).card : Rat) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hCardPosNat)
    have hx' :
        (∑ y ∈ fiberFinset key (key x), f y) /
            ((fiberFinset key (key x)).card : Rat) = 0 := hx
    field_simp [hCardNe] at hx'
    simpa using hx'
  · intro h
    funext x
    unfold finiteCondExp finsetAverage
    rw [h x]
    simp

omit [DecidableEq Ω] in
theorem sum_fiberFinset_eq_sum_univ
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F : Ω → Rat) :
    (∑ b : β, ∑ x ∈ fiberFinset key b, F x) =
      ∑ x : Ω, F x := by
  have hExpand :
      ∀ b : β, (∑ x ∈ fiberFinset key b, F x) =
        ∑ x : Ω, if key x = b then F x else 0 := by
    intro b
    unfold fiberFinset
    rw [← Finset.sum_filter]
  calc
    (∑ b : β, ∑ x ∈ fiberFinset key b, F x) =
        ∑ b : β, ∑ x : Ω, if key x = b then F x else 0 := by
          apply Finset.sum_congr rfl
          intro b _
          exact hExpand b
    _ = ∑ x : Ω, ∑ b : β, if key x = b then F x else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ x : Ω, F x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Fintype.sum_eq_single (key x)]
          · simp
          · intro b hb
            have hne : key x ≠ b := fun h => hb h.symm
            simp [hne]

noncomputable def fiberWeightedInner
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F G : β → Rat) : Rat :=
  ∑ b : β, ((fiberFinset key b).card : Rat) * F b * G b

omit [DecidableEq Ω] in
theorem finiteInner_pullback_eq_fiberWeightedInner
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F G : β → Rat) :
    finiteInner (fun x : Ω => F (key x)) (fun x : Ω => G (key x)) =
      fiberWeightedInner key F G := by
  unfold finiteInner fiberWeightedInner
  rw [← sum_fiberFinset_eq_sum_univ (Ω := Ω) key
    (fun x : Ω => F (key x) * G (key x))]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ x ∈ fiberFinset key b, F (key x) * G (key x))
        = ∑ x ∈ fiberFinset key b, F b * G b := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(mem_fiberFinset (key := key) (b := b) (x := x)).mp hx]
    _ = ((fiberFinset key b).card : Rat) * F b * G b := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

omit [DecidableEq Ω] in
theorem sum_fiberFinset_eq_sum_univ_real
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F : Ω → ℝ) :
    (∑ b : β, ∑ x ∈ fiberFinset key b, F x) =
      ∑ x : Ω, F x := by
  have hExpand :
      ∀ b : β, (∑ x ∈ fiberFinset key b, F x) =
        ∑ x : Ω, if key x = b then F x else 0 := by
    intro b
    unfold fiberFinset
    rw [← Finset.sum_filter]
  calc
    (∑ b : β, ∑ x ∈ fiberFinset key b, F x) =
        ∑ b : β, ∑ x : Ω, if key x = b then F x else 0 := by
          apply Finset.sum_congr rfl
          intro b _
          exact hExpand b
    _ = ∑ x : Ω, ∑ b : β, if key x = b then F x else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ x : Ω, F x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Fintype.sum_eq_single (key x)]
          · simp
          · intro b hb
            have hne : key x ≠ b := fun h => hb h.symm
            simp [hne]

noncomputable def fiberWeightedSumReal
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F : β → ℝ) : ℝ :=
  ∑ b : β, ((fiberFinset key b).card : ℝ) * F b

noncomputable def fiberWeightedInnerReal
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F G : β → ℝ) : ℝ :=
  ∑ b : β, ((fiberFinset key b).card : ℝ) * F b * G b

def fiberWeightedMeanZeroReal
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F : β → ℝ) : Prop :=
  fiberWeightedSumReal key F = 0

omit [DecidableEq Ω] in
theorem sum_pullback_eq_fiberWeightedSumReal
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F : β → ℝ) :
    (∑ x : Ω, F (key x)) = fiberWeightedSumReal key F := by
  unfold fiberWeightedSumReal
  rw [← sum_fiberFinset_eq_sum_univ_real (Ω := Ω) key
    (fun x : Ω => F (key x))]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ x ∈ fiberFinset key b, F (key x))
        = ∑ x ∈ fiberFinset key b, F b := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(mem_fiberFinset (key := key) (b := b) (x := x)).mp hx]
    _ = ((fiberFinset key b).card : ℝ) * F b := by
          rw [Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq Ω] in
theorem finiteMeanZeroReal_pullback_iff_fiberWeightedMeanZeroReal
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F : β → ℝ) :
    finiteMeanZeroReal (fun x : Ω => F (key x)) ↔
      fiberWeightedMeanZeroReal key F := by
  unfold finiteMeanZeroReal fiberWeightedMeanZeroReal
  rw [sum_pullback_eq_fiberWeightedSumReal (Ω := Ω) key F]

omit [DecidableEq Ω] in
theorem finiteMeanZeroReal_pullbackLinearReal_iff_fiberWeightedMeanZeroReal
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F : β → ℝ) :
    finiteMeanZeroReal (pullbackLinearReal key F) ↔
      fiberWeightedMeanZeroReal key F := by
  change finiteMeanZeroReal (fun x : Ω => F (key x)) ↔
    fiberWeightedMeanZeroReal key F
  exact finiteMeanZeroReal_pullback_iff_fiberWeightedMeanZeroReal
    (Ω := Ω) key F

omit [DecidableEq Ω] in
theorem finiteInnerReal_pullback_eq_fiberWeightedInnerReal
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F G : β → ℝ) :
    finiteInnerReal (fun x : Ω => F (key x)) (fun x : Ω => G (key x)) =
      fiberWeightedInnerReal key F G := by
  unfold finiteInnerReal fiberWeightedInnerReal
  rw [← sum_fiberFinset_eq_sum_univ_real (Ω := Ω) key
    (fun x : Ω => F (key x) * G (key x))]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ x ∈ fiberFinset key b, F (key x) * G (key x))
        = ∑ x ∈ fiberFinset key b, F b * G b := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(mem_fiberFinset (key := key) (b := b) (x := x)).mp hx]
    _ = ((fiberFinset key b).card : ℝ) * F b * G b := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

omit [DecidableEq Ω] in
theorem finiteInnerReal_pullbackLinearReal_eq_fiberWeightedInnerReal
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (F G : β → ℝ) :
    finiteInnerReal (pullbackLinearReal key F) (pullbackLinearReal key G) =
      fiberWeightedInnerReal key F G := by
  change finiteInnerReal (fun x : Ω => F (key x))
      (fun x : Ω => G (key x)) =
    fiberWeightedInnerReal key F G
  exact finiteInnerReal_pullback_eq_fiberWeightedInnerReal (Ω := Ω) key F G

section FiniteDimensionalIntertwining

/-- A finite-dimensional replacement for the quotient/intertwining step used
in Lemma 5.9.  If `L u` is a nonzero eigenvector in the image and the
coefficient operator `M` preserves `ker L`, then the same eigenvalue has a
genuine nonzero eigenvector upstairs.  The proof avoids characteristic
polynomials: either `M - λI` has a kernel vector on `ker L`, or it is
surjective on `ker L` and one corrects the lift `u`. -/
theorem exists_eigenvector_of_mod_kernel
    {U W : Type*} [AddCommGroup U] [Module Rat U]
    [AddCommGroup W] [Module Rat W] [FiniteDimensional Rat U]
    (L : U →ₗ[Rat] W) (M : U →ₗ[Rat] U) (lambda : Rat)
    (hKerInv : ∀ v : U, L v = 0 → L (M v) = 0)
    (u : U) (hu : L u ≠ 0)
    (hmod : L (M u - lambda • u) = 0) :
    ∃ v : U, v ≠ 0 ∧ M v = lambda • v := by
  let N : U →ₗ[Rat] U := M - lambda • LinearMap.id
  let K : Submodule Rat U := L.ker
  have hN_mem : ∀ x : K, N x ∈ K := by
    intro x
    change L (N (x : U)) = 0
    have hx : L (x : U) = 0 := by
      exact x.property
    simp [N, hKerInv (x : U) hx, hx]
  let NK : K →ₗ[Rat] K :=
    { toFun := fun x => ⟨N (x : U), hN_mem x⟩
      map_add' := by
        intro x y
        ext
        exact N.map_add (x : U) (y : U)
      map_smul' := by
        intro c x
        ext
        exact N.map_smul c (x : U) }
  by_cases hker : LinearMap.ker NK = ⊥
  · have hinj : Function.Injective NK := (LinearMap.ker_eq_bot).mp hker
    have hsurj : Function.Surjective NK := LinearMap.surjective_of_injective hinj
    have hNu_mem : N u ∈ K := by
      change L (N u) = 0
      simpa [N] using hmod
    rcases hsurj ⟨-N u, K.neg_mem hNu_mem⟩ with ⟨k, hk⟩
    refine ⟨u + (k : U), ?_, ?_⟩
    · intro hzero
      have hLzero : L (u + (k : U)) = 0 := by
        rw [hzero]
        simp
      have hkL : L (k : U) = 0 := by
        exact k.property
      have hu_zero : L u = 0 := by
        simpa [hkL] using hLzero
      exact hu hu_zero
    · have hk_coe : (NK k : U) = -N u := congrArg Subtype.val hk
      have hNzero : N (u + (k : U)) = 0 := by
        calc
          N (u + (k : U)) = N u + N (k : U) := N.map_add u (k : U)
          _ = N u + (NK k : U) := rfl
          _ = N u + -N u := by rw [hk_coe]
          _ = 0 := by simp
      have hSub : M (u + (k : U)) - lambda • (u + (k : U)) = 0 := by
        simpa [N] using hNzero
      exact sub_eq_zero.mp hSub
  · rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨k, hk_mem, hk_ne⟩
    refine ⟨(k : U), ?_, ?_⟩
    · intro hk0
      exact hk_ne (Subtype.ext hk0)
    · have hkNK : NK k = 0 := (LinearMap.mem_ker).mp hk_mem
      have hNzero : N (k : U) = 0 := by
        have hNKcoe : (NK k : U) = 0 := congrArg Subtype.val hkNK
        calc
          N (k : U) = (NK k : U) := rfl
          _ = 0 := hNKcoe
      have hSub : M (k : U) - lambda • (k : U) = 0 := by
        simpa [N] using hNzero
      exact sub_eq_zero.mp hSub

/-- Real version of `exists_eigenvector_of_mod_kernel`.  This is the finite
linear-algebra quotient step needed when the sector eigenvector lives in the
realification of a rational coefficient space. -/
theorem exists_real_eigenvector_of_mod_kernel
    {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ U]
    (L : U →ₗ[ℝ] W) (M : U →ₗ[ℝ] U) (lambda : ℝ)
    (hKerInv : ∀ v : U, L v = 0 → L (M v) = 0)
    (u : U) (hu : L u ≠ 0)
    (hmod : L (M u - lambda • u) = 0) :
    ∃ v : U, v ≠ 0 ∧ M v = lambda • v := by
  let N : U →ₗ[ℝ] U := M - lambda • LinearMap.id
  let K : Submodule ℝ U := L.ker
  have hN_mem : ∀ x : K, N x ∈ K := by
    intro x
    change L (N (x : U)) = 0
    have hx : L (x : U) = 0 := by
      exact x.property
    simp [N, hKerInv (x : U) hx, hx]
  let NK : K →ₗ[ℝ] K :=
    { toFun := fun x => ⟨N (x : U), hN_mem x⟩
      map_add' := by
        intro x y
        ext
        exact N.map_add (x : U) (y : U)
      map_smul' := by
        intro c x
        ext
        exact N.map_smul c (x : U) }
  by_cases hker : LinearMap.ker NK = ⊥
  · have hinj : Function.Injective NK := (LinearMap.ker_eq_bot).mp hker
    have hsurj : Function.Surjective NK := LinearMap.surjective_of_injective hinj
    have hNu_mem : N u ∈ K := by
      change L (N u) = 0
      simpa [N] using hmod
    rcases hsurj ⟨-N u, K.neg_mem hNu_mem⟩ with ⟨k, hk⟩
    refine ⟨u + (k : U), ?_, ?_⟩
    · intro hzero
      have hLzero : L (u + (k : U)) = 0 := by
        rw [hzero]
        simp
      have hkL : L (k : U) = 0 := by
        exact k.property
      have hu_zero : L u = 0 := by
        simpa [hkL] using hLzero
      exact hu hu_zero
    · have hk_coe : (NK k : U) = -N u := congrArg Subtype.val hk
      have hNzero : N (u + (k : U)) = 0 := by
        calc
          N (u + (k : U)) = N u + N (k : U) := N.map_add u (k : U)
          _ = N u + (NK k : U) := rfl
          _ = N u + -N u := by rw [hk_coe]
          _ = 0 := by simp
      have hSub : M (u + (k : U)) - lambda • (u + (k : U)) = 0 := by
        simpa [N] using hNzero
      exact sub_eq_zero.mp hSub
  · rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨k, hk_mem, hk_ne⟩
    refine ⟨(k : U), ?_, ?_⟩
    · intro hk0
      exact hk_ne (Subtype.ext hk0)
    · have hkNK : NK k = 0 := (LinearMap.mem_ker).mp hk_mem
      have hNzero : N (k : U) = 0 := by
        have hNKcoe : (NK k : U) = 0 := congrArg Subtype.val hkNK
        calc
          N (k : U) = (NK k : U) := rfl
          _ = 0 := hNKcoe
      have hSub : M (k : U) - lambda • (k : U) = 0 := by
        simpa [N] using hNzero
      exact sub_eq_zero.mp hSub

end FiniteDimensionalIntertwining

end FiniteProbability

end KTV.Johnson
