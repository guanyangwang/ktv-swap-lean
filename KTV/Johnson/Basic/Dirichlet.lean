import KTV.Johnson.Basic.MarkovKernel

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

section FiniteProbability

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-!
### Finite operator and Dirichlet-form layer

Sections 3 and 4 use only finite-state reversible operators.  The following
definitions keep the Dirichlet-form and generator comparisons at that level,
so the later triangle-reduction arithmetic is not just a standalone scalar
lemma.
-/

noncomputable def finiteOperatorSquareNorm
    (T : (Ω → Rat) → (Ω → Rat)) (f : Ω → Rat) : Rat :=
  finiteInner (T f) (T f)

noncomputable def operatorConvexCombination
    (scale : Rat) (T : (Ω → Rat) → (Ω → Rat))
    (f : Ω → Rat) (x : Ω) : Rat :=
  ((1 : Rat) - scale) * f x + scale * T f x

omit [DecidableEq Ω] in
theorem finiteInner_comm (f g : Ω → Rat) :
    finiteInner f g = finiteInner g f := by
  unfold finiteInner
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [DecidableEq Ω] in
theorem finiteInner_smul_left (c : Rat) (f g : Ω → Rat) :
    finiteInner (c • f) g = c * finiteInner f g := by
  unfold finiteInner
  calc
    (∑ x : Ω, (c • f) x * g x) =
        ∑ x : Ω, c * (f x * g x) := by
          apply Finset.sum_congr rfl
          intro x _
          change c * f x * g x = c * (f x * g x)
          ring
    _ = c * ∑ x : Ω, f x * g x := by
          rw [Finset.mul_sum]

omit [DecidableEq Ω] in
theorem finiteInner_smul_right (c : Rat) (f g : Ω → Rat) :
    finiteInner f (c • g) = c * finiteInner f g := by
  unfold finiteInner
  calc
    (∑ x : Ω, f x * (c • g) x) =
        ∑ x : Ω, c * (f x * g x) := by
          apply Finset.sum_congr rfl
          intro x _
          change f x * (c * g x) = c * (f x * g x)
          ring
    _ = c * ∑ x : Ω, f x * g x := by
          rw [Finset.mul_sum]

omit [DecidableEq Ω] in
theorem finiteInner_smul_smul (c d : Rat) (f g : Ω → Rat) :
    finiteInner (c • f) (d • g) = c * d * finiteInner f g := by
  rw [finiteInner_smul_left, finiteInner_smul_right]
  ring

omit [DecidableEq Ω] in
theorem finiteInner_add_left (f g h : Ω → Rat) :
    finiteInner (f + g) h = finiteInner f h + finiteInner g h := by
  unfold finiteInner
  calc
    (∑ x : Ω, (f + g) x * h x) =
        ∑ x : Ω, (f x * h x + g x * h x) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [Pi.add_apply]
          ring
    _ = (∑ x : Ω, f x * h x) + ∑ x : Ω, g x * h x := by
          rw [Finset.sum_add_distrib]

omit [DecidableEq Ω] in
theorem finiteInner_add_right (f g h : Ω → Rat) :
    finiteInner f (g + h) = finiteInner f g + finiteInner f h := by
  rw [finiteInner_comm f (g + h), finiteInner_add_left, finiteInner_comm g f,
    finiteInner_comm h f]

omit [DecidableEq Ω] in
theorem finiteInner_fintype_sum_left
    {ι : Type*} [Fintype ι] (F : ι → Ω → Rat) (g : Ω → Rat) :
    finiteInner (∑ a : ι, F a) g =
      ∑ a : ι, finiteInner (F a) g := by
  unfold finiteInner
  calc
    (∑ x : Ω, (∑ a : ι, F a) x * g x) =
        ∑ x : Ω, (∑ a : ι, F a x) * g x := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = ∑ x : Ω, ∑ a : ι, F a x * g x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
    _ = ∑ a : ι, ∑ x : Ω, F a x * g x := by
      rw [Finset.sum_comm]

omit [DecidableEq Ω] in
theorem finiteInner_fintype_sum_right
    {ι : Type*} [Fintype ι] (f : Ω → Rat) (G : ι → Ω → Rat) :
    finiteInner f (∑ a : ι, G a) =
      ∑ a : ι, finiteInner f (G a) := by
  unfold finiteInner
  calc
    (∑ x : Ω, f x * (∑ a : ι, G a) x) =
        ∑ x : Ω, f x * (∑ a : ι, G a x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = ∑ x : Ω, ∑ a : ι, f x * G a x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    _ = ∑ a : ι, ∑ x : Ω, f x * G a x := by
      rw [Finset.sum_comm]

omit [DecidableEq Ω] in
theorem finiteInner_finset_sum_left {α : Type*}
    (s : Finset α) (F : α → Ω → Rat) (g : Ω → Rat) :
    finiteInner (∑ a ∈ s, F a) g =
      ∑ a ∈ s, finiteInner (F a) g := by
  unfold finiteInner
  calc
    (∑ x : Ω, (∑ a ∈ s, F a) x * g x) =
        ∑ x : Ω, (∑ a ∈ s, F a x) * g x := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = ∑ x : Ω, ∑ a ∈ s, F a x * g x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
    _ = ∑ a ∈ s, ∑ x : Ω, F a x * g x := by
      rw [Finset.sum_comm]

omit [DecidableEq Ω] in
theorem finiteInner_finset_sum_right {α : Type*}
    (f : Ω → Rat) (s : Finset α) (G : α → Ω → Rat) :
    finiteInner f (∑ a ∈ s, G a) =
      ∑ a ∈ s, finiteInner f (G a) := by
  unfold finiteInner
  calc
    (∑ x : Ω, f x * (∑ a ∈ s, G a) x) =
        ∑ x : Ω, f x * (∑ a ∈ s, G a x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = ∑ x : Ω, ∑ a ∈ s, f x * G a x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    _ = ∑ a ∈ s, ∑ x : Ω, f x * G a x := by
      rw [Finset.sum_comm]

noncomputable def finiteInnerLeftKernelSubmodule (g : Ω → Rat) :
    Submodule Rat (Ω → Rat) where
  carrier := {f | finiteInner f g = 0}
  zero_mem' := by
    simp [finiteInner]
  add_mem' := by
    intro f h hf hh
    change finiteInner (f + h) g = 0
    rw [finiteInner_add_left, hf, hh]
    ring
  smul_mem' := by
    intro c f hf
    change finiteInner (c • f) g = 0
    rw [finiteInner_smul_left, hf]
    ring

noncomputable def finiteInnerRightKernelSubmodule (f : Ω → Rat) :
    Submodule Rat (Ω → Rat) where
  carrier := {g | finiteInner f g = 0}
  zero_mem' := by
    simp [finiteInner]
  add_mem' := by
    intro g h hg hh
    change finiteInner f (g + h) = 0
    rw [finiteInner_add_right, hg, hh]
    ring
  smul_mem' := by
    intro c g hg
    change finiteInner f (c • g) = 0
    rw [finiteInner_smul_right, hg]
    ring

omit [Fintype Ω] [DecidableEq Ω] in
/-- Finite-dimensional real spectral bridge for Rayleigh bounds.  This is the
honest spectral-theorem step: for a real symmetric operator, an upper bound on
all real eigenvalues gives the corresponding quadratic-form/Rayleigh upper
bound for every vector. -/
theorem real_inner_apply_le_of_isSymmetric_eigenvalue_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) {bound : ℝ}
    (hSymm : T.IsSymmetric)
    (hEig : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → μ ≤ bound) :
    ∀ v : V, inner ℝ v (T v) ≤ bound * inner ℝ v v := by
  intro v
  classical
  let n : Nat := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin n) ℝ V :=
    hSymm.eigenvectorBasis (n := n) rfl
  let eig : Fin n → ℝ :=
    hSymm.eigenvalues (n := n) rfl
  let c : Fin n → ℝ := fun i => b.repr v i
  have hEigLe : ∀ i : Fin n, eig i ≤ bound := by
    intro i
    exact hEig (eig i)
      (hSymm.hasEigenvalue_eigenvalues (n := n) rfl i)
  have hTvCoeff : ∀ i : Fin n, b.repr (T v) i = eig i * c i := by
    intro i
    simpa [b, eig, c] using
      hSymm.eigenvectorBasis_apply_self_apply (n := n) rfl v i
  have hInnerT :
      inner ℝ v (T v) = ∑ i : Fin n, eig i * (c i ^ 2) := by
    rw [← b.sum_inner_mul_inner v (T v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) v]
    rw [← b.repr_apply_apply v i]
    rw [← b.repr_apply_apply (T v) i]
    rw [hTvCoeff i]
    ring
  have hInner :
      inner ℝ v v = ∑ i : Fin n, c i ^ 2 := by
    rw [← b.sum_inner_mul_inner v v]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) v]
    rw [← b.repr_apply_apply v i]
    simp [c, pow_two]
  have hTerm :
      ∀ i : Fin n, eig i * (c i ^ 2) ≤ bound * (c i ^ 2) := by
    intro i
    exact mul_le_mul_of_nonneg_right (hEigLe i) (sq_nonneg (c i))
  calc
    inner ℝ v (T v) = ∑ i : Fin n, eig i * (c i ^ 2) := hInnerT
    _ ≤ ∑ i : Fin n, bound * (c i ^ 2) :=
        Finset.sum_le_sum fun i _ => hTerm i
    _ = bound * (∑ i : Fin n, c i ^ 2) := by
        rw [Finset.mul_sum]
    _ = bound * inner ℝ v v := by
        rw [hInner]

/-- Lower-bound counterpart to
`real_inner_apply_le_of_isSymmetric_eigenvalue_le`. -/
theorem real_inner_apply_ge_of_isSymmetric_eigenvalue_ge
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) {bound : ℝ}
    (hSymm : T.IsSymmetric)
    (hEig : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → bound ≤ μ) :
    ∀ v : V, bound * inner ℝ v v ≤ inner ℝ v (T v) := by
  intro v
  classical
  let n : Nat := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin n) ℝ V :=
    hSymm.eigenvectorBasis (n := n) rfl
  let eig : Fin n → ℝ :=
    hSymm.eigenvalues (n := n) rfl
  let c : Fin n → ℝ := fun i => b.repr v i
  have hEigGe : ∀ i : Fin n, bound ≤ eig i := by
    intro i
    exact hEig (eig i)
      (hSymm.hasEigenvalue_eigenvalues (n := n) rfl i)
  have hTvCoeff : ∀ i : Fin n, b.repr (T v) i = eig i * c i := by
    intro i
    simpa [b, eig, c] using
      hSymm.eigenvectorBasis_apply_self_apply (n := n) rfl v i
  have hInnerT :
      inner ℝ v (T v) = ∑ i : Fin n, eig i * (c i ^ 2) := by
    rw [← b.sum_inner_mul_inner v (T v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) v]
    rw [← b.repr_apply_apply v i]
    rw [← b.repr_apply_apply (T v) i]
    rw [hTvCoeff i]
    ring
  have hInner :
      inner ℝ v v = ∑ i : Fin n, c i ^ 2 := by
    rw [← b.sum_inner_mul_inner v v]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) v]
    rw [← b.repr_apply_apply v i]
    simp [c, pow_two]
  have hTerm :
      ∀ i : Fin n, bound * (c i ^ 2) ≤ eig i * (c i ^ 2) := by
    intro i
    exact mul_le_mul_of_nonneg_right (hEigGe i) (sq_nonneg (c i))
  calc
    bound * inner ℝ v v = bound * (∑ i : Fin n, c i ^ 2) := by
        rw [hInner]
    _ = ∑ i : Fin n, bound * (c i ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin n, eig i * (c i ^ 2) :=
        Finset.sum_le_sum fun i _ => hTerm i
    _ = inner ℝ v (T v) := hInnerT.symm

omit [Fintype Ω] [DecidableEq Ω] in
/-- If a finite-dimensional real symmetric operator has all eigenvalues at
least a nonnegative `bound`, then it satisfies the scaled quadratic inequality
`bound * <v,Tv> <= <Tv,Tv>`. -/
theorem real_inner_apply_scaled_le_norm_apply_of_isSymmetric_eigenvalue_ge
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) {bound : ℝ}
    (hBoundNonneg : 0 ≤ bound)
    (hSymm : T.IsSymmetric)
    (hEig : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → bound ≤ μ) :
    ∀ v : V, bound * inner ℝ v (T v) ≤ inner ℝ (T v) (T v) := by
  intro v
  classical
  let n : Nat := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin n) ℝ V :=
    hSymm.eigenvectorBasis (n := n) rfl
  let eig : Fin n → ℝ :=
    hSymm.eigenvalues (n := n) rfl
  let c : Fin n → ℝ := fun i => b.repr v i
  have hEigGe : ∀ i : Fin n, bound ≤ eig i := by
    intro i
    exact hEig (eig i)
      (hSymm.hasEigenvalue_eigenvalues (n := n) rfl i)
  have hEigNonneg : ∀ i : Fin n, 0 ≤ eig i := by
    intro i
    exact le_trans hBoundNonneg (hEigGe i)
  have hTvCoeff : ∀ i : Fin n, b.repr (T v) i = eig i * c i := by
    intro i
    simpa [b, eig, c] using
      hSymm.eigenvectorBasis_apply_self_apply (n := n) rfl v i
  have hInnerT :
      inner ℝ v (T v) = ∑ i : Fin n, eig i * (c i ^ 2) := by
    rw [← b.sum_inner_mul_inner v (T v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) v]
    rw [← b.repr_apply_apply v i]
    rw [← b.repr_apply_apply (T v) i]
    rw [hTvCoeff i]
    ring
  have hNormT :
      inner ℝ (T v) (T v) =
        ∑ i : Fin n, (eig i * eig i) * (c i ^ 2) := by
    rw [← b.sum_inner_mul_inner (T v) (T v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) (T v)]
    rw [← b.repr_apply_apply (T v) i]
    rw [hTvCoeff i]
    ring
  have hTerm :
      ∀ i : Fin n,
        bound * (eig i * (c i ^ 2)) ≤
          (eig i * eig i) * (c i ^ 2) := by
    intro i
    have hbe : bound * eig i ≤ eig i * eig i :=
      mul_le_mul_of_nonneg_right (hEigGe i) (hEigNonneg i)
    calc
      bound * (eig i * (c i ^ 2)) =
          (bound * eig i) * (c i ^ 2) := by ring
      _ ≤ (eig i * eig i) * (c i ^ 2) :=
          mul_le_mul_of_nonneg_right hbe (sq_nonneg (c i))
  calc
    bound * inner ℝ v (T v) =
        bound * (∑ i : Fin n, eig i * (c i ^ 2)) := by
          rw [hInnerT]
    _ = ∑ i : Fin n, bound * (eig i * (c i ^ 2)) := by
          rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin n, (eig i * eig i) * (c i ^ 2) :=
          Finset.sum_le_sum fun i _ => hTerm i
    _ = inner ℝ (T v) (T v) := hNormT.symm

omit [Fintype Ω] [DecidableEq Ω] in
/-- Variant allowing a kernel: if every eigenvalue of a finite-dimensional real
symmetric operator is either zero or at least `bound`, then
`bound * <v,Tv> <= <Tv,Tv>`. -/
theorem real_inner_apply_scaled_le_norm_apply_of_isSymmetric_eigenvalue_eq_zero_or_ge
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) {bound : ℝ}
    (hBoundNonneg : 0 ≤ bound)
    (hSymm : T.IsSymmetric)
    (hEig : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → μ = 0 ∨ bound ≤ μ) :
    ∀ v : V, bound * inner ℝ v (T v) ≤ inner ℝ (T v) (T v) := by
  intro v
  classical
  let n : Nat := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin n) ℝ V :=
    hSymm.eigenvectorBasis (n := n) rfl
  let eig : Fin n → ℝ :=
    hSymm.eigenvalues (n := n) rfl
  let c : Fin n → ℝ := fun i => b.repr v i
  have hEigZeroOrGe : ∀ i : Fin n, eig i = 0 ∨ bound ≤ eig i := by
    intro i
    exact hEig (eig i)
      (hSymm.hasEigenvalue_eigenvalues (n := n) rfl i)
  have hTvCoeff : ∀ i : Fin n, b.repr (T v) i = eig i * c i := by
    intro i
    simpa [b, eig, c] using
      hSymm.eigenvectorBasis_apply_self_apply (n := n) rfl v i
  have hInnerT :
      inner ℝ v (T v) = ∑ i : Fin n, eig i * (c i ^ 2) := by
    rw [← b.sum_inner_mul_inner v (T v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) v]
    rw [← b.repr_apply_apply v i]
    rw [← b.repr_apply_apply (T v) i]
    rw [hTvCoeff i]
    ring
  have hNormT :
      inner ℝ (T v) (T v) =
        ∑ i : Fin n, (eig i * eig i) * (c i ^ 2) := by
    rw [← b.sum_inner_mul_inner (T v) (T v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) (T v)]
    rw [← b.repr_apply_apply (T v) i]
    rw [hTvCoeff i]
    ring
  have hTerm :
      ∀ i : Fin n,
        bound * (eig i * (c i ^ 2)) ≤
          (eig i * eig i) * (c i ^ 2) := by
    intro i
    rcases hEigZeroOrGe i with hzero | hge
    · rw [hzero]
      norm_num
    · have hEigNonneg : 0 ≤ eig i := le_trans hBoundNonneg hge
      have hbe : bound * eig i ≤ eig i * eig i :=
        mul_le_mul_of_nonneg_right hge hEigNonneg
      calc
        bound * (eig i * (c i ^ 2)) =
            (bound * eig i) * (c i ^ 2) := by ring
        _ ≤ (eig i * eig i) * (c i ^ 2) :=
            mul_le_mul_of_nonneg_right hbe (sq_nonneg (c i))
  calc
    bound * inner ℝ v (T v) =
        bound * (∑ i : Fin n, eig i * (c i ^ 2)) := by
          rw [hInnerT]
    _ = ∑ i : Fin n, bound * (eig i * (c i ^ 2)) := by
          rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin n, (eig i * eig i) * (c i ^ 2) :=
          Finset.sum_le_sum fun i _ => hTerm i
    _ = inner ℝ (T v) (T v) := hNormT.symm

omit [Fintype Ω] [DecidableEq Ω] in
theorem eigenvalue_ge_of_real_inner_rayleigh_lower
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] V) {bound μ : ℝ}
    (hRay :
      ∀ v : V, bound * inner ℝ v v ≤ inner ℝ v (T v))
    (hμ : Module.End.HasEigenvalue T μ) :
    bound ≤ μ := by
  classical
  rcases hμ.exists_hasEigenvector with ⟨v, hvMem, hvNe⟩
  have hvApply : T v = μ • v := by
    simpa [Module.End.mem_eigenspace_iff] using hvMem
  have hvInnerPos : 0 < inner ℝ v v := by
    have hnorm : (0 : ℝ) < ‖v‖ ^ 2 := by
      simpa only [sq_pos_iff, norm_ne_zero_iff] using hvNe
    simpa [inner_self_eq_norm_sq] using hnorm
  have h := hRay v
  have hμInner :
      inner ℝ v (T v) = μ * inner ℝ v v := by
    rw [hvApply, inner_smul_right]
  rw [hμInner] at h
  exact (mul_le_mul_iff_of_pos_right hvInnerPos).mp h

omit [Fintype Ω] [DecidableEq Ω] in
/-- Eigenvalue conversion for the local three-row residual operator.

If `Q = 6 * (Id - A)` and every nonzero eigenvector of `A` has eigenvalue
either `1` or at most `2/3`, then every eigenvalue of `Q` is either zero or at
least two.  This is the ordered-pair normalization of the manuscript's
three-row reduction: a three-row average has six ordered row-pair updates. -/
theorem eigenvalue_eq_zero_or_ge_two_of_six_smul_id_sub_eigenvector_upper
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A Q : V →ₗ[ℝ] V)
    (hQ : Q = (6 : ℝ) • ((LinearMap.id : V →ₗ[ℝ] V) - A))
    (hAEig :
      ∀ (ν : ℝ) (v : V),
        v ≠ 0 → A v = ν • v → ν = 1 ∨ ν ≤ (2 : ℝ) / 3)
    {μ : ℝ}
    (hμ : Module.End.HasEigenvalue Q μ) :
    μ = 0 ∨ (2 : ℝ) ≤ μ := by
  classical
  rcases hμ.exists_hasEigenvector with ⟨v, hvMem, hvNe⟩
  have hvQ : Q v = μ • v := by
    simpa [Module.End.mem_eigenspace_iff] using hvMem
  have hvQ' : (6 : ℝ) • (v - A v) = μ • v := by
    rw [hQ] at hvQ
    simpa [LinearMap.sub_apply, LinearMap.id_apply] using hvQ
  have hDiff : v - A v = (μ / 6) • v := by
    have h := congrArg (fun w : V => ((1 : ℝ) / 6) • w) hvQ'
    simpa [smul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using h
  have hvA : A v = ((1 : ℝ) - μ / 6) • v := by
    calc
      A v = v - (v - A v) := by
        rw [sub_sub_cancel]
      _ = v - (μ / 6) • v := by
        rw [hDiff]
      _ = ((1 : ℝ) - μ / 6) • v := by
        rw [sub_smul, one_smul]
  rcases hAEig ((1 : ℝ) - μ / 6) v hvNe hvA with hTop | hUpper
  · left
    nlinarith
  · right
    nlinarith

omit [Fintype Ω] [DecidableEq Ω] in
/-- If `P` is the fiber-average projection and `A` preserves that average,
then a centered Rayleigh upper bound for `A` implies the eigenvector alternative
`nu = 1 or nu <= bound`.  This is the abstract form of the conditional
three-row gap input: the `nu = 1` eigenspace consists of fiber-constant
functions, and all centered directions have the required spectral upper
bound. -/
theorem eigenvector_eq_one_or_le_of_projection_fixed_rayleigh
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A P : V →ₗ[ℝ] V) {bound ν : ℝ}
    (hPA : ∀ v : V, P (A v) = P v)
    (hRay :
      ∀ v : V, P v = 0 →
        inner ℝ v (A v) ≤ bound * inner ℝ v v)
    (v : V) (hvNe : v ≠ 0) (hEig : A v = ν • v) :
    ν = 1 ∨ ν ≤ bound := by
  by_cases hν : ν = 1
  · exact Or.inl hν
  · right
    have hPvEq : P v = ν • P v := by
      calc
        P v = P (A v) := (hPA v).symm
        _ = P (ν • v) := by rw [hEig]
        _ = ν • P v := by rw [map_smul]
    have hPvZero : P v = 0 := by
      have hCoeffNe : ((1 : ℝ) - ν) ≠ 0 := by
        intro hCoeff
        apply hν
        linarith
      have hZero : ((1 : ℝ) - ν) • P v = 0 := by
        calc
          ((1 : ℝ) - ν) • P v = P v - ν • P v := by
            rw [sub_smul, one_smul]
          _ = P v - P v := by rw [← hPvEq]
          _ = 0 := sub_self (P v)
      exact (smul_eq_zero.mp hZero).resolve_left hCoeffNe
    have hvInnerPos : 0 < inner ℝ v v := by
      have hnorm : (0 : ℝ) < ‖v‖ ^ 2 := by
        simpa only [sq_pos_iff, norm_ne_zero_iff] using hvNe
      simpa [inner_self_eq_norm_sq] using hnorm
    have h := hRay v hPvZero
    have hInner :
        inner ℝ v (A v) = ν * inner ℝ v v := by
      rw [hEig, inner_smul_right]
    rw [hInner] at h
    exact (mul_le_mul_iff_of_pos_right hvInnerPos).mp h

omit [Fintype Ω] [DecidableEq Ω] in
theorem real_inner_apply_scaled_le_norm_apply_of_isSymmetric_rayleigh_lower
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) {bound : ℝ}
    (hBoundNonneg : 0 ≤ bound)
    (hSymm : T.IsSymmetric)
    (hRay :
      ∀ v : V, bound * inner ℝ v v ≤ inner ℝ v (T v)) :
    ∀ v : V, bound * inner ℝ v (T v) ≤ inner ℝ (T v) (T v) :=
  real_inner_apply_scaled_le_norm_apply_of_isSymmetric_eigenvalue_ge
    T hBoundNonneg hSymm
    (fun _μ hμ => eigenvalue_ge_of_real_inner_rayleigh_lower T hRay hμ)

def finiteMeanZeroEuclideanRestriction
    (T : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω)
    (hPreserve :
      ∀ f : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean f → finiteMeanZeroEuclidean (T f)) :
    finiteMeanZeroEuclideanSubmodule (Ω := Ω) →ₗ[ℝ]
      finiteMeanZeroEuclideanSubmodule (Ω := Ω) where
  toFun f := ⟨T f.1, hPreserve f.1 f.2⟩
  map_add' f g := by
    ext x
    simp
  map_smul' c f := by
    ext x
    simp

omit [DecidableEq Ω] in
theorem finiteMeanZeroEuclideanRestriction_isSymmetric_of_full
    (T : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω)
    (hPreserve :
      ∀ f : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean f → finiteMeanZeroEuclidean (T f))
    (hSymm : T.IsSymmetric) :
    (finiteMeanZeroEuclideanRestriction (Ω := Ω) T hPreserve).IsSymmetric := by
  intro F G
  simpa [finiteMeanZeroEuclideanRestriction] using hSymm F.1 G.1

theorem ratLinearMapEuclideanExtension_restriction_isSymmetric
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (hPreserve :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          finiteMeanZeroEuclidean (ratLinearMapEuclideanExtension (Ω := Ω) T F)) :
    (finiteMeanZeroEuclideanRestriction
      (Ω := Ω) (ratLinearMapEuclideanExtension (Ω := Ω) T) hPreserve).IsSymmetric :=
  finiteMeanZeroEuclideanRestriction_isSymmetric_of_full
    (Ω := Ω) (ratLinearMapEuclideanExtension (Ω := Ω) T) hPreserve
    (ratLinearMapEuclideanExtension_isSymmetric (Ω := Ω) T hSelf)

omit [DecidableEq Ω] in
theorem finiteMeanZeroEuclidean_rayleigh_of_restricted_isSymmetric_eigenvalue_le
    (T : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω)
    (hPreserve :
      ∀ f : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean f → finiteMeanZeroEuclidean (T f))
    {bound : ℝ}
    (hSymm :
      (finiteMeanZeroEuclideanRestriction (Ω := Ω) T hPreserve).IsSymmetric)
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction (Ω := Ω) T hPreserve) μ →
            μ ≤ bound) :
    ∀ f : EuclideanSpace ℝ Ω, finiteMeanZeroEuclidean f →
      finiteInnerEuclidean f (T f) ≤ bound * finiteInnerEuclidean f f := by
  intro f hf
  let v : finiteMeanZeroEuclideanSubmodule (Ω := Ω) := ⟨f, hf⟩
  have h :=
    real_inner_apply_le_of_isSymmetric_eigenvalue_le
      (finiteMeanZeroEuclideanRestriction (Ω := Ω) T hPreserve)
      hSymm hEig v
  simpa [v, finiteMeanZeroEuclideanRestriction,
    finiteInnerEuclidean_eq_inner] using h

omit [DecidableEq Ω] in
theorem finiteMeanZeroEuclidean_rayleigh_lower_of_restricted_isSymmetric_eigenvalue_ge
    (T : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω)
    (hPreserve :
      ∀ f : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean f → finiteMeanZeroEuclidean (T f))
    {bound : ℝ}
    (hSymm :
      (finiteMeanZeroEuclideanRestriction (Ω := Ω) T hPreserve).IsSymmetric)
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction (Ω := Ω) T hPreserve) μ →
            bound ≤ μ) :
    ∀ f : EuclideanSpace ℝ Ω, finiteMeanZeroEuclidean f →
      bound * finiteInnerEuclidean f f ≤ finiteInnerEuclidean f (T f) := by
  intro f hf
  let v : finiteMeanZeroEuclideanSubmodule (Ω := Ω) := ⟨f, hf⟩
  have h :=
    real_inner_apply_ge_of_isSymmetric_eigenvalue_ge
      (finiteMeanZeroEuclideanRestriction (Ω := Ω) T hPreserve)
      hSymm hEig v
  simpa [v, finiteMeanZeroEuclideanRestriction,
    finiteInnerEuclidean_eq_inner] using h

omit [DecidableEq Ω] in
theorem rayleighLowerOnMeanZero_of_euclideanMeanZeroSpectral
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (TEuclidean : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω)
    {bound : Rat}
    (hCast :
      ∀ f : Ω → Rat,
        TEuclidean (functionToEuclidean (ratFunctionToReal f)) =
          functionToEuclidean (ratFunctionToReal (T f)))
    (hPreserve :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          finiteMeanZeroEuclidean (TEuclidean F))
    (hSymm :
      (finiteMeanZeroEuclideanRestriction
        (Ω := Ω) TEuclidean hPreserve).IsSymmetric)
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction
            (Ω := Ω) TEuclidean hPreserve) μ →
            (bound : ℝ) ≤ μ) :
    ∀ f : Ω → Rat, finiteMeanZero f →
      bound * finiteInner f f ≤ finiteInner f (T f) := by
  intro f hf0
  have hf0Real : finiteMeanZeroReal (ratFunctionToReal f) :=
    finiteMeanZeroReal_ratFunctionToReal (Ω := Ω) hf0
  have h :=
    finiteMeanZeroEuclidean_rayleigh_lower_of_restricted_isSymmetric_eigenvalue_ge
      (Ω := Ω) TEuclidean hPreserve hSymm hEig
      (functionToEuclidean (ratFunctionToReal f))
      (finiteMeanZeroEuclidean_functionToEuclidean (Ω := Ω) hf0Real)
  rw [hCast f] at h
  rw [finiteInnerEuclidean_functionToEuclidean (Ω := Ω)
      (ratFunctionToReal f) (ratFunctionToReal (T f)),
    finiteInnerEuclidean_functionToEuclidean (Ω := Ω)
      (ratFunctionToReal f) (ratFunctionToReal f)] at h
  rw [finiteInnerReal_ratFunctionToReal (Ω := Ω) f (T f),
    finiteInnerReal_ratFunctionToReal (Ω := Ω) f f] at h
  exact_mod_cast h

theorem rayleighLowerOnMeanZero_of_canonicalEuclideanMeanZeroSpectral
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    {bound : Rat}
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (hPreserve :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          finiteMeanZeroEuclidean (ratLinearMapEuclideanExtension (Ω := Ω) T F))
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction
            (Ω := Ω) (ratLinearMapEuclideanExtension (Ω := Ω) T) hPreserve) μ →
            (bound : ℝ) ≤ μ) :
    ∀ f : Ω → Rat, finiteMeanZero f →
      bound * finiteInner f f ≤ finiteInner f (T f) :=
  rayleighLowerOnMeanZero_of_euclideanMeanZeroSpectral
    (Ω := Ω) T (ratLinearMapEuclideanExtension (Ω := Ω) T)
    (ratLinearMapEuclideanExtension_cast (Ω := Ω) T)
    hPreserve
    (ratLinearMapEuclideanExtension_restriction_isSymmetric
      (Ω := Ω) T hSelf hPreserve)
    hEig

/-- If a real operator has the quadratic inequality `||T v||^2 >= <v,Tv>`,
is positive semidefinite, and has trivial kernel, then every eigenvalue is at
least one.  This is the abstract spectral step used by the three-row reduction
after restricting to the mean-zero subspace. -/
theorem eigenvalue_ge_one_of_quadratic_ge_nonneg_kernel_trivial
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] V)
    (hQuadratic :
      ∀ v : V, inner ℝ v (T v) ≤ inner ℝ (T v) (T v))
    (hNonneg :
      ∀ v : V, 0 ≤ inner ℝ v (T v))
    (hKer :
      ∀ v : V, T v = 0 → v = 0)
    {μ : ℝ}
    (hμ : Module.End.HasEigenvalue T μ) :
    1 ≤ μ := by
  classical
  rcases hμ.exists_hasEigenvector with ⟨v, hvMem, hvNe⟩
  have hvApply : T v = μ • v := by
    simpa [Module.End.mem_eigenspace_iff] using hvMem
  have hvInnerPos : 0 < inner ℝ v v := by
    have hnorm : (0 : ℝ) < ‖v‖ ^ 2 := by
      simpa only [sq_pos_iff, norm_ne_zero_iff] using hvNe
    simpa [inner_self_eq_norm_sq] using hnorm
  have hQuad := hQuadratic v
  have hQuadμ :
      μ * inner ℝ v v ≤ μ * μ * inner ℝ v v := by
    have hLeft : inner ℝ v (μ • v) = μ * inner ℝ v v := by
      rw [inner_smul_right]
    have hRight :
        inner ℝ (μ • v) (μ • v) =
          μ * μ * inner ℝ v v := by
      rw [inner_smul_left, inner_smul_right]
      simp
      ring
    rw [hvApply, hLeft, hRight] at hQuad
    exact hQuad
  have hNonnegμ :
      0 ≤ μ * inner ℝ v v := by
    simpa [hvApply, inner_smul_right] using hNonneg v
  have hμNonneg : 0 ≤ μ :=
    (mul_nonneg_iff_of_pos_right hvInnerPos).mp hNonnegμ
  have hμNe : μ ≠ 0 := by
    intro h0
    have hTv : T v = 0 := by
      rw [hvApply, h0, zero_smul]
    exact hvNe (hKer v hTv)
  have hμPos : 0 < μ := lt_of_le_of_ne hμNonneg hμNe.symm
  have hMuSq : μ ≤ μ * μ := by
    nlinarith [hQuadμ, hvInnerPos]
  nlinarith [hMuSq, hμPos]

/-- Scaled version of `eigenvalue_ge_one_of_quadratic_ge_nonneg_kernel_trivial`.
If `c * <v,Tv> <= ||Tv||^2`, `T` is positive semidefinite, and `ker T = 0`,
then every eigenvalue of `T` is at least `c`. -/
theorem eigenvalue_ge_of_scaled_quadratic_nonneg_kernel_trivial
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] V) {c μ : ℝ}
    (hQuadratic :
      ∀ v : V, c * inner ℝ v (T v) ≤ inner ℝ (T v) (T v))
    (hNonneg :
      ∀ v : V, 0 ≤ inner ℝ v (T v))
    (hKer :
      ∀ v : V, T v = 0 → v = 0)
    (hμ : Module.End.HasEigenvalue T μ) :
    c ≤ μ := by
  classical
  rcases hμ.exists_hasEigenvector with ⟨v, hvMem, hvNe⟩
  have hvApply : T v = μ • v := by
    simpa [Module.End.mem_eigenspace_iff] using hvMem
  have hvInnerPos : 0 < inner ℝ v v := by
    have hnorm : (0 : ℝ) < ‖v‖ ^ 2 := by
      simpa only [sq_pos_iff, norm_ne_zero_iff] using hvNe
    simpa [inner_self_eq_norm_sq] using hnorm
  have hQuad := hQuadratic v
  have hQuadμ :
      c * (μ * inner ℝ v v) ≤ μ * μ * inner ℝ v v := by
    have hLeft : inner ℝ v (μ • v) = μ * inner ℝ v v := by
      rw [inner_smul_right]
    have hRight :
        inner ℝ (μ • v) (μ • v) =
          μ * μ * inner ℝ v v := by
      rw [inner_smul_left, inner_smul_right]
      simp
      ring
    rw [hvApply, hLeft, hRight] at hQuad
    exact hQuad
  have hNonnegμ :
      0 ≤ μ * inner ℝ v v := by
    simpa [hvApply, inner_smul_right] using hNonneg v
  have hμNonneg : 0 ≤ μ :=
    (mul_nonneg_iff_of_pos_right hvInnerPos).mp hNonnegμ
  have hμNe : μ ≠ 0 := by
    intro h0
    have hTv : T v = 0 := by
      rw [hvApply, h0, zero_smul]
    exact hvNe (hKer v hTv)
  have hμPos : 0 < μ := lt_of_le_of_ne hμNonneg hμNe.symm
  have hPosProd : 0 < μ * inner ℝ v v := mul_pos hμPos hvInnerPos
  have hQuadμ' : c * (μ * inner ℝ v v) ≤ μ * (μ * inner ℝ v v) := by
    calc
      c * (μ * inner ℝ v v) ≤ μ * μ * inner ℝ v v := hQuadμ
      _ = μ * (μ * inner ℝ v v) := by ring
  exact (mul_le_mul_iff_of_pos_right hPosProd).mp hQuadμ'

theorem rayleighLowerOnMeanZero_of_canonicalEuclidean_scaled_quadratic_nonneg_kernel
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    {bound : Rat}
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (hPreserve :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          finiteMeanZeroEuclidean (ratLinearMapEuclideanExtension (Ω := Ω) T F))
    (hQuadratic :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          (bound : ℝ) *
              finiteInnerEuclidean F
                (ratLinearMapEuclideanExtension (Ω := Ω) T F) ≤
            finiteInnerEuclidean
              (ratLinearMapEuclideanExtension (Ω := Ω) T F)
              (ratLinearMapEuclideanExtension (Ω := Ω) T F))
    (hNonneg :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          0 ≤ finiteInnerEuclidean F
            (ratLinearMapEuclideanExtension (Ω := Ω) T F))
    (hKer :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          ratLinearMapEuclideanExtension (Ω := Ω) T F = 0 → F = 0) :
    ∀ f : Ω → Rat, finiteMeanZero f →
      bound * finiteInner f f ≤ finiteInner f (T f) := by
  refine
    rayleighLowerOnMeanZero_of_canonicalEuclideanMeanZeroSpectral
      (Ω := Ω) T hSelf hPreserve ?_
  intro μ hμ
  refine
    eigenvalue_ge_of_scaled_quadratic_nonneg_kernel_trivial
      (finiteMeanZeroEuclideanRestriction
        (Ω := Ω) (ratLinearMapEuclideanExtension (Ω := Ω) T) hPreserve)
      ?_ ?_ ?_ hμ
  · intro v
    simpa [finiteMeanZeroEuclideanRestriction, finiteInnerEuclidean_eq_inner]
      using hQuadratic v.1 v.2
  · intro v
    simpa [finiteMeanZeroEuclideanRestriction, finiteInnerEuclidean_eq_inner]
      using hNonneg v.1 v.2
  · intro v hv0
    apply Subtype.ext
    apply hKer v.1 v.2
    have hv0Val := congrArg Subtype.val hv0
    simpa [finiteMeanZeroEuclideanRestriction] using hv0Val

omit [DecidableEq Ω] in
theorem finiteInner_self_nonneg (f : Ω → Rat) :
    0 ≤ finiteInner f f := by
  unfold finiteInner
  exact Finset.sum_nonneg fun x _ => mul_self_nonneg (f x)

omit [DecidableEq Ω] in
theorem finiteInner_self_eq_zero_iff (f : Ω → Rat) :
    finiteInner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext x
    have hx_nonneg : 0 ≤ f x * f x := mul_self_nonneg (f x)
    have hx_le :
        f x * f x ≤ ∑ y : Ω, f y * f y := by
      exact Finset.single_le_sum
        (fun y _hy => mul_self_nonneg (f y)) (Finset.mem_univ x)
    have hx_le_zero : f x * f x ≤ 0 := by
      simpa [finiteInner] using hx_le.trans (le_of_eq h)
    have hx_zero : f x * f x = 0 := le_antisymm hx_le_zero hx_nonneg
    exact mul_self_eq_zero.mp hx_zero
  · intro h
    rw [h]
    simp [finiteInner]

omit [DecidableEq Ω] in
/-- The rational bilinear form associated with `finiteInner`. -/
noncomputable def finiteInnerBilinForm :
    LinearMap.BilinForm Rat (Ω → Rat) :=
  LinearMap.mk₂ Rat
    (fun f g : Ω → Rat => finiteInner f g)
    (by
      intro f g h
      exact finiteInner_add_left f g h)
    (by
      intro c f g
      simpa using finiteInner_smul_left (Ω := Ω) c f g)
    (by
      intro f g h
      exact finiteInner_add_right f g h)
    (by
      intro c f g
      simpa using finiteInner_smul_right (Ω := Ω) c f g)

omit [DecidableEq Ω] in
@[simp]
theorem finiteInnerBilinForm_apply (f g : Ω → Rat) :
    finiteInnerBilinForm (Ω := Ω) f g = finiteInner f g := rfl

omit [DecidableEq Ω] in
theorem finiteInnerBilinForm_isSymm :
    (finiteInnerBilinForm (Ω := Ω)).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro f g
  exact finiteInner_comm (Ω := Ω) f g

omit [DecidableEq Ω] in
/-- Restriction of `finiteInner` to a finite-dimensional submodule. -/
noncomputable def finiteInnerSubmoduleBilinForm
    (U : Submodule Rat (Ω → Rat)) :
    LinearMap.BilinForm Rat U :=
  LinearMap.mk₂ Rat
    (fun f g : U => finiteInner (f : Ω → Rat) (g : Ω → Rat))
    (by
      intro f g h
      exact finiteInner_add_left (Ω := Ω) f g h)
    (by
      intro c f g
      simpa using finiteInner_smul_left (Ω := Ω) c (f : Ω → Rat) (g : Ω → Rat))
    (by
      intro f g h
      exact finiteInner_add_right (Ω := Ω) f g h)
    (by
      intro c f g
      simpa using finiteInner_smul_right (Ω := Ω) c (f : Ω → Rat) (g : Ω → Rat))

omit [DecidableEq Ω] in
@[simp]
theorem finiteInnerSubmoduleBilinForm_apply
    (U : Submodule Rat (Ω → Rat)) (f g : U) :
    finiteInnerSubmoduleBilinForm (Ω := Ω) U f g =
      finiteInner (f : Ω → Rat) (g : Ω → Rat) := rfl

omit [DecidableEq Ω] in
theorem finiteInnerSubmoduleBilinForm_isSymm
    (U : Submodule Rat (Ω → Rat)) :
    (finiteInnerSubmoduleBilinForm (Ω := Ω) U).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro f g
  exact finiteInner_comm (Ω := Ω) (f : Ω → Rat) (g : Ω → Rat)

omit [DecidableEq Ω] in
/-- A canonical choice of an orthogonal basis for any finite submodule of a
finite rational function space, with respect to `finiteInner`. -/
noncomputable def finiteInnerSubmoduleOrthogonalBasis
    (U : Submodule Rat (Ω → Rat)) :
    Module.Basis (Fin (Module.finrank Rat U)) Rat U :=
  Classical.choose
    (LinearMap.BilinForm.exists_orthogonal_basis
      (B := finiteInnerSubmoduleBilinForm (Ω := Ω) U)
      (LinearMap.BilinForm.isSymm_iff.mp
        (finiteInnerSubmoduleBilinForm_isSymm (Ω := Ω) U)))

omit [DecidableEq Ω] in
theorem finiteInnerSubmoduleOrthogonalBasis_isOrtho
    (U : Submodule Rat (Ω → Rat)) :
    (finiteInnerSubmoduleBilinForm (Ω := Ω) U).IsOrthoᵢ
      (finiteInnerSubmoduleOrthogonalBasis (Ω := Ω) U) :=
  Classical.choose_spec
    (LinearMap.BilinForm.exists_orthogonal_basis
      (B := finiteInnerSubmoduleBilinForm (Ω := Ω) U)
      (LinearMap.BilinForm.isSymm_iff.mp
        (finiteInnerSubmoduleBilinForm_isSymm (Ω := Ω) U)))

omit [DecidableEq Ω] in
theorem finiteInnerSubmoduleOrthogonalBasis_ne_zero
    (U : Submodule Rat (Ω → Rat))
    (i : Fin (Module.finrank Rat U)) :
    ((finiteInnerSubmoduleOrthogonalBasis (Ω := Ω) U i : U) :
      Ω → Rat) ≠ 0 := by
  classical
  let b := finiteInnerSubmoduleOrthogonalBasis (Ω := Ω) U
  intro hzero
  exact b.linearIndependent.ne_zero i (Subtype.ext hzero)

omit [DecidableEq Ω] in
theorem finiteInnerSubmoduleOrthogonalBasis_orthogonal
    (U : Submodule Rat (Ω → Rat))
    {i j : Fin (Module.finrank Rat U)} (hij : i ≠ j) :
    finiteInner
        (((finiteInnerSubmoduleOrthogonalBasis (Ω := Ω) U i : U) : Ω → Rat))
        (((finiteInnerSubmoduleOrthogonalBasis (Ω := Ω) U j : U) : Ω → Rat)) =
      0 := by
  classical
  have hOrtho :=
    finiteInnerSubmoduleOrthogonalBasis_isOrtho (Ω := Ω) U
  change
    finiteInnerSubmoduleBilinForm (Ω := Ω) U
      (finiteInnerSubmoduleOrthogonalBasis (Ω := Ω) U i)
      (finiteInnerSubmoduleOrthogonalBasis (Ω := Ω) U j) = 0
  simpa [LinearMap.isOrtho_def] using (hOrtho hij)

omit [DecidableEq Ω] in
theorem finiteInnerSubmoduleOrthogonalBasis_span
    (U : Submodule Rat (Ω → Rat)) :
    Submodule.span Rat
        (Set.range
          (fun i : Fin (Module.finrank Rat U) =>
            ((finiteInnerSubmoduleOrthogonalBasis (Ω := Ω) U i : U) :
              Ω → Rat))) =
      U := by
  classical
  let b := finiteInnerSubmoduleOrthogonalBasis (Ω := Ω) U
  let W : Submodule Rat (Ω → Rat) :=
    Submodule.span Rat
      (Set.range
        (fun i : Fin (Module.finrank Rat U) => ((b i : U) : Ω → Rat)))
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro v hv
    rcases hv with ⟨i, rfl⟩
    exact (b i).2
  · intro f hf
    change f ∈ W
    let u : U := ⟨f, hf⟩
    have hsumU : (∑ i : Fin (Module.finrank Rat U), b.repr u i • b i) = u := by
      exact b.sum_repr u
    have hsumAmbient :
        (∑ i : Fin (Module.finrank Rat U),
            b.repr u i • ((b i : U) : Ω → Rat)) = f := by
      simp_rw [← Submodule.coe_smul_of_tower]
      rw [← Submodule.coe_sum U
        (fun i : Fin (Module.finrank Rat U) => b.repr u i • b i) Finset.univ]
      have h := congrArg (fun v : U => ((v : Ω → Rat))) hsumU
      exact h
    rw [← hsumAmbient]
    exact
      Submodule.sum_mem W fun i _ =>
        Submodule.smul_mem W (b.repr u i)
          (Submodule.subset_span (show ((b i : U) : Ω → Rat) ∈
            Set.range
              (fun i : Fin (Module.finrank Rat U) => ((b i : U) : Ω → Rat)) from
              ⟨i, rfl⟩))

noncomputable def ratLinearMapQuadraticDefectBilin
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (c : Rat) :
    LinearMap.BilinForm Rat (Ω → Rat) :=
  LinearMap.mk₂ Rat
    (fun f g =>
      finiteInner (T f) (T g) -
        (c / 2) * (finiteInner f (T g) + finiteInner g (T f)))
    (by
      intro f g h
      rw [map_add]
      rw [finiteInner_add_left, finiteInner_add_left, finiteInner_add_right]
      ring)
    (by
      intro a f g
      rw [map_smul]
      rw [finiteInner_smul_left, finiteInner_smul_left, finiteInner_smul_right]
      ring)
    (by
      intro f g h
      rw [map_add]
      rw [finiteInner_add_right, finiteInner_add_right, finiteInner_add_left]
      ring)
    (by
      intro a f g
      rw [map_smul]
      rw [finiteInner_smul_right, finiteInner_smul_right, finiteInner_smul_left]
      ring)

omit [DecidableEq Ω] in
theorem ratLinearMapQuadraticDefectBilin_isSymm
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (c : Rat) :
    (ratLinearMapQuadraticDefectBilin (Ω := Ω) T c).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro f g
  unfold ratLinearMapQuadraticDefectBilin
  simp only [LinearMap.mk₂_apply]
  rw [finiteInner_comm (Ω := Ω) (T f) (T g)]
  ring

omit [DecidableEq Ω] in
theorem ratLinearMapQuadraticDefectBilin_self
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (c : Rat)
    (f : Ω → Rat) :
    ratLinearMapQuadraticDefectBilin (Ω := Ω) T c f f =
      finiteInner (T f) (T f) - c * finiteInner f (T f) := by
  unfold ratLinearMapQuadraticDefectBilin
  simp only [LinearMap.mk₂_apply]
  ring

noncomputable def operatorGapDefectBilin
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (gap : Rat) :
    LinearMap.BilinForm Rat (Ω → Rat) :=
  LinearMap.mk₂ Rat
    (fun f g =>
      ((1 : Rat) - gap) * finiteInner f g -
        ((1 : Rat) / 2) *
          (finiteInner f (T g) + finiteInner g (T f)))
    (by
      intro f g h
      rw [map_add]
      rw [finiteInner_add_left, finiteInner_add_left,
        finiteInner_add_right]
      ring)
    (by
      intro a f g
      rw [map_smul]
      rw [finiteInner_smul_left, finiteInner_smul_left,
        finiteInner_smul_right]
      ring)
    (by
      intro f g h
      rw [map_add]
      rw [finiteInner_add_right, finiteInner_add_right,
        finiteInner_add_left]
      ring)
    (by
      intro a f g
      rw [map_smul]
      rw [finiteInner_smul_right, finiteInner_smul_right,
        finiteInner_smul_left]
      ring)

omit [DecidableEq Ω] in
theorem operatorGapDefectBilin_isSymm
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (gap : Rat) :
    (operatorGapDefectBilin (Ω := Ω) T gap).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro f g
  unfold operatorGapDefectBilin
  simp only [LinearMap.mk₂_apply]
  rw [finiteInner_comm (Ω := Ω) f g]
  ring

omit [DecidableEq Ω] in
theorem operatorGapDefectBilin_self
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (gap : Rat)
    (f : Ω → Rat) :
    operatorGapDefectBilin (Ω := Ω) T gap f f =
      finiteInner f f - finiteInner f (T f) -
        gap * finiteInner f f := by
  unfold operatorGapDefectBilin
  simp only [LinearMap.mk₂_apply]
  ring

theorem linearMap_injective_of_finiteInner_energy_pos
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : (α → Rat) →ₗ[Rat] (α → Rat))
    (B : (α → Rat) →ₗ[Rat] (β → Rat))
    {c : Rat} (hc : 0 < c)
    (hEnergy :
      ∀ f : α → Rat,
        finiteInner (Ω := α) f (A f) =
          c * finiteInner (Ω := α) f f +
            finiteInner (Ω := β) (B f) (B f)) :
    Function.Injective A := by
  intro f g hfg
  let d : α → Rat := f - g
  have hA0 : A d = 0 := by
    dsimp [d]
    rw [map_sub, hfg]
    simp
  have hSumZero :
      c * finiteInner (Ω := α) d d +
          finiteInner (Ω := β) (B d) (B d) = 0 := by
    have h := hEnergy d
    rw [hA0] at h
    simpa [finiteInner] using h.symm
  have hNormNonneg : 0 ≤ finiteInner (Ω := α) d d :=
    finiteInner_self_nonneg (Ω := α) d
  have hBNormNonneg : 0 ≤ finiteInner (Ω := β) (B d) (B d) :=
    finiteInner_self_nonneg (Ω := β) (B d)
  have hCNormNonneg : 0 ≤ c * finiteInner (Ω := α) d d :=
    mul_nonneg (le_of_lt hc) hNormNonneg
  have hCNormZero : c * finiteInner (Ω := α) d d = 0 := by
    linarith
  have hNormZero : finiteInner (Ω := α) d d = 0 :=
    (mul_eq_zero.mp hCNormZero).resolve_left (ne_of_gt hc)
  have hd0 : d = 0 :=
    (finiteInner_self_eq_zero_iff (Ω := α) d).mp hNormZero
  funext x
  have hx := congrFun hd0 x
  exact sub_eq_zero.mp hx

omit [DecidableEq Ω] in
theorem finiteInnerReal_self_nonneg (f : Ω → ℝ) :
    0 ≤ finiteInnerReal f f := by
  unfold finiteInnerReal
  exact Finset.sum_nonneg fun x _ => mul_self_nonneg (f x)

omit [DecidableEq Ω] in
theorem finiteInnerReal_self_eq_zero_iff (f : Ω → ℝ) :
    finiteInnerReal f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext x
    have hx_nonneg : 0 ≤ f x * f x := mul_self_nonneg (f x)
    have hx_le :
        f x * f x ≤ ∑ y : Ω, f y * f y := by
      exact Finset.single_le_sum
        (fun y _hy => mul_self_nonneg (f y)) (Finset.mem_univ x)
    have hx_le_zero : f x * f x ≤ 0 := by
      simpa [finiteInnerReal] using hx_le.trans (le_of_eq h)
    have hx_zero : f x * f x = 0 := le_antisymm hx_le_zero hx_nonneg
    exact mul_self_eq_zero.mp hx_zero
  · intro h
    rw [h]
    simp [finiteInnerReal]

omit [DecidableEq Ω] in
theorem finiteInnerReal_self_pos_of_ne {f : Ω → ℝ} (hf : f ≠ 0) :
    0 < finiteInnerReal f f := by
  exact lt_of_le_of_ne (finiteInnerReal_self_nonneg (Ω := Ω) f)
    (fun hzero => hf
      ((finiteInnerReal_self_eq_zero_iff (Ω := Ω) f).mp hzero.symm))

omit [DecidableEq Ω] in
theorem finiteInnerReal_mul_right (c : ℝ) (f : Ω → ℝ) :
    finiteInnerReal f (fun x => c * f x) = c * finiteInnerReal f f := by
  unfold finiteInnerReal
  calc
    (∑ x : Ω, f x * (c * f x)) =
        ∑ x : Ω, c * (f x * f x) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = c * ∑ x : Ω, f x * f x := by
          rw [Finset.mul_sum]

omit [DecidableEq Ω] in
theorem finiteInnerReal_smul_left (c : ℝ) (f g : Ω → ℝ) :
    finiteInnerReal (c • f) g = c * finiteInnerReal f g := by
  unfold finiteInnerReal
  calc
    (∑ x : Ω, (c • f) x * g x) =
        ∑ x : Ω, c * (f x * g x) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
    _ = c * ∑ x : Ω, f x * g x := by
          rw [Finset.mul_sum]

omit [DecidableEq Ω] in
theorem finiteInnerReal_smul_right (c : ℝ) (f g : Ω → ℝ) :
    finiteInnerReal f (c • g) = c * finiteInnerReal f g := by
  unfold finiteInnerReal
  calc
    (∑ x : Ω, f x * (c • g) x) =
        ∑ x : Ω, c * (f x * g x) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
    _ = c * ∑ x : Ω, f x * g x := by
          rw [Finset.mul_sum]

omit [DecidableEq Ω] in
theorem finiteInnerReal_add_left (f g h : Ω → ℝ) :
    finiteInnerReal (f + g) h =
      finiteInnerReal f h + finiteInnerReal g h := by
  unfold finiteInnerReal
  calc
    (∑ x : Ω, (f + g) x * h x) =
        ∑ x : Ω, (f x * h x + g x * h x) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [Pi.add_apply]
          ring
    _ = (∑ x : Ω, f x * h x) + ∑ x : Ω, g x * h x := by
          rw [Finset.sum_add_distrib]

omit [DecidableEq Ω] in
theorem finiteInnerReal_add_right (f g h : Ω → ℝ) :
    finiteInnerReal f (g + h) =
      finiteInnerReal f g + finiteInnerReal f h := by
  unfold finiteInnerReal
  calc
    (∑ x : Ω, f x * (g + h) x) =
        ∑ x : Ω, (f x * g x + f x * h x) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [Pi.add_apply]
          ring
    _ = (∑ x : Ω, f x * g x) + ∑ x : Ω, f x * h x := by
          rw [Finset.sum_add_distrib]

omit [DecidableEq Ω] in
theorem finiteInnerReal_fintype_sum_right
    {ι : Type*} [Fintype ι] (f : Ω → ℝ) (G : ι → Ω → ℝ) :
    finiteInnerReal f (∑ a : ι, G a) =
      ∑ a : ι, finiteInnerReal f (G a) := by
  unfold finiteInnerReal
  calc
    (∑ x : Ω, f x * (∑ a : ι, G a) x) =
        ∑ x : Ω, f x * (∑ a : ι, G a x) := by
          apply Finset.sum_congr rfl
          intro x _
          simp
    _ = ∑ x : Ω, ∑ a : ι, f x * G a x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ = ∑ a : ι, ∑ x : Ω, f x * G a x := by
          rw [Finset.sum_comm]

omit [DecidableEq Ω] in
theorem finiteInnerReal_fintype_sum_left
    {ι : Type*} [Fintype ι] (F : ι → Ω → ℝ) (g : Ω → ℝ) :
    finiteInnerReal (∑ a : ι, F a) g =
      ∑ a : ι, finiteInnerReal (F a) g := by
  unfold finiteInnerReal
  calc
    (∑ x : Ω, (∑ a : ι, F a) x * g x) =
        ∑ x : Ω, (∑ a : ι, F a x) * g x := by
          apply Finset.sum_congr rfl
          intro x _
          simp
    _ = ∑ x : Ω, ∑ a : ι, F a x * g x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
    _ = ∑ a : ι, ∑ x : Ω, F a x * g x := by
          rw [Finset.sum_comm]

noncomputable def ratLinearMapQuadraticDefectBilinReal
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (c : Rat) :
    LinearMap.BilinForm ℝ (Ω → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun F G =>
      finiteInnerReal (ratLinearMapRealExtension T F)
          (ratLinearMapRealExtension T G) -
        ((c : ℝ) / 2) *
          (finiteInnerReal F (ratLinearMapRealExtension T G) +
            finiteInnerReal G (ratLinearMapRealExtension T F)))
    (by
      intro F G H
      rw [map_add]
      rw [finiteInnerReal_add_left, finiteInnerReal_add_left,
        finiteInnerReal_add_right]
      ring)
    (by
      intro a F G
      rw [map_smul]
      rw [finiteInnerReal_smul_left, finiteInnerReal_smul_left,
        finiteInnerReal_smul_right]
      ring)
    (by
      intro F G H
      rw [map_add]
      rw [finiteInnerReal_add_right, finiteInnerReal_add_right,
        finiteInnerReal_add_left]
      ring)
    (by
      intro a F G
      rw [map_smul]
      rw [finiteInnerReal_smul_right, finiteInnerReal_smul_right,
        finiteInnerReal_smul_left]
      ring)

theorem ratLinearMapQuadraticDefectBilinReal_ratFunctionToReal
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (c : Rat)
    (f g : Ω → Rat) :
    ratLinearMapQuadraticDefectBilinReal (Ω := Ω) T c
        (ratFunctionToReal f) (ratFunctionToReal g) =
      (ratLinearMapQuadraticDefectBilin (Ω := Ω) T c f g : ℝ) := by
  unfold ratLinearMapQuadraticDefectBilinReal
    ratLinearMapQuadraticDefectBilin
  simp only [LinearMap.mk₂_apply]
  rw [ratLinearMapRealExtension_cast T f,
    ratLinearMapRealExtension_cast T g]
  rw [finiteInnerReal_ratFunctionToReal (Ω := Ω) (T f) (T g),
    finiteInnerReal_ratFunctionToReal (Ω := Ω) f (T g),
    finiteInnerReal_ratFunctionToReal (Ω := Ω) g (T f)]
  norm_num

noncomputable def operatorGapDefectBilinReal
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (gap : Rat) :
    LinearMap.BilinForm ℝ (Ω → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun F G =>
      ((1 : ℝ) - (gap : ℝ)) * finiteInnerReal F G -
        ((1 : ℝ) / 2) *
          (finiteInnerReal F (ratLinearMapRealExtension T G) +
            finiteInnerReal G (ratLinearMapRealExtension T F)))
    (by
      intro F G H
      rw [map_add]
      rw [finiteInnerReal_add_left, finiteInnerReal_add_left,
        finiteInnerReal_add_right]
      ring)
    (by
      intro a F G
      rw [map_smul]
      rw [finiteInnerReal_smul_left, finiteInnerReal_smul_left,
        finiteInnerReal_smul_right]
      ring)
    (by
      intro F G H
      rw [map_add]
      rw [finiteInnerReal_add_right, finiteInnerReal_add_right,
        finiteInnerReal_add_left]
      ring)
    (by
      intro a F G
      rw [map_smul]
      rw [finiteInnerReal_smul_right, finiteInnerReal_smul_right,
        finiteInnerReal_smul_left]
      ring)

theorem operatorGapDefectBilinReal_ratFunctionToReal
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (gap : Rat)
    (f g : Ω → Rat) :
    operatorGapDefectBilinReal (Ω := Ω) T gap
        (ratFunctionToReal f) (ratFunctionToReal g) =
      (operatorGapDefectBilin (Ω := Ω) T gap f g : ℝ) := by
  unfold operatorGapDefectBilinReal operatorGapDefectBilin
  simp only [LinearMap.mk₂_apply]
  rw [ratLinearMapRealExtension_cast T f,
    ratLinearMapRealExtension_cast T g]
  rw [finiteInnerReal_ratFunctionToReal (Ω := Ω) f g,
    finiteInnerReal_ratFunctionToReal (Ω := Ω) f (T g),
    finiteInnerReal_ratFunctionToReal (Ω := Ω) g (T f)]
  norm_num

theorem operatorGapDefectBilinReal_self
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (gap : Rat)
    (F : Ω → ℝ) :
    operatorGapDefectBilinReal (Ω := Ω) T gap F F =
      finiteInnerReal F F -
        finiteInnerReal F (ratLinearMapRealExtension T F) -
          (gap : ℝ) * finiteInnerReal F F := by
  unfold operatorGapDefectBilinReal
  simp only [LinearMap.mk₂_apply]
  ring

omit [Fintype Ω] [DecidableEq Ω] in
theorem bilinForm_sum_smul_self_of_pairwise_orthogonal
    {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ M)
    (a : ι → ℝ) (v : ι → M)
    (hOrtho : ∀ i j : ι, i ≠ j → B (v i) (v j) = 0) :
    B (∑ i : ι, a i • v i) (∑ j : ι, a j • v j) =
      ∑ i : ι, (a i * a i) * B (v i) (v i) := by
  classical
  have hLeft :
      B (∑ i : ι, a i • v i) (∑ j : ι, a j • v j) =
        ∑ i : ι, B (a i • v i) (∑ j : ι, a j • v j) := by
    have hMap :
        B (∑ i : ι, a i • v i) =
          ∑ i : ι, B (a i • v i) := by
      exact map_sum B (fun i : ι => a i • v i) Finset.univ
    calc
      B (∑ i : ι, a i • v i) (∑ j : ι, a j • v j) =
          ((∑ i : ι, B (a i • v i)) : M →ₗ[ℝ] ℝ)
            (∑ j : ι, a j • v j) := by
            rw [hMap]
      _ = ∑ i : ι, B (a i • v i) (∑ j : ι, a j • v j) := by
            rw [LinearMap.sum_apply]
  have hSnd :
      ∀ i : ι,
        B (v i) (∑ j : ι, a j • v j) =
          ∑ j : ι, a j * B (v i) (v j) := by
    intro i
    calc
        B (v i) (∑ j : ι, a j • v j) =
            ∑ j : ι, B (v i) (a j • v j) := by
              rw [map_sum]
      _ = ∑ j : ι, a j * B (v i) (v j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [map_smul]
            rfl
  have hDiag :
      ∀ i : ι,
        (∑ j : ι, a j * B (v i) (v j)) =
          a i * B (v i) (v i) := by
    intro i
    apply Finset.sum_eq_single i
    · intro j _ hji
      have hij : i ≠ j := fun h => hji h.symm
      rw [hOrtho i j hij]
      ring
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  calc
    B (∑ i : ι, a i • v i) (∑ j : ι, a j • v j)
        = ∑ i : ι, B (a i • v i) (∑ j : ι, a j • v j) := hLeft
    _ = ∑ i : ι, a i * B (v i) (∑ j : ι, a j • v j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul]
          rfl
    _ = ∑ i : ι, a i * (∑ j : ι, a j * B (v i) (v j)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hSnd i]
    _ = ∑ i : ι, a i * (a i * B (v i) (v i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hDiag i]
    _ = ∑ i : ι, (a i * a i) * B (v i) (v i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring

theorem ratLinearMapQuadraticDefectBilinReal_self
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) (c : Rat)
    (F : Ω → ℝ) :
    ratLinearMapQuadraticDefectBilinReal (Ω := Ω) T c F F =
      finiteInnerReal (ratLinearMapRealExtension T F)
          (ratLinearMapRealExtension T F) -
        (c : ℝ) * finiteInnerReal F (ratLinearMapRealExtension T F) := by
  unfold ratLinearMapQuadraticDefectBilinReal
  simp only [LinearMap.mk₂_apply]
  ring

theorem ratLinearMapQuadraticDefectBilinReal_nonneg_of_rat
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) {c : Rat}
    (hRat :
      ∀ f : Ω → Rat,
        c * finiteInner f (T f) ≤ finiteInner (T f) (T f))
    (F : Ω → ℝ) :
    0 ≤ ratLinearMapQuadraticDefectBilinReal (Ω := Ω) T c F F := by
  classical
  let Bq := ratLinearMapQuadraticDefectBilin (Ω := Ω) T c
  let Br := ratLinearMapQuadraticDefectBilinReal (Ω := Ω) T c
  let ι := Fin (Module.finrank Rat (Ω → Rat))
  let hExists :=
    LinearMap.BilinForm.exists_orthogonal_basis
      (B := Bq)
      (LinearMap.BilinForm.isSymm_iff.mp
        (ratLinearMapQuadraticDefectBilin_isSymm (Ω := Ω) T c))
  let b : Module.Basis ι Rat (Ω → Rat) :=
    Classical.choose hExists
  have hbOrtho :
      Bq.IsOrthoᵢ b :=
    Classical.choose_spec hExists
  let a : ι → ℝ := fun i =>
    ∑ x : Ω,
      F x * ((b.repr (piSingleRat (Ω := Ω) x) i : Rat) : ℝ)
  let v : ι → Ω → ℝ := fun i => ratFunctionToReal (Ω := Ω) (b i)
  have hExpand : F = ∑ i : ι, a i • v i := by
    exact realFunction_eq_sum_ratBasis (Ω := Ω) b F
  have hOrthoReal :
      ∀ i j : ι, i ≠ j → Br (v i) (v j) = 0 := by
    intro i j hij
    have hRatOrtho : Bq (b i) (b j) = 0 := by
      simpa [Bq, LinearMap.isOrtho_def] using hbOrtho hij
    rw [ratLinearMapQuadraticDefectBilinReal_ratFunctionToReal
      (Ω := Ω) T c (b i) (b j)]
    exact_mod_cast hRatOrtho
  have hDiagNonneg :
      ∀ i : ι, 0 ≤ Br (v i) (v i) := by
    intro i
    have hRatDiag : 0 ≤ Bq (b i) (b i) := by
      rw [ratLinearMapQuadraticDefectBilin_self (Ω := Ω) T c]
      have h := hRat (b i)
      linarith
    rw [ratLinearMapQuadraticDefectBilinReal_ratFunctionToReal
      (Ω := Ω) T c (b i) (b i)]
    exact_mod_cast hRatDiag
  rw [hExpand]
  rw [bilinForm_sum_smul_self_of_pairwise_orthogonal Br a v hOrthoReal]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_self_nonneg (a i)) (hDiagNonneg i)

theorem ratLinearMapRealExtension_scaled_quadratic_le_of_rat
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) {c : Rat}
    (hRat :
      ∀ f : Ω → Rat,
        c * finiteInner f (T f) ≤ finiteInner (T f) (T f))
    (F : Ω → ℝ) :
    (c : ℝ) * finiteInnerReal F (ratLinearMapRealExtension T F) ≤
      finiteInnerReal (ratLinearMapRealExtension T F)
        (ratLinearMapRealExtension T F) := by
  have hNonneg :=
    ratLinearMapQuadraticDefectBilinReal_nonneg_of_rat
      (Ω := Ω) T hRat F
  rw [ratLinearMapQuadraticDefectBilinReal_self (Ω := Ω) T c F] at hNonneg
  linarith

theorem ratLinearMapEuclideanExtension_scaled_quadratic_le_of_rat
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) {c : Rat}
    (hRat :
      ∀ f : Ω → Rat,
        c * finiteInner f (T f) ≤ finiteInner (T f) (T f))
    (F : EuclideanSpace ℝ Ω) :
    (c : ℝ) *
        finiteInnerEuclidean F
          (ratLinearMapEuclideanExtension (Ω := Ω) T F) ≤
      finiteInnerEuclidean
        (ratLinearMapEuclideanExtension (Ω := Ω) T F)
        (ratLinearMapEuclideanExtension (Ω := Ω) T F) := by
  let f : Ω → ℝ := euclideanToFunction F
  have hFun :=
    ratLinearMapRealExtension_scaled_quadratic_le_of_rat
      (Ω := Ω) T hRat f
  change (c : ℝ) *
      finiteInnerReal (euclideanToFunction F)
        (euclideanToFunction
          (ratLinearMapEuclideanExtension (Ω := Ω) T F)) ≤
    finiteInnerReal
      (euclideanToFunction
        (ratLinearMapEuclideanExtension (Ω := Ω) T F))
      (euclideanToFunction
        (ratLinearMapEuclideanExtension (Ω := Ω) T F))
  rw [euclideanToFunction_ratLinearMapEuclideanExtension (Ω := Ω) T F]
  simpa [f] using hFun

theorem ratLinearMap_scaled_quadratic_le_of_canonicalEuclidean_rayleigh_lower
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) {c : Rat}
    (hc : 0 ≤ (c : ℝ))
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (hRay :
      ∀ F : EuclideanSpace ℝ Ω,
        (c : ℝ) * finiteInnerEuclidean F F ≤
          finiteInnerEuclidean F
            (ratLinearMapEuclideanExtension (Ω := Ω) T F)) :
    ∀ f : Ω → Rat,
      c * finiteInner f (T f) ≤ finiteInner (T f) (T f) := by
  intro f
  let TE := ratLinearMapEuclideanExtension (Ω := Ω) T
  have hScaled :
      ∀ F : EuclideanSpace ℝ Ω,
        (c : ℝ) * finiteInnerEuclidean F (TE F) ≤
          finiteInnerEuclidean (TE F) (TE F) := by
    intro F
    have h :=
      real_inner_apply_scaled_le_norm_apply_of_isSymmetric_rayleigh_lower
        TE hc
        (ratLinearMapEuclideanExtension_isSymmetric (Ω := Ω) T hSelf)
        (by
          intro G
          simpa [finiteInnerEuclidean_eq_inner, TE] using hRay G)
        F
    simpa [finiteInnerEuclidean_eq_inner, TE] using h
  have hF :=
    hScaled (functionToEuclidean (ratFunctionToReal f))
  dsimp [TE] at hF
  rw [ratLinearMapEuclideanExtension_cast (Ω := Ω) T f] at hF
  rw [finiteInnerEuclidean_functionToEuclidean (Ω := Ω)
      (ratFunctionToReal f) (ratFunctionToReal (T f)),
    finiteInnerEuclidean_functionToEuclidean (Ω := Ω)
      (ratFunctionToReal (T f)) (ratFunctionToReal (T f))] at hF
  rw [finiteInnerReal_ratFunctionToReal (Ω := Ω) f (T f),
    finiteInnerReal_ratFunctionToReal (Ω := Ω) (T f) (T f)] at hF
  exact_mod_cast hF

theorem ratLinearMap_scaled_quadratic_le_of_canonicalEuclidean_eigenvalue_eq_zero_or_ge
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) {c : Rat}
    (hc : 0 ≤ (c : ℝ))
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (ratLinearMapEuclideanExtension (Ω := Ω) T) μ →
          μ = 0 ∨ (c : ℝ) ≤ μ) :
    ∀ f : Ω → Rat,
      c * finiteInner f (T f) ≤ finiteInner (T f) (T f) := by
  intro f
  let TE := ratLinearMapEuclideanExtension (Ω := Ω) T
  have hScaled :
      ∀ F : EuclideanSpace ℝ Ω,
        (c : ℝ) * finiteInnerEuclidean F (TE F) ≤
          finiteInnerEuclidean (TE F) (TE F) := by
    intro F
    have h :=
      real_inner_apply_scaled_le_norm_apply_of_isSymmetric_eigenvalue_eq_zero_or_ge
        TE hc
        (ratLinearMapEuclideanExtension_isSymmetric (Ω := Ω) T hSelf)
        (by
          intro μ hμ
          exact hEig μ (by simpa [TE] using hμ))
        F
    simpa [finiteInnerEuclidean_eq_inner, TE] using h
  have hF :=
    hScaled (functionToEuclidean (ratFunctionToReal f))
  dsimp [TE] at hF
  rw [ratLinearMapEuclideanExtension_cast (Ω := Ω) T f] at hF
  rw [finiteInnerEuclidean_functionToEuclidean (Ω := Ω)
      (ratFunctionToReal f) (ratFunctionToReal (T f)),
    finiteInnerEuclidean_functionToEuclidean (Ω := Ω)
      (ratFunctionToReal (T f)) (ratFunctionToReal (T f))] at hF
  rw [finiteInnerReal_ratFunctionToReal (Ω := Ω) f (T f),
    finiteInnerReal_ratFunctionToReal (Ω := Ω) (T f) (T f)] at hF
  exact_mod_cast hF

omit [DecidableEq Ω] in
theorem finiteInner_sub_self (f g : Ω → Rat) :
    finiteInner (f - g) (f - g) =
      finiteInner f f - 2 * finiteInner f g + finiteInner g g := by
  unfold finiteInner
  calc
    (∑ x : Ω, (f - g) x * (f - g) x) =
        ∑ x : Ω, (f x * f x - 2 * (f x * g x) + g x * g x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp
      ring
    _ =
        (∑ x : Ω, f x * f x) -
          2 * (∑ x : Ω, f x * g x) +
          ∑ x : Ω, g x * g x := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

omit [DecidableEq Ω] in
theorem finiteInner_sub_sub
    (f g h k : Ω → Rat) :
    finiteInner (f - g) (h - k) =
      finiteInner f h - finiteInner f k -
        finiteInner g h + finiteInner g k := by
  unfold finiteInner
  calc
    (∑ x : Ω, (f - g) x * (h - k) x) =
        ∑ x : Ω,
          (f x * h x - f x * k x -
            g x * h x + g x * k x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp
      ring
    _ =
        (∑ x : Ω, f x * h x) -
          (∑ x : Ω, f x * k x) -
          (∑ x : Ω, g x * h x) +
          (∑ x : Ω, g x * k x) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]

omit [DecidableEq Ω] in
theorem finiteInner_operatorConvexCombination_right
    (scale : Rat) (T : (Ω → Rat) → (Ω → Rat)) (f : Ω → Rat) :
    finiteInner f (operatorConvexCombination (Ω := Ω) scale T f) =
      ((1 : Rat) - scale) * finiteInner f f +
        scale * finiteInner f (T f) := by
  unfold finiteInner operatorConvexCombination
  have hPoint :
      (∑ x : Ω, f x * (((1 : Rat) - scale) * f x + scale * T f x)) =
        ∑ x : Ω,
          (((1 : Rat) - scale) * (f x * f x) +
            scale * (f x * T f x)) := by
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hPoint, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

noncomputable def finiteOperatorDirichlet
    (T : (Ω → Rat) → (Ω → Rat)) (f : Ω → Rat) : Rat :=
  finiteInner f f - finiteInner f (T f)

omit [DecidableEq Ω] in
theorem finiteOperatorDirichlet_centered_gap_of_fiberwise
    {β : Type*} [Fintype β] [DecidableEq β]
    (key : Ω → β) (T : (Ω → Rat) → (Ω → Rat)) {gamma : Rat}
    (hFiber :
      ∀ g : Ω → Rat, finiteCondExp key g = 0 →
        ∀ b : β,
          gamma * (∑ x ∈ fiberFinset key b, g x * g x) ≤
            ∑ x ∈ fiberFinset key b,
              (g x * g x - g x * T g x)) :
    ∀ g : Ω → Rat, finiteCondExp key g = 0 →
      gamma * finiteInner g g ≤ finiteOperatorDirichlet T g := by
  intro g hg
  have hSum :
      (∑ b : β, gamma * (∑ x ∈ fiberFinset key b, g x * g x)) ≤
        ∑ b : β, ∑ x ∈ fiberFinset key b,
          (g x * g x - g x * T g x) :=
    Finset.sum_le_sum fun b _ => hFiber g hg b
  calc
    gamma * finiteInner g g =
        ∑ b : β, gamma * (∑ x ∈ fiberFinset key b, g x * g x) := by
          unfold finiteInner
          rw [← sum_fiberFinset_eq_sum_univ key (fun x => g x * g x)]
          rw [Finset.mul_sum]
    _ ≤ ∑ b : β, ∑ x ∈ fiberFinset key b,
          (g x * g x - g x * T g x) := hSum
    _ = finiteOperatorDirichlet T g := by
          unfold finiteOperatorDirichlet finiteInner
          rw [sum_fiberFinset_eq_sum_univ
            (Ω := Ω) key (fun x => g x * g x - g x * T g x)]
          rw [Finset.sum_sub_distrib]

omit [DecidableEq Ω] in
theorem finiteOperatorDirichlet_operatorConvexCombination
    (scale : Rat) (T : (Ω → Rat) → (Ω → Rat)) (f : Ω → Rat) :
    finiteOperatorDirichlet
        (operatorConvexCombination (Ω := Ω) scale T) f =
      scale * finiteOperatorDirichlet T f := by
  unfold finiteOperatorDirichlet
  rw [finiteInner_operatorConvexCombination_right]
  ring

omit [DecidableEq Ω] in
theorem finiteOperatorDirichlet_eq_scaled_of_operator_eq_convexCombination
    {scale : Rat} {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    (hLazy :
      ∀ f : Ω → Rat,
        Tlazy f = operatorConvexCombination (Ω := Ω) scale Tactive f)
    (f : Ω → Rat) :
    finiteOperatorDirichlet Tlazy f =
      scale * finiteOperatorDirichlet Tactive f := by
  have hApply := hLazy f
  unfold finiteOperatorDirichlet
  rw [hApply]
  exact finiteOperatorDirichlet_operatorConvexCombination
    (Ω := Ω) scale Tactive f

noncomputable def FiniteMarkovKernel.lazyFromActive
    (scale : Rat) (hScaleNonneg : 0 ≤ scale) (hScaleLeOne : scale ≤ 1)
    (K : FiniteMarkovKernel Ω) : FiniteMarkovKernel Ω where
  prob x y := (if y = x then (1 : Rat) - scale else 0) + scale * K.prob x y
  nonneg := by
    intro x y
    have hStay : 0 ≤ (if y = x then (1 : Rat) - scale else 0) := by
      by_cases h : y = x
      · simp [h, sub_nonneg.mpr hScaleLeOne]
      · simp [h]
    exact add_nonneg hStay (mul_nonneg hScaleNonneg (K.nonneg x y))
  row_sum := by
    intro x
    have hStaySum :
        (∑ y : Ω, (if y = x then (1 : Rat) - scale else 0)) =
          (1 : Rat) - scale := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [hyx]
      · intro hx
        exact (hx (Finset.mem_univ x)).elim
    have hMoveSum :
        (∑ y : Ω, scale * K.prob x y) = scale := by
      rw [← Finset.mul_sum, K.row_sum x]
      ring
    calc
      (∑ y : Ω,
        ((if y = x then (1 : Rat) - scale else 0) + scale * K.prob x y)) =
          (∑ y : Ω, (if y = x then (1 : Rat) - scale else 0)) +
            ∑ y : Ω, scale * K.prob x y := by
          rw [Finset.sum_add_distrib]
      _ = 1 := by
          rw [hStaySum, hMoveSum]
          ring

theorem FiniteMarkovKernel.apply_lazyFromActive_eq_operatorConvexCombination
    (scale : Rat) (hScaleNonneg : 0 ≤ scale) (hScaleLeOne : scale ≤ 1)
    (K : FiniteMarkovKernel Ω) (f : Ω → Rat) :
    (K.lazyFromActive scale hScaleNonneg hScaleLeOne).apply f =
      operatorConvexCombination (Ω := Ω) scale K.apply f := by
  funext x
  unfold FiniteMarkovKernel.apply FiniteMarkovKernel.lazyFromActive
    operatorConvexCombination
  have hPoint :
      (∑ y : Ω,
        (((if y = x then (1 : Rat) - scale else 0) + scale * K.prob x y) *
          f y)) =
        (∑ y : Ω,
          ((if y = x then (1 : Rat) - scale else 0) * f y +
            (scale * K.prob x y) * f y)) := by
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hStay :
      (∑ y : Ω, (if y = x then (1 : Rat) - scale else 0) * f y) =
        ((1 : Rat) - scale) * f x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [hyx]
    · intro hx
      exact (hx (Finset.mem_univ x)).elim
  have hMove :
      (∑ y : Ω, (scale * K.prob x y) * f y) =
        scale * ∑ y : Ω, K.prob x y * f y := by
    calc
      (∑ y : Ω, (scale * K.prob x y) * f y) =
          ∑ y : Ω, scale * (K.prob x y * f y) := by
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ = scale * ∑ y : Ω, K.prob x y * f y := by
          rw [Finset.mul_sum]
  rw [hPoint, Finset.sum_add_distrib, hStay, hMove]

omit [DecidableEq Ω] in
theorem FiniteMarkovKernel.finiteInner_apply_eq_apply_of_reversible
    (K : FiniteMarkovKernel Ω) (hRev : K.IsReversibleUniform)
    (f g : Ω → Rat) :
    finiteInner f (K.apply g) = finiteInner (K.apply f) g := by
  unfold finiteInner FiniteMarkovKernel.apply
  calc
    (∑ x : Ω, f x * ∑ y : Ω, K.prob x y * g y) =
        ∑ x : Ω, ∑ y : Ω, f x * (K.prob x y * g y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    _ = ∑ y : Ω, ∑ x : Ω, f x * (K.prob x y * g y) := by
      rw [Finset.sum_comm]
    _ = ∑ y : Ω, ∑ x : Ω, (K.prob y x * f x) * g y := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [hRev x y]
      ring
    _ = ∑ y : Ω, (∑ x : Ω, K.prob y x * f x) * g y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]

theorem deterministicProposalKernel_apply_selfAdjoint_of_involutive
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (step : ι → Ω → Ω)
    (hInv : ∀ i : ι, ∀ x : Ω, step i (step i x) = x)
    (f g : Ω → Rat) :
    finiteInner f ((deterministicProposalKernel step).apply g) =
      finiteInner ((deterministicProposalKernel step).apply f) g :=
  FiniteMarkovKernel.finiteInner_apply_eq_apply_of_reversible
    (Ω := Ω) (deterministicProposalKernel step)
    (deterministicProposalKernel_reversible_of_involutive
      (Ω := Ω) step hInv)
    f g

omit [DecidableEq Ω] in
theorem uniformFiberKernel_reversible {β : Type*} [DecidableEq β]
    (key : Ω → β) :
    (uniformFiberKernel key).IsReversibleUniform := by
  intro x y
  unfold uniformFiberKernel
  change
    (if key y = key x then
      (1 : Rat) / ((fiberFinset key (key x)).card : Rat)
    else
      0) =
    (if key x = key y then
      (1 : Rat) / ((fiberFinset key (key y)).card : Rat)
    else
      0)
  by_cases hxy : key y = key x
  · have hyx : key x = key y := hxy.symm
    have hSet : fiberFinset key (key x) = fiberFinset key (key y) := by
      unfold fiberFinset
      rw [hyx]
    have hFiber :
        (fiberFinset key (key x)).card =
          (fiberFinset key (key y)).card :=
      congrArg Finset.card hSet
    rw [if_pos hxy, if_pos hyx, hFiber]
  · have hyx : key x ≠ key y := fun h => hxy h.symm
    rw [if_neg hxy, if_neg hyx]

omit [DecidableEq Ω] in
theorem finiteInner_finiteCondExp_self {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → Rat) :
    finiteInner f (finiteCondExp key f) =
      finiteInner (finiteCondExp key f) (finiteCondExp key f) := by
  let K := uniformFiberKernel (Ω := Ω) key
  have hSelf :
      finiteInner f (K.apply (K.apply f)) =
        finiteInner (K.apply f) (K.apply f) :=
    FiniteMarkovKernel.finiteInner_apply_eq_apply_of_reversible
      (Ω := Ω) K (uniformFiberKernel_reversible (Ω := Ω) key) f (K.apply f)
  have hApply : K.apply f = finiteCondExp key f :=
    uniformFiberKernel_apply_eq_finiteCondExp (Ω := Ω) key f
  have hApply2 : K.apply (K.apply f) = finiteCondExp key f := by
    rw [hApply, uniformFiberKernel_apply_eq_finiteCondExp,
      finiteCondExp_idempotent]
  calc
    finiteInner f (finiteCondExp key f) =
        finiteInner f (K.apply (K.apply f)) := by
      rw [hApply2]
    _ = finiteInner (K.apply f) (K.apply f) := hSelf
    _ = finiteInner (finiteCondExp key f) (finiteCondExp key f) := by
      rw [hApply]

omit [DecidableEq Ω] in
theorem finiteInner_finiteCondExp_eq_finiteCondExp_left
    {β : Type*} [DecidableEq β] (key : Ω → β) (f g : Ω → Rat) :
    finiteInner f (finiteCondExp key g) =
      finiteInner (finiteCondExp key f) g := by
  let K := uniformFiberKernel (Ω := Ω) key
  have hSelf :
      finiteInner f (K.apply g) =
        finiteInner (K.apply f) g :=
    FiniteMarkovKernel.finiteInner_apply_eq_apply_of_reversible
      (Ω := Ω) K (uniformFiberKernel_reversible (Ω := Ω) key) f g
  have hApplyF : K.apply f = finiteCondExp key f :=
    uniformFiberKernel_apply_eq_finiteCondExp (Ω := Ω) key f
  have hApplyG : K.apply g = finiteCondExp key g :=
    uniformFiberKernel_apply_eq_finiteCondExp (Ω := Ω) key g
  simpa [hApplyF, hApplyG] using hSelf

omit [DecidableEq Ω] in
theorem finiteCondExp_tower_of_refines
    {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (keyCoarse : Ω → β) (keyFine : Ω → γ)
    (hRefine :
      ∀ x y : Ω, keyFine y = keyFine x → keyCoarse y = keyCoarse x)
    (f : Ω → Rat) :
    finiteCondExp keyCoarse (finiteCondExp keyFine f) =
      finiteCondExp keyCoarse f := by
  let g : Ω → Rat := finiteCondExp keyFine f - f
  have hFineFixCoarse :
      ∀ h : Ω → Rat,
        finiteCondExp keyCoarse h = h →
          finiteCondExp keyFine h = h := by
    intro h hh
    apply finiteCondExp_eq_of_constantOn_fibers
    intro x y hxy
    have hCoarse : keyCoarse y = keyCoarse x := hRefine x y hxy
    calc
      h y = finiteCondExp keyCoarse h y := by
          exact (congrFun hh y).symm
      _ = finiteCondExp keyCoarse h x :=
          finiteCondExp_eq_of_key_eq keyCoarse h hCoarse
      _ = h x := by
          exact congrFun hh x
  have hCoarseG_zero : finiteCondExp keyCoarse g = 0 := by
    let h : Ω → Rat := finiteCondExp keyCoarse g
    have hCoarseFixed : finiteCondExp keyCoarse h = h := by
      dsimp [h]
      exact finiteCondExp_idempotent keyCoarse g
    have hFineFixed : finiteCondExp keyFine h = h :=
      hFineFixCoarse h hCoarseFixed
    have hSelf : finiteInner h h = 0 := by
      calc
        finiteInner h h =
            finiteInner (finiteCondExp keyCoarse g) h := by rfl
        _ = finiteInner g (finiteCondExp keyCoarse h) := by
            rw [← finiteInner_finiteCondExp_eq_finiteCondExp_left
              (Ω := Ω) keyCoarse g h]
        _ = finiteInner g h := by rw [hCoarseFixed]
        _ = finiteInner (finiteCondExp keyFine f - f) h := by rfl
        _ =
            finiteInner (finiteCondExp keyFine f) h -
              finiteInner f h := by
            have hSub :=
              finiteInner_sub_sub
                (Ω := Ω) (finiteCondExp keyFine f) f h 0
            simpa [finiteInner] using hSub
        _ =
            finiteInner f (finiteCondExp keyFine h) -
              finiteInner f h := by
            rw [← finiteInner_finiteCondExp_eq_finiteCondExp_left
              (Ω := Ω) keyFine f h]
        _ = finiteInner f h - finiteInner f h := by rw [hFineFixed]
        _ = 0 := by ring
    exact (finiteInner_self_eq_zero_iff (Ω := Ω) h).mp hSelf
  have hLinear :
      finiteCondExp keyCoarse (finiteCondExp keyFine f - f) =
        finiteCondExp keyCoarse (finiteCondExp keyFine f) -
          finiteCondExp keyCoarse f := by
    change
      finiteCondExpLinear keyCoarse (finiteCondExp keyFine f - f) =
        finiteCondExpLinear keyCoarse (finiteCondExp keyFine f) -
          finiteCondExpLinear keyCoarse f
    rw [map_sub]
  have hSub :
      finiteCondExp keyCoarse (finiteCondExp keyFine f) -
          finiteCondExp keyCoarse f =
        0 := by
    rw [← hLinear]
    exact hCoarseG_zero
  exact sub_eq_zero.mp hSub

omit [DecidableEq Ω] in
theorem finiteCondExp_sum_eq
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → Rat) :
    (∑ x : Ω, finiteCondExp key f x) = ∑ x : Ω, f x := by
  have h :=
    finiteInner_finiteCondExp_eq_finiteCondExp_left
      (Ω := Ω) key (fun _x : Ω => (1 : Rat)) f
  have hConst :
      finiteCondExp key (fun _x : Ω => (1 : Rat)) =
        (fun _x : Ω => (1 : Rat)) := by
    exact finiteCondExp_eq_of_factors
      (Ω := Ω) (key := key) (F := fun _b : β => (1 : Rat))
      (by intro x; rfl)
  simpa [finiteInner, hConst] using h

omit [DecidableEq Ω] in
theorem finiteCondExp_preserves_finiteMeanZero
    {β : Type*} [DecidableEq β] (key : Ω → β)
    {f : Ω → Rat} (hf : finiteMeanZero f) :
    finiteMeanZero (finiteCondExp key f) := by
  unfold finiteMeanZero at *
  rw [finiteCondExp_sum_eq (Ω := Ω) key f]
  exact hf

noncomputable def finiteCondExpRangeSubmodule
    {β : Type*} [DecidableEq β] (key : Ω → β) :
    Submodule Rat (Ω → Rat) :=
  LinearMap.range (finiteCondExpLinear key)

def finiteOrthogonalToSubmodule
    (U : Submodule Rat (Ω → Rat)) (f : Ω → Rat) : Prop :=
  ∀ g : Ω → Rat, g ∈ U → finiteInner f g = 0

omit [DecidableEq Ω] in
theorem finiteCondExp_mem_range
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → Rat) :
    finiteCondExp key f ∈ finiteCondExpRangeSubmodule key := by
  exact ⟨f, rfl⟩

omit [DecidableEq Ω] in
theorem finiteCondExp_eq_zero_of_orthogonalToRange
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → Rat)
    (hOrth :
      finiteOrthogonalToSubmodule
        (Ω := Ω) (finiteCondExpRangeSubmodule key) f) :
    finiteCondExp key f = 0 := by
  let p := finiteCondExp key f
  have hpRange : p ∈ finiteCondExpRangeSubmodule key := by
    exact finiteCondExp_mem_range key f
  have hInner : finiteInner f p = 0 := hOrth p hpRange
  have hProj := finiteInner_finiteCondExp_self (Ω := Ω) key f
  have hpSelf : finiteInner p p = 0 := by
    simpa [p] using hProj ▸ hInner
  exact (finiteInner_self_eq_zero_iff (Ω := Ω) p).mp hpSelf

omit [DecidableEq Ω] in
theorem finiteOperatorDirichlet_finiteCondExp_eq_centered_norm
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → Rat) :
    finiteOperatorDirichlet (finiteCondExp key) f =
      finiteInner (fun x => f x - finiteCondExp key f x)
        (fun x => f x - finiteCondExp key f x) := by
  unfold finiteOperatorDirichlet
  change
    finiteInner f f - finiteInner f (finiteCondExp key f) =
      finiteInner (f - finiteCondExp key f) (f - finiteCondExp key f)
  rw [finiteInner_sub_self f (finiteCondExp key f)]
  have hProj := finiteInner_finiteCondExp_self (Ω := Ω) key f
  rw [← hProj]
  ring

noncomputable def finiteCondExpResidual
    {β : Type*} [DecidableEq β] (key : Ω → β)
    (f : Ω → Rat) : Ω → Rat :=
  f - finiteCondExp key f

noncomputable def finiteCondExpResidualLinear
    {β : Type*} [DecidableEq β] (key : Ω → β) :
    (Ω → Rat) →ₗ[Rat] (Ω → Rat) :=
  LinearMap.id - finiteCondExpLinear key

omit [DecidableEq Ω] in
@[simp]
theorem finiteCondExpResidualLinear_apply
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → Rat) :
    finiteCondExpResidualLinear key f = finiteCondExpResidual key f := by
  rfl

omit [DecidableEq Ω] in
@[simp]
theorem finiteCondExpResidualRealLinear_apply
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → ℝ) :
    finiteCondExpResidualRealLinear key f = finiteCondExpResidualReal key f := by
  rfl

theorem ratLinearMapRealExtension_finiteCondExpResidualLinear
    {β : Type*} [DecidableEq β] (key : Ω → β) :
    ratLinearMapRealExtension (finiteCondExpResidualLinear key) =
      finiteCondExpResidualRealLinear key := by
  unfold finiteCondExpResidualLinear finiteCondExpResidualRealLinear
  rw [ratLinearMapRealExtension_sub, ratLinearMapRealExtension_id,
    ratLinearMapRealExtension_finiteCondExpLinear]

omit [DecidableEq Ω] in
theorem finiteInner_finiteCondExpResidual_eq_residual_left
    {β : Type*} [DecidableEq β] (key : Ω → β)
    (f g : Ω → Rat) :
    finiteInner f (finiteCondExpResidual key g) =
      finiteInner (finiteCondExpResidual key f) g := by
  unfold finiteCondExpResidual
  have hLeft :
      finiteInner f (g - finiteCondExp key g) =
        finiteInner (f - 0) (g - finiteCondExp key g) := by
    simp
  have hRight :
      finiteInner (f - finiteCondExp key f) g =
        finiteInner (f - finiteCondExp key f) (g - 0) := by
    simp
  rw [hLeft, hRight]
  rw [finiteInner_sub_sub, finiteInner_sub_sub]
  rw [finiteInner_finiteCondExp_eq_finiteCondExp_left]
  simp [finiteInner]

omit [DecidableEq Ω] in
theorem finiteInner_finiteCondExpResidual_right_eq_dirichlet
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → Rat) :
    finiteInner f (finiteCondExpResidual key f) =
      finiteOperatorDirichlet (finiteCondExp key) f := by
  unfold finiteCondExpResidual finiteOperatorDirichlet finiteInner
  calc
    (∑ x : Ω, f x * (f x - finiteCondExp key f x)) =
        ∑ x : Ω, (f x * f x - f x * finiteCondExp key f x) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ =
        (∑ x : Ω, f x * f x) -
          ∑ x : Ω, f x * finiteCondExp key f x := by
      rw [Finset.sum_sub_distrib]

omit [DecidableEq Ω] in
theorem finiteInner_finiteCondExpResidual_self_eq_dirichlet
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → Rat) :
    finiteInner (finiteCondExpResidual key f) (finiteCondExpResidual key f) =
      finiteOperatorDirichlet (finiteCondExp key) f := by
  rw [finiteOperatorDirichlet_finiteCondExp_eq_centered_norm (Ω := Ω) key f]
  rfl

omit [DecidableEq Ω] in
theorem finiteCondExpResidual_idempotent
    {β : Type*} [DecidableEq β] (key : Ω → β) (f : Ω → Rat) :
    finiteCondExpResidual key (finiteCondExpResidual key f) =
      finiteCondExpResidual key f := by
  have hCentered : finiteCondExp key (f - finiteCondExp key f) = 0 := by
    change finiteCondExpLinear key (f - finiteCondExp key f) = 0
    rw [map_sub]
    ext x
    change finiteCondExp key f x -
        finiteCondExp key (finiteCondExp key f) x = 0
    rw [finiteCondExp_idempotent]
    ring
  unfold finiteCondExpResidual
  rw [hCentered]
  simp

omit [DecidableEq Ω] in
theorem finiteCondExpResidual_commute_of_finiteCondExp_commute
    {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (key₁ : Ω → β) (key₂ : Ω → γ)
    (hcomm :
      ∀ f : Ω → Rat,
        finiteCondExp key₁ (finiteCondExp key₂ f) =
          finiteCondExp key₂ (finiteCondExp key₁ f))
    (f : Ω → Rat) :
    finiteCondExpResidual key₁ (finiteCondExpResidual key₂ f) =
      finiteCondExpResidual key₂ (finiteCondExpResidual key₁ f) := by
  unfold finiteCondExpResidual
  have h₁ :
      finiteCondExp key₁ (f - finiteCondExp key₂ f) =
        finiteCondExp key₁ f -
          finiteCondExp key₁ (finiteCondExp key₂ f) := by
    change
      finiteCondExpLinear key₁ (f - finiteCondExp key₂ f) =
        finiteCondExpLinear key₁ f -
          finiteCondExpLinear key₁ (finiteCondExp key₂ f)
    rw [map_sub]
  have h₂ :
      finiteCondExp key₂ (f - finiteCondExp key₁ f) =
        finiteCondExp key₂ f -
          finiteCondExp key₂ (finiteCondExp key₁ f) := by
    change
      finiteCondExpLinear key₂ (f - finiteCondExp key₁ f) =
        finiteCondExpLinear key₂ f -
          finiteCondExpLinear key₂ (finiteCondExp key₁ f)
    rw [map_sub]
  rw [h₁, h₂, hcomm f]
  ext x
  simp
  ring

omit [DecidableEq Ω] in
theorem finiteInner_finiteCondExpResidual_cross_eq_norm_of_commute
    {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (key₁ : Ω → β) (key₂ : Ω → γ)
    (hcomm :
      ∀ f : Ω → Rat,
        finiteCondExp key₁ (finiteCondExp key₂ f) =
          finiteCondExp key₂ (finiteCondExp key₁ f))
    (f : Ω → Rat) :
    finiteInner
        (finiteCondExpResidual key₁ f)
        (finiteCondExpResidual key₂ f) =
      finiteInner
        (finiteCondExpResidual key₁ (finiteCondExpResidual key₂ f))
        (finiteCondExpResidual key₁ (finiteCondExpResidual key₂ f)) := by
  let h := finiteCondExpResidual key₁ (finiteCondExpResidual key₂ f)
  have hR₂h :
      finiteCondExpResidual key₂ h = h := by
    dsimp [h]
    rw [finiteCondExpResidual_commute_of_finiteCondExp_commute
      (Ω := Ω) key₂ key₁ (fun g => (hcomm g).symm)
      (finiteCondExpResidual key₂ f)]
    rw [finiteCondExpResidual_idempotent]
  calc
    finiteInner
        (finiteCondExpResidual key₁ f)
        (finiteCondExpResidual key₂ f)
        = finiteInner f h := by
          dsimp [h]
          exact
            (finiteInner_finiteCondExpResidual_eq_residual_left
              (Ω := Ω) key₁ f (finiteCondExpResidual key₂ f)).symm
    _ = finiteInner
          (finiteCondExpResidual key₂ f) h := by
          have hAdj :=
            finiteInner_finiteCondExpResidual_eq_residual_left
              (Ω := Ω) key₂ f h
          rw [hR₂h] at hAdj
          exact hAdj
    _ = finiteInner h h := by
          dsimp [h]
          exact
            (finiteInner_finiteCondExpResidual_right_eq_dirichlet
              (Ω := Ω) key₁ (finiteCondExpResidual key₂ f)).trans
              (finiteInner_finiteCondExpResidual_self_eq_dirichlet
                (Ω := Ω) key₁ (finiteCondExpResidual key₂ f)).symm

omit [DecidableEq Ω] in
theorem finiteInner_finiteCondExpResidual_cross_nonneg_of_commute
    {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (key₁ : Ω → β) (key₂ : Ω → γ)
    (hcomm :
      ∀ f : Ω → Rat,
        finiteCondExp key₁ (finiteCondExp key₂ f) =
          finiteCondExp key₂ (finiteCondExp key₁ f))
    (f : Ω → Rat) :
    0 ≤ finiteInner
        (finiteCondExpResidual key₁ f)
        (finiteCondExpResidual key₂ f) := by
  rw [finiteInner_finiteCondExpResidual_cross_eq_norm_of_commute
    (Ω := Ω) key₁ key₂ hcomm f]
  exact finiteInner_self_nonneg (Ω := Ω) _

omit [DecidableEq Ω] in
theorem finiteCondExp_centered_eq_zero {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → Rat) :
    finiteCondExp key (f - finiteCondExp key f) = 0 := by
  change finiteCondExpLinear key (f - finiteCondExp key f) = 0
  rw [map_sub]
  ext x
  change finiteCondExp key f x -
      finiteCondExp key (finiteCondExp key f) x = 0
  rw [finiteCondExp_idempotent]
  ring

omit [DecidableEq Ω] in
theorem finiteOperatorDirichlet_eq_centered_of_selfAdjoint_fixedCondExp
    {β : Type*} [DecidableEq β] (key : Ω → β)
    (T : (Ω → Rat) → (Ω → Rat))
    (hSelfAdj :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (hFixCond :
      ∀ f : Ω → Rat,
        T (finiteCondExp key f) = finiteCondExp key f)
    (hApplyCentered :
      ∀ f : Ω → Rat,
        T (f - finiteCondExp key f) =
          T f - finiteCondExp key f)
    (f : Ω → Rat) :
    finiteOperatorDirichlet T f =
      finiteOperatorDirichlet T (f - finiteCondExp key f) := by
  let p : Ω → Rat := finiteCondExp key f
  have hTp : T p = p := by
    dsimp [p]
    exact hFixCond f
  have hApply :
      T (f - p) = T f - p := by
    dsimp [p]
    exact hApplyCentered f
  have hCross : finiteInner p (T f) = finiteInner f p := by
    calc
      finiteInner p (T f) = finiteInner (T p) f := hSelfAdj p f
      _ = finiteInner p f := by rw [hTp]
      _ = finiteInner f p := finiteInner_comm (Ω := Ω) p f
  unfold finiteOperatorDirichlet
  rw [hApply]
  rw [finiteInner_sub_self f p]
  rw [finiteInner_sub_sub f p (T f) p]
  rw [hCross]
  ring

noncomputable def finiteGeneratorDirichlet
    (L : (Ω → Rat) → (Ω → Rat)) (f : Ω → Rat) : Rat :=
  - finiteInner f (L f)

def OperatorSpectralGapAtLeast
    (T : (Ω → Rat) → (Ω → Rat)) (gap : Rat) : Prop :=
  ∀ f : Ω → Rat, finiteMeanZero f →
    gap * finiteInner f f ≤ finiteOperatorDirichlet T f

omit [DecidableEq Ω] in
theorem finiteMeanZero_eq_zero_of_subsingleton [Subsingleton Ω]
    {f : Ω → Rat} (hf0 : finiteMeanZero f) :
    f = 0 := by
  by_cases hΩ : Nonempty Ω
  · rcases hΩ with ⟨x0⟩
    have hConst : ∀ x : Ω, f x = f x0 := by
      intro x
      rw [Subsingleton.elim x x0]
    have hSum : (∑ x : Ω, f x) = (Fintype.card Ω : Rat) * f x0 := by
      calc
        (∑ x : Ω, f x) = ∑ _x : Ω, f x0 := by
          apply Finset.sum_congr rfl
          intro x _
          exact hConst x
        _ = (Fintype.card Ω : Rat) * f x0 := by
          rw [Finset.sum_const, Finset.card_univ]
          simp [nsmul_eq_mul]
    have hCardNe : (Fintype.card Ω : Rat) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨x0⟩))
    have hMul : (Fintype.card Ω : Rat) * f x0 = 0 := by
      rw [← hSum]
      exact hf0
    have hx0 : f x0 = 0 := (mul_eq_zero.mp hMul).resolve_left hCardNe
    funext x
    rw [hConst x, hx0]
    rfl
  · funext x
    exact (hΩ ⟨x⟩).elim

omit [DecidableEq Ω] in
theorem operatorSpectralGapAtLeast_of_subsingleton [Subsingleton Ω]
    (T : (Ω → Rat) → (Ω → Rat)) (gap : Rat) :
    OperatorSpectralGapAtLeast (Ω := Ω) T gap := by
  intro f hf0
  have hf : f = 0 :=
    finiteMeanZero_eq_zero_of_subsingleton (Ω := Ω) hf0
  rw [hf]
  unfold finiteOperatorDirichlet finiteInner
  simp

def RayleighUpperOnMeanZero
    (T : (Ω → Rat) → (Ω → Rat)) (bound : Rat) : Prop :=
  ∀ f : Ω → Rat, finiteMeanZero f →
    finiteInner f (T f) ≤ bound * finiteInner f f

omit [DecidableEq Ω] in
theorem rayleighUpperOnMeanZero_of_realLinearRayleigh
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (TReal : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    {bound : Rat}
    (hCast :
      ∀ f : Ω → Rat,
        TReal (ratFunctionToReal f) = ratFunctionToReal (T f))
    (hReal :
      ∀ F : Ω → ℝ, finiteMeanZeroReal F →
        finiteInnerReal F (TReal F) ≤
          (bound : ℝ) * finiteInnerReal F F) :
    RayleighUpperOnMeanZero (Ω := Ω) (fun f => T f) bound := by
  intro f hf0
  have h :=
    hReal (ratFunctionToReal f)
      (finiteMeanZeroReal_ratFunctionToReal (Ω := Ω) hf0)
  rw [hCast f] at h
  rw [finiteInnerReal_ratFunctionToReal (Ω := Ω) f (T f),
    finiteInnerReal_ratFunctionToReal (Ω := Ω) f f] at h
  exact_mod_cast h

omit [DecidableEq Ω] in
theorem rayleighUpperOnMeanZero_of_euclideanRayleigh
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (TEuclidean : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω)
    {bound : Rat}
    (hCast :
      ∀ f : Ω → Rat,
        TEuclidean (functionToEuclidean (ratFunctionToReal f)) =
          functionToEuclidean (ratFunctionToReal (T f)))
    (hEuclidean :
      ∀ F : EuclideanSpace ℝ Ω, finiteMeanZeroEuclidean F →
        finiteInnerEuclidean F (TEuclidean F) ≤
          (bound : ℝ) * finiteInnerEuclidean F F) :
    RayleighUpperOnMeanZero (Ω := Ω) (fun f => T f) bound := by
  intro f hf0
  have hf0Real : finiteMeanZeroReal (ratFunctionToReal f) :=
    finiteMeanZeroReal_ratFunctionToReal (Ω := Ω) hf0
  have h :=
    hEuclidean (functionToEuclidean (ratFunctionToReal f))
      (finiteMeanZeroEuclidean_functionToEuclidean (Ω := Ω) hf0Real)
  rw [hCast f] at h
  rw [finiteInnerEuclidean_functionToEuclidean (Ω := Ω)
      (ratFunctionToReal f) (ratFunctionToReal (T f)),
    finiteInnerEuclidean_functionToEuclidean (Ω := Ω)
      (ratFunctionToReal f) (ratFunctionToReal f)] at h
  rw [finiteInnerReal_ratFunctionToReal (Ω := Ω) f (T f),
    finiteInnerReal_ratFunctionToReal (Ω := Ω) f f] at h
  exact_mod_cast h

omit [DecidableEq Ω] in
theorem rayleighUpperOnMeanZero_of_euclideanMeanZeroSpectral
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (TEuclidean : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω)
    {bound : Rat}
    (hCast :
      ∀ f : Ω → Rat,
        TEuclidean (functionToEuclidean (ratFunctionToReal f)) =
          functionToEuclidean (ratFunctionToReal (T f)))
    (hPreserve :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          finiteMeanZeroEuclidean (TEuclidean F))
    (hSymm :
      (finiteMeanZeroEuclideanRestriction
        (Ω := Ω) TEuclidean hPreserve).IsSymmetric)
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction
            (Ω := Ω) TEuclidean hPreserve) μ →
            μ ≤ (bound : ℝ)) :
    RayleighUpperOnMeanZero (Ω := Ω) (fun f => T f) bound :=
  rayleighUpperOnMeanZero_of_euclideanRayleigh
    (Ω := Ω) T TEuclidean hCast
    (finiteMeanZeroEuclidean_rayleigh_of_restricted_isSymmetric_eigenvalue_le
      (Ω := Ω) TEuclidean hPreserve hSymm hEig)

theorem rayleighUpperOnMeanZero_of_canonicalEuclideanMeanZeroSpectral
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    {bound : Rat}
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (hPreserve :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          finiteMeanZeroEuclidean (ratLinearMapEuclideanExtension (Ω := Ω) T F))
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction
            (Ω := Ω) (ratLinearMapEuclideanExtension (Ω := Ω) T) hPreserve) μ →
            μ ≤ (bound : ℝ)) :
    RayleighUpperOnMeanZero (Ω := Ω) (fun f => T f) bound :=
  rayleighUpperOnMeanZero_of_euclideanMeanZeroSpectral
    (Ω := Ω) T (ratLinearMapEuclideanExtension (Ω := Ω) T)
    (ratLinearMapEuclideanExtension_cast (Ω := Ω) T)
    hPreserve
    (ratLinearMapEuclideanExtension_restriction_isSymmetric
      (Ω := Ω) T hSelf hPreserve)
    hEig

def GeneratorSpectralGapAtLeast
    (L : (Ω → Rat) → (Ω → Rat)) (gap : Rat) : Prop :=
  ∀ f : Ω → Rat, finiteMeanZero f →
    gap * finiteInner f f ≤ finiteGeneratorDirichlet L f

def OperatorGeneratorRelation
    (T L : (Ω → Rat) → (Ω → Rat)) : Prop :=
  ∀ f x, L f x = T f x - f x

section EquivTransport

variable {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']

noncomputable def pullFunction (e : Ω ≃ Ω') (g : Ω' → Rat) : Ω → Rat :=
  fun x => g (e x)

noncomputable def pushFunction (e : Ω ≃ Ω') (f : Ω → Rat) : Ω' → Rat :=
  fun y => f (e.symm y)

noncomputable def transportOperator
    (e : Ω ≃ Ω') (T : (Ω → Rat) → (Ω → Rat)) :
    (Ω' → Rat) → (Ω' → Rat) :=
  fun g => pushFunction e (T (pullFunction e g))

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem transportOperator_finiteCondExp
    {β : Type*} [DecidableEq β] (e : Ω ≃ Ω') (key : Ω → β) :
    transportOperator e (finiteCondExp key) =
      finiteCondExp (fun y : Ω' => key (e.symm y)) := by
  funext f y
  unfold transportOperator pushFunction pullFunction finiteCondExp finsetAverage
  let S : Finset Ω := fiberFinset key (key (e.symm y))
  let T : Finset Ω' :=
    fiberFinset (fun y' : Ω' => key (e.symm y')) (key (e.symm y))
  have hMap : S.map e.toEmbedding = T := by
    ext z
    simp [S, T, mem_fiberFinset]
  have hSum : (∑ x ∈ S, f (e x)) = ∑ z ∈ T, f z := by
    rw [← hMap]
    simp
  have hCard : S.card = T.card := by
    rw [← hMap, Finset.card_map]
  rw [hSum, hCard]

omit [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω'] in
theorem pull_pushFunction (e : Ω ≃ Ω') (f : Ω → Rat) :
    pullFunction e (pushFunction e f) = f := by
  funext x
  simp [pullFunction, pushFunction]

omit [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω'] in
theorem push_pullFunction (e : Ω ≃ Ω') (g : Ω' → Rat) :
    pushFunction e (pullFunction e g) = g := by
  funext y
  simp [pullFunction, pushFunction]

omit [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω'] in
theorem transportOperator_symm_transportOperator
    (e : Ω ≃ Ω') (T : (Ω → Rat) → (Ω → Rat)) :
    transportOperator e.symm (transportOperator e T) = T := by
  funext f x
  have hpull : pullFunction e (pullFunction e.symm f) = f := by
    funext x
    simp [pullFunction]
  simp [transportOperator, pushFunction, hpull]

omit [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω'] in
theorem transportOperator_transportOperator_symm
    (e : Ω ≃ Ω') (T : (Ω' → Rat) → (Ω' → Rat)) :
    transportOperator e (transportOperator e.symm T) = T := by
  funext f y
  have hpull : pullFunction e.symm (pullFunction e f) = f := by
    funext y
    simp [pullFunction]
  simp [transportOperator, pushFunction, hpull]

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem finiteInner_pullFunction
    (e : Ω ≃ Ω') (f g : Ω' → Rat) :
    finiteInner (pullFunction e f) (pullFunction e g) =
      finiteInner f g := by
  unfold finiteInner pullFunction
  exact Equiv.sum_comp e (fun y : Ω' => f y * g y)

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem finiteMeanZero_pullFunction
    (e : Ω ≃ Ω') {f : Ω' → Rat}
    (hf : finiteMeanZero f) :
    finiteMeanZero (pullFunction e f) := by
  unfold finiteMeanZero pullFunction at *
  rw [Equiv.sum_comp e f]
  exact hf

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem finiteInner_pushFunction
    (e : Ω ≃ Ω') (f g : Ω → Rat) :
    finiteInner (pushFunction e f) (pushFunction e g) =
      finiteInner f g := by
  unfold finiteInner pushFunction
  exact Equiv.sum_comp e.symm (fun x : Ω => f x * g x)

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem finiteMeanZero_pushFunction
    (e : Ω ≃ Ω') {f : Ω → Rat}
    (hf : finiteMeanZero f) :
    finiteMeanZero (pushFunction e f) := by
  unfold finiteMeanZero pushFunction at *
  rw [Equiv.sum_comp e.symm f]
  exact hf

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem finiteOperatorDirichlet_transportOperator
    (e : Ω ≃ Ω') (T : (Ω → Rat) → (Ω → Rat)) (f : Ω' → Rat) :
    finiteOperatorDirichlet (transportOperator e T) f =
      finiteOperatorDirichlet T (pullFunction e f) := by
  unfold finiteOperatorDirichlet transportOperator
  rw [← finiteInner_pullFunction e f f]
  have hInner :=
    finiteInner_pullFunction e f
      (pushFunction e (T (pullFunction e f)))
  rw [pull_pushFunction e (T (pullFunction e f))] at hInner
  rw [← hInner]

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem operatorSpectralGapAtLeast_transport
    (e : Ω ≃ Ω') {T : (Ω → Rat) → (Ω → Rat)} {gap : Rat}
    (hGap : OperatorSpectralGapAtLeast (Ω := Ω) T gap) :
    OperatorSpectralGapAtLeast (Ω := Ω') (transportOperator e T) gap := by
  intro f hf0
  have h := hGap (pullFunction e f) (finiteMeanZero_pullFunction e hf0)
  rw [finiteOperatorDirichlet_transportOperator]
  simpa [finiteInner_pullFunction e f f] using h

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem operatorSpectralGapAtLeast_untransport
    (e : Ω ≃ Ω') {T : (Ω → Rat) → (Ω → Rat)} {gap : Rat}
    (hGap :
      OperatorSpectralGapAtLeast (Ω := Ω') (transportOperator e T) gap) :
    OperatorSpectralGapAtLeast (Ω := Ω) T gap := by
  intro f hf0
  have h := hGap (pushFunction e f) (finiteMeanZero_pushFunction e hf0)
  rw [finiteOperatorDirichlet_transportOperator] at h
  rw [pull_pushFunction] at h
  simpa [finiteInner_pushFunction e f f] using h

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem finiteGeneratorDirichlet_transportOperator
    (e : Ω ≃ Ω') (L : (Ω → Rat) → (Ω → Rat)) (f : Ω' → Rat) :
    finiteGeneratorDirichlet (transportOperator e L) f =
      finiteGeneratorDirichlet L (pullFunction e f) := by
  unfold finiteGeneratorDirichlet transportOperator
  have hInner :=
    finiteInner_pullFunction e f
      (pushFunction e (L (pullFunction e f)))
  rw [pull_pushFunction e (L (pullFunction e f))] at hInner
  rw [← hInner]

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem generatorSpectralGapAtLeast_transport
    (e : Ω ≃ Ω') {L : (Ω → Rat) → (Ω → Rat)} {gap : Rat}
    (hGap : GeneratorSpectralGapAtLeast (Ω := Ω) L gap) :
    GeneratorSpectralGapAtLeast (Ω := Ω') (transportOperator e L) gap := by
  intro f hf0
  have h := hGap (pullFunction e f) (finiteMeanZero_pullFunction e hf0)
  rw [finiteGeneratorDirichlet_transportOperator]
  simpa [finiteInner_pullFunction e f f] using h

omit [DecidableEq Ω] [DecidableEq Ω'] in
theorem generatorSpectralGapAtLeast_untransport
    (e : Ω ≃ Ω') {L : (Ω → Rat) → (Ω → Rat)} {gap : Rat}
    (hGap :
      GeneratorSpectralGapAtLeast (Ω := Ω') (transportOperator e L) gap) :
    GeneratorSpectralGapAtLeast (Ω := Ω) L gap := by
  intro f hf0
  have h := hGap (pushFunction e f) (finiteMeanZero_pushFunction e hf0)
  rw [finiteGeneratorDirichlet_transportOperator] at h
  rw [pull_pushFunction] at h
  simpa [finiteInner_pushFunction e f f] using h

end EquivTransport

noncomputable def operatorDifferenceGenerator
    (T : (Ω → Rat) → (Ω → Rat)) (f : Ω → Rat) (x : Ω) : Rat :=
  T f x - f x

omit [Fintype Ω] [DecidableEq Ω] in
theorem transportOperator_operatorDifferenceGenerator
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']
    (e : Ω ≃ Ω') (T : (Ω → Rat) → (Ω → Rat)) :
    transportOperator e (operatorDifferenceGenerator T) =
      operatorDifferenceGenerator (transportOperator e T) := by
  funext f y
  unfold transportOperator operatorDifferenceGenerator pushFunction pullFunction
  simp

omit [Fintype Ω] [DecidableEq Ω] in
theorem operatorDifferenceGenerator_relation
    (T : (Ω → Rat) → (Ω → Rat)) :
    OperatorGeneratorRelation T (operatorDifferenceGenerator T) := by
  intro f x
  rfl

omit [Fintype Ω] [DecidableEq Ω] in
theorem operatorGeneratorRelation_transport
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']
    (e : Ω ≃ Ω') {T L : (Ω → Rat) → (Ω → Rat)}
    (hRel : OperatorGeneratorRelation T L) :
    OperatorGeneratorRelation
      (transportOperator e T) (transportOperator e L) := by
  intro f y
  unfold transportOperator pushFunction pullFunction
  rw [hRel]
  simp

omit [DecidableEq Ω] in
theorem finiteGeneratorDirichlet_eq_operatorDirichlet_of_relation
    {T L : (Ω → Rat) → (Ω → Rat)}
    (hRel : OperatorGeneratorRelation T L) (f : Ω → Rat) :
    finiteGeneratorDirichlet L f = finiteOperatorDirichlet T f := by
  unfold finiteGeneratorDirichlet finiteOperatorDirichlet finiteInner
  have hPoint :
      (∑ x : Ω, f x * L f x) =
        ∑ x : Ω, (f x * T f x - f x * f x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hRel f x]
    ring
  rw [hPoint, Finset.sum_sub_distrib]
  ring

omit [DecidableEq Ω] in
theorem generatorSpectralGapAtLeast_of_operatorSpectralGapAtLeast
    {T L : (Ω → Rat) → (Ω → Rat)} {gap : Rat}
    (hRel : OperatorGeneratorRelation T L)
    (hGap : OperatorSpectralGapAtLeast T gap) :
    GeneratorSpectralGapAtLeast L gap := by
  intro f hf0
  rw [finiteGeneratorDirichlet_eq_operatorDirichlet_of_relation hRel f]
  exact hGap f hf0

omit [DecidableEq Ω] in
theorem operatorSpectralGapAtLeast_of_generatorSpectralGapAtLeast
    {T L : (Ω → Rat) → (Ω → Rat)} {gap : Rat}
    (hRel : OperatorGeneratorRelation T L)
    (hGap : GeneratorSpectralGapAtLeast L gap) :
    OperatorSpectralGapAtLeast T gap := by
  intro f hf0
  rw [← finiteGeneratorDirichlet_eq_operatorDirichlet_of_relation hRel f]
  exact hGap f hf0

omit [DecidableEq Ω] in
theorem operatorSpectralGapAtLeast_of_dirichlet_comparison
    {TH Tsw : (Ω → Rat) → (Ω → Rat)}
    {factor gammaH : Rat}
    (hFactorNonneg : 0 ≤ factor)
    (hHeatBath : OperatorSpectralGapAtLeast TH gammaH)
    (hComparison :
      ∀ f : Ω → Rat,
        factor * finiteOperatorDirichlet TH f ≤ finiteOperatorDirichlet Tsw f) :
    OperatorSpectralGapAtLeast Tsw (factor * gammaH) := by
  intro f hf0
  have hH := hHeatBath f hf0
  have hMul := mul_le_mul_of_nonneg_left hH hFactorNonneg
  calc
    (factor * gammaH) * finiteInner f f =
        factor * (gammaH * finiteInner f f) := by ring
    _ ≤ factor * finiteOperatorDirichlet TH f := hMul
    _ ≤ finiteOperatorDirichlet Tsw f := hComparison f

omit [DecidableEq Ω] in
theorem operatorSpectralGapAtLeast_of_dirichlet_comparison_meanZero
    {TH Tsw : (Ω → Rat) → (Ω → Rat)}
    {factor gammaH : Rat}
    (hFactorNonneg : 0 ≤ factor)
    (hHeatBath : OperatorSpectralGapAtLeast TH gammaH)
    (hComparison :
      ∀ f : Ω → Rat, finiteMeanZero f →
        factor * finiteOperatorDirichlet TH f ≤ finiteOperatorDirichlet Tsw f) :
    OperatorSpectralGapAtLeast Tsw (factor * gammaH) := by
  intro f hf0
  have hH := hHeatBath f hf0
  have hMul := mul_le_mul_of_nonneg_left hH hFactorNonneg
  calc
    (factor * gammaH) * finiteInner f f =
        factor * (gammaH * finiteInner f f) := by ring
    _ ≤ factor * finiteOperatorDirichlet TH f := hMul
    _ ≤ finiteOperatorDirichlet Tsw f := hComparison f hf0

omit [DecidableEq Ω] in
theorem operatorSpectralGapAtLeast_of_scaled_dirichlet
    {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    {scale activeGap targetGap : Rat}
    (hScaleNonneg : 0 ≤ scale)
    (hTarget : targetGap ≤ scale * activeGap)
    (hDir :
      ∀ f : Ω → Rat,
        finiteOperatorDirichlet Tlazy f =
          scale * finiteOperatorDirichlet Tactive f)
    (hActive : OperatorSpectralGapAtLeast Tactive activeGap) :
    OperatorSpectralGapAtLeast Tlazy targetGap := by
  intro f hf0
  have hNormNonneg : 0 ≤ finiteInner f f :=
    finiteInner_self_nonneg (Ω := Ω) f
  have hTargetNorm :
      targetGap * finiteInner f f ≤
        (scale * activeGap) * finiteInner f f :=
    mul_le_mul_of_nonneg_right hTarget hNormNonneg
  have hActiveF := hActive f hf0
  have hScaled :
      scale * (activeGap * finiteInner f f) ≤
        scale * finiteOperatorDirichlet Tactive f :=
    mul_le_mul_of_nonneg_left hActiveF hScaleNonneg
  calc
    targetGap * finiteInner f f ≤
        (scale * activeGap) * finiteInner f f := hTargetNorm
    _ = scale * (activeGap * finiteInner f f) := by ring
    _ ≤ scale * finiteOperatorDirichlet Tactive f := hScaled
    _ = finiteOperatorDirichlet Tlazy f := by rw [hDir f]

omit [DecidableEq Ω] in
theorem operatorSpectralGapAtLeast_of_rayleighUpperOnMeanZero
    {T : (Ω → Rat) → (Ω → Rat)} {bound gap : Rat}
    (hGap : gap = 1 - bound)
    (hRayleigh : RayleighUpperOnMeanZero (Ω := Ω) T bound) :
    OperatorSpectralGapAtLeast (Ω := Ω) T gap := by
  intro f hf0
  have hRay := hRayleigh f hf0
  unfold finiteOperatorDirichlet
  subst gap
  have hSub :
      finiteInner f f - bound * finiteInner f f ≤
        finiteInner f f - finiteInner f (T f) :=
    sub_le_sub_left hRay (finiteInner f f)
  calc
    ((1 : Rat) - bound) * finiteInner f f =
        finiteInner f f - bound * finiteInner f f := by ring
    _ ≤ finiteInner f f - finiteInner f (T f) := hSub

theorem operatorGapDefectBilinReal_nonneg_on_ratSubmoduleRealSpan
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) {gap : Rat}
    (U : Submodule Rat (Ω → Rat))
    (hRat :
      ∀ f : Ω → Rat, f ∈ U →
        0 ≤ operatorGapDefectBilin (Ω := Ω) T gap f f)
    {F : Ω → ℝ}
    (hF : F ∈ ratSubmoduleRealSpan (Ω := Ω) U) :
    0 ≤ operatorGapDefectBilinReal (Ω := Ω) T gap F F := by
  classical
  let Bq := operatorGapDefectBilin (Ω := Ω) T gap
  let Br := operatorGapDefectBilinReal (Ω := Ω) T gap
  let BqSub : LinearMap.BilinForm Rat U :=
    LinearMap.mk₂ Rat
      (fun f g : U => Bq ((f : U) : Ω → Rat) ((g : U) : Ω → Rat))
      (by
        intro f g h
        simp [Submodule.coe_add, LinearMap.add_apply])
      (by
        intro a f g
        simp [LinearMap.smul_apply, smul_eq_mul])
      (by
        intro f g h
        simp [Submodule.coe_add])
      (by
        intro a f g
        simp [smul_eq_mul])
  have hSymmSub : BqSub.IsSymm := by
    rw [LinearMap.BilinForm.isSymm_def]
    intro f g
    change
      Bq ((f : U) : Ω → Rat) ((g : U) : Ω → Rat) =
        Bq ((g : U) : Ω → Rat) ((f : U) : Ω → Rat)
    have hSymm := operatorGapDefectBilin_isSymm (Ω := Ω) T gap
    rw [LinearMap.BilinForm.isSymm_def] at hSymm
    exact hSymm _ _
  haveI : FiniteDimensional Rat U := inferInstance
  let ι := Fin (Module.finrank Rat U)
  let hExists :=
    LinearMap.BilinForm.exists_orthogonal_basis
      (B := BqSub)
      (LinearMap.BilinForm.isSymm_iff.mp hSymmSub)
  let b : Module.Basis ι Rat U := Classical.choose hExists
  have hbOrtho : BqSub.IsOrthoᵢ b := Classical.choose_spec hExists
  rcases
    realFunction_mem_ratSubmoduleRealSpan_basis_sum
      (Ω := Ω) b hF with
    ⟨a, hExpand⟩
  let v : ι → Ω → ℝ :=
    fun i => ratFunctionToReal (Ω := Ω) (((b i : U) : Ω → Rat))
  have hOrthoReal :
      ∀ i j : ι, i ≠ j → Br (v i) (v j) = 0 := by
    intro i j hij
    have hRatOrtho :
        Bq (((b i : U) : Ω → Rat)) (((b j : U) : Ω → Rat)) = 0 := by
      change BqSub (b i) (b j) = 0
      simpa [LinearMap.isOrtho_def] using hbOrtho hij
    change
      operatorGapDefectBilinReal (Ω := Ω) T gap
          (ratFunctionToReal (Ω := Ω) (((b i : U) : Ω → Rat)))
          (ratFunctionToReal (Ω := Ω) (((b j : U) : Ω → Rat))) = 0
    rw [operatorGapDefectBilinReal_ratFunctionToReal (Ω := Ω) T gap]
    exact_mod_cast (by simpa [Bq] using hRatOrtho)
  have hDiagNonneg :
      ∀ i : ι, 0 ≤ Br (v i) (v i) := by
    intro i
    have hRatDiag :
        0 ≤ Bq (((b i : U) : Ω → Rat)) (((b i : U) : Ω → Rat)) :=
      hRat (((b i : U) : Ω → Rat)) (b i).2
    change
      0 ≤ operatorGapDefectBilinReal (Ω := Ω) T gap
          (ratFunctionToReal (Ω := Ω) (((b i : U) : Ω → Rat)))
          (ratFunctionToReal (Ω := Ω) (((b i : U) : Ω → Rat)))
    rw [operatorGapDefectBilinReal_ratFunctionToReal (Ω := Ω) T gap]
    exact_mod_cast (by simpa [Bq] using hRatDiag)
  rw [hExpand]
  rw [bilinForm_sum_smul_self_of_pairwise_orthogonal Br a v hOrthoReal]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_self_nonneg (a i)) (hDiagNonneg i)

theorem ratLinearMapRealExtension_rayleighUpper_on_ratSubmoduleRealSpan
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (U : Submodule Rat (Ω → Rat)) {bound : Rat}
    (hRat :
      ∀ f : Ω → Rat, f ∈ U →
        finiteInner f (T f) ≤ bound * finiteInner f f)
    {F : Ω → ℝ}
    (hF : F ∈ ratSubmoduleRealSpan (Ω := Ω) U) :
    finiteInnerReal F (ratLinearMapRealExtension T F) ≤
      (bound : ℝ) * finiteInnerReal F F := by
  have hNonneg :
      0 ≤ operatorGapDefectBilinReal
        (Ω := Ω) T ((1 : Rat) - bound) F F :=
    operatorGapDefectBilinReal_nonneg_on_ratSubmoduleRealSpan
        (Ω := Ω) T U
        (by
          intro f hfU
          rw [operatorGapDefectBilin_self]
          have h := hRat f hfU
          have hNonneg :
              0 ≤ bound * finiteInner f f - finiteInner f (T f) :=
            sub_nonneg.mpr h
          have hEq :
              bound * finiteInner f f - finiteInner f (T f) =
                finiteInner f f - finiteInner f (T f) -
                  ((1 : Rat) - bound) * finiteInner f f := by
            ring
          rw [← hEq]
          exact hNonneg)
        hF
  have hDef :
      operatorGapDefectBilinReal (Ω := Ω) T ((1 : Rat) - bound) F F =
        (bound : ℝ) * finiteInnerReal F F -
          finiteInnerReal F (ratLinearMapRealExtension T F) := by
    rw [operatorGapDefectBilinReal_self
      (Ω := Ω) T ((1 : Rat) - bound) F]
    rw [Rat.cast_sub, Rat.cast_one]
    ring
  rw [hDef] at hNonneg
  exact sub_nonneg.mp hNonneg

theorem operatorGapDefectBilinReal_nonneg_on_meanZero_of_operatorSpectralGapAtLeast
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) {gap : Rat}
    (hGap : OperatorSpectralGapAtLeast (Ω := Ω) (fun f => T f) gap)
    {F : Ω → ℝ} (hF0 : finiteMeanZeroReal F) :
    0 ≤ operatorGapDefectBilinReal (Ω := Ω) T gap F F := by
  classical
  let U : Submodule Rat (Ω → Rat) :=
    (⊤ : Submodule Rat (Ω → Rat)) ⊓ finiteMeanZeroSubmodule (Ω := Ω)
  let Bq := operatorGapDefectBilin (Ω := Ω) T gap
  let Br := operatorGapDefectBilinReal (Ω := Ω) T gap
  let BqSub : LinearMap.BilinForm Rat U :=
    LinearMap.mk₂ Rat
      (fun f g : U => Bq ((f : U) : Ω → Rat) ((g : U) : Ω → Rat))
      (by
        intro f g h
        simp [Submodule.coe_add, LinearMap.add_apply])
      (by
        intro a f g
        simp [LinearMap.smul_apply, smul_eq_mul])
      (by
        intro f g h
        simp [Submodule.coe_add])
      (by
        intro a f g
        simp [smul_eq_mul])
  have hSymmSub : BqSub.IsSymm := by
    rw [LinearMap.BilinForm.isSymm_def]
    intro f g
    change
      Bq ((f : U) : Ω → Rat) ((g : U) : Ω → Rat) =
        Bq ((g : U) : Ω → Rat) ((f : U) : Ω → Rat)
    have hSymm := operatorGapDefectBilin_isSymm (Ω := Ω) T gap
    rw [LinearMap.BilinForm.isSymm_def] at hSymm
    exact hSymm _ _
  let ι := Fin (Module.finrank Rat U)
  let hExists :=
    LinearMap.BilinForm.exists_orthogonal_basis
      (B := BqSub)
      (LinearMap.BilinForm.isSymm_iff.mp hSymmSub)
  let b : Module.Basis ι Rat U := Classical.choose hExists
  have hbOrtho : BqSub.IsOrthoᵢ b := Classical.choose_spec hExists
  have hFspanTop :
      F ∈ ratSubmoduleRealSpan
        (Ω := Ω) (⊤ : Submodule Rat (Ω → Rat)) :=
    ratSubmoduleRealSpan_top (Ω := Ω) F
  have hFspan :
      F ∈ ratSubmoduleRealSpan (Ω := Ω) U := by
    dsimp [U]
    simpa using
      (ratSubmoduleRealSpan_meanZero_mem_inter
        (Ω := Ω) (U := (⊤ : Submodule Rat (Ω → Rat)))
        hFspanTop hF0)
  rcases
    realFunction_mem_ratSubmoduleRealSpan_basis_sum
      (Ω := Ω) b hFspan with
    ⟨a, hExpand⟩
  let v : ι → Ω → ℝ :=
    fun i => ratFunctionToReal (Ω := Ω) (((b i : U) : Ω → Rat))
  have hOrthoReal :
      ∀ i j : ι, i ≠ j → Br (v i) (v j) = 0 := by
    intro i j hij
    have hRatOrtho :
        Bq (((b i : U) : Ω → Rat)) (((b j : U) : Ω → Rat)) = 0 := by
      change BqSub (b i) (b j) = 0
      simpa [LinearMap.isOrtho_def] using hbOrtho hij
    change
      operatorGapDefectBilinReal (Ω := Ω) T gap
          (ratFunctionToReal (Ω := Ω) (((b i : U) : Ω → Rat)))
          (ratFunctionToReal (Ω := Ω) (((b j : U) : Ω → Rat))) = 0
    rw [operatorGapDefectBilinReal_ratFunctionToReal]
    exact_mod_cast (by simpa [Bq] using hRatOrtho)
  have hDiagNonneg :
      ∀ i : ι, 0 ≤ Br (v i) (v i) := by
    intro i
    have hRatDiag :
        0 ≤ Bq (((b i : U) : Ω → Rat)) (((b i : U) : Ω → Rat)) := by
      rw [operatorGapDefectBilin_self]
      have hMean : finiteMeanZero (((b i : U) : Ω → Rat)) := by
        simpa [finiteMeanZeroSubmodule] using (b i).2.2
      have h := hGap (((b i : U) : Ω → Rat)) hMean
      unfold finiteOperatorDirichlet at h
      linarith
    change
      0 ≤ operatorGapDefectBilinReal (Ω := Ω) T gap
          (ratFunctionToReal (Ω := Ω) (((b i : U) : Ω → Rat)))
          (ratFunctionToReal (Ω := Ω) (((b i : U) : Ω → Rat)))
    rw [operatorGapDefectBilinReal_ratFunctionToReal]
    exact_mod_cast (by simpa [Bq] using hRatDiag)
  rw [hExpand]
  rw [bilinForm_sum_smul_self_of_pairwise_orthogonal Br a v hOrthoReal]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_self_nonneg (a i)) (hDiagNonneg i)

theorem ratLinearMapRealExtension_rayleighUpperOnMeanZero_of_operatorSpectralGapAtLeast
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) {gap bound : Rat}
    (hBound : bound = 1 - gap)
    (hGap : OperatorSpectralGapAtLeast (Ω := Ω) (fun f => T f) gap) :
    ∀ F : Ω → ℝ, finiteMeanZeroReal F →
      finiteInnerReal F (ratLinearMapRealExtension T F) ≤
        (bound : ℝ) * finiteInnerReal F F := by
  intro F hF0
  have hNonneg :=
    operatorGapDefectBilinReal_nonneg_on_meanZero_of_operatorSpectralGapAtLeast
      (Ω := Ω) T hGap hF0
  rw [operatorGapDefectBilinReal_self (Ω := Ω) T gap F] at hNonneg
  have hBoundReal : (bound : ℝ) = (1 : ℝ) - (gap : ℝ) := by
    exact_mod_cast hBound
  rw [hBoundReal]
  nlinarith

theorem ratLinearMapEuclideanExtension_rayleighUpperOnMeanZero_of_operatorSpectralGapAtLeast
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) {gap bound : Rat}
    (hBound : bound = 1 - gap)
    (hGap : OperatorSpectralGapAtLeast (Ω := Ω) (fun f => T f) gap) :
    ∀ F : EuclideanSpace ℝ Ω, finiteMeanZeroEuclidean F →
      finiteInnerEuclidean F
          (ratLinearMapEuclideanExtension (Ω := Ω) T F) ≤
        (bound : ℝ) * finiteInnerEuclidean F F := by
  intro F hF0
  have hReal :=
    ratLinearMapRealExtension_rayleighUpperOnMeanZero_of_operatorSpectralGapAtLeast
      (Ω := Ω) T hBound hGap
      (euclideanToFunction F)
      (finiteMeanZeroReal_euclideanToFunction (Ω := Ω) hF0)
  change
    finiteInnerReal (euclideanToFunction F)
        (euclideanToFunction
          (ratLinearMapEuclideanExtension (Ω := Ω) T F)) ≤
      (bound : ℝ) *
        finiteInnerReal (euclideanToFunction F) (euclideanToFunction F)
  rw [euclideanToFunction_ratLinearMapEuclideanExtension]
  exact hReal

omit [DecidableEq Ω] in
theorem operatorSpectralGapAtLeast_of_euclideanMeanZeroSpectral
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (TEuclidean : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω)
    {bound gap : Rat}
    (hGap : gap = 1 - bound)
    (hCast :
      ∀ f : Ω → Rat,
        TEuclidean (functionToEuclidean (ratFunctionToReal f)) =
          functionToEuclidean (ratFunctionToReal (T f)))
    (hPreserve :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          finiteMeanZeroEuclidean (TEuclidean F))
    (hSymm :
      (finiteMeanZeroEuclideanRestriction
        (Ω := Ω) TEuclidean hPreserve).IsSymmetric)
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction
            (Ω := Ω) TEuclidean hPreserve) μ →
            μ ≤ (bound : ℝ)) :
    OperatorSpectralGapAtLeast (Ω := Ω) (fun f => T f) gap :=
  operatorSpectralGapAtLeast_of_rayleighUpperOnMeanZero
    (Ω := Ω) hGap
    (rayleighUpperOnMeanZero_of_euclideanMeanZeroSpectral
      (Ω := Ω) T TEuclidean hCast hPreserve hSymm hEig)

theorem operatorSpectralGapAtLeast_of_canonicalEuclideanMeanZeroSpectral
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    {bound gap : Rat}
    (hGap : gap = 1 - bound)
    (hSelf :
      ∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g)
    (hPreserve :
      ∀ F : EuclideanSpace ℝ Ω,
        finiteMeanZeroEuclidean F →
          finiteMeanZeroEuclidean (ratLinearMapEuclideanExtension (Ω := Ω) T F))
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction
            (Ω := Ω) (ratLinearMapEuclideanExtension (Ω := Ω) T) hPreserve) μ →
            μ ≤ (bound : ℝ)) :
    OperatorSpectralGapAtLeast (Ω := Ω) (fun f => T f) gap :=
  operatorSpectralGapAtLeast_of_rayleighUpperOnMeanZero
    (Ω := Ω) hGap
    (rayleighUpperOnMeanZero_of_canonicalEuclideanMeanZeroSpectral
      (Ω := Ω) T hSelf hPreserve hEig)

omit [DecidableEq Ω] in
theorem finiteOperatorDirichlet_eq_inner_of_map_zero
    {T : (Ω → Rat) → (Ω → Rat)} {f : Ω → Rat}
    (hZero : T f = 0) :
    finiteOperatorDirichlet T f = finiteInner f f := by
  unfold finiteOperatorDirichlet finiteInner
  rw [hZero]
  simp

end FiniteProbability

end KTV.Johnson
