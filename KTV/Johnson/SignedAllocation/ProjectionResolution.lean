import KTV.Johnson.SignedAllocation.ProjectionResolution.Core

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- row-space projection-resolution in the form used by the manuscript: a finite chosen-sector
orthogonal projection package only on the row space
`R = L²(F_1)+L²(F_2)+L²(F_3)`.  Unlike
`ProjectionResolutionCompatibleChosenSectorProjectionCore`, this does not assert that the
harmonic-pair sectors decompose the whole ambient function space. -/
structure RowSpaceChosenSectorProjectionResolutionCore
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  Index : Type*
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  label_injective : Function.Injective label
  project :
    Index →
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat)
  decomposes_on_rowSpace :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      f ∈ compatibleRowSpaceSubmodule (P := P) (Q := Q) θ →
        (∑ a : Index, project a f) = f
  project_mem :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        project a f ∈ compatibleHarmonicPairSectorOfIndex θ (label a)
  project_id_on_sector :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ (label a) → project a f = f
  project_zero_on_other :
    ∀ a b : Index, a ≠ b →
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ (label b) → project a f = 0
  project_mean_zero :
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        finiteMeanZero f → finiteMeanZero (project a f)

/-- In the row-space projection-resolution interface, identity on a chosen sector follows
from decomposition on row space plus annihilation of all other chosen sectors.
Thus this row-space projection-resolution interface does not need to store this field
independently. -/
theorem rowSpaceProjectionResolution_project_id_on_sector_of_decomposes_zero_on_other
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams} {ι : Type*} [Fintype ι]
    (label : ι → HarmonicPairSectorIndex P Q)
    (project :
      ι →
        (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
          (CompatibleSignedAllocationState P Q θ → Rat))
    (sector_le_rowSpace :
      ∀ a : ι,
        compatibleHarmonicPairSectorOfIndex θ (label a) ≤
          compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (decomposes_on_rowSpace :
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleRowSpaceSubmodule (P := P) (Q := Q) θ →
          (∑ a : ι, project a f) = f)
    (project_zero_on_other :
      ∀ a b : ι, a ≠ b →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ compatibleHarmonicPairSectorOfIndex θ (label b) →
            project a f = 0)
    (a : ι) {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : f ∈ compatibleHarmonicPairSectorOfIndex θ (label a)) :
    project a f = f := by
  classical
  have hfRow : f ∈ compatibleRowSpaceSubmodule (P := P) (Q := Q) θ :=
    sector_le_rowSpace a hf
  have hDecomp := decomposes_on_rowSpace f hfRow
  have hSingle : (∑ b : ι, project b f) = project a f := by
    apply Finset.sum_eq_single a
    · intro b _ hb
      exact project_zero_on_other b a hb f hf
    · intro hnot
      exact (hnot (Finset.mem_univ a)).elim
  rw [hSingle] at hDecomp
  exact hDecomp

/-- Constructor for row-space projection-resolution data where the sector-identity field is
derived rather than supplied. -/
noncomputable def
    RowSpaceChosenSectorProjectionResolutionCore.ofDecomposesZeroOnOther
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams} {ι : Type*} [Fintype ι]
    (label : ι → HarmonicPairSectorIndex P Q)
    (label_injective : Function.Injective label)
    (project :
      ι →
        (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
          (CompatibleSignedAllocationState P Q θ → Rat))
    (sector_le_rowSpace :
      ∀ a : ι,
        compatibleHarmonicPairSectorOfIndex θ (label a) ≤
          compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (decomposes_on_rowSpace :
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleRowSpaceSubmodule (P := P) (Q := Q) θ →
          (∑ a : ι, project a f) = f)
    (project_mem :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          project a f ∈ compatibleHarmonicPairSectorOfIndex θ (label a))
    (project_zero_on_other :
      ∀ a b : ι, a ≠ b →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ compatibleHarmonicPairSectorOfIndex θ (label b) →
            project a f = 0)
    (project_mean_zero :
      ∀ a : ι,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (project a f)) :
    RowSpaceChosenSectorProjectionResolutionCore (P := P) (Q := Q) θ where
  Index := ι
  index_fintype := inferInstance
  label := label
  label_injective := label_injective
  project := project
  decomposes_on_rowSpace := decomposes_on_rowSpace
  project_mem := project_mem
  project_id_on_sector := by
    intro a f hf
    exact
      rowSpaceProjectionResolution_project_id_on_sector_of_decomposes_zero_on_other
        (P := P) (Q := Q) (θ := θ)
        label project sector_le_rowSpace decomposes_on_rowSpace
        project_zero_on_other a hf
  project_zero_on_other := project_zero_on_other
  project_mean_zero := project_mean_zero

/-- A generic finite-direct-sum criterion for the coverage condition used in
projection-resolution coarsening.  If projections decompose `rowSpace`, each projection
lands in `W a ≤ V a`, and each `V a` is disjoint from the sum of the other
`V`-blocks, then every vector in `V a` is already in `W a`. -/
theorem submodule_inf_iSup_eq_bot_of_finiteInner_orthogonal
    {Ω ι : Type*} [Fintype Ω]
    (U : Submodule Rat (Ω → Rat))
    (V : ι → Submodule Rat (Ω → Rat))
    (hOrth :
      ∀ i : ι, ∀ f : Ω → Rat, f ∈ U →
        ∀ g : Ω → Rat, g ∈ V i → finiteInner f g = 0) :
    U ⊓ (⨆ i : ι, V i) = ⊥ := by
  classical
  apply le_antisymm
  · intro f hf
    have hfU : f ∈ U := hf.1
    have hfSup : f ∈ ⨆ i : ι, V i := hf.2
    have hAll :
        ∀ g : Ω → Rat, g ∈ (⨆ i : ι, V i) → finiteInner f g = 0 := by
      intro g hg
      refine
        Submodule.iSup_induction
          (p := V)
          (motive := fun g => finiteInner f g = 0)
          hg ?mem ?zero ?add
      · intro i g hgV
        exact hOrth i f hfU g hgV
      · unfold finiteInner
        simp
      · intro g₁ g₂ h₁ h₂
        rw [finiteInner_add_right, h₁, h₂]
        ring
    have hSelf : finiteInner f f = 0 := hAll f hfSup
    have hfZero : f = 0 :=
      (finiteInner_self_eq_zero_iff (Ω := Ω) f).mp hSelf
    simp [hfZero]
  · exact bot_le

/-- Pairwise finite-inner-product orthogonality of submodules gives supremum
independence.  This is the standard `iSupIndep` version of
`submodule_inf_iSup_eq_bot_of_finiteInner_orthogonal`, and is the form needed
to pass from the Johnson block orthogonality statements to mathlib's internal
direct-sum/projector API. -/
theorem submodule_iSupIndep_of_finiteInner_pairwise_orthogonal
    {Ω ι : Type*} [Fintype Ω]
    (V : ι → Submodule Rat (Ω → Rat))
    (hOrth :
      ∀ i j : ι, i ≠ j →
        ∀ f : Ω → Rat, f ∈ V i →
          ∀ g : Ω → Rat, g ∈ V j → finiteInner f g = 0) :
    iSupIndep V := by
  classical
  rw [iSupIndep_def]
  intro i
  rw [disjoint_iff_inf_le]
  have hbot :
      V i ⊓ (⨆ j : {j : ι // j ≠ i}, V j.1) = ⊥ :=
    submodule_inf_iSup_eq_bot_of_finiteInner_orthogonal
      (Ω := Ω)
      (U := V i)
      (V := fun j : {j : ι // j ≠ i} => V j.1)
      (by
        intro j f hf g hg
        exact hOrth i j.1 j.2.symm f hf g hg)
  simpa [iSup_subtype'] using (le_of_eq hbot)

/-- Finite-dimensional direct-sum coverage criterion.  If a finite independent
family of submodules has total dimension equal to the ambient dimension, then
its supremum is the whole ambient space. -/
theorem submodule_iSup_eq_top_of_iSupIndep_finrank_sum
    {K ι M : Type*} [DivisionRing K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (V : ι → Submodule K M)
    (hInd : iSupIndep V)
    (hDim : (∑ i : ι, Module.finrank K (V i)) = Module.finrank K M) :
    (⨆ i : ι, V i) = ⊤ := by
  classical
  have hInj : Function.Injective (DirectSum.coeLinearMap V) :=
    hInd.dfinsupp_lsum_injective
  have hSupFinrank :
      Module.finrank K (↥((⨆ i : ι, V i) : Submodule K M)) =
        ∑ i : ι, Module.finrank K (V i) := by
    calc
      Module.finrank K (↥((⨆ i : ι, V i) : Submodule K M))
          = Module.finrank K
              (↥(LinearMap.range (DirectSum.coeLinearMap V))) := by
              exact congrArg (fun S : Submodule K M => Module.finrank K (↥S))
                (DirectSum.range_coeLinearMap (A := V)).symm
      _ = Module.finrank K (DirectSum ι (fun i : ι => V i)) :=
              LinearMap.finrank_range_of_inj hInj
      _ = ∑ i : ι, Module.finrank K (V i) :=
              Module.finrank_directSum
                (R := K) (M := fun i : ι => V i)
  exact Submodule.eq_top_of_finrank_eq (hSupFinrank.trans hDim)

/-- Finite-inner-product orthogonality plus the correct total dimension gives
coverage.  This is the form used for the Johnson lifted-harmonic degree
blocks. -/
theorem submodule_iSup_eq_top_of_finiteInner_pairwise_orthogonal_finrank_sum
    {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (V : ι → Submodule Rat (Ω → Rat))
    (hOrth :
      ∀ i j : ι, i ≠ j →
        ∀ f : Ω → Rat, f ∈ V i →
          ∀ g : Ω → Rat, g ∈ V j → finiteInner f g = 0)
    (hDim : (∑ i : ι, Module.finrank Rat (V i)) =
      Module.finrank Rat (Ω → Rat)) :
    (⨆ i : ι, V i) = ⊤ := by
  classical
  exact
    submodule_iSup_eq_top_of_iSupIndep_finrank_sum
      (K := Rat) (M := Ω → Rat) V
      (submodule_iSupIndep_of_finiteInner_pairwise_orthogonal
        (Ω := Ω) V hOrth)
      hDim

/-- Johnson degree-block coverage from pairwise orthogonality and the expected
total dimension.  This is the finite-dimensional replacement for taking the
degree-block `span_top` part of projection-resolution as a primitive assumption. -/
theorem liftedHarmonicSubmodule_degreeBlocks_span_top_of_finiteInner_orthogonal_finrank_sum
    {E : Type*} [Fintype E] [DecidableEq E] (k : Nat)
    (hOrth :
      ∀ ell m : Fin (k + 1), ell ≠ m →
        ∀ f : Slice E k → Rat, f ∈ liftedHarmonicSubmodule E ell.1 k →
          ∀ g : Slice E k → Rat, g ∈ liftedHarmonicSubmodule E m.1 k →
            finiteInner f g = 0)
    (hDim :
      (∑ ell : Fin (k + 1),
        Module.finrank Rat (liftedHarmonicSubmodule E ell.1 k)) =
          Module.finrank Rat (Slice E k → Rat)) :
    (⨆ ell : Fin (k + 1), liftedHarmonicSubmodule E ell.1 k) = ⊤ := by
  classical
  exact
    submodule_iSup_eq_top_of_finiteInner_pairwise_orthogonal_finrank_sum
      (Ω := Slice E k) (ι := Fin (k + 1))
      (fun ell : Fin (k + 1) => liftedHarmonicSubmodule E ell.1 k)
      hOrth hDim

/-- The natural finite set of Johnson lifted harmonic degrees on the `a`-slice:
`0, ..., min a (|E|-a)`. -/
def johnsonLiftedDegreeSupport (E : Type*) [Fintype E] (a : Nat) : Finset Nat :=
  Finset.range (Nat.min a (Fintype.card E - a) + 1)

theorem mem_johnsonLiftedDegreeSupport
    {E : Type*} [Fintype E] {a ell : Nat} :
    ell ∈ johnsonLiftedDegreeSupport E a ↔
      ell ≤ Nat.min a (Fintype.card E - a) := by
  simp [johnsonLiftedDegreeSupport]

/-- Positive Johnson lifted harmonic degrees on the `a`-slice.  This is the
support relevant to the mean-zero part after removing constants. -/
def johnsonPositiveLiftedDegreeSupport (E : Type*) [Fintype E] (a : Nat) :
    Finset Nat :=
  (johnsonLiftedDegreeSupport E a).erase 0

theorem mem_johnsonPositiveLiftedDegreeSupport
    {E : Type*} [Fintype E] {a ell : Nat} :
    ell ∈ johnsonPositiveLiftedDegreeSupport E a ↔
      0 < ell ∧ ell ≤ Nat.min a (Fintype.card E - a) := by
  classical
  by_cases h0 : ell = 0
  · subst ell
    simp [johnsonPositiveLiftedDegreeSupport]
  · have hpos : 0 < ell := Nat.pos_of_ne_zero h0
    simp [johnsonPositiveLiftedDegreeSupport,
      mem_johnsonLiftedDegreeSupport, h0, hpos]

/-- Pairwise finite-inner-product orthogonality for a finite family of lifted
Johnson harmonic degree subspaces on one slice. -/
def liftedHarmonicSubmodulesPairwiseOrthogonalOn
    (E : Type*) [Fintype E] [DecidableEq E] (a : Nat)
    (support : Finset Nat) : Prop :=
  ∀ ell m : Nat, ell ∈ support → m ∈ support → ell ≠ m →
    ∀ f : Slice E a → Rat, f ∈ liftedHarmonicSubmodule E ell a →
      ∀ g : Slice E a → Rat, g ∈ liftedHarmonicSubmodule E m a →
        finiteInner f g = 0

/-- Pairwise orthogonality of supported lifted harmonic degree subspaces gives
the directness condition for each summand against the sum of the others. -/
theorem liftedHarmonicSubmodule_support_direct_of_pairwiseOrthogonalOn
    {E : Type*} [Fintype E] [DecidableEq E] (a : Nat)
    (support : Finset Nat)
    (hOrth :
      liftedHarmonicSubmodulesPairwiseOrthogonalOn (E := E) a support) :
    ∀ ell : {ell : Nat // ell ∈ support},
      liftedHarmonicSubmodule E ell.1 a ⊓
          (⨆ m : {m : {m : Nat // m ∈ support} // m ≠ ell},
            liftedHarmonicSubmodule E m.1.1 a) =
        ⊥ := by
  classical
  intro ell
  exact
    submodule_inf_iSup_eq_bot_of_finiteInner_orthogonal
      (Ω := Slice E a)
      (U := liftedHarmonicSubmodule E ell.1 a)
      (V := fun m : {m : {m : Nat // m ∈ support} // m ≠ ell} =>
        liftedHarmonicSubmodule E m.1.1 a)
      (by
        intro m f hf g hg
        have hne : ell.1 ≠ m.1.1 := by
          intro hEq
          apply m.2
          exact Subtype.ext hEq.symm
        exact hOrth ell.1 m.1.1 ell.2 m.1.2 hne f hf g hg)

/-- Supremum-independence form of supported lifted Johnson harmonic
orthogonality.  This is the direct-sum bridge needed to turn the degree-wise
Johnson harmonic orthogonality theorem into mathlib's projector API. -/
theorem liftedHarmonicSubmodule_support_iSupIndep_of_pairwiseOrthogonalOn
    {E : Type*} [Fintype E] [DecidableEq E] (a : Nat)
    (support : Finset Nat)
    (hOrth :
      liftedHarmonicSubmodulesPairwiseOrthogonalOn (E := E) a support) :
    iSupIndep
      (fun ell : {ell : Nat // ell ∈ support} =>
        liftedHarmonicSubmodule E ell.1 a) := by
  classical
  exact
    submodule_iSupIndep_of_finiteInner_pairwise_orthogonal
      (Ω := Slice E a)
      (V := fun ell : {ell : Nat // ell ∈ support} =>
        liftedHarmonicSubmodule E ell.1 a)
      (by
        intro ell m hne f hf g hg
        have hneDegree : ell.1 ≠ m.1 := by
          intro hEq
          exact hne (Subtype.ext hEq)
        exact hOrth ell.1 m.1 ell.2 m.2 hneDegree f hf g hg)

/-- Internal direct-sum form of supported lifted Johnson harmonic
orthogonality.  The family is viewed inside its supported span, so coverage of
the ambient full slice space is not included here; that is the separate
spanning half of projection-resolution. -/
theorem liftedHarmonicSubmodule_support_isInternalSubmodule_of_pairwiseOrthogonalOn
    {E : Type*} [Fintype E] [DecidableEq E] (a : Nat)
    (support : Finset Nat)
    (hOrth :
      liftedHarmonicSubmodulesPairwiseOrthogonalOn (E := E) a support) :
    DirectSum.IsInternal
      (fun ell : {ell : Nat // ell ∈ support} =>
        (liftedHarmonicSubmodule E ell.1 a).comap
          (⨆ ell : Nat, ⨆ _ : ell ∈ (support : Set Nat),
            liftedHarmonicSubmodule E ell a).subtype) := by
  classical
  let A : Nat → Submodule Rat (Slice E a → Rat) :=
    fun ell => liftedHarmonicSubmodule E ell a
  have hInd :
      iSupIndep
        (fun ell : {ell : Nat // ell ∈ (support : Set Nat)} =>
          A ell.1) := by
    simpa [A] using
      liftedHarmonicSubmodule_support_iSupIndep_of_pairwiseOrthogonalOn
        (E := E) (a := a) support hOrth
  have hInternal :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep
      (R := Rat) (A := A) (s := (support : Set Nat)) hInd
  simpa [A] using hInternal

/-- The canonical projector onto one summand of an internal direct sum of
submodules.  It is defined by decomposing through the inverse of
`DirectSum.coeLinearMap`, taking the requested component, and including it back
into the ambient module. -/
noncomputable def internalDirectSumProjector
    {R ι M : Type*} [Semiring R] [DecidableEq ι]
    [AddCommMonoid M] [Module R M]
    (A : ι → Submodule R M) (h : DirectSum.IsInternal A) (i : ι) :
    M →ₗ[R] M :=
  (A i).subtype.comp
    ((DirectSum.component R ι (fun i => A i) i).comp
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm.toLinearMap)

theorem internalDirectSumProjector_mem
    {R ι M : Type*} [Semiring R] [DecidableEq ι]
    [AddCommMonoid M] [Module R M]
    (A : ι → Submodule R M) (h : DirectSum.IsInternal A) (i : ι)
    (x : M) :
    internalDirectSumProjector A h i x ∈ A i := by
  change
    ((DirectSum.component R ι (fun i => A i) i)
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm x)).1 ∈
        A i
  exact
    ((DirectSum.component R ι (fun i => A i) i)
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm x)).2

theorem internalDirectSumProjector_id_on
    {R ι M : Type*} [Semiring R] [DecidableEq ι]
    [AddCommMonoid M] [Module R M]
    (A : ι → Submodule R M) (h : DirectSum.IsInternal A) (i : ι)
    {x : M} (hx : x ∈ A i) :
    internalDirectSumProjector A h i x = x := by
  unfold internalDirectSumProjector
  change
    (((LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm x) i).1 = x
  rw [h.ofBijective_coeLinearMap_of_mem hx]

theorem internalDirectSumProjector_zero_on_other
    {R ι M : Type*} [Semiring R] [DecidableEq ι]
    [AddCommMonoid M] [Module R M]
    (A : ι → Submodule R M) (h : DirectSum.IsInternal A)
    {i j : ι} (hij : i ≠ j) {x : M} (hx : x ∈ A j) :
    internalDirectSumProjector A h i x = 0 := by
  unfold internalDirectSumProjector
  change
    (((LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm x) i).1 = 0
  have hcomp :=
    h.ofBijective_coeLinearMap_of_mem_ne (i := j) (j := i) hij.symm hx
  rw [hcomp]
  rfl

theorem internalDirectSumProjector_sum
    {R ι M : Type*} [Semiring R] [DecidableEq ι] [Fintype ι]
    [DecidableEq M] [AddCommMonoid M] [Module R M]
    (A : ι → Submodule R M) (h : DirectSum.IsInternal A)
    (x : M) :
    (∑ i : ι, internalDirectSumProjector A h i x) = x := by
  unfold internalDirectSumProjector
  let y : DirectSum ι (fun i => A i) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h).symm x
  have hy : DirectSum.coeLinearMap A y = x := by
    dsimp [y]
    exact
      LinearEquiv.apply_symm_apply
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) h) x
  change
    (∑ i : ι,
      (((DirectSum.component R ι (fun i => A i) i) y) : M)) = x
  rw [← hy]
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum]
  change
    (∑ i : ι, ((y i : A i) : M)) =
      (∑ x ∈ DFinsupp.support y, ↑(y x))
  have hsum :
      (∑ i ∈ DFinsupp.support y, ((y i : A i) : M)) =
        ∑ i : ι, ((y i : A i) : M) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hyi : y i = 0 := (DFinsupp.notMem_support_iff).mp hi
    simp [hyi]
  exact hsum.symm

/-- A generic row-space family obtained by viewing ambient submodules inside a
distinguished row space. -/
noncomputable def rowSpaceInternalSubmodule
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (rowSpace : Submodule Rat (Ω → Rat))
    (sector : ι → Submodule Rat (Ω → Rat)) :
    ι → Submodule Rat rowSpace :=
  fun i => (sector i).comap rowSpace.subtype

/-- The canonical row-space projector onto one summand of a supported internal
direct sum. -/
noncomputable def rowSpaceInternalProjector
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι]
    (rowSpace : Submodule Rat (Ω → Rat))
    (sector : ι → Submodule Rat (Ω → Rat))
    (hInternal :
      DirectSum.IsInternal
        (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector))
    (i : ι) :
    rowSpace →ₗ[Rat] rowSpace :=
  internalDirectSumProjector
    (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector) hInternal i

/-- Extend a row-space internal projector to the ambient function space by
choosing a linear complement to the row space.  On row-space inputs the choice
of complement is irrelevant. -/
noncomputable def rowSpaceInternalAmbientProjector
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι]
    (rowSpace : Submodule Rat (Ω → Rat))
    (sector : ι → Submodule Rat (Ω → Rat))
    (hInternal :
      DirectSum.IsInternal
        (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector))
    (i : ι) :
    (Ω → Rat) →ₗ[Rat] (Ω → Rat) := by
  classical
  let C := Classical.choose (Submodule.exists_isCompl rowSpace)
  let hC : IsCompl rowSpace C :=
    Classical.choose_spec (Submodule.exists_isCompl rowSpace)
  exact
    rowSpace.subtype.comp
      ((rowSpaceInternalProjector
          (Ω := Ω) rowSpace sector hInternal i).comp
        (rowSpace.projectionOnto C hC))

theorem rowSpaceInternalAmbientProjector_mem
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι]
    (rowSpace : Submodule Rat (Ω → Rat))
    (sector : ι → Submodule Rat (Ω → Rat))
    (hInternal :
      DirectSum.IsInternal
        (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector))
    (i : ι) (f : Ω → Rat) :
    rowSpaceInternalAmbientProjector
        (Ω := Ω) rowSpace sector hInternal i f ∈ sector i := by
  classical
  let C := Classical.choose (Submodule.exists_isCompl rowSpace)
  let hC : IsCompl rowSpace C :=
    Classical.choose_spec (Submodule.exists_isCompl rowSpace)
  simpa [rowSpaceInternalAmbientProjector, rowSpaceInternalProjector,
    rowSpaceInternalSubmodule, C, hC] using
    internalDirectSumProjector_mem
      (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector)
      hInternal i (rowSpace.projectionOnto C hC f)

theorem rowSpaceInternalAmbientProjector_decomposes_on_rowSpace
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι]
    (rowSpace : Submodule Rat (Ω → Rat))
    (sector : ι → Submodule Rat (Ω → Rat))
    (hInternal :
      DirectSum.IsInternal
        (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector))
    (f : Ω → Rat) (hf : f ∈ rowSpace) :
    (∑ i : ι,
      rowSpaceInternalAmbientProjector
        (Ω := Ω) rowSpace sector hInternal i f) = f := by
  classical
  let C := Classical.choose (Submodule.exists_isCompl rowSpace)
  let hC : IsCompl rowSpace C :=
    Classical.choose_spec (Submodule.exists_isCompl rowSpace)
  let rowProj : (Ω → Rat) →ₗ[Rat] rowSpace :=
    rowSpace.projectionOnto C hC
  have hrow : rowProj f = (⟨f, hf⟩ : rowSpace) := by
    simpa [rowProj] using
      (Submodule.projectionOnto_apply_left (p := rowSpace) (q := C) hC
        (⟨f, hf⟩ : rowSpace))
  calc
    (∑ i : ι,
      rowSpaceInternalAmbientProjector
        (Ω := Ω) rowSpace sector hInternal i f)
        =
      rowSpace.subtype
        (∑ i : ι,
          rowSpaceInternalProjector
            (Ω := Ω) rowSpace sector hInternal i (rowProj f)) := by
          rw [map_sum]
          rfl
    _ = rowSpace.subtype (rowProj f) := by
          have hsum :=
            internalDirectSumProjector_sum
              (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector)
              hInternal (rowProj f)
          simpa [rowSpaceInternalProjector] using
            congrArg rowSpace.subtype hsum
    _ = f := by
          rw [hrow]
          rfl

theorem rowSpaceInternalAmbientProjector_id_on_sector
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι]
    (rowSpace : Submodule Rat (Ω → Rat))
    (sector : ι → Submodule Rat (Ω → Rat))
    (hInternal :
      DirectSum.IsInternal
        (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector))
    (hSector_le_rowSpace : ∀ i : ι, sector i ≤ rowSpace)
    (i : ι) (f : Ω → Rat) (hf : f ∈ sector i) :
    rowSpaceInternalAmbientProjector
        (Ω := Ω) rowSpace sector hInternal i f = f := by
  classical
  let C := Classical.choose (Submodule.exists_isCompl rowSpace)
  let hC : IsCompl rowSpace C :=
    Classical.choose_spec (Submodule.exists_isCompl rowSpace)
  let rowProj : (Ω → Rat) →ₗ[Rat] rowSpace :=
    rowSpace.projectionOnto C hC
  have hfRow : f ∈ rowSpace := hSector_le_rowSpace i hf
  have hrow : rowProj f = (⟨f, hfRow⟩ : rowSpace) := by
    simpa [rowProj] using
      (Submodule.projectionOnto_apply_left (p := rowSpace) (q := C) hC
        (⟨f, hfRow⟩ : rowSpace))
  have hid :
      rowSpaceInternalProjector
          (Ω := Ω) rowSpace sector hInternal i (rowProj f) =
        (⟨f, hfRow⟩ : rowSpace) := by
    rw [hrow]
    exact
      internalDirectSumProjector_id_on
        (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector)
        hInternal i hf
  change
    rowSpace.subtype
        (rowSpaceInternalProjector
          (Ω := Ω) rowSpace sector hInternal i (rowProj f)) = f
  rw [hid]
  rfl

theorem rowSpaceInternalAmbientProjector_zero_on_other_sector
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq ι]
    (rowSpace : Submodule Rat (Ω → Rat))
    (sector : ι → Submodule Rat (Ω → Rat))
    (hInternal :
      DirectSum.IsInternal
        (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector))
    (hSector_le_rowSpace : ∀ i : ι, sector i ≤ rowSpace)
    {i j : ι} (hij : i ≠ j) (f : Ω → Rat) (hf : f ∈ sector j) :
    rowSpaceInternalAmbientProjector
        (Ω := Ω) rowSpace sector hInternal i f = 0 := by
  classical
  let C := Classical.choose (Submodule.exists_isCompl rowSpace)
  let hC : IsCompl rowSpace C :=
    Classical.choose_spec (Submodule.exists_isCompl rowSpace)
  let rowProj : (Ω → Rat) →ₗ[Rat] rowSpace :=
    rowSpace.projectionOnto C hC
  have hfRow : f ∈ rowSpace := hSector_le_rowSpace j hf
  have hrow : rowProj f = (⟨f, hfRow⟩ : rowSpace) := by
    simpa [rowProj] using
      (Submodule.projectionOnto_apply_left (p := rowSpace) (q := C) hC
        (⟨f, hfRow⟩ : rowSpace))
  have hzero :
      rowSpaceInternalProjector
          (Ω := Ω) rowSpace sector hInternal i (rowProj f) = 0 := by
    rw [hrow]
    exact
      internalDirectSumProjector_zero_on_other
        (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector)
        hInternal hij hf
  change
    rowSpace.subtype
        (rowSpaceInternalProjector
          (Ω := Ω) rowSpace sector hInternal i (rowProj f)) = 0
  rw [hzero]
  rfl

/-- A generic internal-direct-sum row-space construction of an invariant
projection resolution. -/
noncomputable def rowSpaceInternalInvariantResolution
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι]
    (rowSpace : Submodule Rat (Ω → Rat))
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (sector : ι → Submodule Rat (Ω → Rat))
    (hInternal :
      DirectSum.IsInternal
        (rowSpaceInternalSubmodule (Ω := Ω) rowSpace sector))
    (hSector_le_rowSpace : ∀ i : ι, sector i ≤ rowSpace)
    (hPreserve :
      ∀ i : ι, ∀ f : Ω → Rat, f ∈ sector i → T f ∈ sector i) :
    FineSectorRowSpaceInvariantProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace where
  sector := sector
  project := fun i =>
    rowSpaceInternalAmbientProjector
      (Ω := Ω) rowSpace sector hInternal i
  decomposes_on := by
    intro f hfRow
    exact
      rowSpaceInternalAmbientProjector_decomposes_on_rowSpace
        (Ω := Ω) rowSpace sector hInternal f hfRow
  project_mem := by
    intro i f
    exact
      rowSpaceInternalAmbientProjector_mem
        (Ω := Ω) rowSpace sector hInternal i f
  project_id_on_sector := by
    intro i f hf
    exact
      rowSpaceInternalAmbientProjector_id_on_sector
        (Ω := Ω) rowSpace sector hInternal hSector_le_rowSpace i f hf
  project_zero_on_other := by
    intro i j hij f hf
    exact
      rowSpaceInternalAmbientProjector_zero_on_other_sector
        (Ω := Ω) rowSpace sector hInternal hSector_le_rowSpace hij f hf
  operator_preserves_sector := by
    intro i f hf
    exact hPreserve i f hf

theorem submodule_le_projectTarget_of_direct_decomposition
    {M ι : Type*} [AddCommGroup M] [Module Rat M]
    [Fintype ι] [DecidableEq ι]
    (rowSpace : Submodule Rat M)
    (V W : ι → Submodule Rat M)
    (project : ι → M →ₗ[Rat] M)
    (decomposes_on :
      ∀ f : M, f ∈ rowSpace → (∑ a : ι, project a f) = f)
    (project_mem : ∀ a : ι, ∀ f : M, project a f ∈ W a)
    (W_le_V : ∀ a : ι, W a ≤ V a)
    (V_le_rowSpace : ∀ a : ι, V a ≤ rowSpace)
    (V_direct :
      ∀ a : ι,
        V a ⊓ (⨆ b : {b : ι // b ≠ a}, V b.1) = ⊥) :
    ∀ a : ι, V a ≤ W a := by
  classical
  intro a f hfV
  have hfRow : f ∈ rowSpace := V_le_rowSpace a hfV
  have hDec := decomposes_on f hfRow
  let rest : M := ∑ b ∈ (Finset.univ.erase a), project b f
  have hrest_eq : rest = f - project a f := by
    calc
      rest =
          (∑ b : ι, project b f) - project a f := by
            dsimp [rest]
            exact
              Finset.sum_erase_eq_sub
                (s := (Finset.univ : Finset ι))
                (f := fun b : ι => project b f)
                (a := a) (Finset.mem_univ a)
      _ = f - project a f := by rw [hDec]
  have hrestV : rest ∈ V a := by
    rw [hrest_eq]
    exact Submodule.sub_mem (V a) hfV (W_le_V a (project_mem a f))
  have hrestOther : rest ∈ ⨆ b : {b : ι // b ≠ a}, V b.1 := by
    dsimp [rest]
    apply Submodule.sum_mem
    intro b hb
    have hbne : b ≠ a := (Finset.mem_erase.mp hb).1
    exact
      Submodule.mem_iSup_of_mem
        (⟨b, hbne⟩ : {b : ι // b ≠ a})
        (W_le_V b (project_mem b f))
  have hrestBot : rest ∈ (⊥ : Submodule Rat M) := by
    rw [← V_direct a]
    exact ⟨hrestV, hrestOther⟩
  have hrestZero : rest = 0 := by
    simpa using hrestBot
  have hf_eq : f = project a f := by
    have hsub : f - project a f = 0 := by
      rw [← hrest_eq, hrestZero]
    exact sub_eq_zero.mp hsub
  rw [hf_eq]
  exact project_mem a f

noncomputable def ProjectionResolutionCompatibleChosenSectorProjectionData.toRowSpaceProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorProjectionData (P := P) (Q := Q) θ) :
    RowSpaceChosenSectorProjectionResolutionCore (P := P) (Q := Q) θ where
  Index := D.Index
  index_fintype := D.index_fintype
  label := D.label
  label_injective := D.label_injective
  project := D.project
  decomposes_on_rowSpace := by
    intro f _hfRow
    letI : Fintype D.Index := D.index_fintype
    exact D.decomposes f
  project_mem := D.project_mem
  project_id_on_sector := D.project_id_on_sector
  project_zero_on_other := D.project_zero_on_other
  project_mean_zero := D.project_mean_zero

/-- The mean-zero consequences of the row-space projection-resolution orthogonal decomposition.
For non-scalar harmonic sectors, every sector vector is orthogonal to
constants.  For the scalar/count sector, the orthogonal projection of a global
mean-zero vector remains mean-zero. -/
structure ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorProjectionCore (P := P) (Q := Q) θ) where
  nonScalar_sector_mean_zero :
    ∀ a : D.Index,
      harmonicPairSectorIndexNonScalar (P := P) (Q := Q) (D.label a) →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ compatibleHarmonicPairSectorOfIndex θ (D.label a) →
            finiteMeanZero f
  scalar_project_mean_zero :
    ∀ a : D.Index,
      harmonicPairSectorIndexScalar (P := P) (Q := Q) (D.label a) →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (D.project a f)

/-- A more generator-level route to the chosen-sector mean-zero principles.
The non-scalar part is reduced to checking the active basis generators
`F_{i,s}^{h,g}`; linearity then gives mean-zero for the whole sector. -/
noncomputable def ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples.of_piSingleGenerators
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorProjectionCore (P := P) (Q := Q) θ)
    (hNonScalarBasis :
      ∀ a : D.Index,
        harmonicPairSectorIndexNonScalar (P := P) (Q := Q) (D.label a) →
          ∀ row : ActiveSectorIndex θ (D.label a).1 (D.label a).2.1,
            finiteMeanZero
              (compatibleActiveSectorCombinationLinear
                θ (D.label a).2.2.1 (D.label a).2.2.2
                (piSingleRat
                  (Ω := ActiveSectorIndex θ (D.label a).1 (D.label a).2.1)
                  row)))
    (hScalarProject :
      ∀ a : D.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (D.label a) →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → finiteMeanZero (D.project a f)) :
    ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples (P := P) (Q := Q) D where
  nonScalar_sector_mean_zero := by
    intro a hNonScalar f hf
    exact
      finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_of_piSingle
        (P := P) (Q := Q) θ (D.label a)
        (hNonScalarBasis a hNonScalar) hf
  scalar_project_mean_zero := hScalarProject

/-- Block-generator version of
`ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples.of_piSingleGenerators`.
This is the form closest to the paper notation `F_{i,s}^{h,g}`. -/
noncomputable def ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples.of_blockGenerators
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorProjectionCore (P := P) (Q := Q) θ)
    (hNonScalarBlock :
      ∀ a : D.Index,
        harmonicPairSectorIndexNonScalar (P := P) (Q := Q) (D.label a) →
          ∀ row : ActiveSectorIndex θ (D.label a).1 (D.label a).2.1,
            finiteMeanZero
              (compatibleBlockGenerator
                θ (D.label a).2.2.1 (D.label a).2.2.2
                row.1.1 row.1.2))
    (hScalarProject :
      ∀ a : D.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (D.label a) →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → finiteMeanZero (D.project a f)) :
    ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples (P := P) (Q := Q) D where
  nonScalar_sector_mean_zero := by
    intro a hNonScalar f hf
    exact
      finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_of_blockGenerators
        (P := P) (Q := Q) θ (D.label a)
        (hNonScalarBlock a hNonScalar) hf
  scalar_project_mean_zero := hScalarProject

noncomputable def linearThreeRowParams_chosenSectorMeanZeroPrinciples_of_scalarProject
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (D : ProjectionResolutionCompatibleChosenSectorProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProject :
      ∀ a : D.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (D.label a) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f → finiteMeanZero (D.project a f)) :
    ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples (P := P) (Q := Q) D :=
  ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples.of_blockGenerators
    (P := P) (Q := Q) D
    (by
      intro a hNonScalar row
      exact
        linearThreeRowParams_compatibleBlockGenerator_finiteMeanZero_of_nonScalar
          (P := P) (Q := Q) p q d next
          (D.label a).2.2.1 (D.label a).2.2.2
          row.1.1 row.1.2
          hp hCardP hCardQ (hnext row.1.1) hNonScalar)
    hScalarProject

noncomputable def ProjectionResolutionCompatibleChosenSectorProjectionCore.toProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorProjectionCore (P := P) (Q := Q) θ)
    (M : ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples (P := P) (Q := Q) D) :
    ProjectionResolutionCompatibleChosenSectorProjectionData (P := P) (Q := Q) θ where
  Index := D.Index
  index_fintype := D.index_fintype
  label := D.label
  label_injective := D.label_injective
  project := D.project
  decomposes := by
    intro f
    letI : Fintype D.Index := D.index_fintype
    exact D.decomposes f
  project_mem := D.project_mem
  project_id_on_sector := D.project_id_on_sector
  project_zero_on_other := D.project_zero_on_other
  project_mean_zero := by
    intro a f hf0
    rcases harmonicPairSectorIndex_scalar_or_nonScalar
        (P := P) (Q := Q) (D.label a) with hScalar | hNonScalar
    · exact M.scalar_project_mean_zero a hScalar f hf0
    · exact
        M.nonScalar_sector_mean_zero a hNonScalar
          (D.project a f) (D.project_mem a f)

noncomputable def ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ)
    (M : ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples
      (P := P) (Q := Q)
      (ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toCore
        (P := P) (Q := Q) D)) :
    ProjectionResolutionCompatibleProjectionData (P := P) (Q := Q) θ where
  decomposition :=
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition
      (P := P) (Q := Q) D
  project_mean_zero := by
    classical
    intro idx f hf0
    letI : Fintype D.Index := D.index_fintype
    by_cases h : ∃ a : D.Index, D.label a = idx
    · rcases h with ⟨a, ha⟩
      have hproj :
          (ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition
            (P := P) (Q := Q) D).project idx f = D.project a f := by
        rw [← ha,
          ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition_project_label
            (P := P) (Q := Q) D a]
      rw [hproj]
      rcases harmonicPairSectorIndex_scalar_or_nonScalar
          (P := P) (Q := Q) (D.label a) with hScalar | hNonScalar
      · exact M.scalar_project_mean_zero a hScalar f hf0
      · exact
          M.nonScalar_sector_mean_zero a hNonScalar
            (D.project a f) (D.project_mem a f)
    · have hnot : ∀ a : D.Index, D.label a ≠ idx := by
        intro a ha
        exact h ⟨a, ha⟩
      have hproj :
          (ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition
            (P := P) (Q := Q) D).project idx f = 0 := by
        rw [
          ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toDecomposition_project_not_label
            (P := P) (Q := Q) D idx hnot]
        rfl
      rw [hproj]
      simp [finiteMeanZero]

noncomputable def ProjectionResolutionCompatibleChosenSectorProjectionCore.toRowSpaceProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleChosenSectorProjectionCore (P := P) (Q := Q) θ)
    (M : ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples (P := P) (Q := Q) D) :
    RowSpaceChosenSectorProjectionResolutionCore (P := P) (Q := Q) θ :=
  ProjectionResolutionCompatibleChosenSectorProjectionData.toRowSpaceProjectionResolution
    (P := P) (Q := Q)
    (ProjectionResolutionCompatibleChosenSectorProjectionCore.toProjectionData
      (P := P) (Q := Q) D M)

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.project_commutes
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (a : D.Index)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    D.project a (compatibleSignedThreeProjectionAverageLinear θ f) =
      compatibleSignedThreeProjectionAverageLinear θ (D.project a f) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  change D.project a (T f) = T (D.project a f)
  calc
    D.project a (T f)
        = D.project a (T (∑ b : D.Index, D.project b f)) := by
          rw [D.decomposes f]
    _ = D.project a (∑ b : D.Index, T (D.project b f)) := by
          rw [map_sum]
    _ = ∑ b : D.Index, D.project a (T (D.project b f)) := by
          rw [map_sum]
    _ = D.project a (T (D.project a f)) := by
          apply Finset.sum_eq_single a
          · intro b _ hba
            exact D.project_zero_on_other a b (fun hab => hba hab.symm)
              (T (D.project b f))
              (D.operator_preserves_fine b (D.project b f)
                (D.project_mem_fine b f))
          · intro hnot
            exact (hnot (Finset.mem_univ a)).elim
    _ = T (D.project a f) := by
          exact D.project_id_on_fine a (T (D.project a f))
            (D.operator_preserves_fine a (D.project a f)
              (D.project_mem_fine a f))

noncomputable def ProjectionResolutionCompatibleFineInvariantProjectionData.toProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ) :
    ProjectionResolutionCompatibleFineProjectionData (P := P) (Q := Q) θ where
  Index := D.Index
  index_fintype := D.index_fintype
  label := D.label
  project := D.project
  decomposes := by
    intro f
    letI : Fintype D.Index := D.index_fintype
    exact D.decomposes f
  project_mean_zero := by
    intro a f hf
    exact D.project_mean_zero a f hf
  project_mem := by
    intro a f
    exact D.fineSector_le_label a (D.project_mem_fine a f)
  project_commutes := by
    intro a f
    exact D.project_commutes a f

/-- A full-space finite fine-block projection package restricts immediately to
the row-space resolution interface used by row-space projection-resolution. -/
noncomputable def ProjectionResolutionCompatibleFineProjectionData.toRowSpaceFineResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineProjectionData (P := P) (Q := Q) θ) :
    letI : Fintype D.Index := D.index_fintype
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q θ)
      (ι := D.Index)
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
      (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  refine
    { sector := fun a => compatibleHarmonicPairSectorOfIndex θ (D.label a)
      project := D.project
      decomposes_on := ?_
      project_mem := ?_
      project_commutes_on := ?_ }
  · intro f _hfRow
    exact D.decomposes f
  · intro a f
    exact D.project_mem a f
  · intro a f _hfRow
    exact D.project_commutes a f

/-- The invariant fine-block package also restricts to the row-space
resolution, after deriving commutation from fine-block invariance. -/
noncomputable def ProjectionResolutionCompatibleFineInvariantProjectionData.toRowSpaceFineResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ) :
    letI : Fintype D.Index := D.index_fintype
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q θ)
      (ι := D.Index)
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
      (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) :=
  ProjectionResolutionCompatibleFineProjectionData.toRowSpaceFineResolution
    (P := P) (Q := Q)
    (ProjectionResolutionCompatibleFineInvariantProjectionData.toProjectionData D)

/-- A full-space fine-invariant projection-resolution package restricts directly to the
row-space fine-invariant resolution.  This keeps the row-space interface in the
structural form: projector commutation is derived later from fine-block
invariance, not stored as an input. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toRowSpaceFineInvariantResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ) :
    letI : Fintype D.Index := D.index_fintype
    FineSectorRowSpaceInvariantProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q θ)
      (ι := D.Index)
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
      (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  exact
    { sector := D.fineSector
      project := D.project
      decomposes_on := by
        intro f _hfRow
        exact D.decomposes f
      project_mem := D.project_mem_fine
      project_id_on_sector := D.project_id_on_fine
      project_zero_on_other := D.project_zero_on_other
      operator_preserves_sector := D.operator_preserves_fine }

/-- The finite set of harmonic-pair labels hit by a fine invariant projection-resolution
package.  This support is the chosen-sector index set after coarsening equal
fine labels. -/
noncomputable def ProjectionResolutionCompatibleFineInvariantProjectionData.labelSupport
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ) :
    Finset (HarmonicPairSectorIndex P Q) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  exact (Finset.univ : Finset D.Index).image D.label

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.label_mem_support
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (a : D.Index) :
    D.label a ∈ D.labelSupport := by
  classical
  letI : Fintype D.Index := D.index_fintype
  dsimp [ProjectionResolutionCompatibleFineInvariantProjectionData.labelSupport]
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩

/-- Coarse fine sector obtained by summing all fine sectors with a fixed
harmonic-pair label. -/
noncomputable def ProjectionResolutionCompatibleFineInvariantProjectionData.coarseSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  ⨆ a : {a : D.Index // D.label a = idx}, D.fineSector a.1

/-- Coarse projection obtained by summing the fine projections with a fixed
harmonic-pair label. -/
noncomputable def ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q) :
    (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  exact ∑ a : D.Index, if D.label a = idx then D.project a else 0

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject_apply
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    D.coarseProject idx f =
      (letI : Fintype D.Index := D.index_fintype
       ∑ a : D.Index, if D.label a = idx then D.project a f else 0) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  ext x
  simp [ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : D.label a = idx <;> simp [ha]

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject_decomposes_on_labelSupport
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    (∑ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
      D.coarseProject idx.1 f) = f := by
  classical
  letI : Fintype D.Index := D.index_fintype
  let support := D.labelSupport
  change
    (∑ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
      D.coarseProject idx.1 f) = f
  rw [Finset.univ_eq_attach support]
  change (∑ idx ∈ support.attach, D.coarseProject idx.1 f) = f
  calc
    (∑ idx ∈ support.attach, D.coarseProject idx.1 f)
        =
      ∑ idx ∈ support, D.coarseProject idx f := by
        exact Finset.sum_attach support (fun idx => D.coarseProject idx f)
    _ =
      ∑ idx ∈ support,
        ∑ a : D.Index, if D.label a = idx then D.project a f else 0 := by
        apply Finset.sum_congr rfl
        intro idx _
        rw [D.coarseProject_apply idx f]
    _ =
      ∑ a : D.Index,
        ∑ idx ∈ support, if D.label a = idx then D.project a f else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ a : D.Index, D.project a f := by
        apply Finset.sum_congr rfl
        intro a _
        have hsingle :
            (∑ idx ∈ support,
              if D.label a = idx then D.project a f else 0) =
              (if D.label a = D.label a then D.project a f else 0) := by
          apply Finset.sum_eq_single (D.label a)
          · intro idx _ hidx
            have hne : D.label a ≠ idx := fun h => hidx h.symm
            simp [hne]
          · intro hnot
            exact (hnot (by simpa [support] using D.label_mem_support a)).elim
        simpa using hsingle
    _ = f := by
        exact D.decomposes f

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject_mem_coarseSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    D.coarseProject idx f ∈ D.coarseSector idx := by
  classical
  letI : Fintype D.Index := D.index_fintype
  rw [D.coarseProject_apply idx f]
  apply Submodule.sum_mem
  intro a _
  by_cases ha : D.label a = idx
  · simp [ha]
    exact
      Submodule.mem_iSup_of_mem
        (⟨a, ha⟩ : {a : D.Index // D.label a = idx})
        (D.project_mem_fine a f)
  · rw [if_neg ha]
    exact Submodule.zero_mem _

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject_mem_labelSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    D.coarseProject idx f ∈ compatibleHarmonicPairSectorOfIndex θ idx := by
  classical
  letI : Fintype D.Index := D.index_fintype
  rw [D.coarseProject_apply idx f]
  apply Submodule.sum_mem
  intro a _
  by_cases ha : D.label a = idx
  · simp [ha]
    simpa [ha] using D.fineSector_le_label a (D.project_mem_fine a f)
  · rw [if_neg ha]
    exact Submodule.zero_mem _

/-- The coarse block obtained by grouping fine blocks with label `idx` lies in
the harmonic-pair sector labelled by `idx`. -/
theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseSector_le_labelSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q) :
    D.coarseSector idx ≤ compatibleHarmonicPairSectorOfIndex θ idx := by
  classical
  change
    (⨆ a : {a : D.Index // D.label a = idx}, D.fineSector a.1) ≤
      compatibleHarmonicPairSectorOfIndex θ idx
  refine iSup_le ?_
  intro a f hf
  have hfLabel := D.fineSector_le_label a.1 hf
  simpa [a.2] using hfLabel

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject_id_on_coarseSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q)
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : f ∈ D.coarseSector idx) :
    D.coarseProject idx f = f := by
  classical
  letI : Fintype D.Index := D.index_fintype
  refine
    Submodule.iSup_induction
      (p := fun a : {a : D.Index // D.label a = idx} => D.fineSector a.1)
      (motive := fun f => D.coarseProject idx f = f)
      hf ?mem ?zero ?add
  · intro a f hf
    rw [D.coarseProject_apply idx f]
    have hsingle :
        (∑ b : D.Index, if D.label b = idx then D.project b f else 0) =
          (if D.label a.1 = idx then D.project a.1 f else 0) := by
      apply Finset.sum_eq_single a.1
      · intro b _ hb
        by_cases hbLabel : D.label b = idx
        · have hba : b ≠ a.1 := fun h => hb h
          simp [hbLabel]
          exact D.project_zero_on_other b a.1 hba f hf
        · rw [if_neg hbLabel]
      · intro hnot
        exact (hnot (Finset.mem_univ a.1)).elim
    rw [hsingle]
    simpa [a.2] using D.project_id_on_fine a.1 f hf
  · rw [map_zero]
  · intro f g hf hg
    rw [map_add, hf, hg]

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject_zero_on_other_coarseSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    {idx idx' : HarmonicPairSectorIndex P Q}
    (hidx : idx ≠ idx')
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : f ∈ D.coarseSector idx') :
    D.coarseProject idx f = 0 := by
  classical
  letI : Fintype D.Index := D.index_fintype
  refine
    Submodule.iSup_induction
      (p := fun a : {a : D.Index // D.label a = idx'} => D.fineSector a.1)
      (motive := fun f => D.coarseProject idx f = 0)
      hf ?mem ?zero ?add
  · intro a f hf
    rw [D.coarseProject_apply idx f]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hbLabel : D.label b = idx
    · have hba : b ≠ a.1 := by
        intro h
        apply hidx
        rw [← hbLabel, h, a.2]
      simp [hbLabel]
      exact D.project_zero_on_other b a.1 hba f hf
    · rw [if_neg hbLabel]
  · rw [map_zero]
  · intro f g hf hg
    rw [map_add, hf, hg]
    simp

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject_commutes
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    D.coarseProject idx (compatibleSignedThreeProjectionAverageLinear θ f) =
      compatibleSignedThreeProjectionAverageLinear θ (D.coarseProject idx f) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  change D.coarseProject idx (T f) = T (D.coarseProject idx f)
  calc
    D.coarseProject idx (T f)
        = ∑ a : D.Index, if D.label a = idx then D.project a (T f) else 0 := by
          exact D.coarseProject_apply idx (T f)
    _ = ∑ a : D.Index, if D.label a = idx then T (D.project a f) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : D.label a = idx
          · rw [if_pos ha, if_pos ha]
            exact ProjectionResolutionCompatibleFineInvariantProjectionData.project_commutes D a f
          · rw [if_neg ha, if_neg ha]
    _ = T (∑ a : D.Index, if D.label a = idx then D.project a f else 0) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : D.label a = idx
          · rw [if_pos ha, if_pos ha]
          · rw [if_neg ha, if_neg ha, map_zero]
    _ = T (D.coarseProject idx f) := by
          exact congrArg T (D.coarseProject_apply idx f).symm

theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject_orthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    {idx idx' : HarmonicPairSectorIndex P Q}
    (hidx : idx ≠ idx')
    (f g : CompatibleSignedAllocationState P Q θ → Rat) :
    finiteInner (D.coarseProject idx f) (D.coarseProject idx' g) = 0 := by
  classical
  letI : Fintype D.Index := D.index_fintype
  rw [D.coarseProject_apply idx f, D.coarseProject_apply idx' g]
  rw [finiteInner_sum_left]
  apply Finset.sum_eq_zero
  intro a _
  rw [finiteInner_sum_right]
  apply Finset.sum_eq_zero
  intro b _
  by_cases ha : D.label a = idx
  · by_cases hb : D.label b = idx'
    · have hab : a ≠ b := by
        intro h
        apply hidx
        rw [← ha, h, hb]
      simpa [ha, hb] using hProjectOrthogonal a b hab f g
    · simp [ha, hb, finiteInner]
  · rw [if_neg ha]
    simp [finiteInner]

/-- Pairwise orthogonality of compatible harmonic-pair sectors.  This is the
compatible-state analogue of `harmonicPairSectorsPairwiseOrthogonal`, and is
the natural Johnson-theoretic input needed to turn sector orthogonality into the
lattice directness hypotheses used by the coarsening bridge. -/
def compatibleHarmonicPairSectorsPairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) : Prop :=
  ∀ idx idx' : HarmonicPairSectorIndex P Q,
    idx ≠ idx' →
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
          ∀ g : CompatibleSignedAllocationState P Q θ → Rat,
            g ∈ compatibleHarmonicPairSectorOfIndex θ idx' →
              finiteInner f g = 0

theorem compatibleHarmonicPairSectorsPairwiseOrthogonal.blockGenerator_orthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) θ)
    (idx idx' : HarmonicPairSectorIndex P Q)
    (hne : idx ≠ idx')
    (row : ActiveSectorIndex θ idx.1 idx.2.1)
    (row' : ActiveSectorIndex θ idx'.1 idx'.2.1) :
    finiteInner
      (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
        row.1.1 row.1.2)
      (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
        row'.1.1 row'.1.2) = 0 :=
  hOrth idx idx' hne
    (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
      row.1.1 row.1.2)
    (compatibleBlockGenerator_mem_harmonicPairSectorOfIndex
      (P := P) (Q := Q) θ idx row)
    (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
      row'.1.1 row'.1.2)
    (compatibleBlockGenerator_mem_harmonicPairSectorOfIndex
      (P := P) (Q := Q) θ idx' row')

/-- It is enough to check orthogonality of two fixed compatible sectors on
their active block generators.  Every element of such a sector is a finite
linear combination of those generators. -/
theorem compatibleHarmonicPairSectors_orthogonal_of_activeBlockGenerator_orthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (idx idx' : HarmonicPairSectorIndex P Q)
    (_hne : idx ≠ idx')
    (hBlock :
      ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
      ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
        finiteInner
          (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
            row.1.1 row.1.2)
          (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
            row'.1.1 row'.1.2) = 0) :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
        ∀ g : CompatibleSignedAllocationState P Q θ → Rat,
          g ∈ compatibleHarmonicPairSectorOfIndex θ idx' →
            finiteInner f g = 0 := by
  classical
  intro f hf g hg
  rcases compatibleHarmonicPairSectorOfIndex_mem_active
      (P := P) (Q := Q) θ idx hf with ⟨coeff, rfl⟩
  rcases compatibleHarmonicPairSectorOfIndex_mem_active
      (P := P) (Q := Q) θ idx' hg with ⟨coeff', rfl⟩
  rw [
    compatibleActiveSectorCombinationLinear_eq_sum_smul_compatibleBlockGenerator
      (P := P) (Q := Q) (θ := θ)
      (h := idx.2.2.1) (g := idx.2.2.2) (coeff := coeff),
    compatibleActiveSectorCombinationLinear_eq_sum_smul_compatibleBlockGenerator
      (P := P) (Q := Q) (θ := θ)
      (h := idx'.2.2.1) (g := idx'.2.2.2) (coeff := coeff')]
  rw [finiteInner_sum_left]
  apply Finset.sum_eq_zero
  intro row _
  rw [finiteInner_sum_right]
  apply Finset.sum_eq_zero
  intro row' _
  rw [finiteInner_smul_smul, hBlock row row']
  ring

/-- It is enough to check global sector orthogonality on the active block generators.
Every element of a compatible harmonic-pair sector is a finite linear
combination of those generators. -/
theorem compatibleHarmonicPairSectorsPairwiseOrthogonal_of_activeBlockGenerator_orthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q, idx ≠ idx' →
        ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
        ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
          finiteInner
            (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
              row.1.1 row.1.2)
            (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
              row'.1.1 row'.1.2) = 0) :
    compatibleHarmonicPairSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ := by
  classical
  intro idx idx' hne f hf g hg
  exact
    compatibleHarmonicPairSectors_orthogonal_of_activeBlockGenerator_orthogonal
      (P := P) (Q := Q) θ idx idx' hne
      (hBlock idx idx' hne) f hf g hg

/-- Fine compatible harmonic-pair sector orthogonality implies orthogonality of
the coarser manuscript degree buckets.  The proof is purely linear: each
degree bucket is the supremum of its fine sectors, and orthogonality to a fixed
vector is a submodule. -/
theorem compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal_of_pairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (hOrth : compatibleHarmonicPairSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ) :
    compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ := by
  classical
  intro deg deg' hdeg f hf g hg
  let Zleft : Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
    finiteInnerLeftKernelSubmodule
      (Ω := CompatibleSignedAllocationState P Q θ) g
  change f ∈ Zleft
  have hLeLeft :
      compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg ≤
        Zleft := by
    unfold compatibleHarmonicPairDegreeSector
    refine iSup_le ?_
    intro idx u hu
    change finiteInner u g = 0
    let Zright : Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
      finiteInnerRightKernelSubmodule
        (Ω := CompatibleSignedAllocationState P Q θ) u
    change g ∈ Zright
    have hLeRight :
      compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg' ≤
          Zright := by
      unfold compatibleHarmonicPairDegreeSector
      refine iSup_le ?_
      intro idx' v hv
      change finiteInner u v = 0
      have hidx_ne : idx.1 ≠ idx'.1 := by
        intro hEq
        apply hdeg
        have hfst : deg.1 = deg'.1 := by
          calc
            deg.1 = idx.1.1 := idx.2.1.symm
            _ = idx'.1.1 := by
              simpa using congrArg (fun z : HarmonicPairSectorIndex P Q => z.1) hEq
            _ = deg'.1 := idx'.2.1
        have hsnd : deg.2 = deg'.2 := by
          calc
            deg.2 = idx.1.2.1 := idx.2.2.symm
            _ = idx'.1.2.1 := by
              simpa using congrArg
                (fun z : HarmonicPairSectorIndex P Q => z.2.1) hEq
            _ = deg'.2 := idx'.2.2
        exact Prod.ext hfst hsnd
      exact hOrth idx.1 idx'.1 hidx_ne u hu v hv
    exact hLeRight hg
  exact hLeLeft hf

/-- It is enough to check different `(ell,m)` degree buckets on active block
generators.  This avoids asking for any orthogonality between different fine
harmonic labels inside the same degree bucket. -/
theorem compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal_of_activeBlockGenerator_degree_orthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        (idx.1, idx.2.1) ≠ (idx'.1, idx'.2.1) →
          ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
                row.1.1 row.1.2)
              (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
                row'.1.1 row'.1.2) = 0) :
    compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ := by
  classical
  intro deg deg' hdeg f hf g hg
  let Zleft : Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
    finiteInnerLeftKernelSubmodule
      (Ω := CompatibleSignedAllocationState P Q θ) g
  change f ∈ Zleft
  have hLeLeft :
      compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg ≤
        Zleft := by
    unfold compatibleHarmonicPairDegreeSector
    refine iSup_le ?_
    intro idx u hu
    change finiteInner u g = 0
    let Zright : Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
      finiteInnerRightKernelSubmodule
        (Ω := CompatibleSignedAllocationState P Q θ) u
    change g ∈ Zright
    have hLeRight :
      compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg' ≤
          Zright := by
      unfold compatibleHarmonicPairDegreeSector
      refine iSup_le ?_
      intro idx' v hv
      change finiteInner u v = 0
      have hFineDeg :
          (idx.1.1, idx.1.2.1) ≠ (idx'.1.1, idx'.1.2.1) := by
        intro hEq
        apply hdeg
        have hfst : deg.1 = deg'.1 := by
          calc
            deg.1 = idx.1.1 := idx.2.1.symm
            _ = idx'.1.1 := by
              simpa using congrArg Prod.fst hEq
            _ = deg'.1 := idx'.2.1
        have hsnd : deg.2 = deg'.2 := by
          calc
            deg.2 = idx.1.2.1 := idx.2.2.symm
            _ = idx'.1.2.1 := by
              simpa using congrArg Prod.snd hEq
            _ = deg'.2 := idx'.2.2
        exact Prod.ext hfst hsnd
      have hidx_ne : idx.1 ≠ idx'.1 := by
        intro hEq
        exact hFineDeg
          (Prod.ext
            (congrArg (fun z : HarmonicPairSectorIndex P Q => z.1) hEq)
            (congrArg (fun z : HarmonicPairSectorIndex P Q => z.2.1) hEq))
      exact
        compatibleHarmonicPairSectors_orthogonal_of_activeBlockGenerator_orthogonal
          (P := P) (Q := Q) θ idx.1 idx'.1 hidx_ne
          (hBlock idx.1 idx'.1 hFineDeg) u hu v hv
    exact hLeRight hg
  exact hLeLeft hf

/-- Pairwise orthogonality of the compatible harmonic-pair sectors implies the
directness condition required for every chosen finite support of sector labels.
-/
theorem compatibleHarmonicPairSector_direct_of_pairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (hOrth : compatibleHarmonicPairSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ)
    (support : Finset (HarmonicPairSectorIndex P Q)) :
    ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
      compatibleHarmonicPairSectorOfIndex θ idx.1 ⊓
          (⨆ idx' :
            {idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} //
              idx' ≠ idx},
            compatibleHarmonicPairSectorOfIndex θ idx'.1.1) =
        ⊥ := by
  classical
  intro idx
  exact
    submodule_inf_iSup_eq_bot_of_finiteInner_orthogonal
      (Ω := CompatibleSignedAllocationState P Q θ)
      (U := compatibleHarmonicPairSectorOfIndex θ idx.1)
      (V := fun idx' :
        {idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} //
          idx' ≠ idx} =>
          compatibleHarmonicPairSectorOfIndex θ idx'.1.1)
      (by
        intro idx' f hf g hg
        have hne : idx.1 ≠ idx'.1.1 := by
          intro hEq
          apply idx'.2
          apply Subtype.ext
          exact hEq.symm
        exact hOrth idx.1 idx'.1.1 hne f hf g hg)

/-- Supremum-independence form of
`compatibleHarmonicPairSector_direct_of_pairwiseOrthogonal`.  For any finite
support of harmonic-pair labels, pairwise finite-inner-product orthogonality
makes the supported sector family an internal direct-sum candidate. -/
theorem compatibleHarmonicPairSector_support_iSupIndep_of_pairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (hOrth : compatibleHarmonicPairSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ)
    (support : Finset (HarmonicPairSectorIndex P Q)) :
    iSupIndep
      (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
        compatibleHarmonicPairSectorOfIndex θ idx.1) := by
  classical
  exact
    submodule_iSupIndep_of_finiteInner_pairwise_orthogonal
      (Ω := CompatibleSignedAllocationState P Q θ)
      (V := fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
        compatibleHarmonicPairSectorOfIndex θ idx.1)
      (by
        intro idx idx' hne f hf g hg
        have hneLabel : idx.1 ≠ idx'.1 := by
          intro hEq
          exact hne (Subtype.ext hEq)
        exact hOrth idx.1 idx'.1 hneLabel f hf g hg)

/-- Internal direct-sum form of the supported compatible harmonic-pair sector
orthogonality statement.  The family is viewed inside its supported span, so
the sum is top by construction and `iSupIndep` supplies injectivity. -/
theorem compatibleHarmonicPairSector_support_isInternalSubmodule_of_pairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    {θ : SectorParams}
    (hOrth : compatibleHarmonicPairSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ)
    (support : Finset (HarmonicPairSectorIndex P Q)) :
    DirectSum.IsInternal
      (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
        (compatibleHarmonicPairSectorOfIndex θ idx.1).comap
          (⨆ idx : HarmonicPairSectorIndex P Q,
            ⨆ _ : idx ∈ (support : Set (HarmonicPairSectorIndex P Q)),
              compatibleHarmonicPairSectorOfIndex θ idx).subtype) := by
  classical
  let A : HarmonicPairSectorIndex P Q →
      Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
    fun idx => compatibleHarmonicPairSectorOfIndex θ idx
  have hInd :
      iSupIndep
        (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈
            (support : Set (HarmonicPairSectorIndex P Q))} =>
          A idx.1) := by
    simpa [A] using
      compatibleHarmonicPairSector_support_iSupIndep_of_pairwiseOrthogonal
        (P := P) (Q := Q) (θ := θ) hOrth support
  have hInternal :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep
      (R := Rat)
      (A := A)
      (s := (support : Set (HarmonicPairSectorIndex P Q)))
      hInd
  simpa [A] using hInternal

/-- Supremum-independence for finitely many coarser `(ell,m)` degree buckets.
Pairwise finite-inner-product orthogonality is enough to make the family
independent. -/
theorem compatibleHarmonicPairDegreeSector_support_iSupIndep_of_pairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (hOrth : compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ)
    (support : Finset HarmonicPairDegreeIndex) :
    iSupIndep
      (fun deg : {deg : HarmonicPairDegreeIndex // deg ∈ support} =>
        compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg.1) := by
  classical
  exact
    submodule_iSupIndep_of_finiteInner_pairwise_orthogonal
      (Ω := CompatibleSignedAllocationState P Q θ)
      (V := fun deg : {deg : HarmonicPairDegreeIndex // deg ∈ support} =>
        compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg.1)
      (by
        intro deg deg' hne f hf g hg
        have hneLabel : deg.1 ≠ deg'.1 := by
          intro hEq
          exact hne (Subtype.ext hEq)
        exact hOrth deg.1 deg'.1 hneLabel f hf g hg)

/-- Internal direct-sum form of the supported `(ell,m)` degree-bucket
orthogonality statement.  The family is viewed inside its supported span, so
the spanning condition is built into the ambient submodule. -/
theorem compatibleHarmonicPairDegreeSector_support_isInternalSubmodule_of_pairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (hOrth : compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ)
    (support : Finset HarmonicPairDegreeIndex) :
    DirectSum.IsInternal
      (fun deg : {deg : HarmonicPairDegreeIndex // deg ∈ support} =>
        (compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg.1).comap
          (⨆ deg : HarmonicPairDegreeIndex,
            ⨆ _ : deg ∈ (support : Set HarmonicPairDegreeIndex),
              compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg).subtype) := by
  classical
  let A : HarmonicPairDegreeIndex →
      Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
    fun deg => compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg
  have hInd :
      iSupIndep
        (fun deg : {deg : HarmonicPairDegreeIndex // deg ∈
            (support : Set HarmonicPairDegreeIndex)} =>
          A deg.1) := by
    simpa [A] using
      compatibleHarmonicPairDegreeSector_support_iSupIndep_of_pairwiseOrthogonal
        (P := P) (Q := Q) (θ := θ) hOrth support
  have hInternal :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep
      (R := Rat)
      (A := A)
      (s := (support : Set HarmonicPairDegreeIndex))
      hInd
  simpa [A] using hInternal

/-- Support-local active block generator orthogonality gives the directness
condition required by the row-space coarsening bridge.  Unlike the global
pairwise-orthogonality version, this only asks for labels that actually occur in
the chosen finite support. -/
theorem compatibleHarmonicPairSector_direct_of_activeBlockGenerator_orthogonal_on_support
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈ support → idx' ∈ support → idx ≠ idx' →
          ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
                row.1.1 row.1.2)
              (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
                row'.1.1 row'.1.2) = 0) :
    ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
      compatibleHarmonicPairSectorOfIndex θ idx.1 ⊓
          (⨆ idx' :
            {idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} //
              idx' ≠ idx},
            compatibleHarmonicPairSectorOfIndex θ idx'.1.1) =
        ⊥ := by
  classical
  intro idx
  exact
    submodule_inf_iSup_eq_bot_of_finiteInner_orthogonal
      (Ω := CompatibleSignedAllocationState P Q θ)
      (U := compatibleHarmonicPairSectorOfIndex θ idx.1)
      (V := fun idx' :
        {idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} //
          idx' ≠ idx} =>
          compatibleHarmonicPairSectorOfIndex θ idx'.1.1)
      (by
        intro idx' f hf g hg
        have hne : idx.1 ≠ idx'.1.1 := by
          intro hEq
          apply idx'.2
          apply Subtype.ext
          exact hEq.symm
        exact
          compatibleHarmonicPairSectors_orthogonal_of_activeBlockGenerator_orthogonal
            (P := P) (Q := Q) θ idx.1 idx'.1.1 hne
            (hBlock idx.1 idx'.1.1 idx.2 idx'.1.2 hne)
            f hf g hg)

/-- Supremum-independence form of the support-local active block-generator
orthogonality criterion.  This is the local version needed for the Johnson
support appearing in projection-resolution: only labels in the finite support have to be
checked. -/
theorem compatibleHarmonicPairSector_support_iSupIndep_of_activeBlockGenerator_orthogonal_on_support
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈ support → idx' ∈ support → idx ≠ idx' →
          ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
                row.1.1 row.1.2)
              (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
                row'.1.1 row'.1.2) = 0) :
    iSupIndep
      (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
        compatibleHarmonicPairSectorOfIndex θ idx.1) := by
  classical
  exact
    submodule_iSupIndep_of_finiteInner_pairwise_orthogonal
      (Ω := CompatibleSignedAllocationState P Q θ)
      (V := fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
        compatibleHarmonicPairSectorOfIndex θ idx.1)
      (by
        intro idx idx' hne f hf g hg
        have hneLabel : idx.1 ≠ idx'.1 := by
          intro hEq
          exact hne (Subtype.ext hEq)
        exact
          compatibleHarmonicPairSectors_orthogonal_of_activeBlockGenerator_orthogonal
            (P := P) (Q := Q) θ idx.1 idx'.1 hneLabel
            (hBlock idx.1 idx'.1 idx.2 idx'.2 hneLabel)
            f hf g hg)

/-- Internal direct-sum form of the support-local active block-generator
orthogonality criterion. -/
theorem compatibleHarmonicPairSector_support_isInternalSubmodule_of_activeBlockGenerator_orthogonal_on_support
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    {θ : SectorParams}
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈ support → idx' ∈ support → idx ≠ idx' →
          ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
                row.1.1 row.1.2)
              (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
                row'.1.1 row'.1.2) = 0) :
    DirectSum.IsInternal
      (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} =>
        (compatibleHarmonicPairSectorOfIndex θ idx.1).comap
          (⨆ idx : HarmonicPairSectorIndex P Q,
            ⨆ _ : idx ∈ (support : Set (HarmonicPairSectorIndex P Q)),
              compatibleHarmonicPairSectorOfIndex θ idx).subtype) := by
  classical
  let A : HarmonicPairSectorIndex P Q →
      Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
    fun idx => compatibleHarmonicPairSectorOfIndex θ idx
  have hInd :
      iSupIndep
        (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈
            (support : Set (HarmonicPairSectorIndex P Q))} =>
          A idx.1) := by
    simpa [A] using
      compatibleHarmonicPairSector_support_iSupIndep_of_activeBlockGenerator_orthogonal_on_support
        (P := P) (Q := Q) (θ := θ) support hBlock
  have hInternal :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep
      (R := Rat)
      (A := A)
      (s := (support : Set (HarmonicPairSectorIndex P Q)))
      hInd
  simpa [A] using hInternal

/-- The supported compatible harmonic-pair sector family, viewed as submodules
of the compatible row space.  This is the concrete row-space family to which
the `DirectSum.IsInternal` projector construction applies. -/
noncomputable def compatibleRowSpaceSupportSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q)) :
    {idx : HarmonicPairSectorIndex P Q // idx ∈ support} →
      Submodule Rat
        (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) :=
  fun idx =>
    (compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) θ idx.1).comap
      (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ).subtype

/-- Sector-preservation statement for a finite supported family of compatible
harmonic-pair sectors. -/
def compatibleRowSpaceSupportSectorPreserves
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T :
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat))
    (support : Finset (HarmonicPairSectorIndex P Q)) : Prop :=
  ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      f ∈ compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) θ idx.1 →
        T f ∈ compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) θ idx.1

/-- The canonical row-space projector onto a supported harmonic-pair sector,
constructed from an internal direct-sum proof for the supported row-space
sector family. -/
noncomputable def compatibleRowSpaceSupportSectorProjector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support}) :
    compatibleRowSpaceSubmodule (P := P) (Q := Q) θ →ₗ[Rat]
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ :=
  internalDirectSumProjector
    (compatibleRowSpaceSupportSectorSubmodule
      (P := P) (Q := Q) θ support)
    hInternal idx

theorem compatibleRowSpaceSupportSectorProjector_mem
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
    (f : compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) :
    ((compatibleRowSpaceSupportSectorProjector
        (P := P) (Q := Q) θ support hInternal idx f :
        compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) :
      CompatibleSignedAllocationState P Q θ → Rat) ∈
      compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) θ idx.1 := by
  exact
    internalDirectSumProjector_mem
      (compatibleRowSpaceSupportSectorSubmodule
        (P := P) (Q := Q) θ support)
      hInternal idx f

theorem compatibleRowSpaceSupportSectorProjector_decomposes
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (f : compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) :
    (∑ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
      compatibleRowSpaceSupportSectorProjector
        (P := P) (Q := Q) θ support hInternal idx f) = f := by
  classical
  exact
    internalDirectSumProjector_sum
      (compatibleRowSpaceSupportSectorSubmodule
        (P := P) (Q := Q) θ support)
      hInternal f

theorem compatibleRowSpaceSupportSectorProjector_id_on_sector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
    (f : compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (hf :
      ((f : compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) :
        CompatibleSignedAllocationState P Q θ → Rat) ∈
        compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) θ idx.1) :
    compatibleRowSpaceSupportSectorProjector
        (P := P) (Q := Q) θ support hInternal idx f = f := by
  exact
    internalDirectSumProjector_id_on
      (compatibleRowSpaceSupportSectorSubmodule
        (P := P) (Q := Q) θ support)
      hInternal idx hf

theorem compatibleRowSpaceSupportSectorProjector_zero_on_other_sector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    {idx idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ support}}
    (hne : idx ≠ idx')
    (f : compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (hf :
      ((f : compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) :
        CompatibleSignedAllocationState P Q θ → Rat) ∈
        compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) θ idx'.1) :
    compatibleRowSpaceSupportSectorProjector
        (P := P) (Q := Q) θ support hInternal idx f = 0 := by
  exact
    internalDirectSumProjector_zero_on_other
      (compatibleRowSpaceSupportSectorSubmodule
        (P := P) (Q := Q) θ support)
      hInternal hne hf

/-- Extend the canonical supported-sector projector from the compatible row
space to the ambient function space by choosing an arbitrary linear complement
of the row space.  The choice of complement is irrelevant on row-space inputs,
where this map agrees with the internal direct-sum projector. -/
noncomputable def compatibleRowSpaceSupportSectorAmbientProjector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support}) :
    (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat) := by
  classical
  let U := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ
  let C := Classical.choose (Submodule.exists_isCompl U)
  let hC : IsCompl U C := Classical.choose_spec (Submodule.exists_isCompl U)
  exact
    U.subtype.comp
      ((compatibleRowSpaceSupportSectorProjector
          (P := P) (Q := Q) θ support hInternal idx).comp
        (U.projectionOnto C hC))

theorem compatibleRowSpaceSupportSectorAmbientProjector_apply
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    compatibleRowSpaceSupportSectorAmbientProjector
        (P := P) (Q := Q) θ support hInternal idx f =
      let U := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ
      let C := Classical.choose (Submodule.exists_isCompl U)
      let hC : IsCompl U C := Classical.choose_spec (Submodule.exists_isCompl U)
      ((compatibleRowSpaceSupportSectorProjector
          (P := P) (Q := Q) θ support hInternal idx
          (U.projectionOnto C hC f) : U) :
        CompatibleSignedAllocationState P Q θ → Rat) := by
  rfl

theorem compatibleRowSpaceSupportSectorAmbientProjector_mem
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    compatibleRowSpaceSupportSectorAmbientProjector
        (P := P) (Q := Q) θ support hInternal idx f ∈
      compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) θ idx.1 := by
  classical
  let U := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ
  let C := Classical.choose (Submodule.exists_isCompl U)
  let hC : IsCompl U C := Classical.choose_spec (Submodule.exists_isCompl U)
  simpa [
    compatibleRowSpaceSupportSectorAmbientProjector, U, C, hC] using
    compatibleRowSpaceSupportSectorProjector_mem
      (P := P) (Q := Q) θ support hInternal idx
      (U.projectionOnto C hC f)

theorem compatibleRowSpaceSupportSectorAmbientProjector_decomposes_on_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (f : CompatibleSignedAllocationState P Q θ → Rat)
    (hf :
      f ∈ compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) :
    (∑ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
      compatibleRowSpaceSupportSectorAmbientProjector
        (P := P) (Q := Q) θ support hInternal idx f) = f := by
  classical
  let U := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ
  let C := Classical.choose (Submodule.exists_isCompl U)
  let hC : IsCompl U C := Classical.choose_spec (Submodule.exists_isCompl U)
  let rowProj : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat] U :=
    U.projectionOnto C hC
  have hrow : rowProj f = (⟨f, hf⟩ : U) := by
    simpa [rowProj, U] using
      (Submodule.projectionOnto_apply_left (p := U) (q := C) hC
        (⟨f, hf⟩ : U))
  calc
    (∑ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
      compatibleRowSpaceSupportSectorAmbientProjector
        (P := P) (Q := Q) θ support hInternal idx f)
        =
      U.subtype
        (∑ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
          compatibleRowSpaceSupportSectorProjector
            (P := P) (Q := Q) θ support hInternal idx (rowProj f)) := by
          rw [map_sum]
          rfl
    _ = U.subtype (rowProj f) := by
          rw [
            compatibleRowSpaceSupportSectorProjector_decomposes
              (P := P) (Q := Q) θ support hInternal (rowProj f)]
    _ = f := by
          rw [hrow]
          rfl

theorem compatibleRowSpaceSupportSectorAmbientProjector_id_on_sector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (hSector_le_rowSpace :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) θ idx.1 ≤
          compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
    (f : CompatibleSignedAllocationState P Q θ → Rat)
    (hf :
      f ∈ compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) θ idx.1) :
    compatibleRowSpaceSupportSectorAmbientProjector
        (P := P) (Q := Q) θ support hInternal idx f = f := by
  classical
  let U := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ
  let C := Classical.choose (Submodule.exists_isCompl U)
  let hC : IsCompl U C := Classical.choose_spec (Submodule.exists_isCompl U)
  let rowProj : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat] U :=
    U.projectionOnto C hC
  have hfRow : f ∈ U := hSector_le_rowSpace idx hf
  have hrow : rowProj f = (⟨f, hfRow⟩ : U) := by
    simpa [rowProj, U] using
      (Submodule.projectionOnto_apply_left (p := U) (q := C) hC
        (⟨f, hfRow⟩ : U))
  have hid :
      compatibleRowSpaceSupportSectorProjector
          (P := P) (Q := Q) θ support hInternal idx (rowProj f) =
        (⟨f, hfRow⟩ : U) := by
    rw [hrow]
    exact
      compatibleRowSpaceSupportSectorProjector_id_on_sector
        (P := P) (Q := Q) θ support hInternal idx
        (⟨f, hfRow⟩ : U) hf
  simp [
    compatibleRowSpaceSupportSectorAmbientProjector, U, C, rowProj, hid]

theorem compatibleRowSpaceSupportSectorAmbientProjector_zero_on_other_sector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (hSector_le_rowSpace :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) θ idx.1 ≤
          compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    {idx idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ support}}
    (hne : idx ≠ idx')
    (f : CompatibleSignedAllocationState P Q θ → Rat)
    (hf :
      f ∈ compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) θ idx'.1) :
    compatibleRowSpaceSupportSectorAmbientProjector
        (P := P) (Q := Q) θ support hInternal idx f = 0 := by
  classical
  let U := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ
  let C := Classical.choose (Submodule.exists_isCompl U)
  let hC : IsCompl U C := Classical.choose_spec (Submodule.exists_isCompl U)
  let rowProj : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat] U :=
    U.projectionOnto C hC
  have hfRow : f ∈ U := hSector_le_rowSpace idx' hf
  have hrow : rowProj f = (⟨f, hfRow⟩ : U) := by
    simpa [rowProj, U] using
      (Submodule.projectionOnto_apply_left (p := U) (q := C) hC
        (⟨f, hfRow⟩ : U))
  have hzero :
      compatibleRowSpaceSupportSectorProjector
          (P := P) (Q := Q) θ support hInternal idx (rowProj f) =
        0 := by
    rw [hrow]
    exact
      compatibleRowSpaceSupportSectorProjector_zero_on_other_sector
        (P := P) (Q := Q) θ support hInternal hne
        (⟨f, hfRow⟩ : U) hf
  simp [
    compatibleRowSpaceSupportSectorAmbientProjector, U, C, rowProj, hzero]

/-- A supported internal direct-sum proof for row-space harmonic-pair sectors
constructs the row-space invariant projection-resolution package.  Thus the
ambient projectors in the projection-resolution row-space interface are generated from
directness plus sector preservation, rather than supplied as primitive data. -/
noncomputable def compatibleRowSpaceSupportSectorInvariantResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (T :
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat))
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (hSector_le_rowSpace :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) θ idx.1 ≤
          compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (hPreserve :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ compatibleHarmonicPairSectorOfIndex
              (P := P) (Q := Q) θ idx.1 →
            T f ∈ compatibleHarmonicPairSectorOfIndex
              (P := P) (Q := Q) θ idx.1) :
    FineSectorRowSpaceInvariantProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q θ)
      (ι := {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
      T
      (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) where
  sector := fun idx =>
    compatibleHarmonicPairSectorOfIndex
      (P := P) (Q := Q) θ idx.1
  project := fun idx =>
    compatibleRowSpaceSupportSectorAmbientProjector
      (P := P) (Q := Q) θ support hInternal idx
  decomposes_on := by
    intro f hfRow
    exact
      compatibleRowSpaceSupportSectorAmbientProjector_decomposes_on_rowSpace
        (P := P) (Q := Q) θ support hInternal f hfRow
  project_mem := by
    intro idx f
    exact
      compatibleRowSpaceSupportSectorAmbientProjector_mem
        (P := P) (Q := Q) θ support hInternal idx f
  project_id_on_sector := by
    intro idx f hf
    exact
      compatibleRowSpaceSupportSectorAmbientProjector_id_on_sector
        (P := P) (Q := Q) θ support hInternal
        hSector_le_rowSpace idx f hf
  project_zero_on_other := by
    intro idx idx' hne f hf
    exact
      compatibleRowSpaceSupportSectorAmbientProjector_zero_on_other_sector
        (P := P) (Q := Q) θ support hInternal
        hSector_le_rowSpace hne f hf
  operator_preserves_sector := by
    intro idx f hf
    exact hPreserve idx f hf

noncomputable def compatibleRowSpaceSupportSectorProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (θ : SectorParams)
    (T :
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat))
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hInternal :
      DirectSum.IsInternal
        (compatibleRowSpaceSupportSectorSubmodule
          (P := P) (Q := Q) θ support))
    (hSector_le_rowSpace :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) θ idx.1 ≤
          compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (hPreserve :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ compatibleHarmonicPairSectorOfIndex
              (P := P) (Q := Q) θ idx.1 →
            T f ∈ compatibleHarmonicPairSectorOfIndex
              (P := P) (Q := Q) θ idx.1) :
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q θ)
      (ι := {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
      T
      (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ) :=
  FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution
    (Ω := CompatibleSignedAllocationState P Q θ)
    (ι := {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
    (T := T)
    (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (compatibleRowSpaceSupportSectorInvariantResolution
      (P := P) (Q := Q) θ T support hInternal
      hSector_le_rowSpace hPreserve)

/-- Pairwise orthogonality also gives the absent-sector directness used to show
that a harmonic-pair sector whose label is not present in the chosen support is
zero after the finite supported decomposition spans the row space. -/
theorem compatibleHarmonicPairSector_absentDirect_of_pairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (hOrth : compatibleHarmonicPairSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ)
    (support : Finset (HarmonicPairSectorIndex P Q)) :
    ∀ idx : HarmonicPairSectorIndex P Q,
      idx ∉ support →
        compatibleHarmonicPairSectorOfIndex θ idx ⊓
            (⨆ idx' :
              {idx' : HarmonicPairSectorIndex P Q // idx' ∈ support},
              compatibleHarmonicPairSectorOfIndex θ idx'.1) =
          ⊥ := by
  classical
  intro idx hnot
  exact
    submodule_inf_iSup_eq_bot_of_finiteInner_orthogonal
      (Ω := CompatibleSignedAllocationState P Q θ)
      (U := compatibleHarmonicPairSectorOfIndex θ idx)
      (V := fun idx' :
        {idx' : HarmonicPairSectorIndex P Q // idx' ∈ support} =>
          compatibleHarmonicPairSectorOfIndex θ idx'.1)
      (by
        intro idx' f hf g hg
        have hne : idx ≠ idx'.1 := by
          intro hEq
          exact hnot (by
            rw [hEq]
            exact idx'.2)
        exact hOrth idx idx'.1 hne f hf g hg)

/-- To separate a sector whose label is absent from a finite support, it is
enough to check active block generator orthogonality only against labels in
that support.  This is the absent-sector analogue of
`compatibleHarmonicPairSector_direct_of_activeBlockGenerator_orthogonal_on_support`;
it avoids requiring all harmonic-pair sectors to be globally pairwise
orthogonal. -/
theorem compatibleHarmonicPairSector_absentDirect_of_activeBlockGenerator_orthogonal_against_support
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (support : Finset (HarmonicPairSectorIndex P Q))
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∉ support → idx' ∈ support → idx ≠ idx' →
          ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex θ idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
                row.1.1 row.1.2)
              (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
                row'.1.1 row'.1.2) = 0) :
    ∀ idx : HarmonicPairSectorIndex P Q,
      idx ∉ support →
        compatibleHarmonicPairSectorOfIndex θ idx ⊓
            (⨆ idx' :
              {idx' : HarmonicPairSectorIndex P Q // idx' ∈ support},
              compatibleHarmonicPairSectorOfIndex θ idx'.1) =
          ⊥ := by
  classical
  intro idx hnot
  exact
    submodule_inf_iSup_eq_bot_of_finiteInner_orthogonal
      (Ω := CompatibleSignedAllocationState P Q θ)
      (U := compatibleHarmonicPairSectorOfIndex θ idx)
      (V := fun idx' :
        {idx' : HarmonicPairSectorIndex P Q // idx' ∈ support} =>
          compatibleHarmonicPairSectorOfIndex θ idx'.1)
      (by
        intro idx' f hf g hg
        have hne : idx ≠ idx'.1 := by
          intro hEq
          exact hnot (by
            rw [hEq]
            exact idx'.2)
        exact
          compatibleHarmonicPairSectors_orthogonal_of_activeBlockGenerator_orthogonal
            (P := P) (Q := Q) θ idx idx'.1 hne
            (hBlock idx idx'.1 hnot idx'.2 hne)
            f hf g hg)

/-- Coarse projections preserve mean-zero because they are finite sums of fine
projections that preserve mean-zero. -/
theorem ProjectionResolutionCompatibleFineInvariantProjectionData.coarseProject_mean_zero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (idx : HarmonicPairSectorIndex P Q)
    (f : CompatibleSignedAllocationState P Q θ → Rat)
    (hf0 : finiteMeanZero f) :
    finiteMeanZero (D.coarseProject idx f) := by
  classical
  letI : Fintype D.Index := D.index_fintype
  rw [D.coarseProject_apply idx f]
  change
    (∑ a : D.Index, if D.label a = idx then D.project a f else 0) ∈
      finiteMeanZeroSubmodule
        (Ω := CompatibleSignedAllocationState P Q θ)
  apply Submodule.sum_mem
  intro a _
  by_cases ha : D.label a = idx
  · simp [ha]
    exact D.project_mean_zero a f hf0
  · rw [if_neg ha]
    exact Submodule.zero_mem (finiteMeanZeroSubmodule
      (Ω := CompatibleSignedAllocationState P Q θ))

/-- Directness of the chosen harmonic-pair sectors implies the remaining
coverage condition for the coarsening bridge: every chosen sector is contained in
the sum of fine blocks carrying the same label. -/
theorem ProjectionResolutionCompatibleFineInvariantProjectionData.sector_le_coarse_of_direct
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hSector_le_rowSpace :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ≤
          compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (hDirect :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ⊓
            (⨆ idx' :
              {idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport} //
                idx' ≠ idx},
              compatibleHarmonicPairSectorOfIndex θ idx'.1.1) =
          ⊥) :
    ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
      compatibleHarmonicPairSectorOfIndex θ idx.1 ≤ D.coarseSector idx.1 := by
  classical
  exact
    submodule_le_projectTarget_of_direct_decomposition
      (rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
      (V := fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport} =>
        compatibleHarmonicPairSectorOfIndex θ idx.1)
      (W := fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport} =>
        D.coarseSector idx.1)
      (project := fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport} =>
        D.coarseProject idx.1)
      (by
        intro f _hf
        exact D.coarseProject_decomposes_on_labelSupport f)
      (by
        intro idx f
        exact D.coarseProject_mem_coarseSector idx.1 f)
      (by
        intro idx
        exact D.coarseSector_le_labelSector idx.1)
      (by
        intro idx
        exact hSector_le_rowSpace idx)
      hDirect

/-- Directness also turns full-space decomposition by the chosen coarse labels
into the absent-label zero condition required by the full projection-resolution core. -/
theorem ProjectionResolutionCompatibleFineInvariantProjectionData.sector_zero_of_not_label_of_direct
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hAbsentDirect :
      ∀ idx : HarmonicPairSectorIndex P Q,
        idx ∉ D.labelSupport →
          compatibleHarmonicPairSectorOfIndex θ idx ⊓
              (⨆ idx' :
                {idx' : HarmonicPairSectorIndex P Q // idx' ∈ D.labelSupport},
                compatibleHarmonicPairSectorOfIndex θ idx'.1) =
            ⊥) :
    ∀ idx : HarmonicPairSectorIndex P Q,
      idx ∉ D.labelSupport →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ compatibleHarmonicPairSectorOfIndex θ idx → f = 0 := by
  classical
  intro idx hnot f hf
  have hDec := D.coarseProject_decomposes_on_labelSupport f
  have hfSupport :
      f ∈
        ⨆ idx' : {idx' : HarmonicPairSectorIndex P Q // idx' ∈ D.labelSupport},
          compatibleHarmonicPairSectorOfIndex θ idx'.1 := by
    rw [← hDec]
    apply Submodule.sum_mem
    intro idx' _
    exact
      Submodule.mem_iSup_of_mem idx'
        (D.coarseProject_mem_labelSector idx'.1 f)
  have hfBot : f ∈ (⊥ : Submodule Rat
      (CompatibleSignedAllocationState P Q θ → Rat)) := by
    rw [← hAbsentDirect idx hnot]
    exact ⟨hf, hfSupport⟩
  simpa using hfBot

/-- Coarsening bridge for projection-resolution.  Equal fine labels are grouped by summing
their projections.  Thus the remaining support facts are exactly the geometric
ones: each chosen harmonic-pair sector lies in the coarse span of the fine
blocks with that label, and sectors whose label never occurs are zero. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCoreByCoarsening
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hSector_le_coarse :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ≤ D.coarseSector idx.1)
    (hSectorZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        idx ∉ D.labelSupport →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            f ∈ compatibleHarmonicPairSectorOfIndex θ idx → f = 0) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ where
  Index := {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport}
  index_fintype := inferInstance
  label := fun idx => idx.1
  label_injective := by
    intro a b h
    exact Subtype.ext h
  project := fun idx => D.coarseProject idx.1
  decomposes := by
    intro f
    exact D.coarseProject_decomposes_on_labelSupport f
  project_mem := by
    intro idx f
    exact D.coarseProject_mem_labelSector idx.1 f
  project_id_on_sector := by
    intro idx f hf
    exact D.coarseProject_id_on_coarseSector idx.1 (hSector_le_coarse idx hf)
  project_zero_on_other := by
    intro idx idx' hne f hf
    exact
      D.coarseProject_zero_on_other_coarseSector
        (idx := idx.1) (idx' := idx'.1)
        (fun h => hne (Subtype.ext h)) (hSector_le_coarse idx' hf)
  project_orthogonal := by
    intro idx idx' hne f g
    exact
      D.coarseProject_orthogonal hProjectOrthogonal
        (idx := idx.1) (idx' := idx'.1)
        (fun h => hne (Subtype.ext h)) f g
  sector_zero_of_not_label := by
    intro idx hnot f hf
    have hidx : idx ∉ D.labelSupport := by
      intro hmem
      exact hnot ⟨idx, hmem⟩ rfl
    exact hSectorZero idx hidx f hf

/-- Row-space coarsening bridge for row-space projection-resolution.  This is the paper-facing
version of the previous full-core bridge: equal fine labels are grouped, but no
ambient `sector_zero_of_not_label` fact is required.  The only geometric input
left is that each chosen harmonic-pair sector is contained in the coarse span
of fine blocks with that label. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toRowSpaceProjectionResolutionByCoarsening
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hSector_le_coarse :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ≤ D.coarseSector idx.1) :
    RowSpaceChosenSectorProjectionResolutionCore (P := P) (Q := Q) θ where
  Index := {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport}
  index_fintype := inferInstance
  label := fun idx => idx.1
  label_injective := by
    intro a b h
    exact Subtype.ext h
  project := fun idx => D.coarseProject idx.1
  decomposes_on_rowSpace := by
    intro f _hfRow
    exact D.coarseProject_decomposes_on_labelSupport f
  project_mem := by
    intro idx f
    exact D.coarseProject_mem_labelSector idx.1 f
  project_id_on_sector := by
    intro idx f hf
    exact D.coarseProject_id_on_coarseSector idx.1 (hSector_le_coarse idx hf)
  project_zero_on_other := by
    intro idx idx' hne f hf
    exact
      D.coarseProject_zero_on_other_coarseSector
        (idx := idx.1) (idx' := idx'.1)
        (fun h => hne (Subtype.ext h)) (hSector_le_coarse idx' hf)
  project_mean_zero := by
    intro idx f hf0
    exact D.coarseProject_mean_zero idx.1 f hf0

/-- Row-space coarsening bridge with the coverage condition derived from
directness of the chosen harmonic-pair sectors. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toRowSpaceProjectionResolutionByCoarseningDirect
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hSector_le_rowSpace :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ≤
          compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (hDirect :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ⊓
            (⨆ idx' :
              {idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport} //
                idx' ≠ idx},
              compatibleHarmonicPairSectorOfIndex θ idx'.1.1) =
          ⊥) :
    RowSpaceChosenSectorProjectionResolutionCore (P := P) (Q := Q) θ :=
  D.toRowSpaceProjectionResolutionByCoarsening
    (D.sector_le_coarse_of_direct hSector_le_rowSpace hDirect)

/-- Full projection-resolution coarsening bridge with both support facts derived from sector
directness.  This isolates the remaining Johnson-theoretic task to proving that
the harmonic-pair sectors form the expected direct sum. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCoreByCoarseningDirect
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hSector_le_rowSpace :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ≤
          compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
    (hDirect :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ⊓
            (⨆ idx' :
              {idx' : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport} //
                idx' ≠ idx},
              compatibleHarmonicPairSectorOfIndex θ idx'.1.1) =
          ⊥)
    (hAbsentDirect :
      ∀ idx : HarmonicPairSectorIndex P Q,
        idx ∉ D.labelSupport →
          compatibleHarmonicPairSectorOfIndex θ idx ⊓
              (⨆ idx' :
                {idx' : HarmonicPairSectorIndex P Q // idx' ∈ D.labelSupport},
                compatibleHarmonicPairSectorOfIndex θ idx'.1) =
            ⊥) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ :=
  D.toChosenSectorFullProjectionCoreByCoarsening hProjectOrthogonal
    (D.sector_le_coarse_of_direct hSector_le_rowSpace hDirect)
    (D.sector_zero_of_not_label_of_direct hAbsentDirect)

/-- Orthogonal-basis form of projection-resolution.  This is one layer below the projection
package: it supplies an actual finite orthogonal expansion of the compatible
function space, with every basis vector assigned to a harmonic-pair sector.
The generic linear algebra above constructs the corresponding projectors. -/
structure ProjectionResolutionCompatibleOrthogonalBasisData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  Index : Type*
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  decomposition :
    letI : Fintype Index := index_fintype
    OrthogonalDecomposition
      (Ω := CompatibleSignedAllocationState P Q θ) Index
  vec_mem :
    letI : Fintype Index := index_fintype
    ∀ a : Index,
      decomposition.vec a ∈ compatibleHarmonicPairSectorOfIndex θ (label a)

noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (B : ProjectionResolutionCompatibleOrthogonalBasisData (P := P) (Q := Q) θ)
    (hProjectMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f →
            finiteMeanZero (B.decomposition.project a f))
    (hPreserve :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ B.decomposition.vectorSubmodule a →
            compatibleSignedThreeProjectionAverageLinear θ f ∈
              B.decomposition.vectorSubmodule a) :
    ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ := by
  classical
  letI : Fintype B.Index := B.index_fintype
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  let D :=
    OrthogonalDecomposition.toFineSectorInvariantProjectionDecomposition
      (Ω := CompatibleSignedAllocationState P Q θ)
      (ι := B.Index)
      (κ := HarmonicPairSectorIndex P Q)
      (T := T)
      B.decomposition B.label hPreserve
  exact
    { Index := B.Index
      index_fintype := B.index_fintype
      label := B.label
      fineSector := D.sector
      project := D.project
      decomposes := by
        intro f
        exact D.decomposes f
      project_mem_fine := by
        intro a f
        exact D.project_mem a f
      project_id_on_fine := by
        intro a f hf
        exact D.project_id_on_sector a f hf
      project_zero_on_other := by
        intro a b hab f hf
        exact D.project_zero_on_other a b hab f hf
      fineSector_le_label := by
        intro a f hf
        have hproj := D.project_id_on_sector a f hf
        rw [← hproj]
        change B.decomposition.project a f ∈
          compatibleHarmonicPairSectorOfIndex θ (B.label a)
        exact
          Submodule.smul_mem
            (compatibleHarmonicPairSectorOfIndex θ (B.label a))
            (B.decomposition.coeff f a) (B.vec_mem a)
      project_mean_zero := by
        intro a f hf
        exact hProjectMeanZero a f hf
      operator_preserves_fine := by
        intro a f hf
        exact D.operator_preserves_sector a f hf }

theorem
    ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_project_orthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (B : ProjectionResolutionCompatibleOrthogonalBasisData (P := P) (Q := Q) θ)
    (hProjectMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f →
            finiteMeanZero (B.decomposition.project a f))
    (hPreserve :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ B.decomposition.vectorSubmodule a →
            compatibleSignedThreeProjectionAverageLinear θ f ∈
              B.decomposition.vectorSubmodule a) :
    let D := B.toFineInvariantProjectionData hProjectMeanZero hPreserve
    ∀ a b : D.Index, a ≠ b →
      ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
        finiteInner (D.project a f) (D.project b g) = 0 := by
  classical
  letI : Fintype B.Index := B.index_fintype
  change
    ∀ a b : B.Index, a ≠ b →
      ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
        finiteInner (B.decomposition.project a f)
          (B.decomposition.project b g) = 0
  intro a b hab f g
  exact B.decomposition.project_orthogonal hab f g

/-- Coarsening bridge from an orthogonal-basis projection-resolution input to the full chosen
sector core.  The orthogonality of coarse projections is no longer an external
field: it is derived from the orthogonal expansion used to construct the fine
projections.  The remaining inputs are exactly the support geometry: chosen
sectors are covered by the coarse fine blocks, and absent labels are zero. -/
noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toChosenSectorFullProjectionCoreByCoarsening
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (B : ProjectionResolutionCompatibleOrthogonalBasisData (P := P) (Q := Q) θ)
    (hProjectMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f →
            finiteMeanZero (B.decomposition.project a f))
    (hPreserve :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ B.decomposition.vectorSubmodule a →
            compatibleSignedThreeProjectionAverageLinear θ f ∈
              B.decomposition.vectorSubmodule a)
    (hSector_le_coarse :
      let D := B.toFineInvariantProjectionData hProjectMeanZero hPreserve
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ D.labelSupport},
        compatibleHarmonicPairSectorOfIndex θ idx.1 ≤ D.coarseSector idx.1)
    (hSectorZero :
      let D := B.toFineInvariantProjectionData hProjectMeanZero hPreserve
      ∀ idx : HarmonicPairSectorIndex P Q,
        idx ∉ D.labelSupport →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            f ∈ compatibleHarmonicPairSectorOfIndex θ idx → f = 0) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ := by
  classical
  letI : Fintype B.Index := B.index_fintype
  let D := B.toFineInvariantProjectionData hProjectMeanZero hPreserve
  exact
    D.toChosenSectorFullProjectionCoreByCoarsening
      (B.toFineInvariantProjectionData_project_orthogonal
        hProjectMeanZero hPreserve)
      hSector_le_coarse hSectorZero

theorem
    ProjectionResolutionCompatibleOrthogonalBasisData.project_mean_zero_of_linearThreeRow_scalarProject
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProject :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f →
              finiteMeanZero (B.decomposition.project a f)) :
    letI : Fintype B.Index := B.index_fintype
    ∀ a : B.Index,
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        finiteMeanZero f →
          finiteMeanZero (B.decomposition.project a f) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  intro a f hf0
  rcases harmonicPairSectorIndex_scalar_or_nonScalar
      (P := P) (Q := Q) (B.label a) with hScalar | hNonScalar
  · exact hScalarProject a hScalar f hf0
  · apply
      linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
        (B.label a) hNonScalar
    change B.decomposition.coeff f a • B.decomposition.vec a ∈
      compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) (linearThreeRowParams p q d next) (B.label a)
    exact
      Submodule.smul_mem
        (compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (linearThreeRowParams p q d next) (B.label a))
        (B.decomposition.coeff f a) (B.vec_mem a)

theorem
    ProjectionResolutionCompatibleOrthogonalBasisData.scalar_project_mean_zero_of_one_or_vec_meanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (B : ProjectionResolutionCompatibleOrthogonalBasisData (P := P) (Q := Q) θ)
    (hScalarOneOrMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          ((fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) ∈
              B.decomposition.vectorSubmodule a) ∨
            finiteMeanZero (B.decomposition.vec a)) :
    letI : Fintype B.Index := B.index_fintype
    ∀ a : B.Index,
      harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f →
            finiteMeanZero (B.decomposition.project a f) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  intro a hScalar f hf0
  rcases hScalarOneOrMeanZero a hScalar with hOne | hVec
  · exact
      B.decomposition.project_meanZero_of_one_mem_vectorSubmodule
        a hOne f hf0
  · exact
      B.decomposition.project_meanZero_of_vec_meanZero
        a hVec f hf0

theorem
    ProjectionResolutionCompatibleOrthogonalBasisData.scalar_one_or_vec_meanZero_of_project_one_id_or_zero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (B : ProjectionResolutionCompatibleOrthogonalBasisData (P := P) (Q := Q) θ)
    (hProjectOne :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          B.decomposition.project a
              (fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) =
            (fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) ∨
          B.decomposition.project a
              (fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) =
            0) :
    letI : Fintype B.Index := B.index_fintype
    ∀ a : B.Index,
      harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
        ((fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) ∈
            B.decomposition.vectorSubmodule a) ∨
          finiteMeanZero (B.decomposition.vec a) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  intro a hScalar
  exact
    B.decomposition.one_mem_or_vec_meanZero_of_project_one_id_or_zero
      a (hProjectOne a hScalar)

theorem
    ProjectionResolutionCompatibleOrthogonalBasisData.scalar_one_or_vec_meanZero_of_vec_constant_or_meanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (B : ProjectionResolutionCompatibleOrthogonalBasisData (P := P) (Q := Q) θ)
    (hScalarConstantOrMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          (∀ x y : CompatibleSignedAllocationState P Q θ,
              B.decomposition.vec a x = B.decomposition.vec a y) ∨
            finiteMeanZero (B.decomposition.vec a)) :
    letI : Fintype B.Index := B.index_fintype
    ∀ a : B.Index,
      harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
        ((fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) ∈
            B.decomposition.vectorSubmodule a) ∨
          finiteMeanZero (B.decomposition.vec a) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  intro a hScalar
  exact
    B.decomposition.one_mem_or_vec_meanZero_of_vec_constant_or_meanZero
      a (hScalarConstantOrMeanZero a hScalar)

theorem
    ProjectionResolutionCompatibleOrthogonalBasisData.scalar_project_one_id_or_zero_of_one_or_vecMeanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (B : ProjectionResolutionCompatibleOrthogonalBasisData (P := P) (Q := Q) θ)
    (hScalarOneOrMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          ((fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) ∈
              B.decomposition.vectorSubmodule a) ∨
            finiteMeanZero (B.decomposition.vec a)) :
    letI : Fintype B.Index := B.index_fintype
    ∀ a : B.Index,
      harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
        B.decomposition.project a
            (fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) =
          (fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) ∨
        B.decomposition.project a
            (fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) =
          0 := by
  classical
  letI : Fintype B.Index := B.index_fintype
  intro a hScalar
  exact
    B.decomposition.project_one_id_or_zero_of_one_mem_or_vec_meanZero
      a (hScalarOneOrMeanZero a hScalar)

theorem
    ProjectionResolutionCompatibleOrthogonalBasisData.scalar_project_one_id_or_zero_of_vec_constant_or_meanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (B : ProjectionResolutionCompatibleOrthogonalBasisData (P := P) (Q := Q) θ)
    (hScalarConstantOrMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          (∀ x y : CompatibleSignedAllocationState P Q θ,
              B.decomposition.vec a x = B.decomposition.vec a y) ∨
            finiteMeanZero (B.decomposition.vec a)) :
    letI : Fintype B.Index := B.index_fintype
    ∀ a : B.Index,
      harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
        B.decomposition.project a
            (fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) =
          (fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) ∨
        B.decomposition.project a
            (fun _ : CompatibleSignedAllocationState P Q θ => (1 : Rat)) =
          0 := by
  classical
  letI : Fintype B.Index := B.index_fintype
  exact
    B.scalar_project_one_id_or_zero_of_one_or_vecMeanZero
      (B.scalar_one_or_vec_meanZero_of_vec_constant_or_meanZero
        hScalarConstantOrMeanZero)

noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_eigen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (B : ProjectionResolutionCompatibleOrthogonalBasisData (P := P) (Q := Q) θ)
    (hProjectMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f →
            finiteMeanZero (B.decomposition.project a f))
    (eigenvalue :
      letI : Fintype B.Index := B.index_fintype
      B.Index → Rat)
    (hEigen :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        compatibleSignedThreeProjectionAverageLinear θ (B.decomposition.vec a) =
          fun x => eigenvalue a * B.decomposition.vec a x) :
    ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ := by
  classical
  letI : Fintype B.Index := B.index_fintype
  exact
    B.toFineInvariantProjectionData hProjectMeanZero
      (B.decomposition.operator_preserves_vectorSubmodule_of_eigen
        (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
        eigenvalue hEigen)

noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProject :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f →
              finiteMeanZero (B.decomposition.project a f))
    (eigenvalue :
      letI : Fintype B.Index := B.index_fintype
      B.Index → Rat)
    (hEigen :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        compatibleSignedThreeProjectionAverageLinear
            (linearThreeRowParams p q d next) (B.decomposition.vec a) =
          fun x => eigenvalue a * B.decomposition.vec a x) :
    ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  exact
    B.toFineInvariantProjectionData_of_eigen
      (ProjectionResolutionCompatibleOrthogonalBasisData.project_mean_zero_of_linearThreeRow_scalarProject
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
        B hScalarProject)
      eigenvalue hEigen

noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarOneOrVecMeanZero_eigen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarOneOrMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          ((fun _ : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) => (1 : Rat)) ∈
              B.decomposition.vectorSubmodule a) ∨
            finiteMeanZero (B.decomposition.vec a))
    (eigenvalue :
      letI : Fintype B.Index := B.index_fintype
      B.Index → Rat)
    (hEigen :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        compatibleSignedThreeProjectionAverageLinear
            (linearThreeRowParams p q d next) (B.decomposition.vec a) =
          fun x => eigenvalue a * B.decomposition.vec a x) :
    ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  exact
    B.toFineInvariantProjectionData_of_linearThreeRow_scalarProject_eigen
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
      (B.scalar_project_mean_zero_of_one_or_vec_meanZero hScalarOneOrMeanZero)
      eigenvalue hEigen

noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_scalarConstantOrMeanZero_eigen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarConstantOrMeanZero :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          (∀ x y : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next),
              B.decomposition.vec a x = B.decomposition.vec a y) ∨
            finiteMeanZero (B.decomposition.vec a))
    (eigenvalue :
      letI : Fintype B.Index := B.index_fintype
      B.Index → Rat)
    (hEigen :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        compatibleSignedThreeProjectionAverageLinear
            (linearThreeRowParams p q d next) (B.decomposition.vec a) =
          fun x => eigenvalue a * B.decomposition.vec a x) :
    ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  exact
    B.toFineInvariantProjectionData_of_linearThreeRow_scalarOneOrVecMeanZero_eigen
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
      (B.scalar_one_or_vec_meanZero_of_vec_constant_or_meanZero
        hScalarConstantOrMeanZero)
      eigenvalue hEigen

noncomputable def
    ProjectionResolutionCompatibleOrthogonalBasisData.toFineInvariantProjectionData_of_linearThreeRow_projectOneIdOrZero_eigen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (B : ProjectionResolutionCompatibleOrthogonalBasisData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hProjectOne :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (B.label a) →
          B.decomposition.project a
              (fun _ : CompatibleSignedAllocationState P Q
                (linearThreeRowParams p q d next) => (1 : Rat)) =
            (fun _ : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) => (1 : Rat)) ∨
          B.decomposition.project a
              (fun _ : CompatibleSignedAllocationState P Q
                (linearThreeRowParams p q d next) => (1 : Rat)) =
            0)
    (eigenvalue :
      letI : Fintype B.Index := B.index_fintype
      B.Index → Rat)
    (hEigen :
      letI : Fintype B.Index := B.index_fintype
      ∀ a : B.Index,
        compatibleSignedThreeProjectionAverageLinear
            (linearThreeRowParams p q d next) (B.decomposition.vec a) =
          fun x => eigenvalue a * B.decomposition.vec a x) :
    ProjectionResolutionCompatibleFineInvariantProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) := by
  classical
  letI : Fintype B.Index := B.index_fintype
  exact
    B.toFineInvariantProjectionData_of_linearThreeRow_scalarOneOrVecMeanZero_eigen
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext
      (B.scalar_one_or_vec_meanZero_of_project_one_id_or_zero hProjectOne)
      eigenvalue hEigen

/-- If the fine invariant blocks are exactly the chosen harmonic-pair sectors
that appear in the decomposition, then the fine-block data supplies the full
chosen-sector projection-resolution core.  This is the bridge needed after constructing
the Johnson fine blocks: the remaining inputs are the genuine support facts
for those blocks, not commutation with the three-projection operator. -/
noncomputable def
    ProjectionResolutionCompatibleFineInvariantProjectionData.toChosenSectorFullProjectionCore
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (D : ProjectionResolutionCompatibleFineInvariantProjectionData (P := P) (Q := Q) θ)
    (hLabelInjective : Function.Injective D.label)
    (hSector_le_fine :
      ∀ a : D.Index,
        compatibleHarmonicPairSectorOfIndex θ (D.label a) ≤ D.fineSector a)
    (hProjectOrthogonal :
      ∀ a b : D.Index, a ≠ b →
        ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
          finiteInner (D.project a f) (D.project b g) = 0)
    (hSectorZero :
      ∀ idx : HarmonicPairSectorIndex P Q,
        (∀ a : D.Index, D.label a ≠ idx) →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            f ∈ compatibleHarmonicPairSectorOfIndex θ idx → f = 0) :
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore (P := P) (Q := Q) θ where
  Index := D.Index
  index_fintype := D.index_fintype
  label := D.label
  label_injective := hLabelInjective
  project := D.project
  decomposes := by
    intro f
    letI : Fintype D.Index := D.index_fintype
    exact D.decomposes f
  project_mem := by
    intro a f
    exact D.fineSector_le_label a (D.project_mem_fine a f)
  project_id_on_sector := by
    intro a f hf
    exact D.project_id_on_fine a f (hSector_le_fine a hf)
  project_zero_on_other := by
    intro a b hab f hf
    exact D.project_zero_on_other a b hab f (hSector_le_fine b hf)
  project_orthogonal := hProjectOrthogonal
  sector_zero_of_not_label := hSectorZero

/-- Real version of the finite-block projection-resolution package. -/
structure ProjectionResolutionCompatibleFineRealProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  Index : Type*
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  project :
    Index →
      (CompatibleSignedAllocationState P Q θ → ℝ) →ₗ[ℝ]
        (CompatibleSignedAllocationState P Q θ → ℝ)
  decomposes :
    ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
      (∑ a : Index, project a F) = F
  project_mean_zero :
    ∀ a : Index,
      ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
        finiteMeanZeroReal F → finiteMeanZeroReal (project a F)
  project_mem :
    ∀ a : Index,
      ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
        compatibleHarmonicPairRealSectorOfIndex θ (label a) (project a F)
  project_commutes :
    ∀ a : Index,
      ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
        project a
            (ratLinearMapRealExtension
              (compatibleSignedThreeProjectionAverageLinear θ) F) =
          ratLinearMapRealExtension
            (compatibleSignedThreeProjectionAverageLinear θ) (project a F)

noncomputable def projectionResolutionCompatibleFineRealProjectionData_of_rational
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (D : ProjectionResolutionCompatibleFineProjectionData (P := P) (Q := Q) θ) :
    ProjectionResolutionCompatibleFineRealProjectionData (P := P) (Q := Q) θ where
  Index := D.Index
  index_fintype := D.index_fintype
  label := D.label
  project a := ratLinearMapRealExtension (D.project a)
  decomposes := by
    intro F
    classical
    letI : Fintype D.Index := D.index_fintype
    let Ωθ := CompatibleSignedAllocationState P Q θ
    have hsumBasis :
        ∀ x : Ωθ,
          (∑ a : D.Index, D.project a (piSingleRat (Ω := Ωθ) x)) =
            piSingleRat (Ω := Ωθ) x := by
      intro x
      exact D.decomposes _
    change
      (∑ a : D.Index, ratLinearMapRealExtension (D.project a) F) = F
    funext y
    rw [Finset.sum_apply]
    calc
      (∑ a : D.Index,
        (ratLinearMapRealExtension (D.project a) F) y)
          =
        ∑ a : D.Index,
          ∑ x : Ωθ, (D.project a (piSingleRat (Ω := Ωθ) x) y : ℝ) * F x := by
            apply Finset.sum_congr rfl
            intro a _
            rfl
      _ =
        ∑ x : Ωθ,
          ∑ a : D.Index,
            (D.project a (piSingleRat (Ω := Ωθ) x) y : ℝ) * F x := by
            rw [Finset.sum_comm]
      _ =
        ∑ x : Ωθ,
          (∑ a : D.Index,
            (D.project a (piSingleRat (Ω := Ωθ) x) y : ℝ)) * F x := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_mul]
      _ =
        ∑ x : Ωθ, (piSingleRat (Ω := Ωθ) x y : ℝ) * F x := by
            apply Finset.sum_congr rfl
            intro x _
            have hx := congrFun (hsumBasis x) y
            rw [Finset.sum_apply] at hx
            have hxReal :
                (∑ a : D.Index,
                  (D.project a (piSingleRat (Ω := Ωθ) x) y : ℝ)) =
                (piSingleRat (Ω := Ωθ) x y : ℝ) := by
              exact_mod_cast hx
            rw [hxReal]
      _ = F y := by
            calc
              (∑ x : Ωθ, (piSingleRat (Ω := Ωθ) x y : ℝ) * F x)
                  =
                (piSingleRat (Ω := Ωθ) y y : ℝ) * F y := by
                  apply Finset.sum_eq_single y
                  · intro x _ hxy
                    have hyx : y ≠ x := fun h => hxy h.symm
                    simp [piSingleRat, hyx]
                  · intro hnot
                    exact (hnot (Finset.mem_univ y)).elim
              _ = F y := by simp [piSingleRat]
  project_mean_zero := by
    intro a F hF
    letI : Fintype D.Index := D.index_fintype
    exact
      ratLinearMapRealExtension_preserves_finiteMeanZeroReal_of_preserves_finiteMeanZero
        (Ω := CompatibleSignedAllocationState P Q θ)
        (D.project a) (D.project_mean_zero a) F hF
  project_mem := by
    intro a F
    classical
    letI : Fintype D.Index := D.index_fintype
    let Ωθ := CompatibleSignedAllocationState P Q θ
    let idx := D.label a
    let L :=
      compatibleActiveSectorCombinationLinear
        (P := P) (Q := Q) θ idx.2.2.1 idx.2.2.2
    let witness :
        (x : Ωθ) →
          ∃ coeff : ActiveSectorIndex θ idx.1 idx.2.1 → Rat,
            D.project a (piSingleRat (Ω := Ωθ) x) =
              L coeff :=
      fun x =>
        compatibleHarmonicPairSectorOfIndex_mem_active
          (P := P) (Q := Q) θ idx
          (D.project_mem a (piSingleRat (Ω := Ωθ) x))
    let basisCoeff :
        Ωθ → ActiveSectorIndex θ idx.1 idx.2.1 → Rat :=
      fun x => Classical.choose (witness x)
    have hbasis :
        ∀ x : Ωθ,
          D.project a (piSingleRat (Ω := Ωθ) x) = L (basisCoeff x) := by
      intro x
      exact Classical.choose_spec (witness x)
    refine
      ⟨∑ x : Ωθ,
          F x •
            ratFunctionToReal
              (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x),
        ?_⟩
    change
      ratLinearMapRealExtension (D.project a) F =
        ratLinearMapRealExtension L
          (∑ x : Ωθ,
            F x •
              ratFunctionToReal
                (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x))
    calc
      ratLinearMapRealExtension (D.project a) F =
          ∑ x : Ωθ,
            F x •
              ratFunctionToReal
                (Ω := Ωθ) (D.project a (piSingleRat (Ω := Ωθ) x)) := by
            exact ratLinearMapRealExtension_eq_sum_basis
              (D.project a) F
      _ =
          ∑ x : Ωθ,
            F x • ratFunctionToReal (Ω := Ωθ) (L (basisCoeff x)) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hbasis x]
      _ =
          ∑ x : Ωθ,
            F x •
              ratLinearMapRealExtension L
                (ratFunctionToReal
                  (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x)) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [← ratLinearMapRealExtension_cast L (basisCoeff x)]
      _ =
          ratLinearMapRealExtension L
            (∑ x : Ωθ,
              F x •
                ratFunctionToReal
                  (Ω := ActiveSectorIndex θ idx.1 idx.2.1) (basisCoeff x)) := by
            symm
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [map_smul]
  project_commutes := by
    intro a F
    letI : Fintype D.Index := D.index_fintype
    let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
    let Pa := D.project a
    have hMap : Pa.comp T = T.comp Pa := by
      apply LinearMap.ext
      intro f
      exact D.project_commutes a f
    calc
      ratLinearMapRealExtension Pa (ratLinearMapRealExtension T F)
          =
        ratLinearMapRealExtension (Pa.comp T) F := by
          exact
            (congrArg (fun A => A F)
              (ratLinearMapRealExtension_comp Pa T)).symm
      _ = ratLinearMapRealExtension (T.comp Pa) F := by
          rw [hMap]
      _ =
        ratLinearMapRealExtension T (ratLinearMapRealExtension Pa F) := by
          exact
            congrArg (fun A => A F)
              (ratLinearMapRealExtension_comp T Pa)


end SignedAllocationState

end KTV.Johnson
