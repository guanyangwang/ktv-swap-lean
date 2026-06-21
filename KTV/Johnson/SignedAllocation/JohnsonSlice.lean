import KTV.Johnson.SignedAllocation.JohnsonSlice.GapData

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

universe uSlice

/-- Canonical standard moving Johnson gap, obtained from the closed lifted
harmonic decomposition and the proved moving-walk eigenvalue formula. -/
noncomputable def canonicalSliceJohnsonMovingGapData :
    SliceJohnsonMovingGapData.{uSlice} :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.toGapData
    canonicalSliceJohnsonFullLiftedHarmonicCoherentOrthogonalData

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.degree_le_complement_all
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (a : G.Index F k) :
    G.degree F k a ≤ Fintype.card F - k := by
  classical
  letI : Fintype (G.Index F k) := G.index_fintype F k
  by_cases hk : k < Fintype.card F
  · exact G.degree_le_complement F k hk a
  · have hCardLe : Fintype.card F ≤ k := le_of_not_gt hk
    have hSub : Fintype.card F - k = 0 := Nat.sub_eq_zero_of_le hCardLe
    rw [hSub]
    by_contra hle
    have hpos : 0 < G.degree F k a := by omega
    have hMean :
        finiteMeanZero ((G.decomposition F k).vec a) :=
      finiteMeanZero_of_mem_liftedHarmonicSubmodule_of_pos
        (E := F) (ell := G.degree F k a) (a := k)
        hpos (G.vec_mem_lifted F k a)
    letI : Subsingleton (Slice F k) :=
      subsingleton_slice_of_card_le (E := F) (k := k) hCardLe
    have hzero : (G.decomposition F k).vec a = 0 :=
      finiteMeanZero_eq_zero_of_subsingleton
        (Ω := Slice F k) hMean
    exact (G.decomposition F k).vec_ne_zero a hzero

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.vec_meanZero_of_degree_pos
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (a : G.Index F k)
    (hpos : 0 < G.degree F k a) :
    letI : Fintype (G.Index F k) := G.index_fintype F k
    finiteMeanZero ((G.decomposition F k).vec a) := by
  classical
  letI : Fintype (G.Index F k) := G.index_fintype F k
  exact
    finiteMeanZero_of_mem_liftedHarmonicSubmodule_of_pos
      (E := F) (ell := G.degree F k a) (a := k)
      hpos (G.vec_mem_lifted F k a)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.vec_constant_of_degree_zero
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (a : G.Index F k)
    (hzero : G.degree F k a = 0) :
    letI : Fintype (G.Index F k) := G.index_fintype F k
    ∀ A B : Slice F k,
      (G.decomposition F k).vec a A =
        (G.decomposition F k).vec a B := by
  classical
  letI : Fintype (G.Index F k) := G.index_fintype F k
  exact
    liftedHarmonicSubmodule_zero_constant
      (E := F) (a := k)
      (by simpa [hzero] using G.vec_mem_lifted F k a)

/-- The product-slice orthogonal decomposition obtained by tensoring the two
full Johnson lifted-harmonic decompositions.  This is the fixed row-count
block used in the projection-resolution to row-space projection-resolution bridge. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat) := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  exact
    OrthogonalDecomposition.prod
      (Dα := G.decomposition P a)
      (Dβ := G.decomposition Q b)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_meanZero_of_left_degree_pos
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b)
    (hpos : 0 < G.degree P a idx.1) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    finiteMeanZero
      ((SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx) := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  change
    finiteMeanZero
      (fun z : Slice P a × Slice Q b =>
        (G.decomposition P a).vec idx.1 z.1 *
          (G.decomposition Q b).vec idx.2 z.2)
  exact
    finiteMeanZero_prod_left
      (β := Slice Q b)
      ((G.decomposition Q b).vec idx.2)
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.vec_meanZero_of_degree_pos
        (G := G) P a idx.1 hpos)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_meanZero_of_right_degree_pos
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b)
    (hpos : 0 < G.degree Q b idx.2) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    finiteMeanZero
      ((SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx) := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  change
    finiteMeanZero
      (fun z : Slice P a × Slice Q b =>
        (G.decomposition P a).vec idx.1 z.1 *
          (G.decomposition Q b).vec idx.2 z.2)
  exact
    finiteMeanZero_prod_right
      (α := Slice P a)
      ((G.decomposition P a).vec idx.1)
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.vec_meanZero_of_degree_pos
        (G := G) Q b idx.2 hpos)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_constant_of_degrees_zero
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b)
    (hleft : G.degree P a idx.1 = 0)
    (hright : G.degree Q b idx.2 = 0) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    ∀ z w : Slice P a × Slice Q b,
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx z =
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx w := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  have hPconst :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.vec_constant_of_degree_zero
      (G := G) P a idx.1 hleft
  have hQconst :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.vec_constant_of_degree_zero
      (G := G) Q b idx.2 hright
  intro z w
  change
    (G.decomposition P a).vec idx.1 z.1 *
        (G.decomposition Q b).vec idx.2 z.2 =
      (G.decomposition P a).vec idx.1 w.1 *
        (G.decomposition Q b).vec idx.2 w.2
  rw [hPconst z.1 w.1, hQconst z.2 w.2]

/-- A chosen single-factor harmonic witness for a lifted Johnson block.  This is
the coherent single-slice label used below to label product fine blocks: the
product witness is built from the two single-factor witnesses, rather than
chosen from the product tensor after the fact. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (idx : G.Index F k) :
    letI : Fintype (G.Index F k) := G.index_fintype F k
    { h : Harmonic F (G.degree F k idx) //
      (G.decomposition F k).vec idx = fun A : Slice F k => h.lift A.1 } := by
  classical
  letI : Fintype (G.Index F k) := G.index_fintype F k
  have hMem := G.vec_mem_lifted F k idx
  rw [mem_liftedHarmonicSubmodule] at hMem
  let h0 : Slice F (G.degree F k idx) → Rat := Classical.choose hMem
  have hh0 : h0 ∈ harmonicSubmodule F (G.degree F k idx) :=
    (Classical.choose_spec hMem).1
  have hLift :
      liftToSliceLinear (E := F) (G.degree F k idx) k h0 =
        (G.decomposition F k).vec idx :=
    (Classical.choose_spec hMem).2
  let h : Harmonic F (G.degree F k idx) :=
    { toFun := h0
      lowerShadow_zero := (mem_harmonicSubmodule (E := F)).mp hh0 }
  refine ⟨h, ?_⟩
  funext A
  have hA := congrFun hLift A
  change (G.decomposition F k).vec idx A = h.lift A.1
  rw [← hA]
  rfl

/-- On a supported slice, the chosen single-factor witness is the unique harmonic
with the same lift.  This is the injectivity bridge needed for coherent Johnson
labels across different slice levels. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness_eq_of_lift_eq
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (idx : G.Index F k)
    (hKCard : k ≤ Fintype.card F)
    (h : Harmonic F (G.degree F k idx))
    (hLift :
      letI : Fintype (G.Index F k) := G.index_fintype F k
      (G.decomposition F k).vec idx = fun A : Slice F k => h.lift A.1) :
    letI : Fintype (G.Index F k) := G.index_fintype F k
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
      G F k idx).1 = h := by
  classical
  letI : Fintype (G.Index F k) := G.index_fintype F k
  exact
    Harmonic.ext_of_lift_eq_on_supported
      (E := F)
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
        G F k idx).1
      h
      (G.degree_le_level F k idx)
      hKCard
      (G.degree_le_complement_all F k idx)
      (by
        calc
          (fun A : Slice F k =>
              (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
                G F k idx).1.lift A.1)
              = (G.decomposition F k).vec idx := by
                exact
                  (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
                    G F k idx).2.symm
          _ = (fun A : Slice F k => h.lift A.1) := hLift)

/-- For the coherent degree-block package, the witness recovered from the
assembled full Johnson decomposition is the original coherent harmonic label. -/
@[simp]
theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.harmonicWitness_toFullData_eq
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (F : Type uSlice) [Fintype F] [DecidableEq F] (k : Nat)
    (ell : Fin (k + 1))
    (a : C.SupportedBlockIndex F k ell) :
    let G := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C
    let idx : G.Index F k := ⟨ell, a⟩
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
      G F k idx).1 =
      C.harmonic F ell.1 a.1 := by
  classical
  let G := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C
  let idx : G.Index F k := ⟨ell, a⟩
  have hCardEq : C.card F = Fintype.card F := C.card_eq F
  have hKCard : k ≤ Fintype.card F := by
    simpa [hCardEq] using a.2.1
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness_eq_of_lift_eq
      (G := G) F k idx hKCard
      (C.harmonic F ell.1 a.1)
      (by
        rfl)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_has_harmonic_witness
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    ∃ h : Harmonic P (G.degree P a idx.1),
    ∃ g : Harmonic Q (G.degree Q b idx.2),
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx =
        fun z : Slice P a × Slice Q b => h.lift z.1.1 * g.lift z.2.1 := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  change
    ∃ h : Harmonic P (G.degree P a idx.1),
    ∃ g : Harmonic Q (G.degree Q b idx.2),
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx =
        fun z : Slice P a × Slice Q b => h.lift z.1.1 * g.lift z.2.1
  have hPmem := G.vec_mem_lifted P a idx.1
  have hQmem := G.vec_mem_lifted Q b idx.2
  rw [mem_liftedHarmonicSubmodule] at hPmem hQmem
  rcases hPmem with ⟨hP, hhP, hP_eq⟩
  rcases hQmem with ⟨hQ, hhQ, hQ_eq⟩
  let h : Harmonic P (G.degree P a idx.1) :=
    { toFun := hP
      lowerShadow_zero := (mem_harmonicSubmodule (E := P)).mp hhP }
  let g : Harmonic Q (G.degree Q b idx.2) :=
    { toFun := hQ
      lowerShadow_zero := (mem_harmonicSubmodule (E := Q)).mp hhQ }
  refine ⟨h, g, ?_⟩
  funext z
  rcases z with ⟨A, B⟩
  have hPA := congrFun hP_eq A
  have hQB := congrFun hQ_eq B
  change
    (G.decomposition P a).vec idx.1 A *
        (G.decomposition Q b).vec idx.2 B =
      h.lift A.1 * g.lift B.1
  rw [← hPA, ← hQB]
  rfl

/-- Chosen harmonic-pair witness for a product-slice fine block.  This packages
the existential statement above into a reusable label source for the
harmonic-sector fine-block construction. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicWitness
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    { hg :
        Harmonic P (G.degree P a idx.1) ×
          Harmonic Q (G.degree Q b idx.2) //
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx =
        fun z : Slice P a × Slice Q b => hg.1.lift z.1.1 * hg.2.lift z.2.1 } := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  change
    { hg :
        Harmonic P (G.degree P a idx.1) ×
          Harmonic Q (G.degree Q b idx.2) //
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx =
        fun z : Slice P a × Slice Q b => hg.1.lift z.1.1 * hg.2.lift z.2.1 }
  let h : Harmonic P (G.degree P a idx.1) :=
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
      G P a idx.1).1
  let g : Harmonic Q (G.degree Q b idx.2) :=
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
      G Q b idx.2).1
  refine ⟨(h, g), ?_⟩
  funext z
  rcases z with ⟨A, B⟩
  have hP :=
    congrFun
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
        G P a idx.1).2 A
  have hQ :=
    congrFun
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
        G Q b idx.2).2 B
  change
    (G.decomposition P a).vec idx.1 A *
        (G.decomposition Q b).vec idx.2 B =
      h.lift A.1 * g.lift B.1
  rw [hP, hQ]

@[simp]
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicWitness_left
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicWitness
      G P Q a b idx).1.1 =
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
        G P a idx.1).1 := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  rfl

@[simp]
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicWitness_right
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicWitness
      G P Q a b idx).1.2 =
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
        G Q b idx.2).1 := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  rfl

/-- The harmonic-pair sector label of a product-slice fine block.  Its first two
coordinates are exactly the Johnson degrees of the two slice factors. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    HarmonicPairSectorIndex P Q := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  exact
    ⟨G.degree P a idx.1, G.degree Q b idx.2,
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicWitness
        G P Q a b idx).1⟩

@[simp]
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_degree_left
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q a b idx).1 = G.degree P a idx.1 := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  rfl

@[simp]
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_degree_right
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q a b idx).2.1 = G.degree Q b idx.2 := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  rfl

@[simp]
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_harmonic_left
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q a b idx).2.2.1 =
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
        G P a idx.1).1 := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  rfl

@[simp]
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_harmonic_right
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q a b idx).2.2.2 =
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness
        G Q b idx.2).1 := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  rfl

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_harmonic_left_eq_of_lift_eq
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b)
    (haCard : a ≤ Fintype.card P)
    (h : Harmonic P (G.degree P a idx.1))
    (hLift :
      letI : Fintype (G.Index P a) := G.index_fintype P a
      (G.decomposition P a).vec idx.1 = fun A : Slice P a => h.lift A.1) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q a b idx).2.2.1 = h := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_harmonic_left]
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness_eq_of_lift_eq
      (G := G) P a idx.1 haCard h hLift

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_harmonic_right_eq_of_lift_eq
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b)
    (hbCard : b ≤ Fintype.card Q)
    (g : Harmonic Q (G.degree Q b idx.2))
    (gLift :
      letI : Fintype (G.Index Q b) := G.index_fintype Q b
      (G.decomposition Q b).vec idx.2 = fun B : Slice Q b => g.lift B.1) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q a b idx).2.2.2 = g := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_harmonic_right]
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.harmonicWitness_eq_of_lift_eq
      (G := G) Q b idx.2 hbCard g gLift

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_scalar_iff_degrees_zero
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    harmonicPairSectorIndexScalar
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q a b idx) ↔
      G.degree P a idx.1 = 0 ∧ G.degree Q b idx.2 = 0 := by
  classical
  constructor
  · intro h
    exact ⟨by simpa using h.1, by simpa using h.2⟩
  · intro h
    exact ⟨by simpa using h.1, by simpa using h.2⟩

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_nonScalar_iff_degree_pos
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    harmonicPairSectorIndexNonScalar
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q a b idx) ↔
      0 < G.degree P a idx.1 ∨ 0 < G.degree Q b idx.2 := by
  classical
  constructor
  · intro h
    rcases h with hleft | hright
    · have hleft' : G.degree P a idx.1 ≠ 0 := by
        simpa using hleft
      exact Or.inl (Nat.pos_of_ne_zero hleft')
    · have hright' : G.degree Q b idx.2 ≠ 0 := by
        simpa using hright
      exact Or.inr (Nat.pos_of_ne_zero hright')
  · intro h
    rcases h with hleft | hright
    · exact Or.inl (by simpa using (Nat.ne_of_gt hleft))
    · exact Or.inr (by simpa using (Nat.ne_of_gt hright))

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_meanZero_of_nonScalar_label
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b)
    (hNonScalar :
      harmonicPairSectorIndexNonScalar
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q a b idx)) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    finiteMeanZero
      ((SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx) := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  have hdeg :
      0 < G.degree P a idx.1 ∨ 0 < G.degree Q b idx.2 :=
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_nonScalar_iff_degree_pos
      (G := G) (P := P) (Q := Q) (a := a) (b := b) (idx := idx)).mp
      hNonScalar
  rcases hdeg with hleft | hright
  · exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_meanZero_of_left_degree_pos
        (G := G) (P := P) (Q := Q) (a := a) (b := b) idx hleft
  · exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_meanZero_of_right_degree_pos
        (G := G) (P := P) (Q := Q) (a := a) (b := b) idx hright

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.product_project_meanZero_of_nonScalar_label
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b)
    (hNonScalar :
      harmonicPairSectorIndexNonScalar
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q a b idx)) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    ∀ F : Slice P a × Slice Q b → Rat,
      finiteMeanZero F →
        finiteMeanZero
          ((SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
            G P Q a b).project idx F) := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  intro F hF
  exact
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
      G P Q a b).project_meanZero_of_vec_meanZero idx
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_meanZero_of_nonScalar_label
        (G := G) (P := P) (Q := Q) (a := a) (b := b)
        (idx := idx) hNonScalar)
      F hF

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_constant_of_scalar_label
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b)
    (hScalar :
      harmonicPairSectorIndexScalar
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q a b idx)) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    ∀ z w : Slice P a × Slice Q b,
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx z =
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q a b).vec idx w := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  have hzero :
      G.degree P a idx.1 = 0 ∧ G.degree Q b idx.2 = 0 :=
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_scalar_iff_degrees_zero
      (G := G) (P := P) (Q := Q) (a := a) (b := b) (idx := idx)).mp
      hScalar
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_constant_of_degrees_zero
      (G := G) (P := P) (Q := Q) (a := a) (b := b) idx
      hzero.1 hzero.2

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_eq_lift_of_productHarmonicPairSectorIndex
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (idx : G.Index P a × G.Index Q b) :
    letI : Fintype (G.Index P a) := G.index_fintype P a
    letI : Fintype (G.Index Q b) := G.index_fintype Q b
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
        G P Q a b).vec idx =
      fun z : Slice P a × Slice Q b =>
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q a b idx).2.2.1.lift z.1.1 *
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q a b idx).2.2.2.lift z.2.1 := by
  classical
  letI : Fintype (G.Index P a) := G.index_fintype P a
  letI : Fintype (G.Index Q b) := G.index_fintype Q b
  change
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
        G P Q a b).vec idx =
      fun z : Slice P a × Slice Q b =>
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q a b idx).2.2.1.lift z.1.1 *
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q a b idx).2.2.2.lift z.2.1
  simpa [SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex]
    using
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicWitness
        G P Q a b idx).2

/-- Pull a function on one row's fixed-count product slice back to the compatible
state space, vanishing off the row-count layer `rowBCount row = s`. -/
noncomputable def compatibleRowSliceLift
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (F : Slice P (θ.aSize row s) × Slice Q s → Rat) :
    CompatibleSignedAllocationState P Q θ → Rat := by
  classical
  exact fun x =>
    if hB : x.1.rowBCount row = s then
      F
        (⟨x.1.rowA row, by
            simpa [rowCompatible, hB] using x.2 row⟩,
        ⟨x.1.rowB row, by
            simpa [rowBCount] using hB⟩)
    else 0

theorem compatibleBlockGenerator_eq_compatibleRowSliceLift
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (row : Fin 3) (s : Nat) :
    compatibleBlockGenerator θ h g row s =
      compatibleRowSliceLift P Q θ row s
        (fun z : Slice P (θ.aSize row s) × Slice Q s =>
          h.lift z.1.1 * g.lift z.2.1) := by
  classical
  funext x
  by_cases hB : x.1.rowBCount row = s
  · have hBcard : (x.1.rowB row).card = s := by
      simpa [rowBCount] using hB
    simp [compatibleBlockGenerator, compatibleRowSliceLift, blockGenerator,
      rowBCount, hBcard]
  · have hBcard : (x.1.rowB row).card ≠ s := by
      intro hCard
      exact hB (by simpa [rowBCount] using hCard)
    simp [compatibleBlockGenerator, compatibleRowSliceLift, blockGenerator,
      rowBCount, hBcard]

/-- The row-key function whose pullback is `compatibleRowSliceLift`.  It is
zero away from the compatible fixed-count slice. -/
noncomputable def compatibleRowSliceKeyValue
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (F : Slice P (θ.aSize row s) × Slice Q s → Rat) :
    Finset P × Finset Q → Rat :=
  fun key =>
    if hB : key.2.card = s then
      if hA : key.1.card = θ.aSize row s then
        F (⟨key.1, hA⟩, ⟨key.2, hB⟩)
      else 0
    else 0

theorem compatibleRowSliceLift_eq_rowKeyValue
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (F : Slice P (θ.aSize row s) × Slice Q s → Rat) :
    compatibleRowSliceLift P Q θ row s F =
      fun x =>
        compatibleRowSliceKeyValue P Q θ row s F
          (compatibleRowSigmaKey (P := P) (Q := Q) θ row x) := by
  classical
  funext x
  by_cases hB : x.1.rowBCount row = s
  · have hBcard : (x.1.rowB row).card = s := by
      simpa [rowBCount] using hB
    have hAcard : (x.1.rowA row).card = θ.aSize row s := by
      have hCompat := x.2 row
      rw [rowCompatible] at hCompat
      rw [hB] at hCompat
      exact hCompat
    simp [compatibleRowSliceLift, compatibleRowSliceKeyValue,
      compatibleRowSigmaKey, rowSigmaKey, hB, hBcard, hAcard]
  · have hBcard : ¬ (x.1.rowB row).card = s := by
      intro h
      exact hB (by simpa [rowBCount] using h)
    simp [compatibleRowSliceLift, compatibleRowSliceKeyValue,
      compatibleRowSigmaKey, rowSigmaKey, hB, hBcard]

theorem compatibleRowSliceLift_inner_eq_fiberWeightedInner
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s t : Nat)
    (F : Slice P (θ.aSize row s) × Slice Q s → Rat)
    (H : Slice P (θ.aSize row t) × Slice Q t → Rat) :
    finiteInner
        (compatibleRowSliceLift P Q θ row s F)
        (compatibleRowSliceLift P Q θ row t H) =
      fiberWeightedInner
        (Ω := CompatibleSignedAllocationState P Q θ)
        (compatibleRowSigmaKey (P := P) (Q := Q) θ row)
        (compatibleRowSliceKeyValue P Q θ row s F)
        (compatibleRowSliceKeyValue P Q θ row t H) := by
  classical
  rw [compatibleRowSliceLift_eq_rowKeyValue
      (P := P) (Q := Q) θ row s F,
    compatibleRowSliceLift_eq_rowKeyValue
      (P := P) (Q := Q) θ row t H]
  exact
    finiteInner_pullback_eq_fiberWeightedInner
      (Ω := CompatibleSignedAllocationState P Q θ)
      (compatibleRowSigmaKey (P := P) (Q := Q) θ row)
      (compatibleRowSliceKeyValue P Q θ row s F)
      (compatibleRowSliceKeyValue P Q θ row t H)

theorem linearThreeRowParams_compatibleRowSliceLift_inner_eq_normalizer_mul
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3) (s : Nat)
    (F H : Slice P (linearA d row s) × Slice Q s → Rat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row) :
    finiteInner
        (compatibleRowSliceLift P Q (linearThreeRowParams p q d next) row s F)
        (compatibleRowSliceLift P Q (linearThreeRowParams p q d next) row s H) =
      (linearThreeRowParams p q d next).normalizer row s *
        finiteInner F H := by
  classical
  let θ := linearThreeRowParams p q d next
  let key := compatibleRowSigmaKey (P := P) (Q := Q) θ row
  let FV := compatibleRowSliceKeyValue P Q θ row s F
  let HV := compatibleRowSliceKeyValue P Q θ row s H
  rw [compatibleRowSliceLift_inner_eq_fiberWeightedInner
    (P := P) (Q := Q) (θ := θ) (row := row) (s := s) (t := s)
    (F := F) (H := H)]
  unfold fiberWeightedInner
  have hTerm :
      (∑ b : Finset P × Finset Q,
          ((fiberFinset key b).card : Rat) * FV b * HV b) =
        ∑ b : Finset P × Finset Q,
          if hb : b.1.card = linearA d row s ∧ b.2.card = s then
            θ.normalizer row s *
              (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
          else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases hB : b.2.card = s
    · by_cases hA : b.1.card = linearA d row s
      · have hFrozen : b.1.card = linearA d row b.2.card := by
          rw [hB]
          exact hA
        have hThetaA : linearA d row s = θ.aSize row s := by
          rfl
        have hATheta : b.1.card = θ.aSize row s := by
          rw [← hThetaA]
          exact hA
        have hCard :
            ((fiberFinset key b).card : Rat) = θ.normalizer row s := by
          simpa [θ, key, hB] using
            linearRowKeyFiber_card_eq_normalizer_next
              (P := P) (Q := Q) p q d next row b.1 b.2
              hp hCardP hCardQ hnext hFrozen
        have hPair : b.1.card = linearA d row s ∧ b.2.card = s :=
          ⟨hA, hB⟩
        have hFV :
            FV b = F (⟨b.1, hA⟩, ⟨b.2, hB⟩) := by
          simp [FV, compatibleRowSliceKeyValue, θ, hB, hATheta]
          congr
        have hHV :
            HV b = H (⟨b.1, hA⟩, ⟨b.2, hB⟩) := by
          simp [HV, compatibleRowSliceKeyValue, θ, hB, hATheta]
          congr
        calc
          ((fiberFinset key b).card : Rat) * FV b * HV b
              =
            θ.normalizer row s *
              F (⟨b.1, hA⟩, ⟨b.2, hB⟩) *
                H (⟨b.1, hA⟩, ⟨b.2, hB⟩) := by
              rw [hCard, hFV, hHV]
          _ =
            θ.normalizer row s *
              (F (⟨b.1, hA⟩, ⟨b.2, hB⟩) *
                H (⟨b.1, hA⟩, ⟨b.2, hB⟩)) := by
              ring
          _ =
            (if hb : b.1.card = linearA d row s ∧ b.2.card = s then
              θ.normalizer row s *
                (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                  H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
            else 0) := by
              simp [hPair]
      · have hPairFalse :
            ¬(b.1.card = linearA d row s ∧ b.2.card = s) := by
          intro hb
          exact hA hb.1
        have hANegTheta : ¬ b.1.card = θ.aSize row s := by
          intro h
          have hThetaA' : θ.aSize row s = linearA d row s := by
            rfl
          exact hA (by simpa [hThetaA'] using h)
        have hFV : FV b = 0 := by
          simp [FV, compatibleRowSliceKeyValue, θ, hB, hANegTheta]
        have hRhs :
            (if hb : b.1.card = linearA d row s ∧ b.2.card = s then
              θ.normalizer row s *
                (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                  H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
            else 0) = 0 := by
          simp [hPairFalse]
        calc
          ((fiberFinset key b).card : Rat) * FV b * HV b = 0 := by
            rw [hFV]
            ring
          _ =
            (if hb : b.1.card = linearA d row s ∧ b.2.card = s then
              θ.normalizer row s *
                (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                  H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
            else 0) := by
              rw [hRhs]
    · have hPairFalse :
          ¬(b.1.card = linearA d row s ∧ b.2.card = s) := by
        intro hb
        exact hB hb.2
      have hFV : FV b = 0 := by
        simp [FV, compatibleRowSliceKeyValue, θ, hB]
      have hRhs :
          (if hb : b.1.card = linearA d row s ∧ b.2.card = s then
            θ.normalizer row s *
              (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
          else 0) = 0 := by
        simp [hPairFalse]
      calc
        ((fiberFinset key b).card : Rat) * FV b * HV b = 0 := by
          rw [hFV]
          ring
        _ =
          (if hb : b.1.card = linearA d row s ∧ b.2.card = s then
            θ.normalizer row s *
              (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
                H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
          else 0) := by
            rw [hRhs]
  rw [hTerm]
  have hIndicator :=
    sum_finset_pair_card_indicator_eq_sum_sliceProduct
      (P := P) (Q := Q) (a := linearA d row s) (b := s)
      (T := fun z : Slice P (linearA d row s) × Slice Q s =>
        F z * H z)
  calc
    (∑ b : Finset P × Finset Q,
      if hb : b.1.card = linearA d row s ∧ b.2.card = s then
        θ.normalizer row s *
          (F (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩) *
            H (⟨b.1, hb.1⟩, ⟨b.2, hb.2⟩))
      else 0)
        =
      θ.normalizer row s *
        (∑ z : Slice P (linearA d row s) × Slice Q s, F z * H z) := by
        rw [← hIndicator]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b.1.card = linearA d row s ∧ b.2.card = s
        · simp [hb]
        · simp [hb]
    _ = θ.normalizer row s * finiteInner F H := by
        rfl

/-- Pull one product-slice fine vector back to the compatible state space along a
single row.  This is the concrete fine block sitting inside the row-space piece
for row `row` and minus count `s`. -/
noncomputable def SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s) :
    CompatibleSignedAllocationState P Q θ → Rat := by
  classical
  letI : Fintype (G.Index P (θ.aSize row s)) :=
    G.index_fintype P (θ.aSize row s)
  letI : Fintype (G.Index Q s) := G.index_fintype Q s
  exact fun x =>
    if hB : x.1.rowBCount row = s then
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q (θ.aSize row s) s).vec idx
        (⟨x.1.rowA row, by
            simpa [rowCompatible, hB] using x.2 row⟩,
          ⟨x.1.rowB row, by
            simpa [rowBCount] using hB⟩)
    else 0

noncomputable def compatibleRowSliceLiftLinear
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat) :
    (Slice P (θ.aSize row s) × Slice Q s → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat) where
  toFun F := compatibleRowSliceLift P Q θ row s F
  map_add' F H := by
    funext x
    by_cases hB : x.1.rowBCount row = s
    · simp [compatibleRowSliceLift, hB]
    · simp [compatibleRowSliceLift, hB]
  map_smul' c F := by
    funext x
    by_cases hB : x.1.rowBCount row = s
    · simp [compatibleRowSliceLift, hB, smul_eq_mul]
    · simp [compatibleRowSliceLift, hB, smul_eq_mul]

/-- Average an ambient compatible-state function over fibers with a prescribed
row key, restricted to one fixed row-count product slice. -/
noncomputable def compatibleRowSliceAverageLinear
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat) :
    (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (Slice P (θ.aSize row s) × Slice Q s → Rat) where
  toFun f := fun z =>
    finsetAverage
      (fiberFinset
        (compatibleRowSigmaKey (P := P) (Q := Q) θ row)
        (z.1.1, z.2.1)) f
  map_add' f g := by
    funext z
    unfold finsetAverage
    let S :=
      fiberFinset
        (compatibleRowSigmaKey (P := P) (Q := Q) θ row)
        (z.1.1, z.2.1)
    change (∑ y ∈ S, (f y + g y)) / (S.card : Rat) =
      (∑ y ∈ S, f y) / (S.card : Rat) +
        (∑ y ∈ S, g y) / (S.card : Rat)
    rw [Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    funext z
    unfold finsetAverage
    let S :=
      fiberFinset
        (compatibleRowSigmaKey (P := P) (Q := Q) θ row)
        (z.1.1, z.2.1)
    change (∑ y ∈ S, c * f y) / (S.card : Rat) =
      c * ((∑ y ∈ S, f y) / (S.card : Rat))
    rw [← Finset.mul_sum]
    ring

theorem compatibleRowSliceAverageLinear_lift_count_ne_eq_zero
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) {s t : Nat} (hst : s ≠ t)
    (F : Slice P (θ.aSize row t) × Slice Q t → Rat) :
    compatibleRowSliceAverageLinear P Q θ row s
        (compatibleRowSliceLift P Q θ row t F) = 0 := by
  classical
  funext z
  let fiber :=
    fiberFinset
      (compatibleRowSigmaKey (P := P) (Q := Q) θ row)
      (z.1.1, z.2.1)
  change
    finsetAverage fiber
        (compatibleRowSliceLift P Q θ row t F) = 0
  unfold finsetAverage
  have hSum :
      (∑ y ∈ fiber,
        compatibleRowSliceLift P Q θ row t F y) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    have hkey :
        compatibleRowSigmaKey (P := P) (Q := Q) θ row y =
          (z.1.1, z.2.1) :=
      (mem_fiberFinset
        (key := compatibleRowSigmaKey (P := P) (Q := Q) θ row)
        (b := (z.1.1, z.2.1)) (x := y)).mp hy
    have hBset : y.1.rowB row = z.2.1 := congrArg Prod.snd hkey
    have hB : y.1.rowBCount row = s := by
      unfold rowBCount
      rw [hBset, z.2.2]
    have ht : y.1.rowBCount row ≠ t := by
      intro hyb
      exact hst (by rw [← hB, hyb])
    simp [compatibleRowSliceLift, ht]
  rw [hSum]
  ring

theorem compatibleRowSliceAverageLinear_finiteCondExp_eq
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    compatibleRowSliceAverageLinear P Q θ row s
        (finiteCondExp
          (compatibleRowSigmaKey (P := P) (Q := Q) θ row) f) =
      compatibleRowSliceAverageLinear P Q θ row s f := by
  classical
  funext z
  let key :=
    compatibleRowSigmaKey (P := P) (Q := Q) θ row
  let fiber := fiberFinset key (z.1.1, z.2.1)
  by_cases hFiber : fiber.Nonempty
  · have hConst :
        ∀ y ∈ fiber,
          finiteCondExp key f y = finsetAverage fiber f := by
      intro y hy
      have hkey :
          key y = (z.1.1, z.2.1) :=
        (mem_fiberFinset (key := key) (b := (z.1.1, z.2.1)) (x := y)).mp hy
      simp [finiteCondExp, key, fiber, hkey]
    calc
      compatibleRowSliceAverageLinear P Q θ row s
          (finiteCondExp key f) z =
          finsetAverage fiber (finiteCondExp key f) := by
            rfl
      _ = finsetAverage fiber f :=
          finsetAverage_eq_of_constantOn hFiber hConst
  · have hEmpty : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFiber
    simp [compatibleRowSliceAverageLinear, finsetAverage, key, fiber, hEmpty]

theorem linearThreeRowParams_compatibleRowSliceAverageLinear_lift_eq_self
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3) (s : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (F : Slice P (linearA d row s) × Slice Q s → Rat) :
    compatibleRowSliceAverageLinear P Q
        (linearThreeRowParams p q d next) row s
        (compatibleRowSliceLift P Q
          (linearThreeRowParams p q d next) row s F) = F := by
  classical
  funext z
  let θ := linearThreeRowParams p q d next
  let fiber :=
    fiberFinset
      (compatibleRowSigmaKey (P := P) (Q := Q) θ row)
      (z.1.1, z.2.1)
  have hFrozen : z.1.1.card = linearA d row z.2.1.card := by
    rw [z.2.2]
    exact z.1.2
  have hFiberCard :
      ((fiber.card : Nat) : Rat) = θ.normalizer row s := by
    simpa [θ, fiber, z.2.2] using
      linearRowKeyFiber_card_eq_normalizer_next
        (P := P) (Q := Q) p q d next row z.1.1 z.2.1
        hp hCardP hCardQ hnext hFrozen
  have hsq : s ≤ q := by
    have hle : z.2.1.card ≤ Fintype.card Q :=
      Finset.card_le_univ z.2.1
    simpa [z.2.2, hCardQ] using hle
  have hNne : θ.normalizer row s ≠ 0 := by
    simpa [θ] using
      linearThreeRowParams_normalizer_ne_zero_of_source_count_le
        (p := p) (q := q) (d := d) (next := next)
        (i := row) (s := s) hp hnext hsq
  have hFiberNonempty : fiber.Nonempty := by
    have hCardNatNe : fiber.card ≠ 0 := by
      intro hzero
      apply hNne
      rw [← hFiberCard]
      simp [hzero]
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero hCardNatNe)
  change
    finsetAverage fiber
        (compatibleRowSliceLift P Q θ row s F) = F z
  refine finsetAverage_eq_of_constantOn hFiberNonempty ?_
  intro y hy
  have hkey :
      compatibleRowSigmaKey (P := P) (Q := Q) θ row y =
        (z.1.1, z.2.1) :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey (P := P) (Q := Q) θ row)
      (b := (z.1.1, z.2.1)) (x := y)).mp hy
  have hAset : y.1.rowA row = z.1.1 := congrArg Prod.fst hkey
  have hBset : y.1.rowB row = z.2.1 := congrArg Prod.snd hkey
  have hB : y.1.rowBCount row = s := by
    unfold rowBCount
    rw [hBset, z.2.2]
  have hz :
      (⟨y.1.rowA row, by
          simpa [θ, rowCompatible, hB] using y.2 row⟩,
        ⟨y.1.rowB row, by
          simpa [rowBCount] using hB⟩) = z := by
    apply Prod.ext
    · exact Subtype.ext hAset
    · exact Subtype.ext hBset
  simpa [θ, compatibleRowSliceLift, hB] using congrArg F hz

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_sliceLift
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s) :
    letI : Fintype (G.Index P (θ.aSize row s)) :=
      G.index_fintype P (θ.aSize row s)
    letI : Fintype (G.Index Q s) := G.index_fintype Q s
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx =
      compatibleRowSliceLift P Q θ row s
        ((SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q (θ.aSize row s) s).vec idx) := by
  classical
  letI : Fintype (G.Index P (θ.aSize row s)) :=
    G.index_fintype P (θ.aSize row s)
  letI : Fintype (G.Index Q s) := G.index_fintype Q s
  rfl

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_zero_of_count_ne
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s)
    (x : CompatibleSignedAllocationState P Q θ)
    (hx : x.1.rowBCount row ≠ s) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx x = 0 := by
  classical
  simp [SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
    hx]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_of_same_count_of_scalar_label
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s)
    (hScalar :
      harmonicPairSectorIndexScalar
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q (θ.aSize row s) s idx))
    (x y : CompatibleSignedAllocationState P Q θ)
    (hx : x.1.rowBCount row = s)
    (hy : y.1.rowBCount row = s) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx x =
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx y := by
  classical
  letI : Fintype (G.Index P (θ.aSize row s)) :=
    G.index_fintype P (θ.aSize row s)
  letI : Fintype (G.Index Q s) := G.index_fintype Q s
  let D :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
      G P Q (θ.aSize row s) s
  let zx : Slice P (θ.aSize row s) × Slice Q s :=
    (⟨x.1.rowA row, by
        simpa [rowCompatible, hx] using x.2 row⟩,
      ⟨x.1.rowB row, by
        simpa [rowBCount] using hx⟩)
  let zy : Slice P (θ.aSize row s) × Slice Q s :=
    (⟨y.1.rowA row, by
        simpa [rowCompatible, hy] using y.2 row⟩,
      ⟨y.1.rowB row, by
        simpa [rowBCount] using hy⟩)
  have hConst :
      D.vec idx zx = D.vec idx zy := by
    exact
      SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_constant_of_scalar_label
        (G := G) (P := P) (Q := Q) (a := θ.aSize row s) (b := s)
        idx hScalar zx zy
  simpa [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
    D, zx, zy, hx, hy] using hConst

theorem compatibleRowSliceLift_mul_eq_zero_of_count_ne
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) {s t : Nat} (hst : s ≠ t)
    (F : Slice P (θ.aSize row s) × Slice Q s → Rat)
    (H : Slice P (θ.aSize row t) × Slice Q t → Rat)
    (x : CompatibleSignedAllocationState P Q θ) :
    compatibleRowSliceLift P Q θ row s F x *
      compatibleRowSliceLift P Q θ row t H x = 0 := by
  classical
  by_cases hs : x.1.rowBCount row = s
  · simp [compatibleRowSliceLift, hs, hst]
  · simp [compatibleRowSliceLift, hs]

theorem compatibleRowSliceLift_inner_eq_zero_of_count_ne
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) {s t : Nat} (hst : s ≠ t)
    (F : Slice P (θ.aSize row s) × Slice Q s → Rat)
    (H : Slice P (θ.aSize row t) × Slice Q t → Rat) :
    finiteInner
        (compatibleRowSliceLift P Q θ row s F)
        (compatibleRowSliceLift P Q θ row t H) = 0 := by
  classical
  unfold finiteInner
  apply Finset.sum_eq_zero
  intro x _
  exact compatibleRowSliceLift_mul_eq_zero_of_count_ne
    (P := P) (Q := Q) θ row hst F H x

theorem SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_same_row_active_degree_ne_linearThreeRowParams
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell ell' m m' : Nat}
    (h : Harmonic P ell) (h' : Harmonic P ell')
    (g : Harmonic Q m) (g' : Harmonic Q m')
    (row : Fin 3) (s t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (hActive :
      s ∈ (linearThreeRowParams p q d next).activeCounts ell m row)
    (hActive' :
      t ∈ (linearThreeRowParams p q d next).activeCounts ell' m' row)
    (hdeg : (ell, m) ≠ (ell', m')) :
    finiteInner
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h g row s)
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h' g' row t) = 0 := by
  classical
  let θ := linearThreeRowParams p q d next
  rw [
    compatibleBlockGenerator_eq_compatibleRowSliceLift
      (P := P) (Q := Q) θ h g row s,
    compatibleBlockGenerator_eq_compatibleRowSliceLift
      (P := P) (Q := Q) θ h' g' row t]
  by_cases hst : s = t
  · subst t
    change
      finiteInner
          (compatibleRowSliceLift P Q θ row s
            (fun z : Slice P (linearA d row s) × Slice Q s =>
              h.lift z.1.1 * g.lift z.2.1))
          (compatibleRowSliceLift P Q θ row s
            (fun z : Slice P (linearA d row s) × Slice Q s =>
              h'.lift z.1.1 * g'.lift z.2.1)) = 0
    rw [
      linearThreeRowParams_compatibleRowSliceLift_inner_eq_normalizer_mul
        (P := P) (Q := Q) p q d next row s
        (F := fun z : Slice P (linearA d row s) × Slice Q s =>
          h.lift z.1.1 * g.lift z.2.1)
        (H := fun z : Slice P (linearA d row s) × Slice Q s =>
          h'.lift z.1.1 * g'.lift z.2.1)
        hp hCardP hCardQ hnext]
    have hEllTheta :
        ell ≤ θ.aSize row s :=
      SectorParams.active_ell_le_aSize_of_mem_activeCounts
        (θ := θ) (ell := ell) (m := m) (i := row) (s := s) hActive
    have hEll : ell ≤ linearA d row s := by
      simpa [θ, linearThreeRowParams] using hEllTheta
    have hEllTheta' :
        ell' ≤ θ.aSize row s :=
      SectorParams.active_ell_le_aSize_of_mem_activeCounts
        (θ := θ) (ell := ell') (m := m') (i := row) (s := s) hActive'
    have hEll' : ell' ≤ linearA d row s := by
      simpa [θ, linearThreeRowParams] using hEllTheta'
    have hM : m ≤ s :=
      SectorParams.active_m_le_count_of_mem_activeCounts
        (θ := θ) (ell := ell) (m := m) (i := row) (s := s) hActive
    have hM' : m' ≤ s :=
      SectorParams.active_m_le_count_of_mem_activeCounts
        (θ := θ) (ell := ell') (m := m') (i := row) (s := s) hActive'
    have hProd :
        finiteInner
            (fun z : Slice P (linearA d row s) × Slice Q s =>
              h.lift z.1.1 * g.lift z.2.1)
            (fun z : Slice P (linearA d row s) × Slice Q s =>
              h'.lift z.1.1 * g'.lift z.2.1) = 0 :=
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.finiteInner_product_lift_eq_zero_of_degree_ne
        (B := B) P Q h h' g g' hEll hEll' hM hM' hdeg
    rw [hProd, mul_zero]
  · exact
      compatibleRowSliceLift_inner_eq_zero_of_count_ne
        (P := P) (Q := Q) θ row hst
        (fun z : Slice P (θ.aSize row s) × Slice Q s =>
          h.lift z.1.1 * g.lift z.2.1)
        (fun z : Slice P (θ.aSize row t) × Slice Q t =>
          h'.lift z.1.1 * g'.lift z.2.1)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mul_eq_zero_of_count_ne
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) {s t : Nat} (hst : s ≠ t)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s)
    (idx' : G.Index P (θ.aSize row t) × G.Index Q t)
    (x : CompatibleSignedAllocationState P Q θ) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx x *
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row t idx' x = 0 := by
  classical
  by_cases hs : x.1.rowBCount row = s
  · simp [SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
      hs, hst]
  · simp [SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
      hs]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_count_ne
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) {s t : Nat} (hst : s ≠ t)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s)
    (idx' : G.Index P (θ.aSize row t) × G.Index Q t) :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q θ row s idx)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q θ row t idx') = 0 := by
  classical
  unfold finiteInner
  apply Finset.sum_eq_zero
  intro x _
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mul_eq_zero_of_count_ne
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) hst
      idx idx' x

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_same_count_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3) (s : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (idx idx' : G.Index P (linearA d row s) × G.Index Q s)
    (hidx : idx ≠ idx') :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row s idx)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row s idx') = 0 := by
  classical
  letI : Fintype (G.Index P (linearA d row s)) :=
    G.index_fintype P (linearA d row s)
  letI : Fintype (G.Index Q s) := G.index_fintype Q s
  let D :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
      G P Q (linearA d row s) s
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_sliceLift
      (G := G) (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next) (row := row) (s := s)
      (idx := idx),
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_sliceLift
      (G := G) (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next) (row := row) (s := s)
      (idx := idx')]
  change
    finiteInner
        (compatibleRowSliceLift P Q (linearThreeRowParams p q d next) row s
          (D.vec idx))
        (compatibleRowSliceLift P Q (linearThreeRowParams p q d next) row s
          (D.vec idx')) = 0
  rw [
    linearThreeRowParams_compatibleRowSliceLift_inner_eq_normalizer_mul
      (P := P) (Q := Q) p q d next row s
      (F := D.vec idx) (H := D.vec idx')
      hp hCardP hCardQ hnext]
  rw [D.vec_orthogonal idx idx' hidx, mul_zero]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_sigma_ne_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (row : Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : next row ∈ remainingRows row)
    (a b : Sigma fun s : Fin (Fintype.card Q + 1) =>
      G.Index P (linearA d row s.1) × G.Index Q s.1)
    (hab : a ≠ b) :
    finiteInner
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row a.1.1 a.2)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
          G P Q (linearThreeRowParams p q d next) row b.1.1 b.2) = 0 := by
  classical
  cases a with
  | mk sa ia =>
    cases b with
    | mk sb ib =>
      by_cases hs : sa = sb
      · subst sb
        have hidx : ia ≠ ib := by
          intro hib
          apply hab
          subst ib
          rfl
        exact
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_same_count_ne_linearThreeRowParams
            (G := G) (P := P) (Q := Q)
            p q d next row sa.1 hp hCardP hCardQ hnext ia ib hidx
      · have hst : sa.1 ≠ sb.1 := by
          intro hval
          exact hs (Fin.ext hval)
        exact
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_inner_eq_zero_of_count_ne
            (G := G) (P := P) (Q := Q)
            (θ := linearThreeRowParams p q d next) (row := row)
            (s := sa.1) (t := sb.1) hst ia ib

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSliceLift_productExpansion
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (F : Slice P (θ.aSize row s) × Slice Q s → Rat) :
    letI : Fintype (G.Index P (θ.aSize row s)) :=
      G.index_fintype P (θ.aSize row s)
    letI : Fintype (G.Index Q s) := G.index_fintype Q s
    compatibleRowSliceLift P Q θ row s F =
      ∑ idx : G.Index P (θ.aSize row s) × G.Index Q s,
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
          G P Q (θ.aSize row s) s).coeff F idx •
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
            G P Q θ row s idx := by
  classical
  letI : Fintype (G.Index P (θ.aSize row s)) :=
    G.index_fintype P (θ.aSize row s)
  letI : Fintype (G.Index Q s) := G.index_fintype Q s
  let D :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productDecomposition
      G P Q (θ.aSize row s) s
  funext x
  by_cases hB : x.1.rowBCount row = s
  · let z : Slice P (θ.aSize row s) × Slice Q s :=
      (⟨x.1.rowA row, by
          simpa [rowCompatible, hB] using x.2 row⟩,
        ⟨x.1.rowB row, by
          simpa [rowBCount] using hB⟩)
    calc
      compatibleRowSliceLift P Q θ row s F x = F z := by
        simp [compatibleRowSliceLift, hB, z]
      _ = (∑ idx : G.Index P (θ.aSize row s) × G.Index Q s,
            D.coeff F idx • D.vec idx) z := by
        exact (congrFun (D.expansion F) z).symm
      _ =
          (∑ idx : G.Index P (θ.aSize row s) × G.Index Q s,
            D.coeff F idx •
              SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
                G P Q θ row s idx) x := by
        simp [D, z,
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
          hB]
  · simp [compatibleRowSliceLift,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
      hB]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_compatibleBlockGenerator
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx =
      compatibleBlockGenerator θ
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q (θ.aSize row s) s idx).2.2.1
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q (θ.aSize row s) s idx).2.2.2
        row s := by
  classical
  letI : Fintype (G.Index P (θ.aSize row s)) :=
    G.index_fintype P (θ.aSize row s)
  letI : Fintype (G.Index Q s) := G.index_fintype Q s
  funext x
  by_cases hB : x.1.rowBCount row = s
  · have hBcard : (x.1.rowB row).card = s := by
      simpa [rowBCount] using hB
    have hVec :=
      congrFun
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.product_vec_eq_lift_of_productHarmonicPairSectorIndex
          G P Q (θ.aSize row s) s idx)
        (⟨x.1.rowA row, by
            simpa [rowCompatible, hB] using x.2 row⟩,
          ⟨x.1.rowB row, by
            simpa [rowBCount] using hB⟩)
    simpa [SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
      compatibleBlockGenerator, blockGenerator, rowBCount, hB, hBcard] using hVec
  · have hBcard : ¬ (x.1.rowB row).card = s := by
      intro hc
      exact hB (by simpa [rowBCount] using hc)
    simp [SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector,
      compatibleBlockGenerator, blockGenerator, rowBCount, hBcard]

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (θ : SectorParams)
    (row : Fin 3) (s : Nat)
    (idx : G.Index P (θ.aSize row s) × G.Index Q s)
    (hActive :
      s ∈ θ.activeCounts
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q (θ.aSize row s) s idx).1
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q (θ.aSize row s) s idx).2.1 row) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx ∈
      compatibleHarmonicPairSectorOfIndex θ
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q (θ.aSize row s) s idx) := by
  classical
  letI : Fintype (G.Index P (θ.aSize row s)) :=
    G.index_fintype P (θ.aSize row s)
  letI : Fintype (G.Index Q s) := G.index_fintype Q s
  let label :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q (θ.aSize row s) s idx
  change
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q θ row s idx ∈
      compatibleHarmonicPairSectorSubmodule θ label.2.2.1 label.2.2.2
  rw [
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_eq_compatibleBlockGenerator
      (G := G) (P := P) (Q := Q) (θ := θ) (row := row) (s := s)
      (idx := idx)]
  exact compatibleBlockGenerator_mem_harmonicPairSectorSubmodule
    (P := P) (Q := Q) θ label.2.2.1 label.2.2.2 hActive

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_mem_activeCounts_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (row : Fin 3) (s : Nat) (hsq : s ≤ q)
    (idx : G.Index P (linearA d row s) × G.Index Q s) :
    s ∈ (linearThreeRowParams p q d next).activeCounts
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
        G P Q (linearA d row s) s idx).1
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
        G P Q (linearA d row s) s idx).2.1 row := by
  classical
  let label :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
      G P Q (linearA d row s) s idx
  rw [linearThreeRowParams_active_iff_manuscript]
  refine ⟨?_, hsq, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    fin_cases row
    · simp [linearA, fin3Total]
      omega
    · simp [linearA, fin3Total]
      omega
    · simp [linearA, fin3Total]
      omega
  · change label.1 ≤ linearA d row s
    simpa [label] using
      G.degree_le_level P (linearA d row s) idx.1
  · change label.1 ≤ p - linearA d row s
    have hcomp :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.degree_le_complement_all
        (G := G) P (linearA d row s) idx.1
    simpa [label, hCardP] using hcomp
  · change label.2.1 ≤ s
    simpa [label] using G.degree_le_level Q s idx.2
  · change label.2.1 ≤ q - s
    have hcomp :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.degree_le_complement_all
        (G := G) Q s idx.2
    simpa [label, hCardQ] using hcomp

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (row : Fin 3) (s : Nat) (hsq : s ≤ q)
    (idx : G.Index P ((linearThreeRowParams p q d next).aSize row s) ×
      G.Index Q s) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q (linearThreeRowParams p q d next) row s idx ∈
      compatibleHarmonicPairSectorOfIndex (linearThreeRowParams p q d next)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q ((linearThreeRowParams p q d next).aSize row s) s idx) := by
  classical
  simpa [linearThreeRowParams] using
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex
      (G := G) (P := P) (Q := Q)
      (θ := linearThreeRowParams p q d next) (row := row) (s := s)
      (idx := idx)
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex_mem_activeCounts_linearThreeRowParams
        (G := G) (P := P) (Q := Q)
        p q d next hp hCardP hCardQ row s hsq idx)

theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams_fin
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (row : Fin 3) (s : Fin (Fintype.card Q + 1))
    (idx : G.Index P ((linearThreeRowParams p q d next).aSize row s.1) ×
      G.Index Q s.1) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector
        G P Q (linearThreeRowParams p q d next) row s.1 idx ∈
      compatibleHarmonicPairSectorOfIndex (linearThreeRowParams p q d next)
        (SliceJohnsonFullLiftedHarmonicOrthogonalData.productHarmonicPairSectorIndex
          G P Q ((linearThreeRowParams p q d next).aSize row s.1) s.1 idx) := by
  have hsqCard : s.1 ≤ Fintype.card Q := Nat.lt_succ_iff.mp s.2
  have hsq : s.1 ≤ q := by
    simpa [hCardQ] using hsqCard
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowProductFineVector_mem_harmonicPairSectorOfIndex_linearThreeRowParams
      (G := G) (P := P) (Q := Q)
      p q d next hp hCardP hCardQ row s.1 hsq idx

/-- The exact projection-resolution package used by the final linear three-row closure.
The projection fields are the chosen finite harmonic-pair direct-sum data on the
three-row model; the Johnson field is the slice harmonic orthogonal decomposition
from which the moving-slice spectral input is derived above. -/
structure ProjectionResolutionLinearThreeRowFinalData
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) where
  core : ProjectionResolutionCompatibleChosenSectorProjectionCore.{uPStd, uQStd, uIdx}
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
  scalar_project_mean_zero :
    ∀ a : core.Index,
      harmonicPairSectorIndexScalar (P := P) (Q := Q) (core.label a) →
        ∀ f : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) → Rat,
          finiteMeanZero f → finiteMeanZero (core.project a f)
  johnson :
    SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}

noncomputable def ProjectionResolutionLinearThreeRowFinalData.ofCompatibleProjectionData
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (PR : ProjectionResolutionCompatibleProjectionData
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (J71 : SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowFinalData (P := P) (Q := Q) p q d next where
  core :=
    ProjectionResolutionCompatibleProjectionData.toChosenSectorProjectionCore
      (P := P) (Q := Q) PR
  scalar_project_mean_zero := by
    intro a _hScalar f hf
    exact PR.project_mean_zero a.1 f hf
  johnson := J71

noncomputable def ProjectionResolutionLinearThreeRowFinalData.ofFullProjectionCoreFullJohnson
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (M : ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples
      (P := P) (Q := Q)
      (ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toCore
        (P := P) (Q := Q) D))
    (J71 : SliceJohnsonFullLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowFinalData (P := P) (Q := Q) p q d next where
  core :=
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toCore
      (P := P) (Q := Q) D
  scalar_project_mean_zero := by
    intro a hScalar f hf
    exact M.scalar_project_mean_zero a hScalar f hf
  johnson :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.toMeanZeroData J71

noncomputable def ProjectionResolutionLinearThreeRowFinalData.ofFullProjectionCoreScalarProjectFullJohnson
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProject :
      ∀ a : D.Index,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (D.label a) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f → finiteMeanZero (D.project a f))
    (J71 : SliceJohnsonFullLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowFinalData (P := P) (Q := Q) p q d next where
  core :=
    ProjectionResolutionCompatibleChosenSectorFullProjectionCore.toCore
      (P := P) (Q := Q) D
  scalar_project_mean_zero := by
    intro a hScalar f hf
    exact hScalarProject a hScalar f hf
  johnson :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.toMeanZeroData J71

noncomputable def ProjectionResolutionLinearThreeRowFinalData.ofFullProjectionCoreConstantOrZeroFullJohnson
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hConst : D.scalarConstantOrZero)
    (J71 : SliceJohnsonFullLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowFinalData (P := P) (Q := Q) p q d next :=
  ProjectionResolutionLinearThreeRowFinalData.ofFullProjectionCoreScalarProjectFullJohnson
    (P := P) (Q := Q) p q d next D
    (D.scalar_project_mean_zero_of_constantOrZero hConst)
    J71

noncomputable def ProjectionResolutionLinearThreeRowFinalData.ofFullProjectionCoreAutoScalarFullJohnson
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (D : ProjectionResolutionCompatibleChosenSectorFullProjectionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (J71 : SliceJohnsonFullLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowFinalData (P := P) (Q := Q) p q d next :=
  ProjectionResolutionLinearThreeRowFinalData.ofFullProjectionCoreConstantOrZeroFullJohnson
    (P := P) (Q := Q) p q d next D
    (D.scalarConstantOrZero_of_linearThreeRowParams
      (P := P) (Q := Q) p q d next hCardP hCardQ)
    J71

noncomputable def ProjectionResolutionLinearThreeRowFinalData.meanZeroPrinciples
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionLinearThreeRowFinalData
      (P := P) (Q := Q) p q d next) :
    ProjectionResolutionCompatibleChosenSectorMeanZeroPrinciples
      (P := P) (Q := Q) PR.core :=
  linearThreeRowParams_chosenSectorMeanZeroPrinciples_of_scalarProject
    (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext PR.core PR.scalar_project_mean_zero

noncomputable def ProjectionResolutionLinearThreeRowFinalData.rowSpaceProjectionResolution
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionLinearThreeRowFinalData
      (P := P) (Q := Q) p q d next) :
    RowSpaceChosenSectorProjectionResolutionCore
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  ProjectionResolutionCompatibleChosenSectorProjectionCore.toRowSpaceProjectionResolution
    (P := P) (Q := Q) PR.core
    (ProjectionResolutionLinearThreeRowFinalData.meanZeroPrinciples
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext PR)

/-- Manuscript-facing final projection-resolution package.  It records only the
row-space chosen-sector decomposition used by the final three-row spectral
argument, together with the Johnson moving-slice decomposition.  This avoids
the stronger ambient `sector_zero_of_not_label` requirement in the full-core
interface. -/
structure ProjectionResolutionLinearThreeRowRowSpaceFinalData
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) where
  rowSpace :
    RowSpaceChosenSectorProjectionResolutionCore.{uPStd, uQStd, uIdx}
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
  johnson :
    SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}

/-- Lower-level projection-resolution package.  It records exactly the
row-space fine-sector resolution used by the final harmonic-sector spectral reduction:
the projections only decompose the compatible row space and commute with the
three-projection operator there.  This is weaker than the chosen-sector projection-resolution package
because it does not require injective sector labels, identity on
whole harmonic-pair sectors, or zero-on-other chosen sectors. -/
structure ProjectionResolutionLinearThreeRowRowSpaceFineResolutionData
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) where
  Index : Type uIdx
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  rowResolution :
    letI : Fintype Index := index_fintype
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι := Index)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
  sector_le :
    letI : Fintype Index := index_fintype
    ∀ a : Index,
      rowResolution.sector a ≤
        compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (linearThreeRowParams p q d next) (label a)
  project_mean_zero :
    letI : Fintype Index := index_fintype
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        finiteMeanZero f → finiteMeanZero (rowResolution.project a f)
  johnson :
    SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}

/-- Row-space fine-invariant projection-resolution package.  This is one step closer to the
representation-theoretic construction: instead of requiring commutation of each
projector with the three-projection operator, it asks for the structural
invariance statement that the operator preserves each fine sector. -/
structure ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3) where
  Index : Type uIdx
  index_fintype : Fintype Index
  label : Index → HarmonicPairSectorIndex P Q
  invariantResolution :
    letI : Fintype Index := index_fintype
    FineSectorRowSpaceInvariantProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι := Index)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
  sector_le :
    letI : Fintype Index := index_fintype
    ∀ a : Index,
      invariantResolution.sector a ≤
        compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (linearThreeRowParams p q d next) (label a)
  project_mean_zero :
    letI : Fintype Index := index_fintype
    ∀ a : Index,
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        finiteMeanZero f → finiteMeanZero (invariantResolution.project a f)
  johnson :
    SliceJohnsonLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}

noncomputable def
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData.toFineResolutionData
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (PR : ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next) :
    ProjectionResolutionLinearThreeRowRowSpaceFineResolutionData
      (P := P) (Q := Q) p q d next := by
  classical
  letI : Fintype PR.Index := PR.index_fintype
  exact
    { Index := PR.Index
      index_fintype := PR.index_fintype
      label := PR.label
      rowResolution :=
        FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution
          (Ω := CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next))
          (ι := PR.Index)
          PR.invariantResolution
      sector_le := PR.sector_le
      project_mean_zero := PR.project_mean_zero
      johnson := PR.johnson }

noncomputable def ProjectionResolutionLinearThreeRowRowSpaceFinalData.ofFullJohnson
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (RPR : RowSpaceChosenSectorProjectionResolutionCore.{uPStd, uQStd, uIdx}
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (J71 : SliceJohnsonFullLiftedHarmonicOrthogonalData.{max uPStd uQStd, uJohnsonIdx}) :
    ProjectionResolutionLinearThreeRowRowSpaceFinalData (P := P) (Q := Q) p q d next where
  rowSpace := RPR
  johnson :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.toMeanZeroData J71

noncomputable def ProjectionResolutionLinearThreeRowRowSpaceFinalData.ofFinalData
    {P : Type uPStd} {Q : Type uQStd}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (PR : ProjectionResolutionLinearThreeRowFinalData
      (P := P) (Q := Q) p q d next) :
    ProjectionResolutionLinearThreeRowRowSpaceFinalData (P := P) (Q := Q) p q d next where
  rowSpace :=
    ProjectionResolutionLinearThreeRowFinalData.rowSpaceProjectionResolution
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext PR
  johnson := PR.johnson

noncomputable def SliceJohnsonMovingSpectralData.toGapData
    (G : SliceJohnsonMovingSpectralData.{uSlice}) :
    SliceJohnsonMovingGapData.{uSlice} :=
  SliceJohnsonMovingRayleighData.toGapData
    (SliceJohnsonMovingSpectralData.toRayleighData G)

noncomputable def sliceJohnsonMovingGapData_toActiveMovingGapData
    (E : Type uSlice) [Fintype E] [DecidableEq E]
    (G : SliceJohnsonMovingGapData.{uSlice}) :
    ActiveSliceJohnsonCardInteriorMovingGapData E where
  active_gap := by
    intro A k hk0 hkA
    rw [activeSliceCrossingOrderedDistinctSwapOperator_eq_sliceCrossing (E := E) A k]
    have hcard : Fintype.card {x : E // x ∈ A} = A.card :=
      activeSubtype_card (E := E) A
    simpa [hcard] using
      G.moving_gap {x : E // x ∈ A} k hk0 (by
        simpa [hcard] using hkA)

noncomputable def ActiveSliceJohnsonCardInteriorMovingGapData.toMixtureData
    (E : Type*) [Fintype E] [DecidableEq E]
    (G : ActiveSliceJohnsonCardInteriorMovingGapData E) :
    ActiveSliceJohnsonCardInteriorMixtureData E where
  active_operator := fun A k _hk0 _hkA =>
    activeSliceCrossingOrderedDistinctSwapOperator (E := E) A k
  lazy_mixture := by
    intro A k hk0 hkA f
    exact activeSliceOrderedDistinctSwapOperator_eq_crossing_lazyMixture
      (E := E) A k hk0 hkA f
  active_gap := G.active_gap

noncomputable def ActiveSliceJohnsonCardInteriorMixtureData.toInteriorMixtureData
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (M : ActiveSliceJohnsonCardInteriorMixtureData E) :
    ActiveSliceJohnsonInteriorMixtureData E (Fintype.card E) where
  col_pair_pos := choose_two_pos_of_nonempty_orderedDistinctPair E
  active_operator := M.active_operator
  lazy_mixture := M.lazy_mixture
  active_gap := M.active_gap

noncomputable def ActiveSliceJohnsonCardInteriorMixtureData.toInteriorWalkData
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (M : ActiveSliceJohnsonCardInteriorMixtureData E) :
    ActiveSliceJohnsonCardInteriorWalkData E where
  active_operator := M.active_operator
  dirichlet_scaling :=
    let W :=
      ActiveSliceJohnsonInteriorMixtureData.toWalkData E (Fintype.card E)
        (ActiveSliceJohnsonCardInteriorMixtureData.toInteriorMixtureData E M)
    W.dirichlet_scaling
  active_gap := M.active_gap

noncomputable def ActiveSliceJohnsonCardInteriorMixtureData.toInteriorGapData
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (M : ActiveSliceJohnsonCardInteriorMixtureData E) :
    ActiveSliceJohnsonCardInteriorGapData E :=
  ActiveSliceJohnsonCardInteriorWalkData.toInteriorGapData E
    (ActiveSliceJohnsonCardInteriorMixtureData.toInteriorWalkData E M)

noncomputable def ActiveSliceJohnsonCardInteriorMovingGapData.toInteriorGapData
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (G : ActiveSliceJohnsonCardInteriorMovingGapData E) :
    ActiveSliceJohnsonCardInteriorGapData E :=
  ActiveSliceJohnsonCardInteriorMixtureData.toInteriorGapData E
    (ActiveSliceJohnsonCardInteriorMovingGapData.toMixtureData E G)

noncomputable def sliceJohnsonMovingGapData_toActiveInteriorGapData
    (E : Type uSlice) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (G : SliceJohnsonMovingGapData.{uSlice}) :
    ActiveSliceJohnsonCardInteriorGapData E :=
  ActiveSliceJohnsonCardInteriorMovingGapData.toInteriorGapData E
    (sliceJohnsonMovingGapData_toActiveMovingGapData E G)

/-- Convert the card-normalized active-slice input to the binomial interface
used by the final theorem.  The positivity of the column-pair denominator is
the same nonempty ordered-distinct-pair condition used by the swap chain. -/
noncomputable def ActiveSliceJohnsonCardGapData.toBinomialData
    (E : Type*) [Fintype E] [DecidableEq E]
    [Nonempty (OrderedDistinctPair E)]
    (J : ActiveSliceJohnsonCardGapData E) :
    ActiveSliceJohnsonGapData E (Fintype.card E) where
  col_pair_pos := choose_two_pos_of_nonempty_orderedDistinctPair E
  active_slice_gap := J.active_slice_gap

noncomputable def
    FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginCanonicalJohnsonHalfColumnPair
    {Row Col : Type uSlice}
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    [Nonempty (OrderedDistinctPair Row)]
    [Nonempty (OrderedDistinctPair Col)]
    (M : FixedMarginModel Row Col) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := FixedMarginState M)
      (fixedMarginDistinctRowPairHeatBathOperator M)
      (fixedMarginOrderedDistinctRectangleSwapOperator M) := by
  classical
  let W : ActiveSliceJohnsonCardInteriorWalkData Col :=
    ActiveSliceJohnsonCardInteriorMixtureData.toInteriorWalkData Col
      (ActiveSliceJohnsonCardInteriorMovingGapData.toMixtureData Col
        (sliceJohnsonMovingGapData_toActiveMovingGapData Col
          canonicalSliceJohnsonMovingGapData))
  have hCol : 0 < (((Fintype.card Col).choose 2 : Rat) / 2) := by
    exact div_pos (choose_two_pos_of_nonempty_orderedDistinctPair Col)
      (by norm_num)
  refine
    FiniteSwapDirichletComparisonOnMeanZeroData.ofFixedMarginRowPairColumnAveragedConcreteFiberwiseCenteredGap
      (M := M)
      (colPairCount := (((Fintype.card Col).choose 2 : Rat) / 2))
      hCol
      ?_
  intro p g hg b
  exact
    fixedMarginRowPair_fiberwiseCenteredGap_of_fixedCardSubsetGap
      (M := M) p
      (gamma := (1 : Rat) / (((Fintype.card Col).choose 2 : Rat) / 2))
      (by
        intro X
        exact
          fixedCardSubsetOrderedDistinctSwapGap_of_activeSliceGap
            (E := Col)
            (fixedMarginRowPairActiveColumns X.1 p)
            (fixedMarginRowPairTopActiveColumns X.1 p).card
            (ActiveSliceJohnsonCardInteriorWalkData.active_slice_gap_half_colPair
              Col W
              (fixedMarginRowPairActiveColumns X.1 p)
              (fixedMarginRowPairTopActiveColumns X.1 p).card))
      g hg b


end SignedAllocationState

end KTV.Johnson
