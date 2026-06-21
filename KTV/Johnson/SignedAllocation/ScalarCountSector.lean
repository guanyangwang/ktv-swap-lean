import KTV.Johnson.SignedAllocation.Compatible

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- The coarser manuscript bucket indexed only by the Johnson degrees
`(ell,m)`.  This avoids treating different choices of basis vector inside the
same lifted harmonic degree as different representation-theoretic sectors. -/
abbrev HarmonicPairDegreeIndex := Nat × Nat

noncomputable def compatibleHarmonicPairDegreeSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (deg : HarmonicPairDegreeIndex) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  ⨆ idx : {idx : HarmonicPairSectorIndex P Q //
      idx.1 = deg.1 ∧ idx.2.1 = deg.2},
    compatibleHarmonicPairSectorOfIndex θ idx.1

theorem compatibleHarmonicPairSectorOfIndex_le_degreeSector
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q) :
    compatibleHarmonicPairSectorOfIndex θ idx ≤
      compatibleHarmonicPairDegreeSector θ (idx.1, idx.2.1) := by
  intro f hf
  let outer := idx
  exact
    Submodule.mem_iSup_of_mem
      (⟨outer, by simp [outer]⟩ :
        {idx' : HarmonicPairSectorIndex P Q //
          idx'.1 = outer.1 ∧ idx'.2.1 = outer.2.1})
      hf

/-- Pairwise orthogonality of the coarser manuscript buckets indexed only by
the Johnson degree pair `(ell,m)`.  This is weaker and better aligned with the
representation-theoretic decomposition than asking all concrete harmonic-vector
sectors of the same degree to be mutually orthogonal. -/
def compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) : Prop :=
  ∀ deg deg' : HarmonicPairDegreeIndex,
    deg ≠ deg' →
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairDegreeSector θ deg →
          ∀ g : CompatibleSignedAllocationState P Q θ → Rat,
            g ∈ compatibleHarmonicPairDegreeSector θ deg' →
              finiteInner f g = 0

theorem compatibleHarmonicPairSectorOfIndex_orthogonal_of_degree_ne
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (hOrth : compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
      (P := P) (Q := Q) θ)
    (idx idx' : HarmonicPairSectorIndex P Q)
    (hdeg : (idx.1, idx.2.1) ≠ (idx'.1, idx'.2.1))
    {f g : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : f ∈ compatibleHarmonicPairSectorOfIndex θ idx)
    (hg : g ∈ compatibleHarmonicPairSectorOfIndex θ idx') :
    finiteInner f g = 0 :=
  hOrth (idx.1, idx.2.1) (idx'.1, idx'.2.1) hdeg
    f (compatibleHarmonicPairSectorOfIndex_le_degreeSector
      (P := P) (Q := Q) θ idx hf)
    g (compatibleHarmonicPairSectorOfIndex_le_degreeSector
      (P := P) (Q := Q) θ idx' hg)

theorem compatibleHarmonicPairSectorOfIndex_mem_active
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q)
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : f ∈ compatibleHarmonicPairSectorOfIndex θ idx) :
    ∃ coeff : ActiveSectorIndex θ idx.1 idx.2.1 → Rat,
      f =
        compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
          coeff := by
  rcases hf with ⟨coeffFull, hcoeffFull⟩
  refine
    ⟨activeCoeffRestrictLinear θ idx.1 idx.2.1 coeffFull, ?_⟩
  rw [← hcoeffFull]
  change
    compatibleSectorCombination θ idx.2.2.1 idx.2.2.2 coeffFull =
      compatibleSectorCombination θ idx.2.2.1 idx.2.2.2
        (activeCoeffToFull θ idx.1 idx.2.1
          (activeCoeffRestrictLinear θ idx.1 idx.2.1 coeffFull))
  exact compatibleSectorCombination_congr_active
    (P := P) (Q := Q) θ
    (ell := idx.1) (m := idx.2.1)
    idx.2.2.1 idx.2.2.2
    (by
      intro i s hs
      rw [activeCoeffToFull_apply_active (θ := θ)
        (coeff := activeCoeffRestrictLinear θ idx.1 idx.2.1 coeffFull) hs]
      rfl)

theorem compatibleActiveSectorCombinationLinear_piSingle_eq_compatibleBlockGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (row : ActiveSectorIndex θ ell m) :
    compatibleActiveSectorCombinationLinear θ h g
        (piSingleRat (Ω := ActiveSectorIndex θ ell m) row) =
      compatibleBlockGenerator θ h g row.1.1 row.1.2 := by
  classical
  rcases row with ⟨row, hrow⟩
  rcases row with ⟨i, s⟩
  have hs : s ∈ θ.activeCounts ell m i :=
    (SectorParams.mem_activeIndexFinset
      (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mp hrow
  change
    compatibleSectorCombination θ h g
        (activeCoeffToFull θ ell m
          (piSingleRat
            (Ω := ActiveSectorIndex θ ell m) ⟨(i, s), hrow⟩)) =
      compatibleBlockGenerator θ h g i s
  calc
    compatibleSectorCombination θ h g
        (activeCoeffToFull θ ell m
          (piSingleRat
            (Ω := ActiveSectorIndex θ ell m) ⟨(i, s), hrow⟩))
        =
      compatibleSectorCombination θ h g (sectorBasisCoeff i s) := by
        exact compatibleSectorCombination_congr_active
          (P := P) (Q := Q) θ h g
          (by
            intro j t ht
            rw [activeCoeffToFull_piSingleRat_apply_active
              (θ := θ)
              (row := (⟨(i, s), hrow⟩ :
                ActiveSectorIndex θ ell m)) ht]
            simp [sectorBasisCoeff])
    _ = compatibleBlockGenerator θ h g i s := by
        funext x
        exact sectorCombination_basisCoeff
          (P := P) (Q := Q) θ (ell := ell) (m := m)
          (j := i) (t := s) h g x.1 hs

theorem compatibleActiveSectorCombinationLinear_eq_sum_smul_compatibleBlockGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : ActiveSectorIndex θ ell m → Rat) :
    compatibleActiveSectorCombinationLinear θ h g coeff =
      ∑ row : ActiveSectorIndex θ ell m,
        coeff row • compatibleBlockGenerator θ h g row.1.1 row.1.2 := by
  classical
  let L :=
    compatibleActiveSectorCombinationLinear
      (P := P) (Q := Q) θ h g
  calc
    L coeff =
        L (∑ row : ActiveSectorIndex θ ell m,
          coeff row • piSingleRat (Ω := ActiveSectorIndex θ ell m) row) := by
          rw [ratFunction_expand_piSingle
            (Ω := ActiveSectorIndex θ ell m) coeff]
    _ =
        ∑ row : ActiveSectorIndex θ ell m,
          L (coeff row • piSingleRat (Ω := ActiveSectorIndex θ ell m) row) := by
          rw [map_sum]
    _ =
        ∑ row : ActiveSectorIndex θ ell m,
          coeff row • L (piSingleRat (Ω := ActiveSectorIndex θ ell m) row) := by
          apply Finset.sum_congr rfl
          intro row _
          rw [map_smul]
    _ =
        ∑ row : ActiveSectorIndex θ ell m,
          coeff row • compatibleBlockGenerator θ h g row.1.1 row.1.2 := by
          apply Finset.sum_congr rfl
          intro row _
          rw [compatibleActiveSectorCombinationLinear_piSingle_eq_compatibleBlockGenerator]

theorem compatibleBlockGenerator_mem_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i : Fin 3} {s : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hActive : s ∈ θ.activeCounts ell m i) :
    compatibleBlockGenerator θ h g i s ∈
      compatibleHarmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorBasisCoeff i s, ?_⟩
  funext x
  exact sectorCombination_basisCoeff
    (P := P) (Q := Q) θ (ell := ell) (m := m)
    (j := i) (t := s) h g x.1 hActive

theorem compatibleBlockGenerator_mem_harmonicPairSectorOfIndex
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q)
    (row : ActiveSectorIndex θ idx.1 idx.2.1) :
    compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2 row.1.1 row.1.2 ∈
      compatibleHarmonicPairSectorOfIndex θ idx := by
  classical
  have hActive :
      row.1.2 ∈ θ.activeCounts idx.1 idx.2.1 row.1.1 :=
    (SectorParams.mem_activeIndexFinset
      (θ := θ) (ell := idx.1) (m := idx.2.1)
      (i := row.1.1) (s := row.1.2)).mp row.2
  exact
    compatibleBlockGenerator_mem_harmonicPairSectorSubmodule
      (P := P) (Q := Q) (θ := θ)
      idx.2.2.1 idx.2.2.2 hActive

theorem compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal.blockGenerator_orthogonal_of_degree_ne
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (hOrth :
      compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
        (P := P) (Q := Q) θ)
    (idx idx' : HarmonicPairSectorIndex P Q)
    (hdeg : (idx.1, idx.2.1) ≠ (idx'.1, idx'.2.1))
    (row : ActiveSectorIndex θ idx.1 idx.2.1)
    (row' : ActiveSectorIndex θ idx'.1 idx'.2.1) :
    finiteInner
      (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
        row.1.1 row.1.2)
      (compatibleBlockGenerator θ idx'.2.2.1 idx'.2.2.2
        row'.1.1 row'.1.2) = 0 :=
  compatibleHarmonicPairSectorOfIndex_orthogonal_of_degree_ne
    (P := P) (Q := Q) θ hOrth idx idx' hdeg
    (compatibleBlockGenerator_mem_harmonicPairSectorOfIndex
      (P := P) (Q := Q) θ idx row)
    (compatibleBlockGenerator_mem_harmonicPairSectorOfIndex
      (P := P) (Q := Q) θ idx' row')

theorem linearThreeRowParams_rowBCount_mem_scalar_activeCounts
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i : Fin 3) :
    x.1.rowBCount i ∈ (linearThreeRowParams p q d next).activeCounts 0 0 i := by
  rw [linearThreeRowParams_active_iff_manuscript
    (p := p) (q := q) (d := d) (next := next)
    (ell := 0) (m := 0) (i := i) (s := x.1.rowBCount i)]
  have hCompat := x.2 i
  have hA :
      linearA d i (x.1.rowBCount i) ≤ p := by
    have hCardA : (x.1.rowA i).card ≤ Fintype.card P :=
      Finset.card_le_univ (x.1.rowA i)
    unfold SignedAllocationState.rowCompatible at hCompat
    have hLinear :
        linearA d i (x.1.rowBCount i) = (x.1.rowA i).card := by
      simpa [linearThreeRowParams] using hCompat.symm
    calc
      linearA d i (x.1.rowBCount i) = (x.1.rowA i).card := hLinear
      _ ≤ Fintype.card P := hCardA
      _ = p := hCardP
  have hB : x.1.rowBCount i ≤ q := by
    rw [← hCardQ]
    exact SignedAllocationState.rowBCount_le_card (P := P) (Q := Q) x.1 i
  exact ⟨hA, hB, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem linearThreeRowParams_compatibleHarmonicPairSectorOfIndex_scalar_constantOrZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (idx : HarmonicPairSectorIndex P Q)
    (hScalar : harmonicPairSectorIndexScalar (P := P) (Q := Q) idx) :
    ((fun _ : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) => (1 : Rat)) ∈
        compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (linearThreeRowParams p q d next) idx) ∨
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex
          (P := P) (Q := Q) (linearThreeRowParams p q d next) idx → f = 0 := by
  classical
  rcases idx with ⟨ell, m, hg⟩
  rcases hg with ⟨h, g⟩
  change ell = 0 ∧ m = 0 at hScalar
  rcases hScalar with ⟨hell, hm⟩
  subst ell
  subst m
  let θ := linearThreeRowParams p q d next
  let c : Rat := h.lift (∅ : Finset P) * g.lift (∅ : Finset Q)
  by_cases hc : c = 0
  · right
    intro f hf
    rcases hf with ⟨coeff, hcoeff⟩
    rw [← hcoeff]
    funext x
    change compatibleSectorCombination θ h g coeff x = 0
    unfold compatibleSectorCombination sectorCombination
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro s hs
    have hBlock :
        blockGenerator h g i s x.1 =
          if x.1.rowBCount i = s then c else 0 := by
      simpa [c] using
        blockGenerator_zero_zero_eq_rowBCount_indicator
          (P := P) (Q := Q) h g i s x.1
    rw [hBlock]
    simp [hc]
  · left
    let i0 : Fin 3 := 0
    refine ⟨fun i s => if i = i0 then c⁻¹ else 0, ?_⟩
    funext x
    change compatibleSectorCombination θ h g
      (fun i s => if i = i0 then c⁻¹ else 0) x = 1
    unfold compatibleSectorCombination sectorCombination
    have hxActive :
        x.1.rowBCount i0 ∈ θ.activeCounts 0 0 i0 :=
      linearThreeRowParams_rowBCount_mem_scalar_activeCounts
        (P := P) (Q := Q) p q d next hCardP hCardQ x i0
    have hOuter :
        (∑ i : Fin 3, ∑ s ∈ θ.activeCounts 0 0 i,
          (if i = i0 then c⁻¹ else 0) * blockGenerator h g i s x.1) =
        ∑ s ∈ θ.activeCounts 0 0 i0,
          c⁻¹ * blockGenerator h g i0 s x.1 := by
      apply Finset.sum_eq_single i0
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro s _
        simp [hi]
      · intro hnot
        exact (hnot (Finset.mem_univ i0)).elim
    rw [hOuter]
    have hSingle :
        (∑ s ∈ θ.activeCounts 0 0 i0,
          c⁻¹ * blockGenerator h g i0 s x.1) =
        c⁻¹ * blockGenerator h g i0 (x.1.rowBCount i0) x.1 := by
      apply Finset.sum_eq_single (x.1.rowBCount i0)
      · intro s _ hs_ne
        have hCountNe : x.1.rowBCount i0 ≠ s := by
          intro hs
          exact hs_ne hs.symm
        have hBlock :
            blockGenerator h g i0 s x.1 =
              if x.1.rowBCount i0 = s then c else 0 := by
          simpa [c] using
            blockGenerator_zero_zero_eq_rowBCount_indicator
              (P := P) (Q := Q) h g i0 s x.1
        rw [hBlock]
        simp [hCountNe]
      · intro hnot
        exact (hnot hxActive).elim
    rw [hSingle]
    have hBlock :
        blockGenerator h g i0 (x.1.rowBCount i0) x.1 = c := by
      have h0 :
          x.1.rowBCount i0 = x.1.rowBCount i0 := rfl
      simpa [c, h0] using
        blockGenerator_zero_zero_eq_rowBCount_indicator
          (P := P) (Q := Q) h g i0 (x.1.rowBCount i0) x.1
    rw [hBlock]
    field_simp [hc]

def compatibleCountDependent
    [Fintype P] [Fintype Q]
    (θ : SectorParams)
    (f : CompatibleSignedAllocationState P Q θ → Rat) : Prop :=
  ∃ F : CountVector3 → Rat, ∀ x, f x = F (signedCountVector x.1)

theorem compatibleCountDependent_of_eq_on_signedCountVector
    [Fintype P] [Fintype Q]
    {θ : SectorParams}
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (h :
      ∀ x y : CompatibleSignedAllocationState P Q θ,
        signedCountVector x.1 = signedCountVector y.1 → f x = f y) :
    compatibleCountDependent (P := P) (Q := Q) θ f := by
  classical
  refine
    ⟨fun c =>
      if hc : ∃ x : CompatibleSignedAllocationState P Q θ,
          signedCountVector x.1 = c then
        f (Classical.choose hc)
      else
        0, ?_⟩
  intro x
  let hc : ∃ y : CompatibleSignedAllocationState P Q θ,
      signedCountVector y.1 = signedCountVector x.1 := ⟨x, rfl⟩
  change f x =
    (if hc' : ∃ y : CompatibleSignedAllocationState P Q θ,
        signedCountVector y.1 = signedCountVector x.1 then
      f (Classical.choose hc')
    else
      0)
  rw [dif_pos hc]
  exact h x (Classical.choose hc) (Classical.choose_spec hc).symm

theorem compatibleCountDependent_smul
    [Fintype P] [Fintype Q]
    {θ : SectorParams}
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (c : Rat)
    (hf : compatibleCountDependent (P := P) (Q := Q) θ f) :
    compatibleCountDependent (P := P) (Q := Q) θ (c • f) := by
  rcases hf with ⟨F, hF⟩
  refine ⟨fun v => c * F v, ?_⟩
  intro x
  simp [hF x, Pi.smul_apply, smul_eq_mul]

def compatibleRealCountDependent
    [Fintype P] [Fintype Q]
    (θ : SectorParams)
    (F : CompatibleSignedAllocationState P Q θ → ℝ) : Prop :=
  ∃ G : CountVector3 → ℝ, ∀ x, F x = G (signedCountVector x.1)

def compatibleCountSimplexDependent
    [Fintype P] [Fintype Q]
    (θ : SectorParams) (q : Nat) (hCardQ : Fintype.card Q = q)
    (f : CompatibleSignedAllocationState P Q θ → Rat) : Prop :=
  ∃ G : CountSimplex3 q → Rat,
    ∀ x, f x =
      G (SignedAllocationState.signedCountSimplexOfCard
        (P := P) (Q := Q) q hCardQ x.1)

def compatibleRealCountSimplexDependent
    [Fintype P] [Fintype Q]
    (θ : SectorParams) (q : Nat) (hCardQ : Fintype.card Q = q)
    (F : CompatibleSignedAllocationState P Q θ → ℝ) : Prop :=
  ∃ G : CountSimplex3 q → ℝ,
    ∀ x, F x =
      G (SignedAllocationState.signedCountSimplexOfCard
        (P := P) (Q := Q) q hCardQ x.1)

def compatibleSignedCountKey
    [Fintype P] [Fintype Q]
    (θ : SectorParams) (q : Nat) (hCardQ : Fintype.card Q = q) :
    CompatibleSignedAllocationState P Q θ → CountSimplex3 q :=
  fun x =>
    SignedAllocationState.signedCountSimplexOfCard
      (P := P) (Q := Q) q hCardQ x.1

/-- Concrete choices for a full signed-allocation count fiber.  The first
pair fixes row `0`; the second pair fixes row `1` inside the complements of
row `0`.  Row `2` is then forced. -/
noncomputable def linearCountKeyFiberChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (d : Fin 3 → Nat) {q : Nat} (x : CountSimplex3 q) :
    Finset (Σ _ : Finset P × Finset Q, Finset P × Finset Q) :=
  (((Finset.univ : Finset P).powersetCard
      (linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x))).product
    ((Finset.univ : Finset Q).powersetCard
      (countCoord (0 : Fin 3) x))).sigma fun row0 =>
    (row0.1ᶜ.powersetCard
        (linearA d (1 : Fin 3) (countCoord (1 : Fin 3) x))).product
      (row0.2ᶜ.powersetCard (countCoord (1 : Fin 3) x))

theorem mem_linearCountKeyFiberChoices
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (d : Fin 3 → Nat) {q : Nat} (x : CountSimplex3 q)
    (c : Σ _ : Finset P × Finset Q, Finset P × Finset Q) :
    c ∈ linearCountKeyFiberChoices (P := P) (Q := Q) d x ↔
      c.1 ∈
          ((Finset.univ : Finset P).powersetCard
              (linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x))).product
            ((Finset.univ : Finset Q).powersetCard
              (countCoord (0 : Fin 3) x)) ∧
        c.2.1 ∈
            c.1.1ᶜ.powersetCard
              (linearA d (1 : Fin 3) (countCoord (1 : Fin 3) x)) ∧
          c.2.2 ∈ c.1.2ᶜ.powersetCard (countCoord (1 : Fin 3) x) := by
  simp [linearCountKeyFiberChoices]

theorem linearCountKeyFiberChoices_card
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (d : Fin 3 → Nat) {q : Nat} (x : CountSimplex3 q) :
    (linearCountKeyFiberChoices (P := P) (Q := Q) d x).card =
      Nat.choose (Fintype.card P)
          (linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x)) *
        Nat.choose (Fintype.card Q) (countCoord (0 : Fin 3) x) *
          Nat.choose
            (Fintype.card P -
              linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x))
            (linearA d (1 : Fin 3) (countCoord (1 : Fin 3) x)) *
            Nat.choose
              (Fintype.card Q - countCoord (0 : Fin 3) x)
              (countCoord (1 : Fin 3) x) := by
  classical
  let a0 := linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x)
  let b0 := countCoord (0 : Fin 3) x
  let a1 := linearA d (1 : Fin 3) (countCoord (1 : Fin 3) x)
  let b1 := countCoord (1 : Fin 3) x
  let S : Finset (Finset P × Finset Q) :=
    ((Finset.univ : Finset P).powersetCard a0).product
      ((Finset.univ : Finset Q).powersetCard b0)
  have hCardS :
      S.card = Nat.choose (Fintype.card P) a0 *
        Nat.choose (Fintype.card Q) b0 := by
    simp [S, Finset.card_product, Finset.card_powersetCard]
  have hCard :
      (linearCountKeyFiberChoices (P := P) (Q := Q) d x).card =
        ∑ row0 ∈ S,
          Nat.choose (Fintype.card P - row0.1.card) a1 *
            Nat.choose (Fintype.card Q - row0.2.card) b1 := by
    simp [linearCountKeyFiberChoices, S, a0, b0, a1, b1,
      Finset.card_product, Finset.card_powersetCard, Finset.card_compl]
  calc
    (linearCountKeyFiberChoices (P := P) (Q := Q) d x).card =
        ∑ row0 ∈ S,
          Nat.choose (Fintype.card P - row0.1.card) a1 *
            Nat.choose (Fintype.card Q - row0.2.card) b1 := hCard
    _ =
        ∑ _row0 ∈ S,
          Nat.choose (Fintype.card P - a0) a1 *
            Nat.choose (Fintype.card Q - b0) b1 := by
          apply Finset.sum_congr rfl
          intro row0 hrow0
          have hrow0' :
              row0 ∈
                ((Finset.univ : Finset P).powersetCard a0).product
                  ((Finset.univ : Finset Q).powersetCard b0) := by
            simpa [S] using hrow0
          have hAcard : row0.1.card = a0 :=
            (Finset.mem_powersetCard.mp (Finset.mem_product.mp hrow0').1).2
          have hBcard : row0.2.card = b0 :=
            (Finset.mem_powersetCard.mp (Finset.mem_product.mp hrow0').2).2
          simp [hAcard, hBcard]
    _ =
        S.card *
          (Nat.choose (Fintype.card P - a0) a1 *
            Nat.choose (Fintype.card Q - b0) b1) := by
          simp
    _ =
        Nat.choose (Fintype.card P) a0 *
          Nat.choose (Fintype.card Q) b0 *
            Nat.choose (Fintype.card P - a0) a1 *
              Nat.choose (Fintype.card Q - b0) b1 := by
          rw [hCardS]
          ring
    _ =
        Nat.choose (Fintype.card P)
            (linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x)) *
          Nat.choose (Fintype.card Q) (countCoord (0 : Fin 3) x) *
            Nat.choose
              (Fintype.card P -
                linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x))
              (linearA d (1 : Fin 3) (countCoord (1 : Fin 3) x)) *
              Nat.choose
                (Fintype.card Q - countCoord (0 : Fin 3) x)
                (countCoord (1 : Fin 3) x) := by
          simp [a0, b0, a1, b1]

theorem linearCountKeyFiberChoices_card_eq_factorial_besselWeight
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (x : CountSimplex3 q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    ((linearCountKeyFiberChoices (P := P) (Q := Q) d x).card : Rat) =
      (((Nat.factorial p * Nat.factorial q : Nat) : Rat) *
        besselWeight d (fun i => countCoord i x)) := by
  classical
  let b0 := countCoord (0 : Fin 3) x
  let b1 := countCoord (1 : Fin 3) x
  let b2 := countCoord (2 : Fin 3) x
  let a0 := linearA d (0 : Fin 3) b0
  let a1 := linearA d (1 : Fin 3) b1
  let a2 := linearA d (2 : Fin 3) b2
  have hQtotal : q = b0 + b1 + b2 := by
    have hx := countCoord_zero_add_one_add_two (N := q) x
    simpa [b0, b1, b2] using hx.symm
  have hPtotal : p = a0 + a1 + a2 := by
    have hx := countCoord_zero_add_one_add_two (N := q) x
    simp [a0, a1, a2, b0, b1, b2, linearA, fin3Total] at hp hx ⊢
    omega
  have hPstage :
      ((Nat.choose p a0 * Nat.choose (p - a0) a1 : Nat) : Rat) =
        (Nat.factorial p : Rat) /
          ((Nat.factorial a0 : Rat) * (Nat.factorial a1 : Rat) *
            (Nat.factorial a2 : Rat)) :=
    choose_two_stage_cast_eq_factorial_div hPtotal
  have hQstage :
      ((Nat.choose q b0 * Nat.choose (q - b0) b1 : Nat) : Rat) =
        (Nat.factorial q : Rat) /
          ((Nat.factorial b0 : Rat) * (Nat.factorial b1 : Rat) *
            (Nat.factorial b2 : Rat)) :=
    choose_two_stage_cast_eq_factorial_div hQtotal
  have hCard :=
    linearCountKeyFiberChoices_card
      (P := P) (Q := Q) d x
  have hCardRat :
      ((linearCountKeyFiberChoices (P := P) (Q := Q) d x).card : Rat) =
        ((Nat.choose p a0 * Nat.choose (p - a0) a1 : Nat) : Rat) *
          ((Nat.choose q b0 * Nat.choose (q - b0) b1 : Nat) : Rat) := by
    rw [hCard]
    simp [hCardP, hCardQ, a0, a1, b0, b1, Nat.cast_mul]
    ring
  rw [hCardRat, hPstage, hQstage]
  unfold besselWeight
  rw [Fin.prod_univ_three]
  simp [a0, a1, a2, b0, b1, b2, linearA, Nat.cast_mul]
  field_simp

/-- The same full-count choice, viewed as a row-key completion after freezing
row `0` and taking row `1` as the designated next row. -/
noncomputable def linearCountKeyFiberChoiceRowKeyChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (x : CountSimplex3 q)
    (c : {c // c ∈ linearCountKeyFiberChoices (P := P) (Q := Q) d x}) :
    {r // r ∈ linearRowKeyCompletionChoices
      (P := P) (Q := Q) p q d (0 : Fin 3) (1 : Fin 3)
      c.1.1.1 c.1.1.2} := by
  classical
  let A0 : Finset P := c.1.1.1
  let B0 : Finset Q := c.1.1.2
  let A1 : Finset P := c.1.2.1
  let B1 : Finset Q := c.1.2.2
  have hc :=
    (mem_linearCountKeyFiberChoices
      (P := P) (Q := Q) d x c.1).mp c.2
  have hB0mem :
      B0 ∈ (Finset.univ : Finset Q).powersetCard
        (countCoord (0 : Fin 3) x) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).2
  have hB0card : B0.card = countCoord (0 : Fin 3) x :=
    (Finset.mem_powersetCard.mp hB0mem).2
  have hx1_le : countCoord (1 : Fin 3) x ≤ q - B0.card := by
    simpa [hB0card] using countCoord_one_le_sub_zero (N := q) x
  have hx1_range :
      countCoord (1 : Fin 3) x ∈ Finset.range (q - B0.card + 1) := by
    rw [Finset.mem_range]
    omega
  refine ⟨⟨countCoord (1 : Fin 3) x, (A1, B1)⟩, ?_⟩
  rw [mem_linearRowKeyCompletionChoices]
  exact ⟨hx1_range, by simpa [A0, B0, A1] using hc.2.1,
    by simpa [A0, B0, B1] using hc.2.2⟩

/-- The compatible signed-allocation state encoded by a full-count fiber
choice. -/
noncomputable def linearCountKeyChoiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (c : {c // c ∈ linearCountKeyFiberChoices (P := P) (Q := Q) d x}) :
    CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) := by
  classical
  let A0 : Finset P := c.1.1.1
  let B0 : Finset Q := c.1.1.2
  have hc :=
    (mem_linearCountKeyFiberChoices
      (P := P) (Q := Q) d x c.1).mp c.2
  have hA0mem :
      A0 ∈ (Finset.univ : Finset P).powersetCard
        (linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x)) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).1
  have hB0mem :
      B0 ∈ (Finset.univ : Finset Q).powersetCard
        (countCoord (0 : Fin 3) x) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).2
  have hFrozen : A0.card = linearA d (0 : Fin 3) B0.card := by
    have hA0card := (Finset.mem_powersetCard.mp hA0mem).2
    have hB0card := (Finset.mem_powersetCard.mp hB0mem).2
    rw [hA0card, hB0card]
  exact
    linearRowKeyChoiceState
      (P := P) (Q := Q) p q d next
      (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
      A0 B0 hp hCardP hCardQ
      (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
      hFrozen
      (linearCountKeyFiberChoiceRowKeyChoice
        (P := P) (Q := Q) p q d x c)

theorem linearCountKeyChoiceState_mem_countKey_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (c : {c // c ∈ linearCountKeyFiberChoices (P := P) (Q := Q) d x}) :
    linearCountKeyChoiceState
        (P := P) (Q := Q) p q d next x hp hCardP hCardQ c ∈
      fiberFinset
        (compatibleSignedCountKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
        x := by
  classical
  let A0 : Finset P := c.1.1.1
  let B0 : Finset Q := c.1.1.2
  let A1 : Finset P := c.1.2.1
  let B1 : Finset Q := c.1.2.2
  have hc :=
    (mem_linearCountKeyFiberChoices
      (P := P) (Q := Q) d x c.1).mp c.2
  have hA0mem :
      A0 ∈ (Finset.univ : Finset P).powersetCard
        (linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x)) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).1
  have hB0mem :
      B0 ∈ (Finset.univ : Finset Q).powersetCard
        (countCoord (0 : Fin 3) x) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).2
  have hB1mem :
      B1 ∈ B0ᶜ.powersetCard (countCoord (1 : Fin 3) x) := by
    simpa [B0, B1] using hc.2.2
  have hFrozen : A0.card = linearA d (0 : Fin 3) B0.card := by
    have hA0card := (Finset.mem_powersetCard.mp hA0mem).2
    have hB0card := (Finset.mem_powersetCard.mp hB0mem).2
    rw [hA0card, hB0card]
  let rchoice :=
    linearCountKeyFiberChoiceRowKeyChoice
      (P := P) (Q := Q) p q d x c
  let y :=
    linearRowKeyChoiceState
      (P := P) (Q := Q) p q d next
      (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
      A0 B0 hp hCardP hCardQ
      (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
      hFrozen rchoice
  have hy0 : y.1.rowBCount (0 : Fin 3) = countCoord (0 : Fin 3) x := by
    have hmem :
        y ∈ fiberFinset
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            (0 : Fin 3))
          (A0, B0) := by
      simpa [y, rchoice, A0, B0] using
        linearRowKeyChoiceState_mem_fiber
          (P := P) (Q := Q) p q d next
          (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
          A0 B0 hp hCardP hCardQ
          (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
          hFrozen rchoice
    have hkey :
        compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            (0 : Fin 3) y =
          (A0, B0) :=
      (mem_fiberFinset
        (key := compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
          (0 : Fin 3))
        (b := (A0, B0)) (x := y)).mp hmem
    have hrow : y.1.rowB (0 : Fin 3) = B0 := by
      simpa [compatibleRowSigmaKey, rowSigmaKey] using congrArg Prod.snd hkey
    have hB0card : B0.card = countCoord (0 : Fin 3) x :=
      (Finset.mem_powersetCard.mp hB0mem).2
    unfold rowBCount
    rw [hrow, hB0card]
  have hy1 : y.1.rowBCount (1 : Fin 3) = countCoord (1 : Fin 3) x := by
    have hrow_raw :
        y.1.rowB (1 : Fin 3) = rchoice.1.2.2 := by
      simpa [y] using
        linearRowKeyChoiceState_rowB_left
          (P := P) (Q := Q) p q d next
          (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
          A0 B0 hp hCardP hCardQ
          (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
          hFrozen rchoice
    have hrchoice : rchoice.1.2.2 = B1 := by
      simp [rchoice, linearCountKeyFiberChoiceRowKeyChoice, B1]
    have hB1card : B1.card = countCoord (1 : Fin 3) x :=
      (Finset.mem_powersetCard.mp hB1mem).2
    unfold rowBCount
    rw [hrow_raw, hrchoice, hB1card]
  have hy2 : y.1.rowBCount (2 : Fin 3) = countCoord (2 : Fin 3) x := by
    have hyTotal :
        y.1.rowBCount (0 : Fin 3) + y.1.rowBCount (1 : Fin 3) +
            y.1.rowBCount (2 : Fin 3) = q := by
      have h := sum_rowBCount_eq_card (P := P) (Q := Q) y.1
      simpa [Fin.sum_univ_three, hCardQ] using h
    have hxTotal := countCoord_zero_add_one_add_two (N := q) x
    omega
  rw [mem_fiberFinset]
  change
    compatibleSignedCountKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ
        y = x
  apply Subtype.ext
  funext i
  apply Fin.ext
  fin_cases i
  · change
      countCoord (0 : Fin 3)
          (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1) =
        countCoord (0 : Fin 3) x
    simpa [countCoord_signedCountSimplexOfCard] using hy0
  · change
      countCoord (1 : Fin 3)
          (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1) =
        countCoord (1 : Fin 3) x
    simpa [countCoord_signedCountSimplexOfCard] using hy1
  · change
      countCoord (2 : Fin 3)
          (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1) =
        countCoord (2 : Fin 3) x
    simpa [countCoord_signedCountSimplexOfCard] using hy2

/-- Read the concrete row-`0` and row-`1` subset choices from a compatible
state in a fixed full count fiber. -/
noncomputable def linearCountKeyFiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hCardQ : Fintype.card Q = q)
    (y : {y // y ∈ fiberFinset
      (compatibleSignedCountKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
      x}) :
    {c // c ∈ linearCountKeyFiberChoices (P := P) (Q := Q) d x} := by
  classical
  let A0 : Finset P := y.1.1.rowA (0 : Fin 3)
  let B0 : Finset Q := y.1.1.rowB (0 : Fin 3)
  let A1 : Finset P := y.1.1.rowA (1 : Fin 3)
  let B1 : Finset Q := y.1.1.rowB (1 : Fin 3)
  have hkey :
      compatibleSignedCountKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ
          y.1 =
        x :=
    (mem_fiberFinset
      (key := compatibleSignedCountKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
      (b := x) (x := y.1)).mp y.2
  have hB0card : B0.card = countCoord (0 : Fin 3) x := by
    have hcoord := congrArg (countCoord (0 : Fin 3)) hkey
    simpa [compatibleSignedCountKey, countCoord_signedCountSimplexOfCard,
      B0, rowBCount] using hcoord
  have hB1card : B1.card = countCoord (1 : Fin 3) x := by
    have hcoord := congrArg (countCoord (1 : Fin 3)) hkey
    simpa [compatibleSignedCountKey, countCoord_signedCountSimplexOfCard,
      B1, rowBCount] using hcoord
  have hA0card : A0.card =
      linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x) := by
    have hcompat := y.1.2 (0 : Fin 3)
    have hcompat' :
        (y.1.1.rowA (0 : Fin 3)).card =
          linearA d (0 : Fin 3) (y.1.1.rowBCount (0 : Fin 3)) := by
      simpa [rowCompatible, linearThreeRowParams] using hcompat
    simpa [A0, rowBCount, B0, hB0card] using hcompat'
  have hA1card : A1.card =
      linearA d (1 : Fin 3) (countCoord (1 : Fin 3) x) := by
    have hcompat := y.1.2 (1 : Fin 3)
    have hcompat' :
        (y.1.1.rowA (1 : Fin 3)).card =
          linearA d (1 : Fin 3) (y.1.1.rowBCount (1 : Fin 3)) := by
      simpa [rowCompatible, linearThreeRowParams] using hcompat
    simpa [A1, rowBCount, B1, hB1card] using hcompat'
  have hA0mem :
      A0 ∈ (Finset.univ : Finset P).powersetCard
        (linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A0, hA0card⟩
  have hB0mem :
      B0 ∈ (Finset.univ : Finset Q).powersetCard
        (countCoord (0 : Fin 3) x) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B0, hB0card⟩
  have hA1sub : A1 ⊆ A0ᶜ := by
    simpa [A0, A1] using
      rowA_subset_compl_of_ne
        (P := P) (Q := Q) y.1.1
        (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  have hB1sub : B1 ⊆ B0ᶜ := by
    simpa [B0, B1] using
      rowB_subset_compl_of_ne
        (P := P) (Q := Q) y.1.1
        (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  have hA1mem :
      A1 ∈ A0ᶜ.powersetCard
        (linearA d (1 : Fin 3) (countCoord (1 : Fin 3) x)) :=
    Finset.mem_powersetCard.mpr ⟨hA1sub, hA1card⟩
  have hB1mem :
      B1 ∈ B0ᶜ.powersetCard (countCoord (1 : Fin 3) x) :=
    Finset.mem_powersetCard.mpr ⟨hB1sub, hB1card⟩
  refine ⟨⟨(A0, B0), (A1, B1)⟩, ?_⟩
  rw [mem_linearCountKeyFiberChoices]
  exact ⟨Finset.mem_product.mpr ⟨hA0mem, hB0mem⟩, hA1mem, hB1mem⟩

theorem linearCountKeyFiberStateChoice_choiceState
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (c : {c // c ∈ linearCountKeyFiberChoices (P := P) (Q := Q) d x}) :
    linearCountKeyFiberStateChoice
        (P := P) (Q := Q) p q d next x hCardQ
        ⟨linearCountKeyChoiceState
            (P := P) (Q := Q) p q d next x hp hCardP hCardQ c,
          linearCountKeyChoiceState_mem_countKey_fiber
            (P := P) (Q := Q) p q d next x hp hCardP hCardQ c⟩ =
      c := by
  classical
  let A0 : Finset P := c.1.1.1
  let B0 : Finset Q := c.1.1.2
  let A1 : Finset P := c.1.2.1
  let B1 : Finset Q := c.1.2.2
  have hc :=
    (mem_linearCountKeyFiberChoices
      (P := P) (Q := Q) d x c.1).mp c.2
  have hA0mem :
      A0 ∈ (Finset.univ : Finset P).powersetCard
        (linearA d (0 : Fin 3) (countCoord (0 : Fin 3) x)) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).1
  have hB0mem :
      B0 ∈ (Finset.univ : Finset Q).powersetCard
        (countCoord (0 : Fin 3) x) := by
    simpa [A0, B0] using (Finset.mem_product.mp hc.1).2
  have hFrozen : A0.card = linearA d (0 : Fin 3) B0.card := by
    have hA0card := (Finset.mem_powersetCard.mp hA0mem).2
    have hB0card := (Finset.mem_powersetCard.mp hB0mem).2
    rw [hA0card, hB0card]
  let rchoice :=
    linearCountKeyFiberChoiceRowKeyChoice
      (P := P) (Q := Q) p q d x c
  let y :=
    linearRowKeyChoiceState
      (P := P) (Q := Q) p q d next
      (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
      A0 B0 hp hCardP hCardQ
      (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
      hFrozen rchoice
  have hy_def :
      linearCountKeyChoiceState
          (P := P) (Q := Q) p q d next x hp hCardP hCardQ c = y := by
    rfl
  have hy_key_mem :
      y ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) (0 : Fin 3))
        (A0, B0) := by
    simpa [y, rchoice, A0, B0] using
      linearRowKeyChoiceState_mem_fiber
        (P := P) (Q := Q) p q d next
        (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
        A0 B0 hp hCardP hCardQ
        (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
        hFrozen rchoice
  have hy_key :
      compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
          (0 : Fin 3) y =
        (A0, B0) :=
    (mem_fiberFinset
      (key := compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) (0 : Fin 3))
      (b := (A0, B0)) (x := y)).mp hy_key_mem
  have hRowA0 : y.1.rowA (0 : Fin 3) = A0 := by
    simpa [compatibleRowSigmaKey, rowSigmaKey] using congrArg Prod.fst hy_key
  have hRowB0 : y.1.rowB (0 : Fin 3) = B0 := by
    simpa [compatibleRowSigmaKey, rowSigmaKey] using congrArg Prod.snd hy_key
  have hRowA1 : y.1.rowA (1 : Fin 3) = A1 := by
    have hraw :
        y.1.rowA (1 : Fin 3) = rchoice.1.2.1 := by
      simpa [y] using
        linearRowKeyChoiceState_rowA_left
          (P := P) (Q := Q) p q d next
          (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
          A0 B0 hp hCardP hCardQ
          (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
          hFrozen rchoice
    have hr : rchoice.1.2.1 = A1 := by
      simp [rchoice, linearCountKeyFiberChoiceRowKeyChoice, A1]
    rw [hraw, hr]
  have hRowB1 : y.1.rowB (1 : Fin 3) = B1 := by
    have hraw :
        y.1.rowB (1 : Fin 3) = rchoice.1.2.2 := by
      simpa [y] using
        linearRowKeyChoiceState_rowB_left
          (P := P) (Q := Q) p q d next
          (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
          A0 B0 hp hCardP hCardQ
          (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
          hFrozen rchoice
    have hr : rchoice.1.2.2 = B1 := by
      simp [rchoice, linearCountKeyFiberChoiceRowKeyChoice, B1]
    rw [hraw, hr]
  apply Subtype.ext
  rw [Sigma.ext_iff]
  refine ⟨?_, ?_⟩
  · simpa [linearCountKeyFiberStateChoice, hy_def, A0, B0] using
      Prod.ext hRowA0 hRowB0
  · exact heq_of_eq (by
      simpa [linearCountKeyFiberStateChoice, hy_def, A1, B1] using
        Prod.ext hRowA1 hRowB1)

theorem linearCountKeyChoiceState_fiberStateChoice
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (y : {y // y ∈ fiberFinset
      (compatibleSignedCountKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
      x}) :
    linearCountKeyChoiceState
        (P := P) (Q := Q) p q d next x hp hCardP hCardQ
        (linearCountKeyFiberStateChoice
          (P := P) (Q := Q) p q d next x hCardQ y) =
      y.1 := by
  classical
  let A0 : Finset P := y.1.1.rowA (0 : Fin 3)
  let B0 : Finset Q := y.1.1.rowB (0 : Fin 3)
  let A1 : Finset P := y.1.1.rowA (1 : Fin 3)
  let B1 : Finset Q := y.1.1.rowB (1 : Fin 3)
  have hkey :
      compatibleSignedCountKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ
          y.1 =
        x :=
    (mem_fiberFinset
      (key := compatibleSignedCountKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
      (b := x) (x := y.1)).mp y.2
  have hB1count :
      y.1.1.rowBCount (1 : Fin 3) = countCoord (1 : Fin 3) x := by
    have hcoord := congrArg (countCoord (1 : Fin 3)) hkey
    simpa [compatibleSignedCountKey, countCoord_signedCountSimplexOfCard]
      using hcoord
  have hFrozen : A0.card = linearA d (0 : Fin 3) B0.card := by
    have hcompat := y.1.2 (0 : Fin 3)
    simpa [A0, B0, rowCompatible, rowBCount, linearThreeRowParams]
      using hcompat
  have hyRowMem :
      y.1 ∈ fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
          (0 : Fin 3))
        (A0, B0) := by
    rw [mem_fiberFinset]
    simp [compatibleRowSigmaKey, rowSigmaKey, A0, B0]
  let yRow : {y // y ∈ fiberFinset
      (compatibleRowSigmaKey
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (0 : Fin 3))
      (A0, B0)} := ⟨y.1, hyRowMem⟩
  let c :=
    linearCountKeyFiberStateChoice
      (P := P) (Q := Q) p q d next x hCardQ y
  let rchoice :=
    linearCountKeyFiberChoiceRowKeyChoice
      (P := P) (Q := Q) p q d x c
  have hrchoice :
      rchoice =
        linearRowKeyFiberStateChoice
          (P := P) (Q := Q) p q d next
          (i := (0 : Fin 3)) (left := (1 : Fin 3))
          A0 B0 hCardP hCardQ (by simp [remainingRows]) yRow := by
    apply Subtype.ext
    rw [Sigma.ext_iff]
    refine ⟨?_, ?_⟩
    · simp [rchoice, c, linearCountKeyFiberChoiceRowKeyChoice,
        linearCountKeyFiberStateChoice, linearRowKeyFiberStateChoice,
        A0, B0, yRow, hB1count.symm]
    · exact heq_of_eq (by
        simp [rchoice, c, linearCountKeyFiberChoiceRowKeyChoice,
          linearCountKeyFiberStateChoice, linearRowKeyFiberStateChoice,
          A0, B0, yRow])
  calc
    linearCountKeyChoiceState
        (P := P) (Q := Q) p q d next x hp hCardP hCardQ c =
      linearRowKeyChoiceState
        (P := P) (Q := Q) p q d next
        (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
        A0 B0 hp hCardP hCardQ
        (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
        hFrozen rchoice := by
        rfl
    _ =
      linearRowKeyChoiceState
        (P := P) (Q := Q) p q d next
        (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
        A0 B0 hp hCardP hCardQ
        (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
        hFrozen
        (linearRowKeyFiberStateChoice
          (P := P) (Q := Q) p q d next
          (i := (0 : Fin 3)) (left := (1 : Fin 3))
          A0 B0 hCardP hCardQ (by simp [remainingRows]) yRow) := by
        rw [hrchoice]
    _ = y.1 := by
        exact
          linearRowKeyChoiceState_fiberStateChoice
            (P := P) (Q := Q) p q d next
            (i := (0 : Fin 3)) (left := (1 : Fin 3)) (right := (2 : Fin 3))
            A0 B0 hp hCardP hCardQ
            (by simp [remainingRows]) (by simp [remainingRows]) (by decide)
            hFrozen yRow

theorem linearCountKeyFiberChoices_card_eq_fiber
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (x : CountSimplex3 q)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    (linearCountKeyFiberChoices (P := P) (Q := Q) d x).card =
      (fiberFinset
        (compatibleSignedCountKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
        x).card := by
  classical
  let choices := linearCountKeyFiberChoices (P := P) (Q := Q) d x
  let fiber := fiberFinset
    (compatibleSignedCountKey
      (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
    x
  refine Finset.card_bij'
    (s := choices) (t := fiber)
    (i := fun c hc =>
      linearCountKeyChoiceState
        (P := P) (Q := Q) p q d next x hp hCardP hCardQ ⟨c, hc⟩)
    (j := fun y hy =>
      (linearCountKeyFiberStateChoice
        (P := P) (Q := Q) p q d next x hCardQ ⟨y, hy⟩).1)
    ?_ ?_ ?_ ?_
  · intro c hc
    exact
      linearCountKeyChoiceState_mem_countKey_fiber
        (P := P) (Q := Q) p q d next x hp hCardP hCardQ ⟨c, hc⟩
  · intro y hy
    exact
      (linearCountKeyFiberStateChoice
        (P := P) (Q := Q) p q d next x hCardQ ⟨y, hy⟩).2
  · intro c hc
    exact congrArg Subtype.val
      (linearCountKeyFiberStateChoice_choiceState
        (P := P) (Q := Q) p q d next x hp hCardP hCardQ ⟨c, hc⟩)
  · intro y hy
    exact
      linearCountKeyChoiceState_fiberStateChoice
        (P := P) (Q := Q) p q d next x hp hCardP hCardQ ⟨y, hy⟩

theorem compatibleCountDependent_simplex
    [Fintype P] [Fintype Q]
    (θ : SectorParams) {q : Nat} (hCardQ : Fintype.card Q = q)
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : compatibleCountDependent (P := P) (Q := Q) θ f) :
    compatibleCountSimplexDependent (P := P) (Q := Q) θ q hCardQ f := by
  rcases hf with ⟨G, hG⟩
  refine ⟨fun z => G (fun i => countCoord i z), ?_⟩
  intro x
  rw [hG x]
  apply congrArg G
  funext i
  simp [signedCountVector]

theorem compatibleRealCountDependent_simplex
    [Fintype P] [Fintype Q]
    (θ : SectorParams) {q : Nat} (hCardQ : Fintype.card Q = q)
    {F : CompatibleSignedAllocationState P Q θ → ℝ}
    (hF : compatibleRealCountDependent (P := P) (Q := Q) θ F) :
    compatibleRealCountSimplexDependent (P := P) (Q := Q) θ q hCardQ F := by
  rcases hF with ⟨G, hG⟩
  refine ⟨fun z => G (fun i => countCoord i z), ?_⟩
  intro x
  rw [hG x]
  apply congrArg G
  funext i
  simp [signedCountVector]

/-- Realified membership in one compatible harmonic-pair sector.  This is the
function-space image of the same active coefficient map used in Section 5.3.2,
but over `ℝ` rather than `Rat`. -/
def compatibleHarmonicPairRealSectorOfIndex
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q)
    (F : CompatibleSignedAllocationState P Q θ → ℝ) : Prop :=
  ∃ coeff : ActiveSectorIndex θ idx.1 idx.2.1 → ℝ,
    F =
      ratLinearMapRealExtension
        (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2)
        coeff

theorem compatibleHarmonicPairRealSectorOfIndex_ratFunctionToReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q)
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : f ∈ compatibleHarmonicPairSectorOfIndex θ idx) :
    compatibleHarmonicPairRealSectorOfIndex θ idx
      (ratFunctionToReal
        (Ω := CompatibleSignedAllocationState P Q θ) f) := by
  rcases compatibleHarmonicPairSectorOfIndex_mem_active
      (P := P) (Q := Q) θ idx hf with
    ⟨coeff, hcoeff⟩
  refine ⟨ratFunctionToReal
    (Ω := ActiveSectorIndex θ idx.1 idx.2.1) coeff, ?_⟩
  rw [hcoeff]
  exact
    (ratLinearMapRealExtension_cast
      (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2)
      coeff).symm

theorem compatibleBlockGenerator_zero_zero_countDependent
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (h : Harmonic P 0) (g : Harmonic Q 0)
    (i : Fin 3) (s : Nat) :
    compatibleCountDependent (P := P) (Q := Q) θ
      (compatibleBlockGenerator θ h g i s) := by
  refine
    ⟨fun v =>
      if v i = s then
        h.lift (∅ : Finset P) * g.lift (∅ : Finset Q)
      else 0, ?_⟩
  intro x
  simp [compatibleBlockGenerator,
    blockGenerator_zero_zero_eq_rowBCount_indicator,
    signedCountVector]

theorem compatibleActiveSectorCombinationLinear_piSingle_zero_zero_apply
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (h : Harmonic P 0) (g : Harmonic Q 0)
    (row : ActiveSectorIndex θ 0 0)
    (x : CompatibleSignedAllocationState P Q θ) :
    compatibleActiveSectorCombinationLinear θ h g
        (piSingleRat (Ω := ActiveSectorIndex θ 0 0) row) x =
      if signedCountVector x.1 row.1.1 = row.1.2 then
        h.lift (∅ : Finset P) * g.lift (∅ : Finset Q)
      else 0 := by
  rw [compatibleActiveSectorCombinationLinear_piSingle_eq_compatibleBlockGenerator
    (P := P) (Q := Q) θ h g row]
  simp [compatibleBlockGenerator,
    blockGenerator_zero_zero_eq_rowBCount_indicator,
    signedCountVector]

theorem compatibleActiveSectorCombinationLinear_zero_zero_countDependent
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (h : Harmonic P 0) (g : Harmonic Q 0)
    (coeff : ActiveSectorIndex θ 0 0 → Rat) :
    compatibleCountDependent (P := P) (Q := Q) θ
      (compatibleActiveSectorCombinationLinear θ h g coeff) := by
  classical
  refine
    ⟨fun v =>
      ∑ row : ActiveSectorIndex θ 0 0,
        coeff row *
          if v row.1.1 = row.1.2 then
            h.lift (∅ : Finset P) * g.lift (∅ : Finset Q)
          else 0, ?_⟩
  intro x
  have hMapExpand :
      compatibleActiveSectorCombinationLinear θ h g coeff =
        ∑ row : ActiveSectorIndex θ 0 0,
          coeff row •
            compatibleActiveSectorCombinationLinear θ h g
              (piSingleRat (Ω := ActiveSectorIndex θ 0 0) row) := by
    have hExpand :
        coeff =
          ∑ row : ActiveSectorIndex θ 0 0,
            coeff row • piSingleRat (Ω := ActiveSectorIndex θ 0 0) row :=
      (ratFunction_expand_piSingle
        (Ω := ActiveSectorIndex θ 0 0) coeff).symm
    conv_lhs => rw [hExpand]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro row _
    rw [map_smul]
  calc
    compatibleActiveSectorCombinationLinear θ h g coeff x
        =
      (∑ row : ActiveSectorIndex θ 0 0,
        coeff row •
          compatibleActiveSectorCombinationLinear θ h g
            (piSingleRat (Ω := ActiveSectorIndex θ 0 0) row)) x := by
        exact congrFun hMapExpand x
    _ =
      ∑ row : ActiveSectorIndex θ 0 0,
        coeff row *
          compatibleActiveSectorCombinationLinear θ h g
            (piSingleRat (Ω := ActiveSectorIndex θ 0 0) row) x := by
        rw [Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro row _
        rfl
    _ =
      ∑ row : ActiveSectorIndex θ 0 0,
        coeff row *
          (if signedCountVector x.1 row.1.1 = row.1.2 then
            h.lift (∅ : Finset P) * g.lift (∅ : Finset Q)
          else 0) := by
        apply Finset.sum_congr rfl
        intro row _
        rw [compatibleActiveSectorCombinationLinear_piSingle_zero_zero_apply
          (P := P) (Q := Q) θ h g row x]

theorem compatibleHarmonicPairSectorOfIndex_scalar_countDependent
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q)
    (hidx : harmonicPairSectorIndexScalar idx)
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : f ∈ compatibleHarmonicPairSectorOfIndex θ idx) :
    compatibleCountDependent (P := P) (Q := Q) θ f := by
  rcases idx with ⟨ell, m, h, g⟩
  rcases hidx with ⟨hell, hm⟩
  have hell' : ell = 0 := by simpa using hell
  have hm' : m = 0 := by simpa using hm
  subst ell
  subst m
  rcases compatibleHarmonicPairSectorOfIndex_mem_active
      (P := P) (Q := Q) θ ⟨0, 0, h, g⟩ hf with
    ⟨coeff, hcoeff⟩
  rw [hcoeff]
  exact compatibleActiveSectorCombinationLinear_zero_zero_countDependent
    (P := P) (Q := Q) θ h g coeff

theorem compatibleActiveSectorCombinationLinear_zero_zero_real_countDependent
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (h : Harmonic P 0) (g : Harmonic Q 0)
    (coeff : ActiveSectorIndex θ 0 0 → ℝ) :
    compatibleRealCountDependent (P := P) (Q := Q) θ
      (ratLinearMapRealExtension
        (compatibleActiveSectorCombinationLinear θ h g) coeff) := by
  classical
  refine
    ⟨fun v =>
      ∑ row : ActiveSectorIndex θ 0 0,
        ((if v row.1.1 = row.1.2 then
            h.lift (∅ : Finset P) * g.lift (∅ : Finset Q)
          else 0 : Rat) : ℝ) * coeff row, ?_⟩
  intro x
  unfold ratLinearMapRealExtension
  change
    (∑ row : ActiveSectorIndex θ 0 0,
      ((compatibleActiveSectorCombinationLinear θ h g
          (piSingleRat (Ω := ActiveSectorIndex θ 0 0) row) x : Rat) : ℝ) *
        coeff row) =
      ∑ row : ActiveSectorIndex θ 0 0,
        ((if signedCountVector x.1 row.1.1 = row.1.2 then
            h.lift (∅ : Finset P) * g.lift (∅ : Finset Q)
          else 0 : Rat) : ℝ) * coeff row
  apply Finset.sum_congr rfl
  intro row _
  rw [compatibleActiveSectorCombinationLinear_piSingle_zero_zero_apply
    (P := P) (Q := Q) θ h g row x]

theorem compatibleHarmonicPairRealSectorOfIndex_scalar_countDependent
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q)
    (hidx : harmonicPairSectorIndexScalar idx)
    {F : CompatibleSignedAllocationState P Q θ → ℝ}
    (hF : compatibleHarmonicPairRealSectorOfIndex θ idx F) :
    compatibleRealCountDependent (P := P) (Q := Q) θ F := by
  rcases idx with ⟨ell, m, h, g⟩
  rcases hidx with ⟨hell, hm⟩
  have hell' : ell = 0 := by simpa using hell
  have hm' : m = 0 := by simpa using hm
  subst ell
  subst m
  rcases hF with ⟨coeff, hcoeff⟩
  rw [hcoeff]
  exact compatibleActiveSectorCombinationLinear_zero_zero_real_countDependent
    (P := P) (Q := Q) θ h g coeff

theorem compatibleActiveSectorCombinationLinear_finiteMeanZero_of_piSingle
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hBasis :
      ∀ row : ActiveSectorIndex θ ell m,
        finiteMeanZero
          (compatibleActiveSectorCombinationLinear θ h g
            (piSingleRat (Ω := ActiveSectorIndex θ ell m) row)))
    (coeff : ActiveSectorIndex θ ell m → Rat) :
    finiteMeanZero
      (compatibleActiveSectorCombinationLinear θ h g coeff) :=
  linearMap_finiteMeanZero_of_piSingle
    (α := ActiveSectorIndex θ ell m)
    (β := CompatibleSignedAllocationState P Q θ)
    (compatibleActiveSectorCombinationLinear θ h g)
    hBasis coeff

theorem compatibleActiveSectorCombinationLinear_finiteMeanZero_of_blockGenerators
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hBlock :
      ∀ row : ActiveSectorIndex θ ell m,
        finiteMeanZero
          (compatibleBlockGenerator θ h g row.1.1 row.1.2))
    (coeff : ActiveSectorIndex θ ell m → Rat) :
    finiteMeanZero
      (compatibleActiveSectorCombinationLinear θ h g coeff) :=
  compatibleActiveSectorCombinationLinear_finiteMeanZero_of_piSingle
    (P := P) (Q := Q) θ h g
    (by
      intro row
      rw [compatibleActiveSectorCombinationLinear_piSingle_eq_compatibleBlockGenerator
        (P := P) (Q := Q) θ h g row]
      exact hBlock row)
    coeff

theorem finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_of_piSingle
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q)
    (hBasis :
      ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
        finiteMeanZero
          (compatibleActiveSectorCombinationLinear θ idx.2.2.1 idx.2.2.2
            (piSingleRat (Ω := ActiveSectorIndex θ idx.1 idx.2.1) row)))
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : f ∈ compatibleHarmonicPairSectorOfIndex θ idx) :
    finiteMeanZero f := by
  rcases compatibleHarmonicPairSectorOfIndex_mem_active
      (P := P) (Q := Q) θ idx hf with ⟨coeff, hcoeff⟩
  rw [hcoeff]
  exact
    compatibleActiveSectorCombinationLinear_finiteMeanZero_of_piSingle
      (P := P) (Q := Q) θ idx.2.2.1 idx.2.2.2 hBasis coeff

theorem finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_of_blockGenerators
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q)
    (hBlock :
      ∀ row : ActiveSectorIndex θ idx.1 idx.2.1,
        finiteMeanZero
          (compatibleBlockGenerator θ idx.2.2.1 idx.2.2.2
            row.1.1 row.1.2))
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hf : f ∈ compatibleHarmonicPairSectorOfIndex θ idx) :
    finiteMeanZero f := by
  rcases compatibleHarmonicPairSectorOfIndex_mem_active
      (P := P) (Q := Q) θ idx hf with ⟨coeff, hcoeff⟩
  rw [hcoeff]
  exact
    compatibleActiveSectorCombinationLinear_finiteMeanZero_of_blockGenerators
      (P := P) (Q := Q) θ idx.2.2.1 idx.2.2.2 hBlock coeff

theorem linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (idx : HarmonicPairSectorIndex P Q)
    (hNonScalar : harmonicPairSectorIndexNonScalar idx)
    {f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat}
    (hf : f ∈ compatibleHarmonicPairSectorOfIndex
        (P := P) (Q := Q) (linearThreeRowParams p q d next) idx) :
    finiteMeanZero f := by
  exact
    finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_of_blockGenerators
      (P := P) (Q := Q) (linearThreeRowParams p q d next) idx
      (by
        intro row
        exact
          linearThreeRowParams_compatibleBlockGenerator_finiteMeanZero_of_nonScalar
            (P := P) (Q := Q) p q d next
            idx.2.2.1 idx.2.2.2 row.1.1 row.1.2
            hp hCardP hCardQ (hnext row.1.1) hNonScalar)
      hf

/-- Coarser degree-bucket version of the non-scalar mean-zero fact.  Once a
degree bucket has `ell ≠ 0` or `m ≠ 0`, every vector in the whole bucket is
mean-zero, because the bucket is the `iSup` of concrete non-scalar
harmonic-pair sectors. -/
theorem linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairDegreeSector_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (deg : HarmonicPairDegreeIndex)
    (hNonScalar : deg.1 ≠ 0 ∨ deg.2 ≠ 0)
    {f : CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next) → Rat}
    (hf : f ∈ compatibleHarmonicPairDegreeSector
        (P := P) (Q := Q) (linearThreeRowParams p q d next) deg) :
    finiteMeanZero f := by
  classical
  let θ := linearThreeRowParams p q d next
  dsimp [compatibleHarmonicPairDegreeSector] at hf
  refine
    Submodule.iSup_induction
      (p := fun idx : {idx : HarmonicPairSectorIndex P Q //
          idx.1 = deg.1 ∧ idx.2.1 = deg.2} =>
        compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1)
      (motive := fun f => finiteMeanZero f)
      hf ?mem ?zero ?add
  · intro idx f hfidx
    have hIdxNonScalar :
        harmonicPairSectorIndexNonScalar (P := P) (Q := Q) idx.1 := by
      rcases hNonScalar with hleft | hright
      · exact Or.inl (by
          intro hzero
          exact hleft (by simpa [idx.2.1] using hzero))
      · exact Or.inr (by
          intro hzero
          exact hright (by simpa [idx.2.2] using hzero))
    exact
      linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext idx.1 hIdxNonScalar hfidx
  · exact
      (finiteMeanZeroSubmodule
        (Ω := CompatibleSignedAllocationState P Q θ)).zero_mem
  · intro f g hf0 hg0
    exact
      (finiteMeanZeroSubmodule
        (Ω := CompatibleSignedAllocationState P Q θ)).add_mem hf0 hg0

/-- The part of the Johnson L2 decomposition that is allowed to come from
Section 5.3.1: projections onto the fine harmonic-pair sectors, with exact finite
support and the usual identity/annihilation properties.  No commutation with
the three-projection operator is assumed here; that is proved below from sector
preservation. -/
structure CompatibleHarmonicPairSectorProjectionDecomposition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  project :
    HarmonicPairSectorIndex P Q →
      (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
        (CompatibleSignedAllocationState P Q θ → Rat)
  finiteSupport :
    (CompatibleSignedAllocationState P Q θ → Rat) →
      Finset (HarmonicPairSectorIndex P Q)
  decomposes :
    ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
      (∑ idx ∈ finiteSupport f, project idx f) = f
  support_project_zero :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        idx ∉ finiteSupport f → project idx f = 0
  project_mem :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        project idx f ∈ compatibleHarmonicPairSectorOfIndex θ idx
  project_id_on_sector :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleHarmonicPairSectorOfIndex θ idx → project idx f = f
  project_zero_on_other :
    ∀ idx idx' : HarmonicPairSectorIndex P Q,
      idx ≠ idx' →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          f ∈ compatibleHarmonicPairSectorOfIndex θ idx' → project idx f = 0
  project_orthogonal :
    ∀ idx idx' : HarmonicPairSectorIndex P Q,
      idx ≠ idx' →
        ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
          finiteInner (project idx f) (project idx' g) = 0

/-- A projection decomposition together with the commutation property needed
for the spectral reduction.  In the concrete three-row model this commutation
is constructed from `CompatibleHarmonicPairSectorProjectionDecomposition` and
sector preservation, rather than assumed. -/
structure CompatibleHarmonicPairSectorProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat)) where
  decomposition : CompatibleHarmonicPairSectorProjectionDecomposition
    (P := P) (Q := Q) θ
  project_commutes :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        decomposition.project idx (T f) = T (decomposition.project idx f)

noncomputable def compatibleSignedThreeProjectionAverageLinear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) :
    (CompatibleSignedAllocationState P Q θ → Rat) →ₗ[Rat]
      (CompatibleSignedAllocationState P Q θ → Rat) :=
  threeProjectionAverageLinear
    (fun i => compatibleRowSigmaKey (P := P) (Q := Q) θ i)

theorem compatibleSignedThreeProjectionAverageLinear_countSimplexDependent_eq_linearCountHeatBathOperator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (G : CountSimplex3 q → Rat)
    (x : CompatibleSignedAllocationState P Q
      (linearThreeRowParams p q d next)) :
    compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (fun y : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) =>
          G (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1)) x =
      linearCountHeatBathOperator p q d next hnext G
        (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1) := by
  change
    (∑ i : Fin 3,
      finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (fun y : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) =>
          G (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ y.1)) x) / 3 =
      linearCountHeatBathOperator p q d next hnext G
        (signedCountSimplexOfCard (P := P) (Q := Q) q hCardQ x.1)
  unfold linearCountHeatBathOperator
  apply congrArg (fun z : Rat => z / 3)
  apply Finset.sum_congr rfl
  intro i _
  exact
    finiteCondExp_compatibleRowSigmaKey_countSimplexDependent_eq_linearCountConditionalProjection
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext G i x

theorem compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_linearCountHeatBathOperatorReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (G : CountSimplex3 q → ℝ)
    (x : CompatibleSignedAllocationState P Q
      (linearThreeRowParams p q d next)) :
    ratLinearMapRealExtension
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (fun y : CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next) =>
          G (compatibleSignedCountKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            q hCardQ y)) x =
      linearCountHeatBathOperatorReal p q d next hnext G
        (compatibleSignedCountKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
          q hCardQ x) := by
  classical
  let θ := linearThreeRowParams p q d next
  let key : CompatibleSignedAllocationState P Q θ → CountSimplex3 q :=
    compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ
  let S := linearCountHeatBathOperatorLinear p q d next hnext
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  have hRat :
      ∀ F : CountSimplex3 q → Rat,
        T (pullbackLinearRat key F) =
          pullbackLinearRat key (S F) := by
    intro F
    funext y
    dsimp [T, S, key, pullbackLinearRat]
    rw [linearCountHeatBathOperatorLinear_apply]
    exact
      compatibleSignedThreeProjectionAverageLinear_countSimplexDependent_eq_linearCountHeatBathOperator
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext F y
  have hReal :=
    ratLinearMapRealExtension_intertwines_pullback
      (key := key) S T hRat G
  exact congrFun hReal x

noncomputable def compatibleRowRangeSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (i : Fin 3) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  finiteCondExpRangeSubmodule
    (Ω := CompatibleSignedAllocationState P Q θ)
    (compatibleRowSigmaKey (P := P) (Q := Q) θ i)

noncomputable def compatibleRowSpaceSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) :
    Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
  threeProjectionRowSpaceSubmodule
    (Ω := CompatibleSignedAllocationState P Q θ)
    (fun i => compatibleRowSigmaKey (P := P) (Q := Q) θ i)

noncomputable def compatibleRowSpaceRealSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) :
    Submodule ℝ (CompatibleSignedAllocationState P Q θ → ℝ) :=
  ratSubmoduleRealSpan
    (Ω := CompatibleSignedAllocationState P Q θ)
    (compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)

theorem compatibleSignedThreeProjectionAverageLinear_mem_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (f : CompatibleSignedAllocationState P Q θ → Rat) :
    compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ f ∈
      compatibleRowSpaceSubmodule (P := P) (Q := Q) θ := by
  exact
    threeProjectionAverageLinear_mem_rowSpace
      (Ω := CompatibleSignedAllocationState P Q θ)
      (key := fun i => compatibleRowSigmaKey (P := P) (Q := Q) θ i)
      f

theorem compatibleSignedThreeProjectionAverageLinear_real_mem_rowSpace
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (F : CompatibleSignedAllocationState P Q θ → ℝ) :
    ratLinearMapRealExtension
        (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ) F ∈
      compatibleRowSpaceRealSubmodule (P := P) (Q := Q) θ := by
  exact
    ratLinearMapRealExtension_mem_ratSubmoduleRealSpan
      (U := ⊤)
      (V := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ)
      (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
      (by
        intro f _hf
        exact compatibleSignedThreeProjectionAverageLinear_mem_rowSpace
          (P := P) (Q := Q) θ f)
      (ratSubmoduleRealSpan_top
        (Ω := CompatibleSignedAllocationState P Q θ) F)

def compatibleOrthogonalToRowSpaces
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (f : CompatibleSignedAllocationState P Q θ → Rat) : Prop :=
  ∀ i : Fin 3,
    finiteOrthogonalToSubmodule
      (Ω := CompatibleSignedAllocationState P Q θ)
      (compatibleRowRangeSubmodule (P := P) (Q := Q) θ i) f

theorem compatibleSignedThreeProjectionAverageLinear_eq_zero_of_orthogonalToRowSpaces
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    {f : CompatibleSignedAllocationState P Q θ → Rat}
    (hOrth : compatibleOrthogonalToRowSpaces (P := P) (Q := Q) θ f) :
    compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ f = 0 := by
  exact
    threeProjectionAverageLinear_eq_zero_of_orthogonalToRows
      (Ω := CompatibleSignedAllocationState P Q θ)
      (key := fun i => compatibleRowSigmaKey (P := P) (Q := Q) θ i)
      hOrth

theorem compatibleSignedThreeProjectionAverageLinear_selfAdjoint
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (f g : CompatibleSignedAllocationState P Q θ → Rat) :
    finiteInner f (compatibleSignedThreeProjectionAverageLinear θ g) =
      finiteInner (compatibleSignedThreeProjectionAverageLinear θ f) g := by
  exact threeProjectionAverage_selfAdjoint
    (Ω := CompatibleSignedAllocationState P Q θ)
    (key := fun i => compatibleRowSigmaKey (P := P) (Q := Q) θ i)
    f g

theorem compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) :
    ∀ F : EuclideanSpace ℝ (CompatibleSignedAllocationState P Q θ),
      finiteMeanZeroEuclidean F →
        finiteMeanZeroEuclidean
          (ratLinearMapEuclideanExtension
            (Ω := CompatibleSignedAllocationState P Q θ)
            (compatibleSignedThreeProjectionAverageLinear
              (P := P) (Q := Q) θ) F) :=
  threeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
    (Ω := CompatibleSignedAllocationState P Q θ)
    (fun i => compatibleRowSigmaKey (P := P) (Q := Q) θ i)

theorem compatibleSignedThreeProjectionAverageLinear_operatorGap_ge_one_third_of_canonicalRealSpectral
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (hPreserve :
      ∀ F : EuclideanSpace ℝ (CompatibleSignedAllocationState P Q θ),
        finiteMeanZeroEuclidean F →
          finiteMeanZeroEuclidean
            (ratLinearMapEuclideanExtension
              (Ω := CompatibleSignedAllocationState P Q θ)
              (compatibleSignedThreeProjectionAverageLinear
                (P := P) (Q := Q) θ) F))
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction
            (Ω := CompatibleSignedAllocationState P Q θ)
            (ratLinearMapEuclideanExtension
              (Ω := CompatibleSignedAllocationState P Q θ)
              (compatibleSignedThreeProjectionAverageLinear
                (P := P) (Q := Q) θ))
            hPreserve) μ →
            μ ≤ (((2 : Rat) / 3 : Rat) : ℝ)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q θ)
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) θ f)
      ((1 : Rat) / 3) :=
  operatorSpectralGapAtLeast_of_canonicalEuclideanMeanZeroSpectral
    (Ω := CompatibleSignedAllocationState P Q θ)
    (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
    (bound := (2 : Rat) / 3)
    (gap := (1 : Rat) / 3)
    (by norm_num)
      (compatibleSignedThreeProjectionAverageLinear_selfAdjoint
        (P := P) (Q := Q) θ)
    hPreserve hEig

theorem compatibleSignedThreeProjectionAverageLinear_operatorGap_ge_one_third_of_canonicalRealEigenUpper
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (finiteMeanZeroEuclideanRestriction
            (Ω := CompatibleSignedAllocationState P Q θ)
            (ratLinearMapEuclideanExtension
              (Ω := CompatibleSignedAllocationState P Q θ)
              (compatibleSignedThreeProjectionAverageLinear
                (P := P) (Q := Q) θ))
            (compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
              (P := P) (Q := Q) θ)) μ →
            μ ≤ (((2 : Rat) / 3 : Rat) : ℝ)) :
    OperatorSpectralGapAtLeast
      (Ω := CompatibleSignedAllocationState P Q θ)
      (fun f =>
        compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) θ f)
      ((1 : Rat) / 3) :=
  compatibleSignedThreeProjectionAverageLinear_operatorGap_ge_one_third_of_canonicalRealSpectral
    (P := P) (Q := Q) θ
    (compatibleSignedThreeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
      (P := P) (Q := Q) θ)
    hEig

/-- Packaged projection-resolution input used by the harmonic-sector-to-final assembly:
orthogonal fine-sector projections, plus the fact that each sector projection
preserves global mean-zero.  Commutation with the three-projection operator is
proved later from sector preservation, so it is deliberately not a field here.
-/
structure ProjectionResolutionCompatibleProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  decomposition :
    CompatibleHarmonicPairSectorProjectionDecomposition (P := P) (Q := Q) θ
  project_mean_zero :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        finiteMeanZero f → finiteMeanZero (decomposition.project idx f)

/-- Packaged Section 5.2 scalar/count-sector input in the eigenvalue form used
by the certificate route.  Non-scalar sectors are not included: those are
proved in Section 5.3/5.4 harmonic-sector by the coefficient-matrix argument. -/
structure ScalarCountSectorEigenData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  scalar_eigen_upper :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexScalar idx →
        ∀ lambdaK : Rat,
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f →
              f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
                f ≠ 0 →
                  compatibleSignedThreeProjectionAverageLinear θ f =
                    (fun x => lambdaK * f x) →
                    lambdaK ≤ (2 : Rat) / 3

/-- Packaged Section 5.2 scalar/count-sector input in Rayleigh form.  This is
the form used by the final assembly when we avoid the global finite spectral
decomposition bridge. -/
structure ScalarCountSectorRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  scalar_rayleigh_upper :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexScalar idx →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f →
            f ∈ compatibleHarmonicPairSectorOfIndex θ idx →
              finiteInner f (compatibleSignedThreeProjectionAverageLinear θ f) ≤
                ((2 : Rat) / 3) * finiteInner f f

/-- Packaged constant-sector variant of projection-resolution.  This is the sharper
mean-zero interface for the final Section 5.3/5.4 harmonic-sector closure when scalar sectors are
known to be exactly the constant/count sector: every scalar-sector projection
of a global mean-zero function vanishes. -/
structure ProjectionResolutionConstantSectorProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  decomposition :
    CompatibleHarmonicPairSectorProjectionDecomposition (P := P) (Q := Q) θ
  project_mean_zero :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        finiteMeanZero f → finiteMeanZero (decomposition.project idx f)
  scalar_mean_zero :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexScalar idx →
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → decomposition.project idx f = 0

noncomputable def ProjectionResolutionConstantSectorProjectionData.toCompatibleProjectionData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (PR : ProjectionResolutionConstantSectorProjectionData (P := P) (Q := Q) θ) :
    ProjectionResolutionCompatibleProjectionData (P := P) (Q := Q) θ where
  decomposition := PR.decomposition
  project_mean_zero := PR.project_mean_zero

/-- Real version of the Section 5.2 scalar/count-sector input.  This is the
interface needed by the canonical real spectral route, where eigenvectors may
have irrational coordinates. -/
structure ScalarCountSectorRealEigenData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  scalar_real_eigen_upper :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexScalar idx →
        ∀ lambdaK : ℝ,
          ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
            finiteMeanZeroReal F →
              compatibleHarmonicPairRealSectorOfIndex θ idx F →
                F ≠ 0 →
                  ratLinearMapRealExtension
                      (compatibleSignedThreeProjectionAverageLinear θ) F =
                    (fun x => lambdaK * F x) →
                    lambdaK ≤ (2 : ℝ) / 3

/-- Real Rayleigh-form Section 5.2 scalar/count-sector input.  This is closer to
the Dirichlet-form statement in Section 5 than the eigenvector interface:
the eigenvalue package follows from it by testing the Rayleigh inequality on an
eigenfunction and dividing by its positive squared norm. -/
structure ScalarCountSectorRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  scalar_real_rayleigh_upper :
    ∀ idx : HarmonicPairSectorIndex P Q,
      harmonicPairSectorIndexScalar idx →
        ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
          finiteMeanZeroReal F →
            compatibleHarmonicPairRealSectorOfIndex θ idx F →
              finiteInnerReal F
                  (ratLinearMapRealExtension
                    (compatibleSignedThreeProjectionAverageLinear θ) F) ≤
                ((2 : ℝ) / 3) * finiteInnerReal F F

/-- The multiplicity-weighted inner product on count-simplex functions obtained
by pushing forward the uniform measure on the compatible signed-allocation
state space through the signed count map. -/
noncomputable def compatibleCountWeightedInnerReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (q : Nat) (hCardQ : Fintype.card Q = q)
    (F G : CountSimplex3 q → ℝ) : ℝ :=
  fiberWeightedInnerReal
    (Ω := CompatibleSignedAllocationState P Q θ)
    (compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ) F G

/-- Mean-zero on the count simplex with the same multiplicity weights. -/
def compatibleCountWeightedMeanZeroReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (q : Nat) (hCardQ : Fintype.card Q = q)
    (F : CountSimplex3 q → ℝ) : Prop :=
  fiberWeightedMeanZeroReal
    (Ω := CompatibleSignedAllocationState P Q θ)
    (compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ) F

/-- The explicit scalar-count weight expected from the compatible three-row
fiber cardinalities, up to the global constant `p! q!`: for count vector `x`
and row excesses `d`, the nonconstant factor is
`∏ᵢ 1 / (xᵢ! (xᵢ + dᵢ)!)`. -/
noncomputable def linearCountBesselWeightReal
    {q : Nat} (d : Fin 3 → Nat) (x : CountSimplex3 q) : ℝ :=
  (besselWeight d (fun i => countCoord i x) : ℝ)

theorem linearCountBesselWeightReal_nonneg
    {q : Nat} (d : Fin 3 → Nat) (x : CountSimplex3 q) :
    0 ≤ linearCountBesselWeightReal d x := by
  unfold linearCountBesselWeightReal
  exact_mod_cast besselWeight_nonneg d (fun i => countCoord i x)

theorem linearCountBesselWeightReal_pos
    {q : Nat} (d : Fin 3 → Nat) (x : CountSimplex3 q) :
    0 < linearCountBesselWeightReal d x := by
  unfold linearCountBesselWeightReal
  exact_mod_cast besselWeight_pos d (fun i => countCoord i x)

noncomputable def linearCountBesselWeightedSumReal
    {q : Nat} (d : Fin 3 → Nat) (F : CountSimplex3 q → ℝ) : ℝ :=
  ∑ x : CountSimplex3 q, linearCountBesselWeightReal d x * F x

noncomputable def linearCountBesselWeightedInnerReal
    {q : Nat} (d : Fin 3 → Nat)
    (F G : CountSimplex3 q → ℝ) : ℝ :=
  ∑ x : CountSimplex3 q, linearCountBesselWeightReal d x * F x * G x

theorem linearCountBesselWeightedInnerReal_self_nonneg
    {q : Nat} (d : Fin 3 → Nat) (F : CountSimplex3 q → ℝ) :
    0 ≤ linearCountBesselWeightedInnerReal d F F := by
  classical
  unfold linearCountBesselWeightedInnerReal
  apply Finset.sum_nonneg
  intro x _
  have hw : 0 ≤ linearCountBesselWeightReal d x :=
    linearCountBesselWeightReal_nonneg d x
  have hsq : 0 ≤ F x * F x := mul_self_nonneg (F x)
  nlinarith

theorem linearCountBesselWeightedInnerReal_self_eq_zero_iff
    {q : Nat} (d : Fin 3 → Nat) (F : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedInnerReal d F F = 0 ↔ F = 0 := by
  classical
  unfold linearCountBesselWeightedInnerReal
  constructor
  · intro hsum
    have hNonneg :
        ∀ x ∈ (Finset.univ : Finset (CountSimplex3 q)),
          0 ≤ linearCountBesselWeightReal d x * F x * F x := by
      intro x _
      have hw : 0 ≤ linearCountBesselWeightReal d x :=
        linearCountBesselWeightReal_nonneg d x
      have hsq : 0 ≤ F x * F x := mul_self_nonneg (F x)
      nlinarith
    have hTermZero :
        ∀ x ∈ (Finset.univ : Finset (CountSimplex3 q)),
          linearCountBesselWeightReal d x * F x * F x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hsum
    funext x
    have hx := hTermZero x (Finset.mem_univ x)
    have hwne : linearCountBesselWeightReal d x ≠ 0 :=
      ne_of_gt (linearCountBesselWeightReal_pos d x)
    rcases mul_eq_zero.mp hx with hWeightTimes | hFx
    · exact (mul_eq_zero.mp hWeightTimes).resolve_left hwne
    · exact hFx
  · intro hF
    simp [hF]

theorem linearCountBesselWeightedInnerReal_self_pos_of_ne_zero
    {q : Nat} (d : Fin 3 → Nat) {F : CountSimplex3 q → ℝ}
    (hF : F ≠ 0) :
    0 < linearCountBesselWeightedInnerReal d F F := by
  have hNonneg := linearCountBesselWeightedInnerReal_self_nonneg d F
  have hNe :
      linearCountBesselWeightedInnerReal d F F ≠ 0 := by
    intro hZero
    exact hF
      ((linearCountBesselWeightedInnerReal_self_eq_zero_iff d F).mp hZero)
  exact lt_of_le_of_ne hNonneg (Ne.symm hNe)

theorem linearCountBesselWeightedInnerReal_self_pos_iff
    {q : Nat} (d : Fin 3 → Nat) (F : CountSimplex3 q → ℝ) :
    0 < linearCountBesselWeightedInnerReal d F F ↔ F ≠ 0 := by
  constructor
  · intro hpos hF
    have hZero :
        linearCountBesselWeightedInnerReal d F F = 0 :=
      (linearCountBesselWeightedInnerReal_self_eq_zero_iff d F).mpr hF
    linarith
  · exact linearCountBesselWeightedInnerReal_self_pos_of_ne_zero d

theorem linearCountBesselWeightedInnerReal_comm
    {q : Nat} (d : Fin 3 → Nat)
    (F G : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedInnerReal d F G =
      linearCountBesselWeightedInnerReal d G F := by
  classical
  unfold linearCountBesselWeightedInnerReal
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem linearCountBesselWeightedInnerReal_add_left
    {q : Nat} (d : Fin 3 → Nat)
    (F G H : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedInnerReal d (F + G) H =
      linearCountBesselWeightedInnerReal d F H +
        linearCountBesselWeightedInnerReal d G H := by
  classical
  unfold linearCountBesselWeightedInnerReal
  calc
    (∑ x : CountSimplex3 q,
      linearCountBesselWeightReal d x * (F + G) x * H x)
        =
      ∑ x : CountSimplex3 q,
        (linearCountBesselWeightReal d x * F x * H x +
          linearCountBesselWeightReal d x * G x * H x) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [Pi.add_apply]
        ring
    _ =
      (∑ x : CountSimplex3 q,
        linearCountBesselWeightReal d x * F x * H x) +
      (∑ x : CountSimplex3 q,
        linearCountBesselWeightReal d x * G x * H x) := by
        rw [Finset.sum_add_distrib]

theorem linearCountBesselWeightedInnerReal_add_right
    {q : Nat} (d : Fin 3 → Nat)
    (F G H : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedInnerReal d F (G + H) =
      linearCountBesselWeightedInnerReal d F G +
        linearCountBesselWeightedInnerReal d F H := by
  rw [linearCountBesselWeightedInnerReal_comm d F (G + H),
    linearCountBesselWeightedInnerReal_add_left,
    linearCountBesselWeightedInnerReal_comm d G F,
    linearCountBesselWeightedInnerReal_comm d H F]

theorem linearCountBesselWeightedInnerReal_smul_left
    {q : Nat} (d : Fin 3 → Nat)
    (c : ℝ) (F G : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedInnerReal d (c • F) G =
      c * linearCountBesselWeightedInnerReal d F G := by
  classical
  unfold linearCountBesselWeightedInnerReal
  calc
    (∑ x : CountSimplex3 q,
      linearCountBesselWeightReal d x * (c • F) x * G x)
        =
      ∑ x : CountSimplex3 q,
        c * (linearCountBesselWeightReal d x * F x * G x) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    _ =
      c * ∑ x : CountSimplex3 q,
        linearCountBesselWeightReal d x * F x * G x := by
        rw [Finset.mul_sum]

theorem linearCountBesselWeightedInnerReal_smul_right
    {q : Nat} (d : Fin 3 → Nat)
    (c : ℝ) (F G : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedInnerReal d F (c • G) =
      c * linearCountBesselWeightedInnerReal d F G := by
  rw [linearCountBesselWeightedInnerReal_comm d F (c • G),
    linearCountBesselWeightedInnerReal_smul_left,
    linearCountBesselWeightedInnerReal_comm d G F]

noncomputable def linearCountBesselWeightedToEuclideanLinear
    {q : Nat} (d : Fin 3 → Nat) :
    (CountSimplex3 q → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (CountSimplex3 q) where
  toFun F :=
    functionToEuclidean fun x : CountSimplex3 q =>
      Real.sqrt (linearCountBesselWeightReal d x) * F x
  map_add' F G := by
    ext x
    simp [functionToEuclidean, PiLp.add_apply, mul_add]
  map_smul' c F := by
    ext x
    simp [functionToEuclidean, PiLp.smul_apply, smul_eq_mul]
    ring_nf

noncomputable def linearCountBesselWeightedFromEuclideanLinear
    {q : Nat} (d : Fin 3 → Nat) :
    EuclideanSpace ℝ (CountSimplex3 q) →ₗ[ℝ] (CountSimplex3 q → ℝ) where
  toFun U := fun x : CountSimplex3 q =>
    U x / Real.sqrt (linearCountBesselWeightReal d x)
  map_add' U V := by
    funext x
    simp only [Pi.add_apply, PiLp.add_apply]
    ring_nf
  map_smul' c U := by
    funext x
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring_nf

theorem linearCountBesselWeightedFrom_toEuclidean
    {q : Nat} (d : Fin 3 → Nat) (F : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedFromEuclideanLinear d
        (linearCountBesselWeightedToEuclideanLinear d F) = F := by
  funext x
  unfold linearCountBesselWeightedFromEuclideanLinear
    linearCountBesselWeightedToEuclideanLinear functionToEuclidean
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hsqrt_ne :
      Real.sqrt (linearCountBesselWeightReal d x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos
      (linearCountBesselWeightReal_pos d x))
  field_simp [hsqrt_ne]

theorem linearCountBesselWeightedTo_fromEuclidean
    {q : Nat} (d : Fin 3 → Nat)
    (U : EuclideanSpace ℝ (CountSimplex3 q)) :
    linearCountBesselWeightedToEuclideanLinear d
        (linearCountBesselWeightedFromEuclideanLinear d U) = U := by
  ext x
  unfold linearCountBesselWeightedFromEuclideanLinear
    linearCountBesselWeightedToEuclideanLinear functionToEuclidean
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  have hsqrt_ne :
      Real.sqrt (linearCountBesselWeightReal d x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos
      (linearCountBesselWeightReal_pos d x))
  field_simp [hsqrt_ne]

theorem linearCountBesselWeightedToEuclidean_inner
    {q : Nat} (d : Fin 3 → Nat)
    (F G : CountSimplex3 q → ℝ) :
    finiteInnerEuclidean
        (linearCountBesselWeightedToEuclideanLinear d F)
        (linearCountBesselWeightedToEuclideanLinear d G) =
      linearCountBesselWeightedInnerReal d F G := by
  classical
  unfold finiteInnerEuclidean linearCountBesselWeightedInnerReal
    linearCountBesselWeightedToEuclideanLinear functionToEuclidean
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro x _
  let w : ℝ := linearCountBesselWeightReal d x
  change
    (Real.sqrt w * F x) * (Real.sqrt w * G x) =
      w * F x * G x
  have hw : 0 ≤ w := linearCountBesselWeightReal_nonneg d x
  have hsqrt : Real.sqrt w * Real.sqrt w = w := by
    simpa [pow_two] using Real.sq_sqrt hw
  calc
    (Real.sqrt w * F x) * (Real.sqrt w * G x) =
        (Real.sqrt w * Real.sqrt w) * F x * G x := by ring
    _ = w * F x * G x := by rw [hsqrt]

def linearCountBesselWeightedEuclideanMeanZero
    {q : Nat} (d : Fin 3 → Nat)
    (U : EuclideanSpace ℝ (CountSimplex3 q)) : Prop :=
  ∑ x : CountSimplex3 q,
    Real.sqrt (linearCountBesselWeightReal d x) * U x = 0

def linearCountBesselWeightedEuclideanMeanZeroSubmodule
    {q : Nat} (d : Fin 3 → Nat) :
    Submodule ℝ (EuclideanSpace ℝ (CountSimplex3 q)) where
  carrier := {U | linearCountBesselWeightedEuclideanMeanZero d U}
  zero_mem' := by
    unfold linearCountBesselWeightedEuclideanMeanZero
    simp
  add_mem' := by
    intro U V hU hV
    unfold linearCountBesselWeightedEuclideanMeanZero at *
    calc
      (∑ x : CountSimplex3 q,
        Real.sqrt (linearCountBesselWeightReal d x) * (U x + V x))
          =
        (∑ x : CountSimplex3 q,
          Real.sqrt (linearCountBesselWeightReal d x) * U x) +
        (∑ x : CountSimplex3 q,
          Real.sqrt (linearCountBesselWeightReal d x) * V x) := by
          simp [mul_add, Finset.sum_add_distrib]
      _ = 0 := by rw [hU, hV]; ring
  smul_mem' := by
    intro c U hU
    unfold linearCountBesselWeightedEuclideanMeanZero at *
    calc
      (∑ x : CountSimplex3 q,
        Real.sqrt (linearCountBesselWeightReal d x) * (c * U x))
          =
        c *
          (∑ x : CountSimplex3 q,
            Real.sqrt (linearCountBesselWeightReal d x) * U x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = 0 := by rw [hU]; ring

def linearCountBesselWeightedMeanZeroReal
    {q : Nat} (d : Fin 3 → Nat) (F : CountSimplex3 q → ℝ) : Prop :=
  linearCountBesselWeightedSumReal d F = 0

theorem linearCountBesselWeightedEuclideanMeanZero_toEuclidean_iff
    {q : Nat} (d : Fin 3 → Nat) (F : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedEuclideanMeanZero d
        (linearCountBesselWeightedToEuclideanLinear d F) ↔
      linearCountBesselWeightedMeanZeroReal d F := by
  classical
  unfold linearCountBesselWeightedEuclideanMeanZero
    linearCountBesselWeightedMeanZeroReal linearCountBesselWeightedSumReal
    linearCountBesselWeightedToEuclideanLinear functionToEuclidean
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  have hsum :
      (∑ x : CountSimplex3 q,
        Real.sqrt (linearCountBesselWeightReal d x) *
          (Real.sqrt (linearCountBesselWeightReal d x) * F x)) =
      ∑ x : CountSimplex3 q, linearCountBesselWeightReal d x * F x := by
    apply Finset.sum_congr rfl
    intro x _
    let w : ℝ := linearCountBesselWeightReal d x
    change Real.sqrt w * (Real.sqrt w * F x) = w * F x
    have hw : 0 ≤ w := linearCountBesselWeightReal_nonneg d x
    have hsqrt : Real.sqrt w * Real.sqrt w = w := by
      simpa [pow_two] using Real.sq_sqrt hw
    calc
      Real.sqrt w * (Real.sqrt w * F x) =
          (Real.sqrt w * Real.sqrt w) * F x := by ring
      _ = w * F x := by rw [hsqrt]
  rw [hsum]

theorem linearCountBesselWeightedMeanZeroReal_fromEuclidean_iff
    {q : Nat} (d : Fin 3 → Nat)
    (U : EuclideanSpace ℝ (CountSimplex3 q)) :
    linearCountBesselWeightedMeanZeroReal d
        (linearCountBesselWeightedFromEuclideanLinear d U) ↔
      linearCountBesselWeightedEuclideanMeanZero d U := by
  have h :=
    linearCountBesselWeightedEuclideanMeanZero_toEuclidean_iff d
      (linearCountBesselWeightedFromEuclideanLinear d U)
  rw [linearCountBesselWeightedTo_fromEuclidean] at h
  exact h.symm

noncomputable def linearCountBesselEuclideanConjugateOperator
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    EuclideanSpace ℝ (CountSimplex3 q) →ₗ[ℝ]
      EuclideanSpace ℝ (CountSimplex3 q) :=
  (linearCountBesselWeightedToEuclideanLinear d).comp
    ((linearCountHeatBathOperatorReal p q d next hnext).comp
      (linearCountBesselWeightedFromEuclideanLinear d))

theorem linearCountBesselEuclideanConjugateOperator_apply_toEuclidean
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (G : CountSimplex3 q → ℝ) :
    linearCountBesselEuclideanConjugateOperator p q d next hnext
        (linearCountBesselWeightedToEuclideanLinear d G) =
      linearCountBesselWeightedToEuclideanLinear d
        (linearCountHeatBathOperatorReal p q d next hnext G) := by
  simp [linearCountBesselEuclideanConjugateOperator,
    linearCountBesselWeightedFrom_toEuclidean]

theorem linearCountBesselWeightedTotalWeightReal_pos
    {q : Nat} (d : Fin 3 → Nat) :
    0 < linearCountBesselWeightedSumReal d
      (fun _ : CountSimplex3 q => (1 : ℝ)) := by
  classical
  let x0 : CountSimplex3 q :=
    countSimplex3WithCoord (N := q) (0 : Fin 3) q le_rfl
  unfold linearCountBesselWeightedSumReal
  have hNonneg :
      ∀ x ∈ (Finset.univ : Finset (CountSimplex3 q)),
        0 ≤ linearCountBesselWeightReal d x *
          (fun _ : CountSimplex3 q => (1 : ℝ)) x := by
    intro x _
    exact le_of_lt
      (mul_pos (linearCountBesselWeightReal_pos d x) zero_lt_one)
  have hTermPos :
      0 < linearCountBesselWeightReal d x0 *
          (fun _ : CountSimplex3 q => (1 : ℝ)) x0 := by
    exact mul_pos (linearCountBesselWeightReal_pos d x0) zero_lt_one
  have hTermLe :
      linearCountBesselWeightReal d x0 *
          (fun _ : CountSimplex3 q => (1 : ℝ)) x0 ≤
        ∑ x : CountSimplex3 q,
          linearCountBesselWeightReal d x *
            (fun _ : CountSimplex3 q => (1 : ℝ)) x := by
    exact Finset.single_le_sum hNonneg (Finset.mem_univ x0)
  exact lt_of_lt_of_le hTermPos hTermLe

theorem linearCountBesselWeightedSumReal_const
    {q : Nat} (d : Fin 3 → Nat) (c : ℝ) :
    linearCountBesselWeightedSumReal d
        (fun _ : CountSimplex3 q => c) =
      linearCountBesselWeightedSumReal d
        (fun _ : CountSimplex3 q => (1 : ℝ)) * c := by
  classical
  unfold linearCountBesselWeightedSumReal
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem linearCountBesselWeightedMeanZeroReal_const_iff
    {q : Nat} (d : Fin 3 → Nat) (c : ℝ) :
    linearCountBesselWeightedMeanZeroReal d
        (fun _ : CountSimplex3 q => c) ↔ c = 0 := by
  constructor
  · intro h
    unfold linearCountBesselWeightedMeanZeroReal at h
    rw [linearCountBesselWeightedSumReal_const] at h
    exact
      (mul_eq_zero.mp h).resolve_left
        (ne_of_gt (linearCountBesselWeightedTotalWeightReal_pos
          (q := q) d))
  · intro hc
    unfold linearCountBesselWeightedMeanZeroReal linearCountBesselWeightedSumReal
    simp [hc]

theorem linearCountBesselWeightedMeanZeroReal_exists_ne_of_ne_zero
    {q : Nat} {d : Fin 3 → Nat} {F : CountSimplex3 q → ℝ}
    (hMean : linearCountBesselWeightedMeanZeroReal d F)
    (hNe : F ≠ 0) :
    ∃ x y : CountSimplex3 q, F x ≠ F y := by
  classical
  by_contra hConst
  have hAll : ∀ x y : CountSimplex3 q, F x = F y := by
    intro x y
    by_contra hxy
    exact hConst ⟨x, y, hxy⟩
  let x0 : CountSimplex3 q :=
    countSimplex3WithCoord (N := q) (0 : Fin 3) q le_rfl
  have hFconst : F = fun _ : CountSimplex3 q => F x0 := by
    funext x
    exact hAll x x0
  have hx0_zero : F x0 = 0 := by
    have hConstMean :
        linearCountBesselWeightedMeanZeroReal d
          (fun _ : CountSimplex3 q => F x0) := by
      rwa [← hFconst]
    exact
      (linearCountBesselWeightedMeanZeroReal_const_iff
        (q := q) d (F x0)).mp hConstMean
  have hFzero : F = 0 := by
    funext x
    rw [hAll x x0, hx0_zero]
    rfl
  exact hNe hFzero

/-- Real eigenvalue upper bound for the linear count heat-bath operator on the
explicit Bessel-weighted mean-zero subspace. -/
def LinearCountBesselRealEigenvalueUpper
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (bound : ℝ) : Prop :=
  ∀ μ : ℝ, ∀ G : CountSimplex3 q → ℝ,
    linearCountBesselWeightedMeanZeroReal d G →
      G ≠ 0 →
        linearCountHeatBathOperatorReal p q d next hnext G =
          (fun x => μ * G x) →
            μ ≤ bound

theorem linearCountBesselRealEigenvalueUpper_of_real_lipschitz_contraction
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {hnext : ∀ i : Fin 3, next i ∈ remainingRows i}
    {c : ℝ}
    (hContract : LinearCountHeatBathContractsReal p q d next hnext c) :
    LinearCountBesselRealEigenvalueUpper p q d next hnext c := by
  intro μ G hG0 hGne hEig
  have hNonconst : FunctionNonconstantReal G :=
    linearCountBesselWeightedMeanZeroReal_exists_ne_of_ne_zero hG0 hGne
  rcases exactLipschitzWitnessReal_of_nonconstant
      (Ω := CountSimplex3 q)
      (dist := countGraphDistance (N := q))
      (f := G)
      (countGraphDistance_nonnegative (N := q))
      (countGraphDistance_separates (N := q))
      hNonconst with ⟨L, ⟨hL⟩⟩
  exact real_eigenvalue_le_of_lipschitz_contraction hContract hL hEig

/-- The exact weighted count-chain Rayleigh statement with the compatible
fiber weights replaced by the explicit Bessel/multinomial factor.  This is the
analytic Section 5.2 scalar-count target after separating out the global count-fiber
cardinality formula. -/
structure ScalarCountSectorLinearCountBesselRealRayleighData
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) where
  count_bessel_real_rayleigh_upper :
    ∀ G : CountSimplex3 q → ℝ,
      linearCountBesselWeightedMeanZeroReal d G →
        linearCountBesselWeightedInnerReal d G
            (linearCountHeatBathOperatorReal p q d next hnext G) ≤
          ((2 : ℝ) / 3) *
            linearCountBesselWeightedInnerReal d G G

/-- Purely enumerative bridge for Section 5.2 scalar-count: the pushforward
fiber multiplicities of the compatible signed-allocation state space are a
positive global scalar multiple of the explicit Bessel count weight. -/
structure ScalarCountSectorCompatibleCountBesselWeightProportionalData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardQ : Fintype.card Q = q) where
  scale : ℝ
  scale_pos : 0 < scale
  weighted_sum_eq :
    ∀ F : CountSimplex3 q → ℝ,
      fiberWeightedSumReal
          (Ω := CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next))
          (compatibleSignedCountKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
          F =
        scale * linearCountBesselWeightedSumReal d F
  weighted_inner_eq :
    ∀ F G : CountSimplex3 q → ℝ,
      compatibleCountWeightedInnerReal
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
          q hCardQ F G =
        scale * linearCountBesselWeightedInnerReal d F G

/-- Pointwise version of the same enumerative input.  This is the concrete
fiber-cardinality formula one needs to prove by choosing the three `P`-row
parts and the three `Q`-row parts with prescribed sizes. -/
structure ScalarCountSectorCompatibleCountBesselPointwiseFiberData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardQ : Fintype.card Q = q) where
  scale : ℝ
  scale_pos : 0 < scale
  fiber_card_eq :
    ∀ x : CountSimplex3 q,
      ((fiberFinset
          (Ω := CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next))
          (compatibleSignedCountKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
          x).card : ℝ) =
        scale * linearCountBesselWeightReal d x

theorem linearCompatibleCountFiber_card_eq_factorial_besselWeightReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (x : CountSimplex3 q) :
    ((fiberFinset
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (compatibleSignedCountKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
        x).card : ℝ) =
      (((Nat.factorial p * Nat.factorial q : Nat) : ℝ) *
        linearCountBesselWeightReal d x) := by
  classical
  have hFiber :
      (linearCountKeyFiberChoices (P := P) (Q := Q) d x).card =
        (fiberFinset
          (Ω := CompatibleSignedAllocationState P Q
            (linearThreeRowParams p q d next))
          (compatibleSignedCountKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
          x).card :=
    linearCountKeyFiberChoices_card_eq_fiber
      (P := P) (Q := Q) p q d next x hp hCardP hCardQ
  have hChoicesRat :
      ((linearCountKeyFiberChoices (P := P) (Q := Q) d x).card : Rat) =
        (((Nat.factorial p * Nat.factorial q : Nat) : Rat) *
          besselWeight d (fun i => countCoord i x)) :=
    linearCountKeyFiberChoices_card_eq_factorial_besselWeight
      (P := P) (Q := Q) p q d x hp hCardP hCardQ
  have hChoicesReal :
      ((linearCountKeyFiberChoices (P := P) (Q := Q) d x).card : ℝ) =
        (((Nat.factorial p * Nat.factorial q : Nat) : ℝ) *
          linearCountBesselWeightReal d x) := by
    have hcast := congrArg (fun r : Rat => (r : ℝ)) hChoicesRat
    simpa [linearCountBesselWeightReal, Nat.cast_mul] using hcast
  calc
    ((fiberFinset
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (compatibleSignedCountKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) q hCardQ)
        x).card : ℝ)
        =
      ((linearCountKeyFiberChoices (P := P) (Q := Q) d x).card : ℝ) := by
        exact_mod_cast hFiber.symm
    _ =
      (((Nat.factorial p * Nat.factorial q : Nat) : ℝ) *
        linearCountBesselWeightReal d x) := hChoicesReal

noncomputable def ScalarCountSectorCompatibleCountBesselPointwiseFiberData.of_linear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q) :
    ScalarCountSectorCompatibleCountBesselPointwiseFiberData
      (P := P) (Q := Q) p q d next hCardQ where
  scale := ((Nat.factorial p * Nat.factorial q : Nat) : ℝ)
  scale_pos := by
    exact_mod_cast
      Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)
  fiber_card_eq := by
    intro x
    exact
      linearCompatibleCountFiber_card_eq_factorial_besselWeightReal
        (P := P) (Q := Q) p q d next hp hCardP hCardQ x

noncomputable def ScalarCountSectorCompatibleCountBesselPointwiseFiberData.toProportionalData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardQ : Fintype.card Q = q)
    (D : ScalarCountSectorCompatibleCountBesselPointwiseFiberData
      (P := P) (Q := Q) p q d next hCardQ) :
    ScalarCountSectorCompatibleCountBesselWeightProportionalData
      (P := P) (Q := Q) p q d next hCardQ where
  scale := D.scale
  scale_pos := D.scale_pos
  weighted_sum_eq := by
    intro F
    unfold fiberWeightedSumReal linearCountBesselWeightedSumReal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [D.fiber_card_eq x]
    ring
  weighted_inner_eq := by
    intro F G
    unfold compatibleCountWeightedInnerReal fiberWeightedInnerReal
      linearCountBesselWeightedInnerReal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [D.fiber_card_eq x]
    ring

/-- The real linear count heat-bath operator preserves the weighted mean-zero
subspace induced by the compatible signed-allocation fibers. -/
theorem linearCountHeatBathOperatorReal_preserves_compatibleCountWeightedMeanZeroReal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {G : CountSimplex3 q → ℝ}
    (hG :
      compatibleCountWeightedMeanZeroReal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        q hCardQ G) :
    compatibleCountWeightedMeanZeroReal
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      q hCardQ
      (linearCountHeatBathOperatorReal p q d next hnext G) := by
  let θ := linearThreeRowParams p q d next
  let key : CompatibleSignedAllocationState P Q θ → CountSimplex3 q :=
    compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  have hPull0 : finiteMeanZeroReal (pullbackLinearReal key G) := by
    exact
      (finiteMeanZeroReal_pullbackLinearReal_iff_fiberWeightedMeanZeroReal
        (Ω := CompatibleSignedAllocationState P Q θ) key G).mpr hG
  have hOpPull :
      ratLinearMapRealExtension T (pullbackLinearReal key G) =
        pullbackLinearReal key
          (linearCountHeatBathOperatorReal p q d next hnext G) := by
    funext x
    exact
      compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_linearCountHeatBathOperatorReal
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext G x
  have hPreserveRat :
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        finiteMeanZero f → finiteMeanZero (T f) := by
    intro f hf
    simpa [T, compatibleSignedThreeProjectionAverageLinear,
      threeProjectionAverageLinear] using
      (threeProjectionAverage_preserves_finiteMeanZero
        (Ω := CompatibleSignedAllocationState P Q θ)
        (key := fun i =>
          compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (f := f) hf)
  have hRealPres :
      finiteMeanZeroReal
        (ratLinearMapRealExtension T (pullbackLinearReal key G)) :=
    ratLinearMapRealExtension_preserves_finiteMeanZeroReal_of_preserves_finiteMeanZero
      (Ω := CompatibleSignedAllocationState P Q θ) T hPreserveRat
      (pullbackLinearReal key G) hPull0
  have hPullTarget :
      finiteMeanZeroReal
        (pullbackLinearReal key
          (linearCountHeatBathOperatorReal p q d next hnext G)) := by
    rwa [← hOpPull]
  exact
    (finiteMeanZeroReal_pullbackLinearReal_iff_fiberWeightedMeanZeroReal
      (Ω := CompatibleSignedAllocationState P Q θ) key
      (linearCountHeatBathOperatorReal p q d next hnext G)).mp
      hPullTarget

/-- The real linear count heat-bath operator is self-adjoint for the exact
fiber-multiplicity weighted inner product induced from the compatible signed
allocation model. -/
theorem linearCountHeatBathOperatorReal_compatibleCountWeightedInner_selfAdjoint
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F G : CountSimplex3 q → ℝ) :
    compatibleCountWeightedInnerReal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        q hCardQ F
        (linearCountHeatBathOperatorReal p q d next hnext G) =
      compatibleCountWeightedInnerReal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        q hCardQ
        (linearCountHeatBathOperatorReal p q d next hnext F) G := by
  let θ := linearThreeRowParams p q d next
  let key : CompatibleSignedAllocationState P Q θ → CountSimplex3 q :=
    compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  have hOpPullF :
      ratLinearMapRealExtension T (pullbackLinearReal key F) =
        pullbackLinearReal key
          (linearCountHeatBathOperatorReal p q d next hnext F) := by
    funext x
    exact
      compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_linearCountHeatBathOperatorReal
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext F x
  have hOpPullG :
      ratLinearMapRealExtension T (pullbackLinearReal key G) =
        pullbackLinearReal key
          (linearCountHeatBathOperatorReal p q d next hnext G) := by
    funext x
    exact
      compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_linearCountHeatBathOperatorReal
        (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext G x
  have hSelfRat :
      ∀ f g : CompatibleSignedAllocationState P Q θ → Rat,
        finiteInner f (T g) = finiteInner (T f) g := by
    intro f g
    simpa [T] using
      compatibleSignedThreeProjectionAverageLinear_selfAdjoint
        (P := P) (Q := Q) θ f g
  have hSelf :=
    ratLinearMapRealExtension_selfAdjoint
      (Ω := CompatibleSignedAllocationState P Q θ) T hSelfRat
      (pullbackLinearReal key F) (pullbackLinearReal key G)
  rw [hOpPullG, hOpPullF] at hSelf
  rw [finiteInnerReal_pullbackLinearReal_eq_fiberWeightedInnerReal
      (Ω := CompatibleSignedAllocationState P Q θ) key F
      (linearCountHeatBathOperatorReal p q d next hnext G)] at hSelf
  rw [finiteInnerReal_pullbackLinearReal_eq_fiberWeightedInnerReal
      (Ω := CompatibleSignedAllocationState P Q θ) key
      (linearCountHeatBathOperatorReal p q d next hnext F) G] at hSelf
  exact hSelf

/-- The count heat-bath operator preserves the explicit Bessel weighted
mean-zero subspace.  This is the same invariant-subspace statement as the
compatible-fiber version above, with the concrete fiber-cardinality formula
used internally to replace compatible multiplicities by the Bessel weights. -/
theorem linearCountHeatBathOperatorReal_preserves_linearCountBesselWeightedMeanZeroReal_of_cardModel
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {G : CountSimplex3 q → ℝ}
    (hG : linearCountBesselWeightedMeanZeroReal d G) :
    linearCountBesselWeightedMeanZeroReal d
      (linearCountHeatBathOperatorReal p q d next hnext G) := by
  let Wpoint :=
    ScalarCountSectorCompatibleCountBesselPointwiseFiberData.of_linear
      (P := P) (Q := Q) p q d next hp hCardP hCardQ
  let W :=
    ScalarCountSectorCompatibleCountBesselPointwiseFiberData.toProportionalData
      (P := P) (Q := Q) p q d next hCardQ Wpoint
  have hCompat :
      compatibleCountWeightedMeanZeroReal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        q hCardQ G := by
    dsimp [compatibleCountWeightedMeanZeroReal, fiberWeightedMeanZeroReal]
    rw [W.weighted_sum_eq G, hG]
    ring
  have hCompatTarget :=
    linearCountHeatBathOperatorReal_preserves_compatibleCountWeightedMeanZeroReal
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext hCompat
  dsimp [compatibleCountWeightedMeanZeroReal, fiberWeightedMeanZeroReal]
    at hCompatTarget
  rw [W.weighted_sum_eq
      (linearCountHeatBathOperatorReal p q d next hnext G)] at hCompatTarget
  exact (mul_eq_zero.mp hCompatTarget).resolve_left (ne_of_gt W.scale_pos)

/-- Pure count-simplex version of
`linearCountHeatBathOperatorReal_preserves_linearCountBesselWeightedMeanZeroReal_of_cardModel`,
using `Fin p` and `Fin q` as the cardinality witnesses. -/
theorem linearCountHeatBathOperatorReal_preserves_linearCountBesselWeightedMeanZeroReal
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {G : CountSimplex3 q → ℝ}
    (hG : linearCountBesselWeightedMeanZeroReal d G) :
    linearCountBesselWeightedMeanZeroReal d
      (linearCountHeatBathOperatorReal p q d next hnext G) :=
  linearCountHeatBathOperatorReal_preserves_linearCountBesselWeightedMeanZeroReal_of_cardModel
    (P := Fin p) (Q := Fin q) p q d next hp
    (by simp) (by simp) hnext hG

/-- The count heat-bath operator is self-adjoint for the explicit Bessel
weighted inner product.  The proof transports the already proved
compatible-fiber self-adjointness through the concrete fiber-cardinality
formula. -/
theorem linearCountHeatBathOperatorReal_linearCountBesselWeightedInner_selfAdjoint_of_cardModel
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F G : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedInnerReal d F
        (linearCountHeatBathOperatorReal p q d next hnext G) =
      linearCountBesselWeightedInnerReal d
        (linearCountHeatBathOperatorReal p q d next hnext F) G := by
  let Wpoint :=
    ScalarCountSectorCompatibleCountBesselPointwiseFiberData.of_linear
      (P := P) (Q := Q) p q d next hp hCardP hCardQ
  let W :=
    ScalarCountSectorCompatibleCountBesselPointwiseFiberData.toProportionalData
      (P := P) (Q := Q) p q d next hCardQ Wpoint
  have hSelf :=
    linearCountHeatBathOperatorReal_compatibleCountWeightedInner_selfAdjoint
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext F G
  rw [W.weighted_inner_eq F
      (linearCountHeatBathOperatorReal p q d next hnext G),
    W.weighted_inner_eq
      (linearCountHeatBathOperatorReal p q d next hnext F) G] at hSelf
  exact mul_left_cancel₀ (ne_of_gt W.scale_pos) hSelf

/-- Pure count-simplex Bessel self-adjointness, using finite cardinality
witnesses `Fin p` and `Fin q`. -/
theorem linearCountHeatBathOperatorReal_linearCountBesselWeightedInner_selfAdjoint
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (F G : CountSimplex3 q → ℝ) :
    linearCountBesselWeightedInnerReal d F
        (linearCountHeatBathOperatorReal p q d next hnext G) =
      linearCountBesselWeightedInnerReal d
        (linearCountHeatBathOperatorReal p q d next hnext F) G :=
  linearCountHeatBathOperatorReal_linearCountBesselWeightedInner_selfAdjoint_of_cardModel
    (P := Fin p) (Q := Fin q) p q d next hp
    (by simp) (by simp) hnext F G

theorem linearCountBesselEuclideanConjugateOperator_preserves_meanZero
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {U : EuclideanSpace ℝ (CountSimplex3 q)}
    (hU : linearCountBesselWeightedEuclideanMeanZero d U) :
    linearCountBesselWeightedEuclideanMeanZero d
      (linearCountBesselEuclideanConjugateOperator p q d next hnext U) := by
  change
    linearCountBesselWeightedEuclideanMeanZero d
      (linearCountBesselWeightedToEuclideanLinear d
        (linearCountHeatBathOperatorReal p q d next hnext
          (linearCountBesselWeightedFromEuclideanLinear d U)))
  exact
    (linearCountBesselWeightedEuclideanMeanZero_toEuclidean_iff d
      (linearCountHeatBathOperatorReal p q d next hnext
        (linearCountBesselWeightedFromEuclideanLinear d U))).mpr
      (linearCountHeatBathOperatorReal_preserves_linearCountBesselWeightedMeanZeroReal
        p q d next hp hnext
        ((linearCountBesselWeightedMeanZeroReal_fromEuclidean_iff d U).mpr hU))

noncomputable def linearCountBesselEuclideanConjugateMeanZeroRestriction
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hp : p = q + fin3Total d) :
    linearCountBesselWeightedEuclideanMeanZeroSubmodule (q := q) d →ₗ[ℝ]
      linearCountBesselWeightedEuclideanMeanZeroSubmodule (q := q) d where
  toFun U :=
    ⟨linearCountBesselEuclideanConjugateOperator p q d next hnext U.1,
      linearCountBesselEuclideanConjugateOperator_preserves_meanZero
        p q d next hp hnext U.2⟩
  map_add' U V := by
    ext x
    simp [linearCountBesselEuclideanConjugateOperator]
  map_smul' c U := by
    ext x
    simp [linearCountBesselEuclideanConjugateOperator]

theorem linearCountBesselEuclideanConjugateOperator_finiteInner_selfAdjoint
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (U V : EuclideanSpace ℝ (CountSimplex3 q)) :
    finiteInnerEuclidean
        (linearCountBesselEuclideanConjugateOperator p q d next hnext U) V =
      finiteInnerEuclidean U
        (linearCountBesselEuclideanConjugateOperator p q d next hnext V) := by
  classical
  let F := linearCountBesselWeightedFromEuclideanLinear d U
  let G := linearCountBesselWeightedFromEuclideanLinear d V
  have hU :
      U = linearCountBesselWeightedToEuclideanLinear d F := by
    dsimp [F]
    exact (linearCountBesselWeightedTo_fromEuclidean d U).symm
  have hV :
      V = linearCountBesselWeightedToEuclideanLinear d G := by
    dsimp [G]
    exact (linearCountBesselWeightedTo_fromEuclidean d V).symm
  calc
    finiteInnerEuclidean
        (linearCountBesselEuclideanConjugateOperator p q d next hnext U) V =
      finiteInnerEuclidean
        (linearCountBesselWeightedToEuclideanLinear d
          (linearCountHeatBathOperatorReal p q d next hnext F))
        (linearCountBesselWeightedToEuclideanLinear d G) := by
        rw [hU, hV]
        simp [linearCountBesselEuclideanConjugateOperator, F, G,
          linearCountBesselWeightedFrom_toEuclidean]
    _ =
      linearCountBesselWeightedInnerReal d
        (linearCountHeatBathOperatorReal p q d next hnext F) G := by
        rw [linearCountBesselWeightedToEuclidean_inner]
    _ =
      linearCountBesselWeightedInnerReal d F
        (linearCountHeatBathOperatorReal p q d next hnext G) := by
        exact
          (linearCountHeatBathOperatorReal_linearCountBesselWeightedInner_selfAdjoint
            p q d next hp hnext F G).symm
    _ =
      finiteInnerEuclidean
        (linearCountBesselWeightedToEuclideanLinear d F)
        (linearCountBesselWeightedToEuclideanLinear d
          (linearCountHeatBathOperatorReal p q d next hnext G)) := by
        rw [linearCountBesselWeightedToEuclidean_inner]
    _ =
      finiteInnerEuclidean U
        (linearCountBesselEuclideanConjugateOperator p q d next hnext V) := by
        rw [hU, hV]
        simp [linearCountBesselEuclideanConjugateOperator, F, G,
          linearCountBesselWeightedFrom_toEuclidean]

theorem linearCountBesselEuclideanConjugateOperator_isSymmetric
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    (linearCountBesselEuclideanConjugateOperator p q d next hnext).IsSymmetric := by
  intro U V
  rw [← finiteInnerEuclidean_eq_inner
      (linearCountBesselEuclideanConjugateOperator p q d next hnext U) V,
    ← finiteInnerEuclidean_eq_inner U
      (linearCountBesselEuclideanConjugateOperator p q d next hnext V)]
  exact
    linearCountBesselEuclideanConjugateOperator_finiteInner_selfAdjoint
      p q d next hp hnext U V

theorem linearCountBesselEuclideanConjugateMeanZeroRestriction_isSymmetric
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    (linearCountBesselEuclideanConjugateMeanZeroRestriction
      p q d next hnext hp).IsSymmetric := by
  intro U V
  simpa [linearCountBesselEuclideanConjugateMeanZeroRestriction] using
    (linearCountBesselEuclideanConjugateOperator_isSymmetric
      p q d next hp hnext U.1 V.1)

noncomputable def ScalarCountSectorLinearCountBesselRealRayleighData.of_eigenvalueUpper
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (linearCountBesselEuclideanConjugateMeanZeroRestriction
            p q d next hnext hp) μ →
          μ ≤ (2 : ℝ) / 3) :
    ScalarCountSectorLinearCountBesselRealRayleighData p q d next hnext where
  count_bessel_real_rayleigh_upper := by
    intro G hG
    let U := linearCountBesselWeightedToEuclideanLinear d G
    have hU : linearCountBesselWeightedEuclideanMeanZero d U :=
      (linearCountBesselWeightedEuclideanMeanZero_toEuclidean_iff d G).mpr hG
    let A := linearCountBesselEuclideanConjugateOperator p q d next hnext
    let R := linearCountBesselEuclideanConjugateMeanZeroRestriction
      p q d next hnext hp
    let v : linearCountBesselWeightedEuclideanMeanZeroSubmodule (q := q) d :=
      ⟨U, hU⟩
    have hRaySub :=
      real_inner_apply_le_of_isSymmetric_eigenvalue_le
        R
        (linearCountBesselEuclideanConjugateMeanZeroRestriction_isSymmetric
          p q d next hp hnext)
        hEig v
    have hRayEuclidean :
        finiteInnerEuclidean U (A U) ≤
          ((2 : ℝ) / 3) * finiteInnerEuclidean U U := by
      simpa [v, R, A, linearCountBesselEuclideanConjugateMeanZeroRestriction,
        finiteInnerEuclidean_eq_inner] using hRaySub
    have hAU :
        A U =
          linearCountBesselWeightedToEuclideanLinear d
            (linearCountHeatBathOperatorReal p q d next hnext G) := by
      simp [A, U, linearCountBesselEuclideanConjugateOperator,
        linearCountBesselWeightedFrom_toEuclidean]
    rw [hAU] at hRayEuclidean
    simpa [U, linearCountBesselWeightedToEuclidean_inner] using hRayEuclidean

noncomputable def ScalarCountSectorLinearCountBesselRealRayleighData.of_realEigenvalueUpper
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hEigReal :
      LinearCountBesselRealEigenvalueUpper p q d next hnext
        ((2 : ℝ) / 3)) :
    ScalarCountSectorLinearCountBesselRealRayleighData p q d next hnext :=
  ScalarCountSectorLinearCountBesselRealRayleighData.of_eigenvalueUpper
    p q d next hp hnext
    (by
      intro μ hμ
      classical
      let A := linearCountBesselEuclideanConjugateMeanZeroRestriction
        p q d next hnext hp
      rcases hμ.exists_hasUnifEigenvector with ⟨v, hv⟩
      have hvEig : A v = μ • v := hv.apply_eq_smul
      let U : EuclideanSpace ℝ (CountSimplex3 q) := v.1
      let G : CountSimplex3 q → ℝ :=
        linearCountBesselWeightedFromEuclideanLinear d U
      have hUeig :
          linearCountBesselEuclideanConjugateOperator p q d next hnext U =
            μ • U := by
        have hvVal := congrArg Subtype.val hvEig
        simpa [A, linearCountBesselEuclideanConjugateMeanZeroRestriction, U]
          using hvVal
      have hG0 : linearCountBesselWeightedMeanZeroReal d G := by
        exact
          (linearCountBesselWeightedMeanZeroReal_fromEuclidean_iff d U).mpr
            v.2
      have hGne : G ≠ 0 := by
        intro hGzero
        apply hv.2
        apply Subtype.ext
        have hTo :=
          congrArg (linearCountBesselWeightedToEuclideanLinear d) hGzero
        simpa [G, U, linearCountBesselWeightedTo_fromEuclidean] using hTo
      have hEigG :
          linearCountHeatBathOperatorReal p q d next hnext G =
            fun x => μ * G x := by
        have hApply :=
          congrArg (linearCountBesselWeightedFromEuclideanLinear d) hUeig
        change
          linearCountBesselWeightedFromEuclideanLinear d
              (linearCountBesselEuclideanConjugateOperator p q d next hnext U) =
            linearCountBesselWeightedFromEuclideanLinear d (μ • U) at hApply
        have hMap :
            linearCountBesselWeightedFromEuclideanLinear d (μ • U) =
              μ • G := by
          simp [G]
        have hLeft :
            linearCountBesselWeightedFromEuclideanLinear d
                (linearCountBesselEuclideanConjugateOperator p q d next hnext U) =
              linearCountHeatBathOperatorReal p q d next hnext G := by
          simp [G, U, linearCountBesselEuclideanConjugateOperator,
            linearCountBesselWeightedFrom_toEuclidean]
        calc
          linearCountHeatBathOperatorReal p q d next hnext G =
              linearCountBesselWeightedFromEuclideanLinear d
                (linearCountBesselEuclideanConjugateOperator
                  p q d next hnext U) := hLeft.symm
          _ = linearCountBesselWeightedFromEuclideanLinear d (μ • U) := hApply
          _ = μ • G := hMap
          _ = fun x => μ * G x := by
                rfl
      exact hEigReal μ G hG0 hGne hEigG)

noncomputable def ScalarCountSectorLinearCountBesselRealRayleighData.of_real_lipschitz_contraction
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hContract :
      LinearCountHeatBathContractsReal p q d next hnext ((2 : ℝ) / 3)) :
    ScalarCountSectorLinearCountBesselRealRayleighData p q d next hnext :=
  ScalarCountSectorLinearCountBesselRealRayleighData.of_realEigenvalueUpper
    p q d next hp hnext
    (linearCountBesselRealEigenvalueUpper_of_real_lipschitz_contraction
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hContract)

noncomputable def ScalarCountSectorLinearCountBesselRealRayleighData.of_adjacentCompletionWeightCouplings
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hWeight : LinearCountAdjacentCompletionWeightCouplings p q d next) :
    ScalarCountSectorLinearCountBesselRealRayleighData p q d next hnext :=
  ScalarCountSectorLinearCountBesselRealRayleighData.of_real_lipschitz_contraction
    p q d next hp hnext
    (linearCountHeatBathContractsReal_of_adjacentCompletionWeightCouplings
      (p := p) (q := q) (d := d) (next := next) (hnext := hnext)
      hp hWeight)

noncomputable def ScalarCountSectorLinearCountBesselRealRayleighData.of_conjugateRayleighUpper
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hRay :
      ∀ U : EuclideanSpace ℝ (CountSimplex3 q),
        linearCountBesselWeightedEuclideanMeanZero d U →
          finiteInnerEuclidean U
              (linearCountBesselEuclideanConjugateOperator p q d next hnext U) ≤
            ((2 : ℝ) / 3) * finiteInnerEuclidean U U) :
    ScalarCountSectorLinearCountBesselRealRayleighData p q d next hnext where
  count_bessel_real_rayleigh_upper := by
    intro G hG
    let U := linearCountBesselWeightedToEuclideanLinear d G
    have hU : linearCountBesselWeightedEuclideanMeanZero d U :=
      (linearCountBesselWeightedEuclideanMeanZero_toEuclidean_iff d G).mpr hG
    have hRayU := hRay U hU
    have hAU :
        linearCountBesselEuclideanConjugateOperator p q d next hnext U =
          linearCountBesselWeightedToEuclideanLinear d
            (linearCountHeatBathOperatorReal p q d next hnext G) := by
      simpa [U] using
        linearCountBesselEuclideanConjugateOperator_apply_toEuclidean
          p q d next hnext G
    rw [hAU] at hRayU
    simpa [U, linearCountBesselWeightedToEuclidean_inner] using hRayU

/-- Section 5.2 scalar-count in the lower-level count-chain form: the only remaining analytic
statement is a Rayleigh bound for the linear three-row count heat-bath operator,
with the exact fiber multiplicities induced by the compatible state space. -/
structure ScalarCountSectorLinearCountWeightedRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) where
  count_weighted_real_rayleigh_upper :
    ∀ G : CountSimplex3 q → ℝ,
      compatibleCountWeightedMeanZeroReal
          (P := P) (Q := Q) (linearThreeRowParams p q d next)
          q hCardQ G →
        compatibleCountWeightedInnerReal
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            q hCardQ G
            (linearCountHeatBathOperatorReal p q d next hnext G) ≤
          ((2 : ℝ) / 3) *
            compatibleCountWeightedInnerReal
              (P := P) (Q := Q) (linearThreeRowParams p q d next)
              q hCardQ G G

noncomputable def ScalarCountSectorLinearCountBesselRealRayleighData.toLinearCountWeightedRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (SC : ScalarCountSectorLinearCountBesselRealRayleighData p q d next hnext)
    (W : ScalarCountSectorCompatibleCountBesselWeightProportionalData
      (P := P) (Q := Q) p q d next hCardQ) :
    ScalarCountSectorLinearCountWeightedRealRayleighData
      (P := P) (Q := Q) p q d next hCardQ hnext where
  count_weighted_real_rayleigh_upper := by
    intro G hG
    have hBesselMeanZero :
        linearCountBesselWeightedMeanZeroReal d G := by
      dsimp [compatibleCountWeightedMeanZeroReal,
        fiberWeightedMeanZeroReal] at hG
      rw [W.weighted_sum_eq G] at hG
      exact (mul_eq_zero.mp hG).resolve_left (ne_of_gt W.scale_pos)
    have hRayleigh :=
      SC.count_bessel_real_rayleigh_upper G hBesselMeanZero
    rw [W.weighted_inner_eq G
        (linearCountHeatBathOperatorReal p q d next hnext G),
      W.weighted_inner_eq G G]
    calc
      W.scale *
          linearCountBesselWeightedInnerReal d G
            (linearCountHeatBathOperatorReal p q d next hnext G)
          ≤
        W.scale *
          (((2 : ℝ) / 3) *
            linearCountBesselWeightedInnerReal d G G) :=
          mul_le_mul_of_nonneg_left hRayleigh (le_of_lt W.scale_pos)
      _ =
        ((2 : ℝ) / 3) *
          (W.scale * linearCountBesselWeightedInnerReal d G G) := by
          ring

/-- Section 5.2 scalar-count reduced to its true scalar-count content: every real
mean-zero function that depends only on the three `B`-row counts satisfies the
`2/3` Rayleigh upper bound for the compatible three-projection operator. -/
structure ScalarCountSectorCountDependentRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  count_dependent_real_rayleigh_upper :
    ∀ F : CompatibleSignedAllocationState P Q θ → ℝ,
      finiteMeanZeroReal F →
        compatibleRealCountDependent θ F →
          finiteInnerReal F
              (ratLinearMapRealExtension
                (compatibleSignedThreeProjectionAverageLinear θ) F) ≤
            ((2 : ℝ) / 3) * finiteInnerReal F F

noncomputable def ScalarCountSectorLinearCountWeightedRealRayleighData.toCountDependentRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (SC : ScalarCountSectorLinearCountWeightedRealRayleighData
      (P := P) (Q := Q) p q d next hCardQ hnext) :
    ScalarCountSectorCountDependentRealRayleighData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) where
  count_dependent_real_rayleigh_upper := by
    intro F hF0 hFcount
    classical
    let θ := linearThreeRowParams p q d next
    let key : CompatibleSignedAllocationState P Q θ → CountSimplex3 q :=
      compatibleSignedCountKey (P := P) (Q := Q) θ q hCardQ
    let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
    rcases compatibleRealCountDependent_simplex
        (P := P) (Q := Q) θ hCardQ hFcount with
      ⟨G, hG⟩
    have hFpull : F = pullbackLinearReal key G := by
      funext x
      simpa [key, compatibleSignedCountKey, pullbackLinearReal] using hG x
    have hGMean :
        compatibleCountWeightedMeanZeroReal
          (P := P) (Q := Q) θ q hCardQ G := by
      have hF0pull : finiteMeanZeroReal (pullbackLinearReal key G) := by
        rw [← hFpull]
        exact hF0
      dsimp [compatibleCountWeightedMeanZeroReal]
      exact
        (finiteMeanZeroReal_pullback_iff_fiberWeightedMeanZeroReal
          (Ω := CompatibleSignedAllocationState P Q θ) key G).mp
          hF0pull
    have hOpPull :
        ratLinearMapRealExtension T (pullbackLinearReal key G) =
          pullbackLinearReal key
            (linearCountHeatBathOperatorReal p q d next hnext G) := by
      funext x
      exact
        compatibleSignedThreeProjectionAverageLinear_real_countSimplexDependent_eq_linearCountHeatBathOperatorReal
          (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext G x
    rw [hFpull]
    change
      finiteInnerReal (pullbackLinearReal key G)
          (ratLinearMapRealExtension T (pullbackLinearReal key G)) ≤
        ((2 : ℝ) / 3) *
          finiteInnerReal (pullbackLinearReal key G) (pullbackLinearReal key G)
    rw [hOpPull]
    rw [finiteInnerReal_pullbackLinearReal_eq_fiberWeightedInnerReal
      (Ω := CompatibleSignedAllocationState P Q θ) key G
      (linearCountHeatBathOperatorReal p q d next hnext G)]
    rw [finiteInnerReal_pullbackLinearReal_eq_fiberWeightedInnerReal
      (Ω := CompatibleSignedAllocationState P Q θ) key G G]
    exact SC.count_weighted_real_rayleigh_upper G hGMean

noncomputable def ScalarCountSectorCountDependentRealRayleighData.toScalarSectorRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (SC : ScalarCountSectorCountDependentRealRayleighData
      (P := P) (Q := Q) θ) :
    ScalarCountSectorRealRayleighData (P := P) (Q := Q) θ where
  scalar_real_rayleigh_upper := by
    intro idx hidxScalar F hF0 hFmem
    exact
      SC.count_dependent_real_rayleigh_upper F hF0
        (compatibleHarmonicPairRealSectorOfIndex_scalar_countDependent
          (P := P) (Q := Q) θ idx hidxScalar hFmem)

noncomputable def ScalarCountSectorLinearCountWeightedRealRayleighData.toScalarSectorRealRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (SC : ScalarCountSectorLinearCountWeightedRealRayleighData
      (P := P) (Q := Q) p q d next hCardQ hnext) :
    ScalarCountSectorRealRayleighData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  (SC.toCountDependentRealRayleighData
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext).toScalarSectorRealRayleighData

noncomputable def ScalarCountSectorRealRayleighData.toScalarSectorRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (SC : ScalarCountSectorRealRayleighData
      (P := P) (Q := Q) θ) :
    ScalarCountSectorRayleighData (P := P) (Q := Q) θ where
  scalar_rayleigh_upper := by
    intro idx hidxScalar f hf0 hfmem
    let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
    have hf0Real :
        finiteMeanZeroReal
          (ratFunctionToReal
            (Ω := CompatibleSignedAllocationState P Q θ) f) :=
      finiteMeanZeroReal_ratFunctionToReal
        (Ω := CompatibleSignedAllocationState P Q θ) hf0
    have hfmemReal :
        compatibleHarmonicPairRealSectorOfIndex θ idx
          (ratFunctionToReal
            (Ω := CompatibleSignedAllocationState P Q θ) f) :=
      compatibleHarmonicPairRealSectorOfIndex_ratFunctionToReal
        (P := P) (Q := Q) θ idx hfmem
    have hRay :=
      SC.scalar_real_rayleigh_upper idx hidxScalar
        (ratFunctionToReal
          (Ω := CompatibleSignedAllocationState P Q θ) f)
        hf0Real hfmemReal
    have hCast :
        ratLinearMapRealExtension T
            (ratFunctionToReal
              (Ω := CompatibleSignedAllocationState P Q θ) f) =
          ratFunctionToReal
            (Ω := CompatibleSignedAllocationState P Q θ) (T f) :=
      ratLinearMapRealExtension_cast T f
    rw [hCast] at hRay
    rw [finiteInnerReal_ratFunctionToReal
        (Ω := CompatibleSignedAllocationState P Q θ) f (T f),
      finiteInnerReal_ratFunctionToReal
        (Ω := CompatibleSignedAllocationState P Q θ) f f] at hRay
    change finiteInner f (T f) ≤ ((2 : Rat) / 3) * finiteInner f f
    have hTwoThirds :
        ((((2 : Rat) / 3 : Rat) : ℝ) = (2 : ℝ) / 3) := by
      norm_num
    have hRayCastProduct :
        (finiteInner f (T f) : ℝ) ≤
          (((2 : Rat) / 3 : Rat) : ℝ) * (finiteInner f f : ℝ) := by
      rw [hTwoThirds]
      exact hRay
    have hProductCast :
        (((2 : Rat) / 3 : Rat) : ℝ) * (finiteInner f f : ℝ) =
          ((((2 : Rat) / 3) * finiteInner f f : Rat) : ℝ) := by
      rw [Rat.cast_mul]
    exact Rat.cast_le.mp (by
      exact le_of_le_of_eq hRayCastProduct hProductCast)

noncomputable def ScalarCountSectorLinearCountWeightedRealRayleighData.toScalarSectorRayleighData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (SC : ScalarCountSectorLinearCountWeightedRealRayleighData
      (P := P) (Q := Q) p q d next hCardQ hnext) :
    ScalarCountSectorRayleighData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  (SC.toScalarSectorRealRayleighData
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext).toScalarSectorRayleighData

/-- Closed Section 5.2 scalar-count Bessel Rayleigh package from the proved shifted
hypergeometric CDF inequalities. -/
noncomputable def ScalarCountSectorLinearCountBesselRealRayleighData.of_shiftedHypergeomCdfInequalities_all
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    ScalarCountSectorLinearCountBesselRealRayleighData p q d next hnext :=
  ScalarCountSectorLinearCountBesselRealRayleighData.of_adjacentCompletionWeightCouplings
    p q d next hp hnext
    (linearCountAdjacentCompletionWeightCouplings_of_shiftedHypergeomCdfInequalities_all
      (p := p) (q := q) (d := d) (next := next) hp hnext)

/-- Closed Section 5.2 scalar-count compatible weighted-count Rayleigh package.  The only
ingredients are the shifted hypergeometric CDF theorem and the proved exact
fiber-cardinality formula. -/
noncomputable def ScalarCountSectorLinearCountWeightedRealRayleighData.of_shiftedHypergeomCdfInequalities_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    ScalarCountSectorLinearCountWeightedRealRayleighData
      (P := P) (Q := Q) p q d next hCardQ hnext :=
  ScalarCountSectorLinearCountBesselRealRayleighData.toLinearCountWeightedRealRayleighData
    (P := P) (Q := Q) p q d next hCardQ hnext
    (ScalarCountSectorLinearCountBesselRealRayleighData.of_shiftedHypergeomCdfInequalities_all
      p q d next hp hnext)
    (ScalarCountSectorCompatibleCountBesselPointwiseFiberData.toProportionalData
      (P := P) (Q := Q) p q d next hCardQ
      (ScalarCountSectorCompatibleCountBesselPointwiseFiberData.of_linear
        (P := P) (Q := Q) p q d next hp hCardP hCardQ))

/-- Closed scalar/count-sector real Rayleigh package obtained from the concrete
Section 5.2 scalar-count count chain. -/
noncomputable def ScalarCountSectorRealRayleighData.of_shiftedHypergeomCdfInequalities_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    ScalarCountSectorRealRayleighData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  (ScalarCountSectorLinearCountWeightedRealRayleighData.of_shiftedHypergeomCdfInequalities_all
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext).toScalarSectorRealRayleighData
      (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext

/-- Closed scalar/count-sector rational Rayleigh package obtained by
realifying the closed Section 5.2 scalar-count count-chain Rayleigh bound. -/
noncomputable def ScalarCountSectorRayleighData.of_shiftedHypergeomCdfInequalities_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    ScalarCountSectorRayleighData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  (ScalarCountSectorRealRayleighData.of_shiftedHypergeomCdfInequalities_all
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext).toScalarSectorRayleighData

noncomputable def ScalarCountSectorRayleighData.toEigenData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (SC : ScalarCountSectorRayleighData (P := P) (Q := Q) θ) :
    ScalarCountSectorEigenData (P := P) (Q := Q) θ where
  scalar_eigen_upper := by
    intro idx hidxScalar lambdaK f hf0 hfmem hFne hEig
    let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
    have hRay :
        finiteInner f (T f) ≤ ((2 : Rat) / 3) * finiteInner f f :=
      SC.scalar_rayleigh_upper idx hidxScalar f hf0 hfmem
    have hInnerEig :
        finiteInner f (T f) = lambdaK * finiteInner f f := by
      rw [hEig]
      unfold finiteInner
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hInnerEig] at hRay
    have hNormPos : 0 < finiteInner f f :=
      lt_of_le_of_ne
        (finiteInner_self_nonneg
          (Ω := CompatibleSignedAllocationState P Q θ) f)
        (fun hzero => hFne
          ((finiteInner_self_eq_zero_iff
            (Ω := CompatibleSignedAllocationState P Q θ) f).mp hzero.symm))
    nlinarith

/-- Closed Section 5.2 scalar/count-sector rational eigenvalue package,
obtained from the proved shifted-hypergeometric CDF inequalities via the
closed rational Rayleigh package. -/
noncomputable def ScalarCountSectorEigenData.of_shiftedHypergeomCdfInequalities_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    ScalarCountSectorEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  (ScalarCountSectorRayleighData.of_shiftedHypergeomCdfInequalities_all
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext).toEigenData

noncomputable def ScalarCountSectorRealRayleighData.toRealEigenData
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams}
    (SC : ScalarCountSectorRealRayleighData
      (P := P) (Q := Q) θ) :
    ScalarCountSectorRealEigenData (P := P) (Q := Q) θ where
  scalar_real_eigen_upper := by
    intro idx hidxScalar lambdaK F hF0 hFmem hFne hEig
    let TReal :=
      ratLinearMapRealExtension
        (compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ)
    have hRay :
        finiteInnerReal F (TReal F) ≤
          ((2 : ℝ) / 3) * finiteInnerReal F F :=
      SC.scalar_real_rayleigh_upper idx hidxScalar F hF0 hFmem
    have hInnerEig :
        finiteInnerReal F (TReal F) =
          lambdaK * finiteInnerReal F F := by
      rw [hEig]
      exact finiteInnerReal_mul_right
        (Ω := CompatibleSignedAllocationState P Q θ) lambdaK F
    have hNormPos : 0 < finiteInnerReal F F :=
      finiteInnerReal_self_pos_of_ne
        (Ω := CompatibleSignedAllocationState P Q θ) hFne
    nlinarith

/-- Closed Section 5.2 scalar/count-sector real eigenvalue package.  This is
the eigenvalue-form interface used by the real spectral route, obtained from
the proved shifted-hypergeometric CDF inequalities via the closed real
Rayleigh package. -/
noncomputable def ScalarCountSectorRealEigenData.of_shiftedHypergeomCdfInequalities_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    ScalarCountSectorRealEigenData
      (P := P) (Q := Q) (linearThreeRowParams p q d next) :=
  (ScalarCountSectorRealRayleighData.of_shiftedHypergeomCdfInequalities_all
    (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext).toRealEigenData


end SignedAllocationState

end KTV.Johnson
