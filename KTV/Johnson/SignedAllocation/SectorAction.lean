import KTV.Johnson.SignedAllocation.Sectors

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

theorem sectorCombination_mem_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat) :
    (fun x => sectorCombination θ h g coeff x) ∈
      harmonicPairSectorSubmodule θ h g := by
  exact ⟨coeff, rfl⟩

theorem sectorCombination_eq_sum_smul_blockGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat) :
    sectorCombination θ h g coeff =
      ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
        coeff i s • blockGenerator h g i s := by
  funext x
  simp [sectorCombination]

def sectorBasisCoeff (j : Fin 3) (t : Nat) (i : Fin 3) (s : Nat) : Rat :=
  if i = j ∧ s = t then 1 else 0

theorem blockGenerator_eq_identity_expansion
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hActive : t ∈ θ.activeCounts ell m j) :
    blockGenerator h g j t x =
      ∑ s ∈ θ.activeCounts ell m j,
        (if s = t then 1 else 0) * blockGenerator h g j s x := by
  symm
  trans (if t = t then 1 else 0) * blockGenerator h g j t x
  · apply Finset.sum_eq_single t
    · intro s _ hne
      simp [hne]
    · intro hnot
      exact (hnot hActive).elim
  · simp

theorem sectorBasisColumnExpansion_eq_sectorCombination
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q) :
    sectorBasisColumnExpansion θ j t h g x =
      sectorCombination θ h g (sectorBasisActionCoeff θ ell m j t) x := rfl

theorem sectorBasisColumnExpansion_mem_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m) :
    sectorBasisColumnExpansion θ j t h g ∈
      harmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorBasisActionCoeff θ ell m j t, ?_⟩
  rfl

theorem sectorCombination_basisCoeff
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hActive : t ∈ θ.activeCounts ell m j) :
    sectorCombination θ h g (sectorBasisCoeff j t) x =
      blockGenerator h g j t x := by
  unfold sectorCombination sectorBasisCoeff
  have hOuter :
      (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
        (if i = j ∧ s = t then 1 else 0) * blockGenerator h g i s x) =
        ∑ s ∈ θ.activeCounts ell m j,
          (if j = j ∧ s = t then 1 else 0) * blockGenerator h g j s x := by
    apply Finset.sum_eq_single j
    · intro i _ hne
      apply Finset.sum_eq_zero
      intro s _
      simp [hne]
    · intro hnot
      exact (hnot (by simp)).elim
  rw [hOuter]
  simp only [true_and]
  exact (blockGenerator_eq_identity_expansion (P := P) (Q := Q) θ
    (ell := ell) (m := m) (j := j) (t := t) h g x hActive).symm

theorem blockGenerator_mem_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hActive : t ∈ θ.activeCounts ell m j) :
    blockGenerator h g j t ∈ harmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorBasisCoeff j t, ?_⟩
  funext x
  exact sectorCombination_basisCoeff (P := P) (Q := Q) θ
    (ell := ell) (m := m) (j := j) (t := t) h g x hActive

noncomputable def projectedBlockExpansion
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (i j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q) : Rat :=
  ∑ s' ∈ θ.activeCounts ell m i,
    θ.signedProjectionCoeff ell m i s' j t *
      blockGenerator h g i s' x

noncomputable def threeProjectionBlockExpansion
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q) : Rat :=
  blockGenerator h g j t x +
    ∑ i ∈ (Finset.univ.filter fun i : Fin 3 => i ≠ j),
      projectedBlockExpansion θ i j t h g x

theorem sum_univ_eq_self_add_ne (j : Fin 3) (F : Fin 3 → Rat) :
    (∑ i : Fin 3, F i) =
      F j + ∑ i ∈ (Finset.univ.filter fun i : Fin 3 => i ≠ j), F i := by
  have hEq : (∑ i ∈ (Finset.univ.filter fun i : Fin 3 => i = j), F i) = F j := by
    apply Finset.sum_eq_single j
    · intro i hi hne
      have hiEq : i = j := by simpa using hi
      exact (hne hiEq).elim
    · intro hnot
      exact (hnot (by simp)).elim
  have hSplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin 3))) (p := fun i : Fin 3 => i = j) (f := F)
  rw [← hSplit, hEq]

theorem sum_univ_eq_self_add_ne_real (j : Fin 3) (F : Fin 3 → ℝ) :
    (∑ i : Fin 3, F i) =
      F j + ∑ i ∈ (Finset.univ.filter fun i : Fin 3 => i ≠ j), F i := by
  have hEq : (∑ i ∈ (Finset.univ.filter fun i : Fin 3 => i = j), F i) = F j := by
    apply Finset.sum_eq_single j
    · intro i hi hne
      have hiEq : i = j := by simpa using hi
      exact (hne hiEq).elim
    · intro hnot
      exact (hnot (by simp)).elim
  have hSplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin 3))) (p := fun i : Fin 3 => i = j) (f := F)
  rw [← hSplit, hEq]

theorem threeProjectionBlockExpansion_eq_sectorBasisColumnExpansion
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hActive : t ∈ θ.activeCounts ell m j) :
    threeProjectionBlockExpansion θ j t h g x =
      sectorBasisColumnExpansion θ j t h g x := by
  unfold threeProjectionBlockExpansion sectorBasisColumnExpansion projectedBlockExpansion
  let F : Fin 3 → Rat := fun i =>
    ∑ s ∈ θ.activeCounts ell m i,
      sectorBasisActionCoeff θ ell m j t i s * blockGenerator h g i s x
  change
    blockGenerator h g j t x +
        ∑ i ∈ (Finset.univ.filter fun i : Fin 3 => i ≠ j),
          (∑ s ∈ θ.activeCounts ell m i,
            θ.signedProjectionCoeff ell m i s j t * blockGenerator h g i s x) =
      ∑ i : Fin 3, F i
  have hId : blockGenerator h g j t x = F j := by
    dsimp [F, sectorBasisActionCoeff]
    simpa using
      (blockGenerator_eq_identity_expansion (P := P) (Q := Q) θ
        (ell := ell) (m := m) (j := j) (t := t) h g x hActive)
  have hNon :
      (∑ i ∈ (Finset.univ.filter fun i : Fin 3 => i ≠ j),
          (∑ s ∈ θ.activeCounts ell m i,
            θ.signedProjectionCoeff ell m i s j t * blockGenerator h g i s x)) =
        ∑ i ∈ (Finset.univ.filter fun i : Fin 3 => i ≠ j), F i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ j := by simpa using hi
    dsimp [F, sectorBasisActionCoeff]
    simp [hne]
  rw [sum_univ_eq_self_add_ne j F]
  rw [← hId, ← hNon]

theorem threeProjectionBlockExpansion_eq_sectorCombination_basisAction
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hActive : t ∈ θ.activeCounts ell m j) :
    threeProjectionBlockExpansion θ j t h g x =
      sectorCombination θ h g (sectorBasisActionCoeff θ ell m j t) x := by
  rw [threeProjectionBlockExpansion_eq_sectorBasisColumnExpansion
    (P := P) (Q := Q) θ (ell := ell) (m := m)
    (j := j) (t := t) h g x hActive]
  rfl

theorem threeProjectionBlockExpansion_mem_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hActive : t ∈ θ.activeCounts ell m j) :
    threeProjectionBlockExpansion θ j t h g ∈
      harmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorBasisActionCoeff θ ell m j t, ?_⟩
  funext x
  exact (threeProjectionBlockExpansion_eq_sectorCombination_basisAction
    (P := P) (Q := Q) θ (ell := ell) (m := m)
    (j := j) (t := t) h g x hActive).symm

noncomputable def sectorCoeffAction (θ : SectorParams) (ell m : Nat)
    (coeff : Fin 3 → Nat → Rat) (i : Fin 3) (s : Nat) : Rat :=
  ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
    coeff j t * sectorBasisActionCoeff θ ell m j t i s

noncomputable def sectorCoeffActionReal (θ : SectorParams) (ell m : Nat)
    (coeff : Fin 3 → Nat → ℝ) (i : Fin 3) (s : Nat) : ℝ :=
  ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
    coeff j t * (sectorBasisActionCoeff θ ell m j t i s : ℝ)

noncomputable def sectorCoeffActionLinear (θ : SectorParams) (ell m : Nat) :
    (Fin 3 → Nat → Rat) →ₗ[Rat] (Fin 3 → Nat → Rat) where
  toFun coeff := sectorCoeffAction θ ell m coeff
  map_add' coeff coeff' := by
    funext i s
    unfold sectorCoeffAction
    change
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (coeff j t + coeff' j t) * sectorBasisActionCoeff θ ell m j t i s) =
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * sectorBasisActionCoeff θ ell m j t i s) +
          ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            coeff' j t * sectorBasisActionCoeff θ ell m j t i s
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  map_smul' r coeff := by
    funext i s
    unfold sectorCoeffAction
    change
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (r * coeff j t) * sectorBasisActionCoeff θ ell m j t i s) =
        r * (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * sectorBasisActionCoeff θ ell m j t i s)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

@[simp]
theorem sectorCoeffActionLinear_apply (θ : SectorParams) (ell m : Nat)
    (coeff : Fin 3 → Nat → Rat) (i : Fin 3) (s : Nat) :
    sectorCoeffActionLinear θ ell m coeff i s =
      sectorCoeffAction θ ell m coeff i s := rfl

noncomputable def activeSectorCoeffActionLinear
    (θ : SectorParams) (ell m : Nat) :
    (ActiveSectorIndex θ ell m → Rat) →ₗ[Rat]
      (ActiveSectorIndex θ ell m → Rat) :=
  (activeCoeffRestrictLinear θ ell m).comp
    ((sectorCoeffActionLinear θ ell m).comp
      (activeCoeffToFullLinear θ ell m))

@[simp]
theorem activeSectorCoeffActionLinear_apply
    (θ : SectorParams) (ell m : Nat)
    (coeff : ActiveSectorIndex θ ell m → Rat)
    (row : ActiveSectorIndex θ ell m) :
    activeSectorCoeffActionLinear θ ell m coeff row =
      sectorCoeffAction θ ell m (activeCoeffToFull θ ell m coeff)
        row.1.1 row.1.2 := rfl

theorem activeSectorCoeffActionLinear_piSingleRat_apply
    (θ : SectorParams) (ell m : Nat)
    (source target : ActiveSectorIndex θ ell m) :
    activeSectorCoeffActionLinear θ ell m
        (piSingleRat (Ω := ActiveSectorIndex θ ell m) source) target =
      sectorBasisActionCoeff θ ell m
        source.1.1 source.1.2 target.1.1 target.1.2 := by
  classical
  have hsourceActive :
      source.1.2 ∈ θ.activeCounts ell m source.1.1 :=
    (SectorParams.mem_activeIndexFinset
      (θ := θ) (ell := ell) (m := m)
      (i := source.1.1) (s := source.1.2)).mp source.2
  unfold activeSectorCoeffActionLinear activeCoeffRestrictLinear
    sectorCoeffActionLinear LinearMap.comp
  change
    sectorCoeffAction θ ell m
      (activeCoeffToFull θ ell m
        (piSingleRat (Ω := ActiveSectorIndex θ ell m) source))
      target.1.1 target.1.2 =
        sectorBasisActionCoeff θ ell m
          source.1.1 source.1.2 target.1.1 target.1.2
  unfold sectorCoeffAction
  calc
    (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
      activeCoeffToFull θ ell m
          (piSingleRat (Ω := ActiveSectorIndex θ ell m) source) j t *
        sectorBasisActionCoeff θ ell m j t target.1.1 target.1.2)
        =
      ∑ t ∈ θ.activeCounts ell m source.1.1,
        activeCoeffToFull θ ell m
            (piSingleRat (Ω := ActiveSectorIndex θ ell m) source) source.1.1 t *
          sectorBasisActionCoeff θ ell m
            source.1.1 t target.1.1 target.1.2 := by
        apply Finset.sum_eq_single source.1.1
        · intro j _ hjne
          apply Finset.sum_eq_zero
          intro t ht
          have hpair : (j, t) ≠ source.1 := by
            intro hEq
            exact hjne (congrArg Prod.fst hEq)
          rw [activeCoeffToFull_piSingleRat_apply_active
            (θ := θ) (row := source) ht]
          simp [hpair]
        · intro hnot
          exact (hnot (Finset.mem_univ source.1.1)).elim
    _ =
      activeCoeffToFull θ ell m
          (piSingleRat (Ω := ActiveSectorIndex θ ell m) source)
          source.1.1 source.1.2 *
        sectorBasisActionCoeff θ ell m
          source.1.1 source.1.2 target.1.1 target.1.2 := by
        apply Finset.sum_eq_single source.1.2
        · intro t ht htne
          have hpair : (source.1.1, t) ≠ source.1 := by
            intro hEq
            exact htne (congrArg Prod.snd hEq)
          rw [activeCoeffToFull_piSingleRat_apply_active
            (θ := θ) (row := source) ht]
          simp [hpair]
        · intro hnot
          exact (hnot hsourceActive).elim
    _ =
      sectorBasisActionCoeff θ ell m
        source.1.1 source.1.2 target.1.1 target.1.2 := by
        rw [activeCoeffToFull_piSingleRat_apply_active
          (θ := θ) (row := source) hsourceActive]
        simp

theorem ratLinearMapRealExtension_activeSectorCoeffActionLinear_apply
    (θ : SectorParams) (ell m : Nat)
    (coeff : ActiveSectorIndex θ ell m → ℝ)
    (target : ActiveSectorIndex θ ell m) :
    ratLinearMapRealExtension (activeSectorCoeffActionLinear θ ell m) coeff target =
      ∑ source : ActiveSectorIndex θ ell m,
        (sectorBasisActionCoeff θ ell m
          source.1.1 source.1.2 target.1.1 target.1.2 : ℝ) * coeff source := by
  classical
  unfold ratLinearMapRealExtension
  change
    (∑ source : ActiveSectorIndex θ ell m,
      ((activeSectorCoeffActionLinear θ ell m
        (piSingleRat (Ω := ActiveSectorIndex θ ell m) source) target : Rat) : ℝ) *
        coeff source) =
      ∑ source : ActiveSectorIndex θ ell m,
        (sectorBasisActionCoeff θ ell m
          source.1.1 source.1.2 target.1.1 target.1.2 : ℝ) * coeff source
  apply Finset.sum_congr rfl
  intro source _
  rw [activeSectorCoeffActionLinear_piSingleRat_apply]

theorem sectorCoeffActionReal_activeCoeffToFullReal_eq_active_sum
    (θ : SectorParams) (ell m : Nat)
    (coeff : ActiveSectorIndex θ ell m → ℝ)
    (target : ActiveSectorIndex θ ell m) :
    sectorCoeffActionReal θ ell m (activeCoeffToFullReal θ ell m coeff)
        target.1.1 target.1.2 =
      ∑ source : ActiveSectorIndex θ ell m,
        coeff source *
          (sectorBasisActionCoeff θ ell m
            source.1.1 source.1.2 target.1.1 target.1.2 : ℝ) := by
  classical
  let F : Fin 3 × Nat → ℝ := fun row =>
    activeCoeffToFullReal θ ell m coeff row.1 row.2 *
      (sectorBasisActionCoeff θ ell m
        row.1 row.2 target.1.1 target.1.2 : ℝ)
  unfold sectorCoeffActionReal
  calc
    (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
      activeCoeffToFullReal θ ell m coeff j t *
        (sectorBasisActionCoeff θ ell m j t target.1.1 target.1.2 : ℝ))
        =
      ∑ row ∈ θ.activeIndexFinset ell m, F row := by
        exact (sum_activeIndexFinset_eq_sum_rows_real θ ell m F).symm
    _ =
      ∑ source : ActiveSectorIndex θ ell m,
        F source.1 := by
        rw [Finset.sum_subtype
          (s := θ.activeIndexFinset ell m)
          (h := fun row => Iff.rfl)
          (f := F)]
    _ =
      ∑ source : ActiveSectorIndex θ ell m,
        coeff source *
          (sectorBasisActionCoeff θ ell m
            source.1.1 source.1.2 target.1.1 target.1.2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro source _
        simp [F, activeCoeffToFullReal_apply_subtype]

theorem sectorCoeffActionReal_activeCoeffToFullReal_apply
    (θ : SectorParams) (ell m : Nat)
    (coeff : ActiveSectorIndex θ ell m → ℝ)
    (target : ActiveSectorIndex θ ell m) :
    sectorCoeffActionReal θ ell m (activeCoeffToFullReal θ ell m coeff)
        target.1.1 target.1.2 =
      ratLinearMapRealExtension (activeSectorCoeffActionLinear θ ell m)
        coeff target := by
  classical
  rw [sectorCoeffActionReal_activeCoeffToFullReal_eq_active_sum,
    ratLinearMapRealExtension_activeSectorCoeffActionLinear_apply]
  apply Finset.sum_congr rfl
  intro source _
  ring

theorem sectorCoeffAction_eq_self_add_parity_offDiagonal_on_active
    (θ : SectorParams) {ell m : Nat} {epsilon : Rat}
    {coeff : Fin 3 → Nat → Rat}
    (hParity : (-1 : Rat) ^ (ell + m) = epsilon)
    {i : Fin 3} {s : Nat} (hs : s ∈ θ.activeCounts ell m i) :
    sectorCoeffAction θ ell m coeff i s =
      coeff i s +
        epsilon *
          (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            θ.offDiagonalCoeff ell m i s j t * coeff j t) := by
  unfold sectorCoeffAction
  let F : Fin 3 → Rat := fun j =>
    ∑ t ∈ θ.activeCounts ell m j,
      coeff j t * sectorBasisActionCoeff θ ell m j t i s
  have hSplit := sum_univ_eq_self_add_ne i F
  have hDiag : F i = coeff i s := by
    dsimp [F, sectorBasisActionCoeff]
    simp only [if_true]
    trans coeff i s * (if s = s then 1 else 0)
    · apply Finset.sum_eq_single s
      · intro t ht hne
        have hst : s ≠ t := fun h => hne h.symm
        simp [hst]
      · intro hnot
        exact (hnot hs).elim
    · simp
  have hOff :
      (∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i), F j) =
        epsilon *
          (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            θ.offDiagonalCoeff ell m i s j t * coeff j t) := by
    let G : Fin 3 → Rat := fun j =>
      ∑ t ∈ θ.activeCounts ell m j,
        θ.offDiagonalCoeff ell m i s j t * coeff j t
    have hGsplit := sum_univ_eq_self_add_ne i G
    have hGdiag : G i = 0 := by
      dsimp [G, SectorParams.offDiagonalCoeff]
      simp
    calc
      (∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i), F j)
          =
        ∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i),
          epsilon * G j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := by simpa using hj
          have hij : i ≠ j := fun h => hji h.symm
          dsimp [F, G, sectorBasisActionCoeff, SectorParams.offDiagonalCoeff,
            SectorParams.signedProjectionCoeff]
          simp [hij, hParity]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          ring
      _ = epsilon *
          (∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i), G j) := by
          rw [Finset.mul_sum]
      _ = epsilon * (∑ j : Fin 3, G j) := by
          rw [hGsplit, hGdiag]
          ring
      _ = epsilon *
          (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            θ.offDiagonalCoeff ell m i s j t * coeff j t) := rfl
  rw [hSplit, hDiag, hOff]

theorem offDiagonal_eigen_of_sectorCoeffAction_eigen_on_active
    (θ : SectorParams) {ell m : Nat} {epsilon lambdaS : Rat}
    {coeff : Fin 3 → Nat → Rat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hParity : (-1 : Rat) ^ (ell + m) = epsilon)
    (hSectorEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        sectorCoeffAction θ ell m coeff i s = lambdaS * coeff i s) :
    ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        θ.offDiagonalCoeff ell m i s j t * coeff j t) =
          (epsilon * (lambdaS - 1)) * coeff i s := by
  intro i s hs
  have hExpand :=
    sectorCoeffAction_eq_self_add_parity_offDiagonal_on_active
      (θ := θ) (ell := ell) (m := m) (epsilon := epsilon)
      (coeff := coeff) hParity hs
  rw [hSectorEig i s hs] at hExpand
  rcases hEpsilon with hEpsilon | hEpsilon
  · rw [hEpsilon] at hExpand ⊢
    nlinarith
  · rw [hEpsilon] at hExpand ⊢
    nlinarith

theorem sectorCoeffActionReal_eq_self_add_parity_offDiagonal_on_active
    (θ : SectorParams) {ell m : Nat} {epsilon : ℝ}
    {coeff : Fin 3 → Nat → ℝ}
    (hParity : (-1 : ℝ) ^ (ell + m) = epsilon)
    {i : Fin 3} {s : Nat} (hs : s ∈ θ.activeCounts ell m i) :
    sectorCoeffActionReal θ ell m coeff i s =
      coeff i s +
        epsilon *
          (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            (θ.offDiagonalCoeff ell m i s j t : ℝ) * coeff j t) := by
  unfold sectorCoeffActionReal
  let F : Fin 3 → ℝ := fun j =>
    ∑ t ∈ θ.activeCounts ell m j,
      coeff j t * (sectorBasisActionCoeff θ ell m j t i s : ℝ)
  have hSplit := sum_univ_eq_self_add_ne_real i F
  have hDiag : F i = coeff i s := by
    dsimp [F, sectorBasisActionCoeff]
    simp only [if_true]
    trans coeff i s * (if s = s then 1 else 0 : Rat)
    · apply Finset.sum_eq_single s
      · intro t ht hne
        have hst : s ≠ t := fun h => hne h.symm
        simp [hst]
      · intro hnot
        exact (hnot hs).elim
    · simp
  have hOff :
      (∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i), F j) =
        epsilon *
          (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            (θ.offDiagonalCoeff ell m i s j t : ℝ) * coeff j t) := by
    let G : Fin 3 → ℝ := fun j =>
      ∑ t ∈ θ.activeCounts ell m j,
        (θ.offDiagonalCoeff ell m i s j t : ℝ) * coeff j t
    have hGsplit := sum_univ_eq_self_add_ne_real i G
    have hGdiag : G i = 0 := by
      dsimp [G, SectorParams.offDiagonalCoeff]
      simp
    calc
      (∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i), F j)
          =
        ∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i),
          epsilon * G j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := by simpa using hj
          have hij : i ≠ j := fun h => hji h.symm
          dsimp [F, G, sectorBasisActionCoeff, SectorParams.offDiagonalCoeff,
            SectorParams.signedProjectionCoeff]
          simp [hij]
          rw [hParity]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          ring
      _ = epsilon *
          (∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i), G j) := by
          rw [Finset.mul_sum]
      _ = epsilon * (∑ j : Fin 3, G j) := by
          rw [hGsplit, hGdiag]
          ring
      _ = epsilon *
          (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            (θ.offDiagonalCoeff ell m i s j t : ℝ) * coeff j t) := rfl
  rw [hSplit, hDiag, hOff]

theorem offDiagonal_eigen_of_sectorCoeffActionReal_eigen_on_active
    (θ : SectorParams) {ell m : Nat} {epsilon lambdaS : ℝ}
    {coeff : Fin 3 → Nat → ℝ}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hParity : (-1 : ℝ) ^ (ell + m) = epsilon)
    (hSectorEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        sectorCoeffActionReal θ ell m coeff i s = lambdaS * coeff i s) :
    ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        (θ.offDiagonalCoeff ell m i s j t : ℝ) * coeff j t) =
          (epsilon * (lambdaS - 1)) * coeff i s := by
  intro i s hs
  have hExpand :=
    sectorCoeffActionReal_eq_self_add_parity_offDiagonal_on_active
      (θ := θ) (ell := ell) (m := m) (epsilon := epsilon)
      (coeff := coeff) hParity hs
  rw [hSectorEig i s hs] at hExpand
  rcases hEpsilon with hEpsilon | hEpsilon
  · rw [hEpsilon] at hExpand ⊢
    nlinarith
  · rw [hEpsilon] at hExpand ⊢
    nlinarith

theorem sectorCoeffAction_eq_affine_of_offDiagonal_eigen_on_active
    (θ : SectorParams) {ell m : Nat} {epsilon mu : Rat}
    {coeff : Fin 3 → Nat → Rat}
    (hParity : (-1 : Rat) ^ (ell + m) = epsilon)
    (hOffEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          θ.offDiagonalCoeff ell m i s j t * coeff j t) =
            mu * coeff i s)
    {i : Fin 3} {s : Nat} (hs : s ∈ θ.activeCounts ell m i) :
    sectorCoeffAction θ ell m coeff i s =
      (1 + epsilon * mu) * coeff i s := by
  unfold sectorCoeffAction
  let F : Fin 3 → Rat := fun j =>
    ∑ t ∈ θ.activeCounts ell m j,
      coeff j t * sectorBasisActionCoeff θ ell m j t i s
  have hSplit := sum_univ_eq_self_add_ne i F
  have hDiag : F i = coeff i s := by
    dsimp [F, sectorBasisActionCoeff]
    simp only [if_true]
    trans coeff i s * (if s = s then 1 else 0)
    · apply Finset.sum_eq_single s
      · intro t ht hne
        have hst : s ≠ t := fun h => hne h.symm
        simp [hst]
      · intro hnot
        exact (hnot hs).elim
    · simp
  have hOff :
      (∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i), F j) =
        epsilon *
          (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            θ.offDiagonalCoeff ell m i s j t * coeff j t) := by
    let G : Fin 3 → Rat := fun j =>
      ∑ t ∈ θ.activeCounts ell m j,
        θ.offDiagonalCoeff ell m i s j t * coeff j t
    have hGsplit := sum_univ_eq_self_add_ne i G
    have hGdiag : G i = 0 := by
      dsimp [G, SectorParams.offDiagonalCoeff]
      simp
    calc
      (∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i), F j)
          =
        ∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i),
          epsilon * G j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := by simpa using hj
          have hij : i ≠ j := fun h => hji h.symm
          dsimp [F, G, sectorBasisActionCoeff, SectorParams.offDiagonalCoeff,
            SectorParams.signedProjectionCoeff]
          simp [hij, hParity]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          ring
      _ = epsilon *
          (∑ j ∈ (Finset.univ.filter fun j : Fin 3 => j ≠ i), G j) := by
          rw [Finset.mul_sum]
      _ = epsilon * (∑ j : Fin 3, G j) := by
          rw [hGsplit, hGdiag]
          ring
      _ = epsilon *
          (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
            θ.offDiagonalCoeff ell m i s j t * coeff j t) := rfl
  rw [hSplit, hDiag, hOff, hOffEig i s hs]
  ring

theorem sectorCombination_sectorCoeffAction
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat) (x : SignedAllocationState P Q) :
    sectorCombination θ h g (sectorCoeffAction θ ell m coeff) x =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * sectorBasisColumnExpansion θ j t h g x := by
  unfold sectorCombination sectorCoeffAction sectorBasisColumnExpansion
  calc
    (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
          blockGenerator h g i s x)
        =
      ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          (coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
            blockGenerator h g i s x := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
    _ =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
          (coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
            blockGenerator h g i s x := by
        calc
          (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
              ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
                (coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
                  blockGenerator h g i s x)
              =
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
              ∑ t ∈ θ.activeCounts ell m j,
                (coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
                  blockGenerator h g i s x := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
          _ =
            ∑ j : Fin 3, ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
              ∑ t ∈ θ.activeCounts ell m j,
                (coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
                  blockGenerator h g i s x := by
            rw [Finset.sum_comm]
          _ =
            ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
              ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
                (coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
                  blockGenerator h g i s x := by
            apply Finset.sum_congr rfl
            intro j _
            calc
              (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
                  ∑ t ∈ θ.activeCounts ell m j,
                    (coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
                      blockGenerator h g i s x)
                  =
                ∑ i : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
                  ∑ s ∈ θ.activeCounts ell m i,
                    (coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
                      blockGenerator h g i s x := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.sum_comm]
              _ =
                ∑ t ∈ θ.activeCounts ell m j, ∑ i : Fin 3,
                  ∑ s ∈ θ.activeCounts ell m i,
                    (coeff j t * sectorBasisActionCoeff θ ell m j t i s) *
                      blockGenerator h g i s x := by
                rw [Finset.sum_comm]
    _ =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
          sectorBasisActionCoeff θ ell m j t i s * blockGenerator h g i s x := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t *
          (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
            sectorBasisActionCoeff θ ell m j t i s * blockGenerator h g i s x) := by
        rfl


end SignedAllocationState

end KTV.Johnson
