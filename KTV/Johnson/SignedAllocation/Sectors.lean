import KTV.Johnson.SignedAllocation.State

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

def signedThreeProjectionGapCertificate
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (gap : Rat) : Prop :=
  SpectralGapCertificate
    (Ω := SignedAllocationState P Q)
    signedThreeProjectionAverage gap

theorem signedThreeProjection_gap_ge_one_third_of_eigenvalue_bound
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (hEig :
      EigenvalueUpperOnMeanZero
        (Ω := SignedAllocationState P Q)
        signedThreeProjectionAverage ((2 : Rat) / 3)) :
    signedThreeProjectionGapCertificate
      (P := P) (Q := Q) ((1 : Rat) / 3) := by
  unfold signedThreeProjectionGapCertificate signedThreeProjectionAverage
  exact threeProjectionGap_ge_one_third_of_eigenvalue_bound hEig

theorem matchesRow_rowBCount [Fintype P] [Fintype Q]
    {x : SignedAllocationState P Q} {θ : SectorParams} {i : Fin 3}
    (hCompat : x.rowCompatible θ i) :
    x.matchesRow θ i (x.rowBCount i) := by
  exact ⟨hCompat, rfl⟩

/-- The generator `F_{i,s}^{h,g}` from Section 5.3.2, evaluated at a concrete
signed-allocation state. -/
noncomputable def blockGenerator [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (i : Fin 3) (s : Nat) (x : SignedAllocationState P Q) : Rat :=
  if (x.rowB i).card = s then h.lift (x.rowA i) * g.lift (x.rowB i) else 0

theorem blockGenerator_eq_of_rowB_card
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    {i : Fin 3} {s : Nat} {x : SignedAllocationState P Q}
    (hCard : (x.rowB i).card = s) :
    blockGenerator h g i s x = h.lift (x.rowA i) * g.lift (x.rowB i) := by
  simp [blockGenerator, hCard]

theorem blockGenerator_eq_zero_of_rowB_card_ne
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    {i : Fin 3} {s : Nat} {x : SignedAllocationState P Q}
    (hCard : (x.rowB i).card ≠ s) :
    blockGenerator h g i s x = 0 := by
  simp [blockGenerator, hCard]

theorem blockGenerator_zero_zero_eq_rowBCount_indicator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (h : Harmonic P 0) (g : Harmonic Q 0)
    (i : Fin 3) (s : Nat) (x : SignedAllocationState P Q) :
    blockGenerator h g i s x =
      if x.rowBCount i = s then
        h.lift (∅ : Finset P) * g.lift (∅ : Finset Q)
      else 0 := by
  classical
  unfold blockGenerator rowBCount
  by_cases hCard : (x.rowB i).card = s
  · simp [hCard,
      Harmonic.lift_zero_congr (E := P) h (x.rowA i) (∅ : Finset P),
      Harmonic.lift_zero_congr (E := Q) g (x.rowB i) (∅ : Finset Q)]
  · simp [hCard]

theorem blockGenerator_congr_row
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    {i : Fin 3} {s : Nat} {x y : SignedAllocationState P Q}
    (hA : x.rowA i = y.rowA i) (hB : x.rowB i = y.rowB i) :
    blockGenerator h g i s x = blockGenerator h g i s y := by
  simp [blockGenerator, hA, hB]

theorem matchesRow_availability
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {θ : SectorParams} {i j : Fin 3} {s t : Nat}
    {x : SignedAllocationState P Q}
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hMatch : x.matchesRow θ i s) (hTrans : θ.canTransition i s j t) :
    θ.aSize j t ≤ (x.rowA i)ᶜ.card ∧ t ≤ (x.rowB i)ᶜ.card :=
  SectorParams.canTransition_availability (P := P) (Q := Q)
    hCardP hCardQ hMatch.1 hMatch.2 hTrans

theorem transitionProb_mul_productAverage_eq_signedCoeff_blockGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {s t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hMatch : x.matchesRow θ i s)
    (hEll : ell ≤ θ.aSize j t) (hM : m ≤ t)
    (hTrans : θ.canTransition i s j t) :
    θ.transitionProb i s j t *
        productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t
          (x.rowA i)ᶜ (x.rowB i)ᶜ
          (fun A' B' => h.lift A' * g.lift B') =
      θ.signedProjectionCoeff ell m i s j t *
        blockGenerator h g i s x := by
  rw [blockGenerator_eq_of_rowB_card h g hMatch.2]
  simpa [Harmonic.lift] using
    (SectorParams.transitionProb_mul_productAverage_lift_compl_eq_signedProjectionCoeff_of_canTransition
      (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
      (s := s) (t := t) (h := h.toFun) h.lowerShadow_zero
      (g := g.toFun) g.lowerShadow_zero (x.rowA i) (x.rowB i)
      hCardP hCardQ hMatch.1 hMatch.2 hEll hM hTrans)

theorem blockGenerator_eq_zero_of_not_active_of_canTransition
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {s t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hMatch : x.matchesRow θ i s)
    (hSourceNotActive : s ∉ θ.activeCounts ell m i)
    (hTargetActive : t ∈ θ.activeCounts ell m j)
    (hTrans : θ.canTransition i s j t) :
    blockGenerator h g i s x = 0 := by
  have hSourceNot : ¬ θ.active ell m i s := by
    intro hs
    exact hSourceNotActive
      ((SectorParams.mem_activeCounts (θ := θ) (ell := ell) (m := m)
        (i := i) (s := s)).mpr hs)
  have hFeas : θ.feasible i s := by
    constructor
    · rw [← hMatch.1, ← hCardP]
      exact Finset.card_le_univ (x.rowA i)
    · rw [← hMatch.2, ← hCardQ]
      exact Finset.card_le_univ (x.rowB i)
  have hEllCompl : ell ≤ θ.pCard - θ.aSize i s :=
    (SectorParams.active_ell_le_aSize_of_mem_activeCounts
      (θ := θ) hTargetActive).trans hTrans.1
  have hMCompl : m ≤ θ.qCard - s :=
    (SectorParams.active_m_le_count_of_mem_activeCounts
      (θ := θ) hTargetActive).trans hTrans.2
  by_cases hEllSource : ell ≤ θ.aSize i s
  · by_cases hMSource : m ≤ s
    · have hActive : θ.active ell m i s :=
        ⟨hFeas, hEllSource, hEllCompl, hMSource, hMCompl⟩
      exact (hSourceNot hActive).elim
    · have hBlt : (x.rowB i).card < m := by
        rw [hMatch.2]
        exact Nat.lt_of_not_ge hMSource
      have hgzero : g.lift (x.rowB i) = 0 := by
        simpa [Harmonic.lift] using
          (lift_eq_zero_of_card_lt (E := Q) g.toFun hBlt)
      rw [blockGenerator_eq_of_rowB_card h g hMatch.2]
      simp [hgzero]
  · have hAlt : (x.rowA i).card < ell := by
      rw [hMatch.1]
      exact Nat.lt_of_not_ge hEllSource
    have hhzero : h.lift (x.rowA i) = 0 := by
      simpa [Harmonic.lift] using
        (lift_eq_zero_of_card_lt (E := P) h.toFun hAlt)
    rw [blockGenerator_eq_of_rowB_card h g hMatch.2]
    simp [hhzero]

theorem sum_signedCoeff_blockGenerator_eq_single_of_matchesRow
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {s t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hActive : s ∈ θ.activeCounts ell m i)
    (hMatch : x.matchesRow θ i s) :
    (∑ s' ∈ θ.activeCounts ell m i,
        θ.signedProjectionCoeff ell m i s' j t *
          blockGenerator h g i s' x) =
      θ.signedProjectionCoeff ell m i s j t * blockGenerator h g i s x := by
  apply Finset.sum_eq_single s
  · intro s' hs' hs'ne
    have hCardNe : (x.rowB i).card ≠ s' := by
      intro hCard
      exact hs'ne (hCard.symm.trans hMatch.2)
    rw [blockGenerator_eq_zero_of_rowB_card_ne h g hCardNe, mul_zero]
  · intro hsNot
    exact (hsNot hActive).elim

theorem transitionProb_mul_productAverage_eq_sum_signedCoeff_blockGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {s t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hActive : s ∈ θ.activeCounts ell m i)
    (hMatch : x.matchesRow θ i s)
    (hEll : ell ≤ θ.aSize j t) (hM : m ≤ t)
    (hTrans : θ.canTransition i s j t) :
    θ.transitionProb i s j t *
        productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t
          (x.rowA i)ᶜ (x.rowB i)ᶜ
          (fun A' B' => h.lift A' * g.lift B') =
      ∑ s' ∈ θ.activeCounts ell m i,
        θ.signedProjectionCoeff ell m i s' j t *
          blockGenerator h g i s' x := by
  rw [transitionProb_mul_productAverage_eq_signedCoeff_blockGenerator
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (s := s) (t := t) h g x hCardP hCardQ hMatch hEll hM hTrans]
  rw [sum_signedCoeff_blockGenerator_eq_single_of_matchesRow
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (s := s) (t := t) h g x hActive hMatch]

theorem transitionProb_mul_productAverage_eq_sum_signedCoeff_blockGenerator_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {s t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hMatch : x.matchesRow θ i s)
    (hTargetActive : t ∈ θ.activeCounts ell m j) :
    θ.transitionProb i s j t *
        productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t
          (x.rowA i)ᶜ (x.rowB i)ᶜ
          (fun A' B' => h.lift A' * g.lift B') =
      ∑ s' ∈ θ.activeCounts ell m i,
        θ.signedProjectionCoeff ell m i s' j t *
          blockGenerator h g i s' x := by
  have hEll : ell ≤ θ.aSize j t :=
    SectorParams.active_ell_le_aSize_of_mem_activeCounts
      (θ := θ) hTargetActive
  have hM : m ≤ t :=
    SectorParams.active_m_le_count_of_mem_activeCounts
      (θ := θ) hTargetActive
  by_cases hTrans : θ.canTransition i s j t
  · by_cases hSourceActive : s ∈ θ.activeCounts ell m i
    · exact transitionProb_mul_productAverage_eq_sum_signedCoeff_blockGenerator
        (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
        (s := s) (t := t) h g x hCardP hCardQ hSourceActive hMatch
        hEll hM hTrans
    · have hLHS :
          θ.transitionProb i s j t *
              productPowersetCardAverage (P := P) (Q := Q)
                (θ.aSize j t) t (x.rowA i)ᶜ (x.rowB i)ᶜ
                (fun A' B' => h.lift A' * g.lift B') =
            θ.signedProjectionCoeff ell m i s j t *
              blockGenerator h g i s x :=
        transitionProb_mul_productAverage_eq_signedCoeff_blockGenerator
          (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
          (s := s) (t := t) h g x hCardP hCardQ hMatch hEll hM hTrans
      have hBlockZero : blockGenerator h g i s x = 0 :=
        blockGenerator_eq_zero_of_not_active_of_canTransition
          (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
          (s := s) (t := t) h g x hCardP hCardQ hMatch
          hSourceActive hTargetActive hTrans
      have hRHSZero :
          (∑ s' ∈ θ.activeCounts ell m i,
            θ.signedProjectionCoeff ell m i s' j t *
              blockGenerator h g i s' x) = 0 := by
        apply Finset.sum_eq_zero
        intro s' hs'
        have hsne : s' ≠ s := by
          intro hEq
          exact hSourceActive (by simpa [hEq] using hs')
        have hCardNe : (x.rowB i).card ≠ s' := by
          intro hCard
          exact hsne (hCard.symm.trans hMatch.2)
        rw [blockGenerator_eq_zero_of_rowB_card_ne h g hCardNe, mul_zero]
      calc
        θ.transitionProb i s j t *
            productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t
              (x.rowA i)ᶜ (x.rowB i)ᶜ
              (fun A' B' => h.lift A' * g.lift B') =
          θ.signedProjectionCoeff ell m i s j t *
              blockGenerator h g i s x := hLHS
        _ = 0 := by rw [hBlockZero, mul_zero]
        _ = ∑ s' ∈ θ.activeCounts ell m i,
              θ.signedProjectionCoeff ell m i s' j t *
                blockGenerator h g i s' x := hRHSZero.symm
  · have hTP :
        θ.transitionProb i s j t = 0 :=
      SectorParams.transitionProb_eq_zero_of_not_canTransition
        (θ := θ) (i := i) (s := s) (j := j) (t := t) hTrans
    have hSignedZero :
        θ.signedProjectionCoeff ell m i s j t = 0 :=
      SectorParams.signedProjectionCoeff_eq_zero_of_not_canTransition
        (θ := θ) (ell := ell) (m := m) (i := i) (s := s)
        (j := j) (t := t) hTrans
    have hRHSZero :
        (∑ s' ∈ θ.activeCounts ell m i,
          θ.signedProjectionCoeff ell m i s' j t *
            blockGenerator h g i s' x) = 0 := by
      apply Finset.sum_eq_zero
      intro s' hs'
      by_cases hsEq : s' = s
      · subst s'
        simp [hSignedZero]
      · have hCardNe : (x.rowB i).card ≠ s' := by
          intro hCard
          exact hsEq (hCard.symm.trans hMatch.2)
        rw [blockGenerator_eq_zero_of_rowB_card_ne h g hCardNe, mul_zero]
    calc
      θ.transitionProb i s j t *
          productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t
            (x.rowA i)ᶜ (x.rowB i)ᶜ
            (fun A' B' => h.lift A' * g.lift B') = 0 := by
          simp [hTP]
      _ = ∑ s' ∈ θ.activeCounts ell m i,
            θ.signedProjectionCoeff ell m i s' j t *
              blockGenerator h g i s' x := hRHSZero.symm

noncomputable def sectorBasisActionCoeff (θ : SectorParams) (ell m : Nat)
    (j : Fin 3) (t : Nat) (i : Fin 3) (s : Nat) : Rat :=
  if i = j then
    if s = t then 1 else 0
  else
    θ.signedProjectionCoeff ell m i s j t

noncomputable def sectorBasisColumnExpansion
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q) : Rat :=
  ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
    sectorBasisActionCoeff θ ell m j t i s * blockGenerator h g i s x

noncomputable def sectorCombination
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat) (x : SignedAllocationState P Q) : Rat :=
  ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
    coeff i s * blockGenerator h g i s x

noncomputable def sectorCombinationLinear
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m) :
    (Fin 3 → Nat → Rat) →ₗ[Rat] (SignedAllocationState P Q → Rat) where
  toFun coeff := fun x => sectorCombination θ h g coeff x
  map_add' coeff coeff' := by
    funext x
    unfold sectorCombination
    change
      (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
        (coeff i s + coeff' i s) * blockGenerator h g i s x) =
        (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
          coeff i s * blockGenerator h g i s x) +
          ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
            coeff' i s * blockGenerator h g i s x
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  map_smul' r coeff := by
    funext x
    unfold sectorCombination
    change
      (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
        (r * coeff i s) * blockGenerator h g i s x) =
        r * (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
          coeff i s * blockGenerator h g i s x)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring

@[simp]
theorem sectorCombinationLinear_apply
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat) (x : SignedAllocationState P Q) :
    sectorCombinationLinear θ h g coeff x = sectorCombination θ h g coeff x := rfl

abbrev ActiveSectorIndex (θ : SectorParams) (ell m : Nat) :=
  {row : Fin 3 × Nat // row ∈ θ.activeIndexFinset ell m}

noncomputable instance instFintypeActiveSectorIndex
    (θ : SectorParams) (ell m : Nat) :
    Fintype (ActiveSectorIndex θ ell m) := by
  classical
  exact Fintype.ofFinset (θ.activeIndexFinset ell m) (by intro row; rfl)

noncomputable def activeCoeffToFull
    (θ : SectorParams) (ell m : Nat)
    (coeff : ActiveSectorIndex θ ell m → Rat) :
    Fin 3 → Nat → Rat :=
  fun i s =>
    if hrow : (i, s) ∈ θ.activeIndexFinset ell m then
      coeff ⟨(i, s), hrow⟩
    else
      0

noncomputable def activeCoeffToFullReal
    (θ : SectorParams) (ell m : Nat)
    (coeff : ActiveSectorIndex θ ell m → ℝ) :
    Fin 3 → Nat → ℝ :=
  fun i s =>
    if hrow : (i, s) ∈ θ.activeIndexFinset ell m then
      coeff ⟨(i, s), hrow⟩
    else
      0

@[simp]
theorem activeCoeffToFull_apply_active
    (θ : SectorParams) {ell m : Nat}
    (coeff : ActiveSectorIndex θ ell m → Rat)
    {i : Fin 3} {s : Nat} (hs : s ∈ θ.activeCounts ell m i) :
    activeCoeffToFull θ ell m coeff i s =
      coeff ⟨(i, s),
        (SectorParams.mem_activeIndexFinset
          (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mpr hs⟩ := by
  classical
  simp [activeCoeffToFull,
    (SectorParams.mem_activeIndexFinset
      (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mpr hs]

@[simp]
theorem activeCoeffToFullReal_apply_active
    (θ : SectorParams) {ell m : Nat}
    (coeff : ActiveSectorIndex θ ell m → ℝ)
    {i : Fin 3} {s : Nat} (hs : s ∈ θ.activeCounts ell m i) :
    activeCoeffToFullReal θ ell m coeff i s =
      coeff ⟨(i, s),
        (SectorParams.mem_activeIndexFinset
          (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mpr hs⟩ := by
  classical
  simp [activeCoeffToFullReal,
    (SectorParams.mem_activeIndexFinset
      (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mpr hs]

@[simp]
theorem activeCoeffToFullReal_apply_subtype
    (θ : SectorParams) (ell m : Nat)
    (coeff : ActiveSectorIndex θ ell m → ℝ)
    (row : ActiveSectorIndex θ ell m) :
    activeCoeffToFullReal θ ell m coeff row.1.1 row.1.2 = coeff row := by
  classical
  rcases row with ⟨row, hrow⟩
  rcases row with ⟨i, s⟩
  have hs : s ∈ θ.activeCounts ell m i :=
    (SectorParams.mem_activeIndexFinset
      (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mp hrow
  simp [activeCoeffToFullReal_apply_active (θ := θ) coeff hs]

theorem activeCoeffToFull_piSingleRat_apply_active
    (θ : SectorParams) {ell m : Nat}
    (row : ActiveSectorIndex θ ell m)
    {i : Fin 3} {s : Nat} (hs : s ∈ θ.activeCounts ell m i) :
    activeCoeffToFull θ ell m (piSingleRat (Ω := ActiveSectorIndex θ ell m) row) i s =
      if (i, s) = row.1 then 1 else 0 := by
  classical
  rw [activeCoeffToFull_apply_active (θ := θ)
    (coeff := piSingleRat (Ω := ActiveSectorIndex θ ell m) row) hs]
  unfold piSingleRat
  by_cases hpair : (i, s) = row.1
  · simp [hpair]
  · have hsub :
        (⟨(i, s),
          (SectorParams.mem_activeIndexFinset
            (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mpr hs⟩ :
            ActiveSectorIndex θ ell m) ≠ row := by
      intro hEq
      exact hpair (congrArg Subtype.val hEq)
    simp [hpair, hsub]

noncomputable def activeCoeffToFullLinear
    (θ : SectorParams) (ell m : Nat) :
    (ActiveSectorIndex θ ell m → Rat) →ₗ[Rat] (Fin 3 → Nat → Rat) where
  toFun coeff := activeCoeffToFull θ ell m coeff
  map_add' coeff coeff' := by
    classical
    funext i s
    by_cases hrow : (i, s) ∈ θ.activeIndexFinset ell m
    · simp [activeCoeffToFull, hrow]
    · simp [activeCoeffToFull, hrow]
  map_smul' r coeff := by
    classical
    funext i s
    by_cases hrow : (i, s) ∈ θ.activeIndexFinset ell m
    · simp [activeCoeffToFull, hrow]
    · simp [activeCoeffToFull, hrow]

@[simp]
theorem activeCoeffToFullLinear_apply
    (θ : SectorParams) (ell m : Nat)
    (coeff : ActiveSectorIndex θ ell m → Rat) (i : Fin 3) (s : Nat) :
    activeCoeffToFullLinear θ ell m coeff i s =
      activeCoeffToFull θ ell m coeff i s := rfl

noncomputable def activeCoeffRestrictLinear
    (θ : SectorParams) (ell m : Nat) :
    (Fin 3 → Nat → Rat) →ₗ[Rat] (ActiveSectorIndex θ ell m → Rat) where
  toFun coeff := fun row => coeff row.1.1 row.1.2
  map_add' coeff coeff' := by
    funext row
    rfl
  map_smul' r coeff := by
    funext row
    rfl

@[simp]
theorem activeCoeffRestrictLinear_apply
    (θ : SectorParams) (ell m : Nat)
    (coeff : Fin 3 → Nat → Rat) (row : ActiveSectorIndex θ ell m) :
    activeCoeffRestrictLinear θ ell m coeff row = coeff row.1.1 row.1.2 := rfl

theorem sectorCombination_congr_active
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    {coeff coeff' : Fin 3 → Nat → Rat}
    (hcoeff :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        coeff i s = coeff' i s) :
    sectorCombination θ h g coeff = sectorCombination θ h g coeff' := by
  funext x
  unfold sectorCombination
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s hs
  rw [hcoeff i s hs]

/-- The generated sector for a fixed harmonic pair `h ⊗ g`, realized as the
range of the coefficient-to-function map.  This is the Lean object used for the
invariance part of row-space projection-resolution. -/
noncomputable def harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m) :
    Submodule Rat (SignedAllocationState P Q → Rat) :=
  LinearMap.range (sectorCombinationLinear θ h g)

abbrev HarmonicPairSectorIndex
    (P Q : Type*) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] :=
  Σ ell : Nat, Σ m : Nat, Harmonic P ell × Harmonic Q m

noncomputable def harmonicPairSectorOfIndex
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) (idx : HarmonicPairSectorIndex P Q) :
    Submodule Rat (SignedAllocationState P Q → Rat) :=
  harmonicPairSectorSubmodule θ idx.2.2.1 idx.2.2.2

def finiteSubmoduleOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (U V : Submodule Rat (SignedAllocationState P Q → Rat)) : Prop :=
  ∀ f : SignedAllocationState P Q → Rat, f ∈ U →
    ∀ g : SignedAllocationState P Q → Rat, g ∈ V → finiteInner f g = 0

def harmonicPairSectorsPairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) : Prop :=
  ∀ idx idx' : HarmonicPairSectorIndex P Q,
    idx ≠ idx' →
      finiteSubmoduleOrthogonal
        (harmonicPairSectorOfIndex θ idx)
        (harmonicPairSectorOfIndex θ idx')

noncomputable def harmonicPairSectorSpan
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) :
    Submodule Rat (SignedAllocationState P Q → Rat) :=
  ⨆ idx : HarmonicPairSectorIndex P Q, harmonicPairSectorOfIndex θ idx

def harmonicPairSectorSpanTop
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) : Prop :=
  ∀ f : SignedAllocationState P Q → Rat, f ∈ harmonicPairSectorSpan θ

structure HarmonicPairSectorOrthogonalDirectSum
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) where
  pairwise_orthogonal : harmonicPairSectorsPairwiseOrthogonal (P := P) (Q := Q) θ
  spans_top : harmonicPairSectorSpanTop (P := P) (Q := Q) θ

def harmonicPairSectorEigenUpper
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (SignedAllocationState P Q → Rat) →ₗ[Rat]
      (SignedAllocationState P Q → Rat))
    (bound : Rat) : Prop :=
  ∀ idx : HarmonicPairSectorIndex P Q, ∀ μ : Rat,
    ∀ f : SignedAllocationState P Q → Rat,
      f ∈ harmonicPairSectorOfIndex θ idx →
        f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound

def harmonicPairSectorIndexScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (idx : HarmonicPairSectorIndex P Q) : Prop :=
  idx.1 = 0 ∧ idx.2.1 = 0

def harmonicPairSectorIndexNonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (idx : HarmonicPairSectorIndex P Q) : Prop :=
  idx.1 ≠ 0 ∨ idx.2.1 ≠ 0

theorem harmonicPairSectorIndex_scalar_or_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (idx : HarmonicPairSectorIndex P Q) :
    harmonicPairSectorIndexScalar idx ∨ harmonicPairSectorIndexNonScalar idx := by
  by_cases hell : idx.1 = 0
  · by_cases hm : idx.2.1 = 0
    · exact Or.inl ⟨hell, hm⟩
    · exact Or.inr (Or.inr hm)
  · exact Or.inr (Or.inl hell)

theorem harmonicPairSectorEigenUpper_of_scalar_nonScalar
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (SignedAllocationState P Q → Rat) →ₗ[Rat]
      (SignedAllocationState P Q → Rat))
    {bound : Rat}
    (hScalar :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexScalar idx →
          ∀ μ : Rat, ∀ f : SignedAllocationState P Q → Rat,
            f ∈ harmonicPairSectorOfIndex θ idx →
              f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound)
    (hNonScalar :
      ∀ idx : HarmonicPairSectorIndex P Q,
        harmonicPairSectorIndexNonScalar idx →
          ∀ μ : Rat, ∀ f : SignedAllocationState P Q → Rat,
            f ∈ harmonicPairSectorOfIndex θ idx →
              f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound) :
    harmonicPairSectorEigenUpper (P := P) (Q := Q) θ T bound := by
  intro idx μ f hf hfnz hEig
  rcases harmonicPairSectorIndex_scalar_or_nonScalar (P := P) (Q := Q) idx with
    hidx | hidx
  · exact hScalar idx hidx μ f hf hfnz hEig
  · exact hNonScalar idx hidx μ f hf hfnz hEig

/-- A usable orthogonal direct-sum certificate: besides pairwise orthogonality
and spanning, it provides finite-support linear projections onto the harmonic
pair sectors and records that these projections commute with the operator. -/
structure HarmonicPairSectorProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (SignedAllocationState P Q → Rat) →ₗ[Rat]
      (SignedAllocationState P Q → Rat)) where
  directSum : HarmonicPairSectorOrthogonalDirectSum (P := P) (Q := Q) θ
  project :
    HarmonicPairSectorIndex P Q →
      (SignedAllocationState P Q → Rat) →ₗ[Rat]
        (SignedAllocationState P Q → Rat)
  finiteSupport :
    (SignedAllocationState P Q → Rat) → Finset (HarmonicPairSectorIndex P Q)
  decomposes :
    ∀ f : SignedAllocationState P Q → Rat,
      (∑ idx ∈ finiteSupport f, project idx f) = f
  project_mem :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ f : SignedAllocationState P Q → Rat,
        project idx f ∈ harmonicPairSectorOfIndex θ idx
  project_commutes :
    ∀ idx : HarmonicPairSectorIndex P Q,
      ∀ f : SignedAllocationState P Q → Rat,
        project idx (T f) = T (project idx f)

theorem eigenvalueUpperOnMeanZero_of_harmonicPairSectorProjectionResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (T : (SignedAllocationState P Q → Rat) →ₗ[Rat]
      (SignedAllocationState P Q → Rat))
    {bound : Rat}
    (R : HarmonicPairSectorProjectionResolution (P := P) (Q := Q) θ T)
    (hSector : harmonicPairSectorEigenUpper (P := P) (Q := Q) θ T bound) :
    EigenvalueUpperOnMeanZero
      (Ω := SignedAllocationState P Q) (fun f => T f) bound := by
  intro μ f _hf0 hfnz hEig
  classical
  have hExists :
      ∃ idx ∈ R.finiteSupport f, R.project idx f ≠ 0 := by
    by_contra hnone
    have hAll :
        ∀ idx ∈ R.finiteSupport f, R.project idx f = 0 := by
      intro idx hidx
      by_contra hne
      exact hnone ⟨idx, hidx, hne⟩
    have hSumZero :
        (∑ idx ∈ R.finiteSupport f, R.project idx f) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      exact hAll idx hidx
    have hfzero : f = 0 := by
      rw [← R.decomposes f, hSumZero]
    exact hfnz hfzero
  rcases hExists with ⟨idx, hidx, hproj_ne⟩
  have hProjEig :
      T (R.project idx f) = (fun x => μ * R.project idx f x) := by
    change T f = (fun x => μ * f x) at hEig
    calc
      T (R.project idx f) = R.project idx (T f) := by
        rw [← R.project_commutes idx f]
      _ = R.project idx (fun x => μ * f x) := by
        rw [hEig]
      _ = μ • R.project idx f := by
        change R.project idx (μ • f) = μ • R.project idx f
        exact (R.project idx).map_smul μ f
      _ = (fun x => μ * R.project idx f x) := by
        rfl
  exact hSector idx μ (R.project idx f) (R.project_mem idx f) hproj_ne hProjEig

theorem signedThreeProjection_eigenvalueUpper_of_harmonicPairSectorResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (R : HarmonicPairSectorProjectionResolution (P := P) (Q := Q) θ
      (signedThreeProjectionAverageLinear (P := P) (Q := Q)))
    (hSector :
      harmonicPairSectorEigenUpper (P := P) (Q := Q) θ
        (signedThreeProjectionAverageLinear (P := P) (Q := Q))
        ((2 : Rat) / 3)) :
    EigenvalueUpperOnMeanZero
      (Ω := SignedAllocationState P Q)
      (signedThreeProjectionAverage (P := P) (Q := Q))
      ((2 : Rat) / 3) := by
  change
    EigenvalueUpperOnMeanZero
      (Ω := SignedAllocationState P Q)
      (fun f => signedThreeProjectionAverageLinear (P := P) (Q := Q) f)
      ((2 : Rat) / 3)
  exact
    eigenvalueUpperOnMeanZero_of_harmonicPairSectorProjectionResolution
      (P := P) (Q := Q) θ
      (signedThreeProjectionAverageLinear (P := P) (Q := Q))
      R hSector

theorem signedThreeProjection_gap_ge_one_third_of_harmonicPairSectorResolution
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams)
    (R : HarmonicPairSectorProjectionResolution (P := P) (Q := Q) θ
      (signedThreeProjectionAverageLinear (P := P) (Q := Q)))
    (hSector :
      harmonicPairSectorEigenUpper (P := P) (Q := Q) θ
        (signedThreeProjectionAverageLinear (P := P) (Q := Q))
        ((2 : Rat) / 3)) :
    signedThreeProjectionGapCertificate (P := P) (Q := Q) ((1 : Rat) / 3) :=
  signedThreeProjection_gap_ge_one_third_of_eigenvalue_bound
    (P := P) (Q := Q)
    (signedThreeProjection_eigenvalueUpper_of_harmonicPairSectorResolution
      (P := P) (Q := Q) θ R hSector)

section FineToCoarseSectors

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq Ω] in
theorem finiteInner_sum_left (F : ι → Ω → Rat) (g : Ω → Rat) :
    finiteInner (∑ a : ι, F a) g = ∑ a : ι, finiteInner (F a) g := by
  unfold finiteInner
  calc
    (∑ x : Ω, (∑ a : ι, F a) x * g x)
        = ∑ x : Ω, (∑ a : ι, F a x) * g x := by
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
theorem finiteInner_sum_right (f : Ω → Rat) (G : ι → Ω → Rat) :
    finiteInner f (∑ a : ι, G a) = ∑ a : ι, finiteInner f (G a) := by
  unfold finiteInner
  calc
    (∑ x : Ω, f x * (∑ a : ι, G a) x)
        = ∑ x : Ω, f x * (∑ a : ι, G a x) := by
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
theorem finiteInner_span_span_eq_zero
    {S T : Set (Ω → Rat)}
    (hST : ∀ f ∈ S, ∀ g ∈ T, finiteInner f g = 0) :
    ∀ f ∈ Submodule.span Rat S,
      ∀ g ∈ Submodule.span Rat T, finiteInner f g = 0 := by
  classical
  intro f hf
  refine Submodule.span_induction ?base ?zero ?add ?smul hf
  · intro y hy g hg
    refine Submodule.span_induction ?baseR ?zeroR ?addR ?smulR hg
    · intro z hz
      exact hST y hy z hz
    · unfold finiteInner
      simp
    · intro z w _hz _hw hz0 hw0
      rw [finiteInner_add_right, hz0, hw0]
      ring
    · intro c z _hz hz0
      rw [finiteInner_smul_right, hz0]
      ring
  · intro g _hg
    unfold finiteInner
    simp
  · intro y z _hy _hz hy0 hz0 g hg
    rw [finiteInner_add_left, hy0 g hg, hz0 g hg]
    ring
  · intro c y _hy hy0 g hg
    rw [finiteInner_smul_left, hy0 g hg]
    ring

/-- A primitive finite orthogonal expansion of the mean-zero subspace.  This is
the linear-algebra content of a Parseval decomposition, without mentioning any
particular operator. -/
structure MeanZeroOrthogonalDecomposition
    (ι : Type*) [Fintype ι] where
  vec : ι → Ω → Rat
  coeff : (Ω → Rat) → ι → Rat
  vec_mean_zero : ∀ a : ι, finiteMeanZero (vec a)
  vec_ne_zero : ∀ a : ι, vec a ≠ 0
  expansion :
    ∀ f : Ω → Rat, finiteMeanZero f →
      (∑ a : ι, coeff f a • vec a) = f
  vec_orthogonal :
    ∀ a b : ι, a ≠ b → finiteInner (vec a) (vec b) = 0

/-- A finite orthogonal expansion of the full function space.  This is the
version naturally supplied by the Johnson slice `L^2` decomposition before the
constant/degree-zero directions are removed. -/
structure OrthogonalDecomposition
    (ι : Type*) [Fintype ι] where
  vec : ι → Ω → Rat
  coeff : (Ω → Rat) → ι → Rat
  vec_ne_zero : ∀ a : ι, vec a ≠ 0
  expansion :
    ∀ f : Ω → Rat, (∑ a : ι, coeff f a • vec a) = f
  vec_orthogonal :
    ∀ a b : ι, a ≠ b → finiteInner (vec a) (vec b) = 0

/-- The standard coordinate-vector orthogonal decomposition of a finite
function space.  This is useful for the one-dimensional/empty slice boundary
cases of the Johnson decomposition. -/
noncomputable def OrthogonalDecomposition.piSingle
    :
    OrthogonalDecomposition (Ω := Ω) Ω where
  vec := fun a => piSingleRat (Ω := Ω) a
  coeff := fun f a => f a
  vec_ne_zero := by
    intro a hzero
    have hAt := congrFun hzero a
    simp [piSingleRat] at hAt
  expansion := by
    intro f
    simpa [smul_eq_mul] using ratFunction_expand_piSingle (Ω := Ω) f
  vec_orthogonal := by
    intro a b hab
    rw [finiteInner_piSingle_left]
    simp [piSingleRat, hab]

/-- A finite nonzero orthogonal spanning family gives an
`OrthogonalDecomposition`.  This is the generic linear-algebra bridge needed
when a first-principles Johnson decomposition is supplied as a family of
orthogonal lifted harmonic vectors whose span is the whole slice space. -/
noncomputable def OrthogonalDecomposition.ofOrthogonalSpan
    {ι : Type*} [Fintype ι]
    (vec : ι → Ω → Rat)
    (vec_ne_zero : ∀ a : ι, vec a ≠ 0)
    (vec_orthogonal :
      ∀ a b : ι, a ≠ b → finiteInner (vec a) (vec b) = 0)
    (span_top : Submodule.span Rat (Set.range vec) = ⊤) :
    OrthogonalDecomposition (Ω := Ω) ι where
  vec := vec
  coeff := fun f a =>
    finiteInner f (vec a) / finiteInner (vec a) (vec a)
  vec_ne_zero := vec_ne_zero
  expansion := by
    intro f
    let coeff : ι → Rat :=
      fun a => finiteInner f (vec a) / finiteInner (vec a) (vec a)
    let s : Ω → Rat := ∑ a : ι, coeff a • vec a
    have hNorm_ne :
        ∀ a : ι, finiteInner (vec a) (vec a) ≠ 0 := by
      intro a hzero
      exact vec_ne_zero a
        ((finiteInner_self_eq_zero_iff (Ω := Ω) (vec a)).mp hzero)
    have hs_inner :
        ∀ a : ι, finiteInner s (vec a) = finiteInner f (vec a) := by
      intro a
      dsimp [s]
      calc
        finiteInner (∑ b : ι, coeff b • vec b) (vec a)
            = ∑ b : ι, finiteInner (coeff b • vec b) (vec a) := by
              rw [finiteInner_sum_left]
        _ = finiteInner (coeff a • vec a) (vec a) := by
              apply Finset.sum_eq_single a
              · intro b _ hb
                rw [finiteInner_smul_left]
                have hba : b ≠ a := fun h => hb h
                rw [vec_orthogonal b a hba]
                ring
              · intro hnot
                exact (hnot (Finset.mem_univ a)).elim
        _ = finiteInner f (vec a) := by
              rw [finiteInner_smul_left]
              dsimp [coeff]
              field_simp [hNorm_ne a]
    have hResidual_orth :
        ∀ a : ι, finiteInner (f - s) (vec a) = 0 := by
      intro a
      have hSubZero : (vec a - 0 : Ω → Rat) = vec a := by
        ext x
        simp
      rw [← hSubZero]
      rw [finiteInner_sub_sub f s (vec a) 0]
      rw [hs_inner a]
      simp [finiteInner]
    have hResidual_span :
        f - s ∈ Submodule.span Rat (Set.range vec) := by
      rw [span_top]
      exact Submodule.mem_top
    have hResidual_all :
        ∀ g : Ω → Rat, g ∈ Submodule.span Rat (Set.range vec) →
          finiteInner (f - s) g = 0 := by
      intro g hg
      refine Submodule.span_induction ?base ?zero ?add ?smul hg
      · intro y hy
        rcases hy with ⟨a, rfl⟩
        exact hResidual_orth a
      · simp [finiteInner]
      · intro y z _hy _hz hy0 hz0
        rw [finiteInner_add_right, hy0, hz0]
        ring
      · intro c y _hy hy0
        rw [finiteInner_smul_right, hy0]
        ring
    have hResidual_self : finiteInner (f - s) (f - s) = 0 :=
      hResidual_all (f - s) hResidual_span
    have hResidual_zero : f - s = 0 :=
      (finiteInner_self_eq_zero_iff (Ω := Ω) (f - s)).mp hResidual_self
    have hfs : f = s := sub_eq_zero.mp hResidual_zero
    dsimp [s, coeff] at hfs ⊢
    exact hfs.symm
  vec_orthogonal := vec_orthogonal

/-- Mean-zero analogue of `OrthogonalDecomposition.ofOrthogonalSpan`.  A finite
nonzero orthogonal family of mean-zero vectors whose span is exactly the
mean-zero subspace gives a `MeanZeroOrthogonalDecomposition`. -/
noncomputable def MeanZeroOrthogonalDecomposition.ofOrthogonalSpan
    {ι : Type*} [Fintype ι]
    (vec : ι → Ω → Rat)
    (vec_mean_zero : ∀ a : ι, finiteMeanZero (vec a))
    (vec_ne_zero : ∀ a : ι, vec a ≠ 0)
    (vec_orthogonal :
      ∀ a b : ι, a ≠ b → finiteInner (vec a) (vec b) = 0)
    (span_meanZero :
      Submodule.span Rat (Set.range vec) =
        finiteMeanZeroSubmodule (Ω := Ω)) :
    MeanZeroOrthogonalDecomposition (Ω := Ω) ι where
  vec := vec
  coeff := fun f a =>
    finiteInner f (vec a) / finiteInner (vec a) (vec a)
  vec_mean_zero := vec_mean_zero
  vec_ne_zero := vec_ne_zero
  expansion := by
    intro f hf
    let coeff : ι → Rat :=
      fun a => finiteInner f (vec a) / finiteInner (vec a) (vec a)
    let s : Ω → Rat := ∑ a : ι, coeff a • vec a
    have hNorm_ne :
        ∀ a : ι, finiteInner (vec a) (vec a) ≠ 0 := by
      intro a hzero
      exact vec_ne_zero a
        ((finiteInner_self_eq_zero_iff (Ω := Ω) (vec a)).mp hzero)
    have hs_inner :
        ∀ a : ι, finiteInner s (vec a) = finiteInner f (vec a) := by
      intro a
      dsimp [s]
      calc
        finiteInner (∑ b : ι, coeff b • vec b) (vec a)
            = ∑ b : ι, finiteInner (coeff b • vec b) (vec a) := by
              rw [finiteInner_sum_left]
        _ = finiteInner (coeff a • vec a) (vec a) := by
              apply Finset.sum_eq_single a
              · intro b _ hb
                rw [finiteInner_smul_left]
                have hba : b ≠ a := fun h => hb h
                rw [vec_orthogonal b a hba]
                ring
              · intro hnot
                exact (hnot (Finset.mem_univ a)).elim
        _ = finiteInner f (vec a) := by
              rw [finiteInner_smul_left]
              dsimp [coeff]
              field_simp [hNorm_ne a]
    have hResidual_orth :
        ∀ a : ι, finiteInner (f - s) (vec a) = 0 := by
      intro a
      have hSubZero : (vec a - 0 : Ω → Rat) = vec a := by
        ext x
        simp
      rw [← hSubZero]
      rw [finiteInner_sub_sub f s (vec a) 0]
      rw [hs_inner a]
      simp [finiteInner]
    have hfSpan : f ∈ Submodule.span Rat (Set.range vec) := by
      rw [span_meanZero]
      exact hf
    have hsSpan : s ∈ Submodule.span Rat (Set.range vec) := by
      dsimp [s]
      apply Submodule.sum_mem
      intro a _
      exact
        Submodule.smul_mem (Submodule.span Rat (Set.range vec))
          (coeff a)
          (Submodule.subset_span (Set.mem_range_self a))
    have hResidual_span :
        f - s ∈ Submodule.span Rat (Set.range vec) :=
      Submodule.sub_mem (Submodule.span Rat (Set.range vec)) hfSpan hsSpan
    have hResidual_all :
        ∀ g : Ω → Rat, g ∈ Submodule.span Rat (Set.range vec) →
          finiteInner (f - s) g = 0 := by
      intro g hg
      refine Submodule.span_induction ?base ?zero ?add ?smul hg
      · intro y hy
        rcases hy with ⟨a, rfl⟩
        exact hResidual_orth a
      · simp [finiteInner]
      · intro y z _hy _hz hy0 hz0
        rw [finiteInner_add_right, hy0, hz0]
        ring
      · intro c y _hy hy0
        rw [finiteInner_smul_right, hy0]
        ring
    have hResidual_self : finiteInner (f - s) (f - s) = 0 :=
      hResidual_all (f - s) hResidual_span
    have hResidual_zero : f - s = 0 :=
      (finiteInner_self_eq_zero_iff (Ω := Ω) (f - s)).mp hResidual_self
    have hfs : f = s := sub_eq_zero.mp hResidual_zero
    dsimp [s, coeff] at hfs ⊢
    exact hfs.symm
  vec_orthogonal := vec_orthogonal

omit [DecidableEq Ω] in
theorem finiteMeanZero_sub_finiteMean_const
    [Nonempty Ω] (f : Ω → Rat) :
    finiteMeanZero (f - finiteMean f • fun _ : Ω => (1 : Rat)) := by
  classical
  unfold finiteMeanZero finiteMean
  have hcardRat : (Fintype.card Ω : Rat) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Ω))
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_sub_distrib]
  have hConst :
      (∑ x : Ω, (∑ y : Ω, f y) / (Fintype.card Ω : Rat)) =
        (Fintype.card Ω : Rat) *
          ((∑ y : Ω, f y) / (Fintype.card Ω : Rat)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp [Finset.card_univ]
  rw [hConst]
  field_simp [hcardRat]
  ring

noncomputable def MeanZeroOrthogonalDecomposition.toFullWithConstant
    {ι : Type*} [Fintype ι] [Nonempty Ω]
    (D : MeanZeroOrthogonalDecomposition (Ω := Ω) ι) :
    OrthogonalDecomposition (Ω := Ω) (Option ι) where
  vec := fun a =>
    match a with
    | none => fun _ : Ω => (1 : Rat)
    | some b => D.vec b
  coeff := fun f a =>
    match a with
    | none => finiteMean f
    | some b =>
        D.coeff (f - finiteMean f • fun _ : Ω => (1 : Rat)) b
  vec_ne_zero := by
    intro a
    cases a with
    | none =>
        intro hzero
        let x0 : Ω := Classical.choice (inferInstance : Nonempty Ω)
        have hx := congrFun hzero x0
        norm_num at hx
    | some b =>
        exact D.vec_ne_zero b
  expansion := by
    intro f
    classical
    let one : Ω → Rat := fun _ => 1
    let r : Ω → Rat := f - finiteMean f • one
    have hr : finiteMeanZero r := by
      simpa [r, one] using
        finiteMeanZero_sub_finiteMean_const (Ω := Ω) f
    have hExp := D.expansion r hr
    rw [Fintype.sum_option]
    change finiteMean f • one +
        (∑ b : ι, D.coeff r b • D.vec b) = f
    rw [hExp]
    ext x
    simp [r, one]
  vec_orthogonal := by
    intro a b hab
    cases a with
    | none =>
        cases b with
        | none => exact (hab rfl).elim
        | some b =>
            have hb := D.vec_mean_zero b
            simpa [finiteInner, finiteMeanZero] using hb
    | some a =>
        cases b with
        | none =>
            have ha := D.vec_mean_zero a
            simpa [finiteInner, finiteMeanZero] using ha
        | some b =>
            exact D.vec_orthogonal a b (by
              intro h
              exact hab (by simp [h]))

omit [DecidableEq Ω] in
theorem finiteMeanZero_eq_zero_of_subsingleton
    [Subsingleton Ω] {f : Ω → Rat} (hf0 : finiteMeanZero f) :
    f = 0 := by
  funext x
  have hsum : (∑ y : Ω, f y) = f x := by
    apply Finset.sum_eq_single x
    · intro y _ hyx
      exact (hyx (Subsingleton.elim y x)).elim
    · intro hnot
      exact (hnot (Finset.mem_univ x)).elim
  exact hsum ▸ hf0

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.coeff_inner
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι) (f : Ω → Rat) :
    finiteInner (D.vec a) f =
      D.coeff f a * finiteInner (D.vec a) (D.vec a) := by
  classical
  have hExpand := D.expansion f
  calc
    finiteInner (D.vec a) f =
        finiteInner (D.vec a)
          (∑ b : ι, D.coeff f b • D.vec b) := by
          exact congrArg (fun z => finiteInner (D.vec a) z) hExpand.symm
    _ = ∑ b : ι, finiteInner (D.vec a)
          (D.coeff f b • D.vec b) := by
          rw [finiteInner_sum_right]
    _ = finiteInner (D.vec a) (D.coeff f a • D.vec a) := by
          apply Finset.sum_eq_single a
          · intro b _ hba
            rw [finiteInner_smul_right]
            have hab : a ≠ b := fun h => hba h.symm
            rw [D.vec_orthogonal a b hab]
            ring
          · intro hnot
            exact (hnot (Finset.mem_univ a)).elim
    _ = D.coeff f a * finiteInner (D.vec a) (D.vec a) := by
          rw [finiteInner_smul_right]

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.coeff_add
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι) (f g : Ω → Rat) :
    D.coeff (f + g) a = D.coeff f a + D.coeff g a := by
  classical
  let n := finiteInner (D.vec a) (D.vec a)
  have hn : n ≠ 0 := by
    intro hzero
    exact D.vec_ne_zero a
      ((finiteInner_self_eq_zero_iff (Ω := Ω) (D.vec a)).mp hzero)
  have hmul :
      D.coeff (f + g) a * n =
        (D.coeff f a + D.coeff g a) * n := by
    calc
      D.coeff (f + g) a * n =
          finiteInner (D.vec a) (f + g) := by
            exact (D.coeff_inner a (f + g)).symm
      _ = finiteInner (D.vec a) f + finiteInner (D.vec a) g := by
            rw [finiteInner_add_right]
      _ = D.coeff f a * n + D.coeff g a * n := by
            rw [D.coeff_inner a f, D.coeff_inner a g]
      _ = (D.coeff f a + D.coeff g a) * n := by
            ring
  exact mul_right_cancel₀ hn hmul

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.coeff_smul
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι) (c : Rat) (f : Ω → Rat) :
    D.coeff (c • f) a = c * D.coeff f a := by
  classical
  let n := finiteInner (D.vec a) (D.vec a)
  have hn : n ≠ 0 := by
    intro hzero
    exact D.vec_ne_zero a
      ((finiteInner_self_eq_zero_iff (Ω := Ω) (D.vec a)).mp hzero)
  have hmul :
      D.coeff (c • f) a * n =
        (c * D.coeff f a) * n := by
    calc
      D.coeff (c • f) a * n =
          finiteInner (D.vec a) (c • f) := by
            exact (D.coeff_inner a (c • f)).symm
      _ = c * finiteInner (D.vec a) f := by
            rw [finiteInner_smul_right]
      _ = c * (D.coeff f a * n) := by
            rw [D.coeff_inner a f]
      _ = (c * D.coeff f a) * n := by
            ring
  exact mul_right_cancel₀ hn hmul

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.coeff_zero
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι) (a : ι) :
    D.coeff 0 a = 0 := by
  have h := D.coeff_smul a (0 : Rat) (D.vec a)
  simpa using h

noncomputable def OrthogonalDecomposition.coeffLinearMap
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι) (a : ι) :
    (Ω → Rat) →ₗ[Rat] Rat where
  toFun f := D.coeff f a
  map_add' f g := D.coeff_add a f g
  map_smul' c f := by
    simpa [smul_eq_mul] using D.coeff_smul a c f

noncomputable def OrthogonalDecomposition.project
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι) (a : ι) :
    (Ω → Rat) →ₗ[Rat] (Ω → Rat) where
  toFun f := D.coeff f a • D.vec a
  map_add' f g := by
    ext x
    simp [OrthogonalDecomposition.coeff_add]
    ring
  map_smul' c f := by
    ext x
    simp [OrthogonalDecomposition.coeff_smul, smul_eq_mul]
    ring

noncomputable def OrthogonalDecomposition.vectorSubmodule
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι) (a : ι) :
    Submodule Rat (Ω → Rat) :=
  Submodule.span Rat ({D.vec a} : Set (Ω → Rat))

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.project_mem_vectorSubmodule
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι) (f : Ω → Rat) :
    D.project a f ∈ D.vectorSubmodule a := by
  exact
    Submodule.smul_mem (D.vectorSubmodule a) (D.coeff f a)
      (Submodule.subset_span (by simp))

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.coeff_vec_self
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι) (a : ι) :
    D.coeff (D.vec a) a = 1 := by
  classical
  let n := finiteInner (D.vec a) (D.vec a)
  have hn : n ≠ 0 := by
    intro hzero
    exact D.vec_ne_zero a
      ((finiteInner_self_eq_zero_iff (Ω := Ω) (D.vec a)).mp hzero)
  have hmul : D.coeff (D.vec a) a * n = 1 * n := by
    calc
      D.coeff (D.vec a) a * n =
          finiteInner (D.vec a) (D.vec a) := by
            exact (D.coeff_inner a (D.vec a)).symm
      _ = 1 * n := by
            simp [n]
  exact mul_right_cancel₀ hn hmul

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.coeff_vec_of_ne
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    {a b : ι} (hab : a ≠ b) :
    D.coeff (D.vec b) a = 0 := by
  classical
  let n := finiteInner (D.vec a) (D.vec a)
  have hn : n ≠ 0 := by
    intro hzero
    exact D.vec_ne_zero a
      ((finiteInner_self_eq_zero_iff (Ω := Ω) (D.vec a)).mp hzero)
  have hmul : D.coeff (D.vec b) a * n = 0 * n := by
    calc
      D.coeff (D.vec b) a * n =
          finiteInner (D.vec a) (D.vec b) := by
            exact (D.coeff_inner a (D.vec b)).symm
      _ = 0 * n := by
            rw [D.vec_orthogonal a b hab]
            ring
  exact mul_right_cancel₀ hn hmul

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.project_id_on_vectorSubmodule
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι) {f : Ω → Rat}
    (hf : f ∈ D.vectorSubmodule a) :
    D.project a f = f := by
  classical
  refine Submodule.span_induction ?base ?zero ?add ?smul hf
  · intro y hy
    have hyEq : y = D.vec a := by simpa using hy
    subst y
    ext x
    simp [OrthogonalDecomposition.project, OrthogonalDecomposition.coeff_vec_self]
  · ext x
    simp [OrthogonalDecomposition.project, OrthogonalDecomposition.coeff_zero]
  · intro y z _hy _hz hy hz
    rw [map_add, hy, hz]
  · intro c y _hy hy
    rw [map_smul, hy]

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.project_zero_on_other_vectorSubmodule
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    {a b : ι} (hab : a ≠ b) {f : Ω → Rat}
    (hf : f ∈ D.vectorSubmodule b) :
    D.project a f = 0 := by
  classical
  refine Submodule.span_induction ?base ?zero ?add ?smul hf
  · intro y hy
    have hyEq : y = D.vec b := by simpa using hy
    subst y
    ext x
    simp [OrthogonalDecomposition.project,
      OrthogonalDecomposition.coeff_vec_of_ne D hab]
  · ext x
    simp [OrthogonalDecomposition.project, OrthogonalDecomposition.coeff_zero]
  · intro y z _hy _hz hy hz
    rw [map_add, hy, hz]
    simp
  · intro c y _hy hy
    rw [map_smul, hy]
    simp

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.project_orthogonal
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    {a b : ι} (hab : a ≠ b) (f g : Ω → Rat) :
    finiteInner (D.project a f) (D.project b g) = 0 := by
  change
    finiteInner (D.coeff f a • D.vec a)
        (D.coeff g b • D.vec b) = 0
  rw [finiteInner_smul_smul, D.vec_orthogonal a b hab]
  ring

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.project_meanZero_of_vec_meanZero
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι)
    (hVec : finiteMeanZero (D.vec a)) :
    ∀ f : Ω → Rat, finiteMeanZero f → finiteMeanZero (D.project a f) := by
  intro f _hf
  change finiteMeanZero (D.coeff f a • D.vec a)
  exact (finiteMeanZeroSubmodule (Ω := Ω)).smul_mem (D.coeff f a) hVec

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.project_meanZero_of_one_mem_vectorSubmodule
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι)
    (hOne : (fun _ : Ω => (1 : Rat)) ∈ D.vectorSubmodule a) :
    ∀ f : Ω → Rat, finiteMeanZero f → finiteMeanZero (D.project a f) := by
  classical
  intro f hf0
  let one : Ω → Rat := fun _ => 1
  have hOneProj : D.project a one = one :=
    D.project_id_on_vectorSubmodule a hOne
  have hfInner : finiteInner f one = 0 := by
    simpa [finiteMeanZero, finiteInner, one] using hf0
  have hDecomp : (∑ b : ι, D.project b f) = f := by
    simpa [OrthogonalDecomposition.project] using D.expansion f
  have hDecompInner :
      finiteInner f one =
        ∑ b : ι, finiteInner (D.project b f) one := by
    calc
      finiteInner f one =
          finiteInner (∑ b : ι, D.project b f) one := by
            rw [hDecomp]
      _ = ∑ b : ι, finiteInner (D.project b f) one := by
            exact finiteInner_sum_left
              (Ω := Ω) (ι := ι) (fun b => D.project b f) one
  have hOnly :
      (∑ b : ι, finiteInner (D.project b f) one) =
        finiteInner (D.project a f) one := by
    apply Finset.sum_eq_single a
    · intro b _ hb
      have hOrth := D.project_orthogonal (a := b) (b := a) hb f one
      simpa [hOneProj] using hOrth
    · intro hnot
      exact (hnot (Finset.mem_univ a)).elim
  have hTargetInner : finiteInner (D.project a f) one = 0 := by
    calc
      finiteInner (D.project a f) one =
          ∑ b : ι, finiteInner (D.project b f) one := hOnly.symm
      _ = finiteInner f one := hDecompInner.symm
      _ = 0 := hfInner
  simpa [finiteMeanZero, finiteInner, one] using hTargetInner

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.vec_meanZero_of_project_one_eq_zero
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι)
    (hProjZero : D.project a (fun _ : Ω => (1 : Rat)) = 0) :
    finiteMeanZero (D.vec a) := by
  classical
  let one : Ω → Rat := fun _ => 1
  have hsmul : D.coeff one a • D.vec a = 0 := by
    simpa [OrthogonalDecomposition.project, one] using hProjZero
  have hCoeffZero : D.coeff one a = 0 := by
    by_contra hCoeff
    have hVecZero : D.vec a = 0 := by
      funext x
      have hx := congrFun hsmul x
      change D.coeff one a * D.vec a x = 0 at hx
      exact (mul_eq_zero.mp hx).resolve_left hCoeff
    exact D.vec_ne_zero a hVecZero
  have hInnerZero : finiteInner (D.vec a) one = 0 := by
    rw [D.coeff_inner a one, hCoeffZero]
    ring
  simpa [finiteMeanZero, finiteInner, one] using hInnerZero

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.project_one_eq_zero_of_vec_meanZero
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι)
    (hVec : finiteMeanZero (D.vec a)) :
    D.project a (fun _ : Ω => (1 : Rat)) = 0 := by
  classical
  let one : Ω → Rat := fun _ => 1
  have hInnerZero : finiteInner (D.vec a) one = 0 := by
    simpa [finiteMeanZero, finiteInner, one] using hVec
  have hCoeffNorm :
      D.coeff one a * finiteInner (D.vec a) (D.vec a) = 0 := by
    have h := D.coeff_inner a one
    rw [hInnerZero] at h
    exact h.symm
  have hNormNe : finiteInner (D.vec a) (D.vec a) ≠ 0 := by
    intro hNorm
    exact D.vec_ne_zero a
      ((finiteInner_self_eq_zero_iff (Ω := Ω) (D.vec a)).mp hNorm)
  have hCoeff : D.coeff one a = 0 :=
    (mul_eq_zero.mp hCoeffNorm).resolve_right hNormNe
  ext x
  simp [OrthogonalDecomposition.project, one, hCoeff]

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.one_mem_or_vec_meanZero_of_project_one_id_or_zero
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι)
    (hProjectOne :
      D.project a (fun _ : Ω => (1 : Rat)) = (fun _ : Ω => (1 : Rat)) ∨
        D.project a (fun _ : Ω => (1 : Rat)) = 0) :
    ((fun _ : Ω => (1 : Rat)) ∈ D.vectorSubmodule a) ∨
      finiteMeanZero (D.vec a) := by
  rcases hProjectOne with hOne | hZero
  · left
    rw [← hOne]
    exact D.project_mem_vectorSubmodule a (fun _ : Ω => (1 : Rat))
  · right
    exact D.vec_meanZero_of_project_one_eq_zero a hZero

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.one_mem_or_vec_meanZero_of_vec_constant_or_meanZero
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι)
    (hConstOrMeanZero :
      (∀ x y : Ω, D.vec a x = D.vec a y) ∨
        finiteMeanZero (D.vec a)) :
    ((fun _ : Ω => (1 : Rat)) ∈ D.vectorSubmodule a) ∨
      finiteMeanZero (D.vec a) := by
  classical
  rcases hConstOrMeanZero with hConst | hMean
  · left
    by_cases hΩ : Nonempty Ω
    · let x0 : Ω := Classical.choice hΩ
      have hx0 : D.vec a x0 ≠ 0 := by
        intro hxzero
        have hVecZero : D.vec a = 0 := by
          funext x
          calc
            D.vec a x = D.vec a x0 := hConst x x0
            _ = 0 := hxzero
        exact D.vec_ne_zero a hVecZero
      have hone :
          (fun _ : Ω => (1 : Rat)) =
            (D.vec a x0)⁻¹ • D.vec a := by
        funext x
        change (1 : Rat) = (D.vec a x0)⁻¹ * D.vec a x
        rw [hConst x x0]
        field_simp [hx0]
      rw [hone]
      exact
        Submodule.smul_mem (D.vectorSubmodule a) _
          (Submodule.subset_span
            (by simp))
    · have hVecZero : D.vec a = 0 := by
        funext x
        exact (hΩ ⟨x⟩).elim
      exact (D.vec_ne_zero a hVecZero).elim
  · right
    exact hMean

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.project_one_id_or_zero_of_one_mem_or_vec_meanZero
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (a : ι)
    (hOneOrMean :
      ((fun _ : Ω => (1 : Rat)) ∈ D.vectorSubmodule a) ∨
        finiteMeanZero (D.vec a)) :
    D.project a (fun _ : Ω => (1 : Rat)) = (fun _ : Ω => (1 : Rat)) ∨
      D.project a (fun _ : Ω => (1 : Rat)) = 0 := by
  rcases hOneOrMean with hOne | hMean
  · left
    exact D.project_id_on_vectorSubmodule a hOne
  · right
    exact D.project_one_eq_zero_of_vec_meanZero a hMean

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.operator_preserves_vectorSubmodule_of_eigen
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (eigenvalue : ι → Rat)
    (hEigen :
      ∀ a : ι, T (D.vec a) = fun x => eigenvalue a * D.vec a x) :
    ∀ a : ι, ∀ f : Ω → Rat,
      f ∈ D.vectorSubmodule a → T f ∈ D.vectorSubmodule a := by
  intro a f hf
  classical
  refine Submodule.span_induction ?base ?zero ?add ?smul hf
  · intro y hy
    have hyEq : y = D.vec a := by simpa using hy
    subst y
    have hT : T (D.vec a) = eigenvalue a • D.vec a := by
      funext x
      simpa using congrFun (hEigen a) x
    rw [hT]
    exact
      Submodule.smul_mem (D.vectorSubmodule a) (eigenvalue a)
        (Submodule.subset_span
          (by simp))
  · rw [map_zero]
    exact Submodule.zero_mem (D.vectorSubmodule a)
  · intro y z _hy _hz hy hz
    rw [map_add]
    exact Submodule.add_mem (D.vectorSubmodule a) hy hz
  · intro c y _hy hy
    rw [map_smul]
    exact Submodule.smul_mem (D.vectorSubmodule a) c hy

omit [DecidableEq Ω] in
theorem OrthogonalDecomposition.coeff_eq_zero_of_meanZero_of_constant
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    {degree : ι → Nat}
    (hConstZero :
      ∀ a : ι, degree a = 0 → ∀ x y : Ω, D.vec a x = D.vec a y)
    {f : Ω → Rat} (hf0 : finiteMeanZero f)
    {a : ι} (ha0 : degree a = 0) :
    D.coeff f a = 0 := by
  classical
  by_cases hΩ : Nonempty Ω
  · rcases hΩ with ⟨x0⟩
    have hInnerZero : finiteInner (D.vec a) f = 0 := by
      unfold finiteInner finiteMeanZero at *
      calc
        (∑ x : Ω, D.vec a x * f x) =
            ∑ x : Ω, D.vec a x0 * f x := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hConstZero a ha0 x x0]
        _ = D.vec a x0 * (∑ x : Ω, f x) := by
            rw [Finset.mul_sum]
        _ = 0 := by
            rw [hf0]
            ring
    have hCoeffNorm :
        D.coeff f a * finiteInner (D.vec a) (D.vec a) = 0 := by
      have h := D.coeff_inner a f
      rw [hInnerZero] at h
      exact h.symm
    have hNormNe : finiteInner (D.vec a) (D.vec a) ≠ 0 := by
      intro hNorm
      exact D.vec_ne_zero a
        ((finiteInner_self_eq_zero_iff (Ω := Ω) (D.vec a)).mp hNorm)
    exact (mul_eq_zero.mp hCoeffNorm).resolve_right hNormNe
  · have hVecZero : D.vec a = 0 := by
      funext x
      exact (hΩ ⟨x⟩).elim
    exact (D.vec_ne_zero a hVecZero).elim

noncomputable def OrthogonalDecomposition.toMeanZeroPositiveDegree
    {ι : Type*} [Fintype ι]
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (degree : ι → Nat)
    (hMeanPos :
      ∀ a : ι, 0 < degree a → finiteMeanZero (D.vec a))
    (hConstZero :
      ∀ a : ι, degree a = 0 → ∀ x y : Ω, D.vec a x = D.vec a y) :
    MeanZeroOrthogonalDecomposition (Ω := Ω) {a : ι // 0 < degree a} where
  vec a := D.vec a.1
  coeff f a := D.coeff f a.1
  vec_mean_zero a := hMeanPos a.1 a.2
  vec_ne_zero a := D.vec_ne_zero a.1
  expansion := by
    intro f hf0
    classical
    let term : ι → Ω → Rat := fun a => D.coeff f a • D.vec a
    let S : Finset ι := Finset.univ.filter (fun a : ι => 0 < degree a)
    have hSubtype :
        (∑ a : {a : ι // 0 < degree a}, D.coeff f a.1 • D.vec a.1) =
          ∑ a ∈ S, term a := by
      let e : {a : ι // 0 < degree a} ≃ {a : ι // a ∈ S} :=
        { toFun := fun a =>
            ⟨a.1, by
              dsimp [S]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩⟩
          invFun := fun a =>
            ⟨a.1, by
              have ha : a.1 ∈ Finset.univ.filter
                  (fun a : ι => 0 < degree a) := by
                exact a.2
              exact (Finset.mem_filter.mp ha).2⟩
          left_inv := by
            intro a
            rfl
          right_inv := by
            intro a
            rfl }
      calc
        (∑ a : {a : ι // 0 < degree a}, D.coeff f a.1 • D.vec a.1) =
            ∑ a : {a : ι // a ∈ S}, term a.1 := by
            exact Fintype.sum_equiv e
              (fun a : {a : ι // 0 < degree a} =>
                D.coeff f a.1 • D.vec a.1)
              (fun a : {a : ι // a ∈ S} => term a.1)
              (by intro a; rfl)
        _ = ∑ a ∈ S, term a := by
            rw [Finset.univ_eq_attach S]
            exact Finset.sum_attach S (fun a => term a)
    have hFilterFull :
        (∑ a ∈ S, term a) = ∑ a : ι, term a := by
      apply Finset.sum_subset
      · intro a _ha
        exact Finset.mem_univ a
      · intro a _ha hnot
        have hnotPos : ¬ 0 < degree a := by
          intro hpos
          exact hnot (by simp [S, hpos])
        have ha0 : degree a = 0 := Nat.eq_zero_of_not_pos hnotPos
        have hc :=
          D.coeff_eq_zero_of_meanZero_of_constant
            (degree := degree) hConstZero hf0 ha0
        simp [term, hc]
    calc
      (∑ a : {a : ι // 0 < degree a}, D.coeff f a.1 • D.vec a.1)
          = ∑ a ∈ S, term a := hSubtype
      _ = ∑ a : ι, term a := hFilterFull
      _ = f := by
          simpa [term] using D.expansion f
  vec_orthogonal := by
    intro a b hab
    exact D.vec_orthogonal a.1 b.1 (fun h => hab (Subtype.ext h))

theorem finiteInner_prod_tensor
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f f' : α → Rat) (g g' : β → Rat) :
    finiteInner (Ω := α × β)
        (fun z => f z.1 * g z.2)
        (fun z => f' z.1 * g' z.2) =
      finiteInner f f' * finiteInner g g' := by
  classical
  unfold finiteInner
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : α, ∑ y : β,
      (f x * g y) * (f' x * g' y))
        =
      ∑ x : α, f x * f' x * (∑ y : β, g y * g' y) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
    _ =
      (∑ x : α, f x * f' x) * (∑ y : β, g y * g' y) := by
        rw [Finset.sum_mul]
    _ =
      (∑ x : α, f x * f' x) *
        (∑ x : β, g x * g' x) := rfl

theorem finiteMeanZero_prod_left
    {α β : Type*} [Fintype α] [Fintype β]
    {f : α → Rat} (g : β → Rat)
    (hf : finiteMeanZero f) :
    finiteMeanZero (fun z : α × β => f z.1 * g z.2) := by
  classical
  unfold finiteMeanZero at *
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : α, ∑ y : β, f x * g y)
        = ∑ x : α, f x * (∑ y : β, g y) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ = (∑ x : α, f x) * (∑ y : β, g y) := by
          rw [Finset.sum_mul]
    _ = 0 := by
          rw [hf]
          ring

theorem finiteMeanZero_prod_right
    {α β : Type*} [Fintype α] [Fintype β]
    (f : α → Rat) {g : β → Rat}
    (hg : finiteMeanZero g) :
    finiteMeanZero (fun z : α × β => f z.1 * g z.2) := by
  classical
  unfold finiteMeanZero at *
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : α, ∑ y : β, f x * g y)
        = ∑ x : α, f x * (∑ y : β, g y) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ = (∑ x : α, f x) * (∑ y : β, g y) := by
          rw [Finset.sum_mul]
    _ = 0 := by
          rw [hg]
          ring

noncomputable def OrthogonalDecomposition.prod
    {α β ι κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [Fintype κ]
    (Dα : OrthogonalDecomposition (Ω := α) ι)
    (Dβ : OrthogonalDecomposition (Ω := β) κ) :
    OrthogonalDecomposition (Ω := α × β) (ι × κ) where
  vec ab := fun z => Dα.vec ab.1 z.1 * Dβ.vec ab.2 z.2
  coeff f ab :=
    Dβ.coeff (fun y : β => Dα.coeff (fun x : α => f (x, y)) ab.1) ab.2
  vec_ne_zero := by
    intro ab hzero
    rcases ab with ⟨a, b⟩
    have haExists : ∃ x : α, Dα.vec a x ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact Dα.vec_ne_zero a (by funext x; exact hnone x)
    have hbExists : ∃ y : β, Dβ.vec b y ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact Dβ.vec_ne_zero b (by funext y; exact hnone y)
    rcases haExists with ⟨x, hx⟩
    rcases hbExists with ⟨y, hy⟩
    have hAt := congrFun hzero (x, y)
    exact mul_ne_zero hx hy hAt
  expansion := by
    intro f
    funext z
    rcases z with ⟨x, y⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    calc
      (∑ a : ι, ∑ b : κ,
        Dβ.coeff (fun y : β => Dα.coeff (fun x : α => f (x, y)) a) b *
          (Dα.vec a x * Dβ.vec b y))
          =
        ∑ a : ι,
          Dα.vec a x *
            (∑ b : κ,
              Dβ.coeff
                  (fun y : β => Dα.coeff (fun x : α => f (x, y)) a) b *
                Dβ.vec b y) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring
      _ =
        ∑ a : ι,
          Dα.vec a x * Dα.coeff (fun x : α => f (x, y)) a := by
          apply Finset.sum_congr rfl
          intro a _
          have hβ :=
            congrFun
              (Dβ.expansion
                (fun y : β => Dα.coeff (fun x : α => f (x, y)) a)) y
          have hβ' :
              (∑ b : κ,
                Dβ.coeff
                    (fun y : β => Dα.coeff (fun x : α => f (x, y)) a) b *
                  Dβ.vec b y) =
                Dα.coeff (fun x : α => f (x, y)) a := by
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hβ
          rw [hβ']
      _ =
        ∑ a : ι,
          Dα.coeff (fun x : α => f (x, y)) a * Dα.vec a x := by
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = f (x, y) := by
          have hα := congrFun (Dα.expansion (fun x : α => f (x, y))) x
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hα
  vec_orthogonal := by
    intro ab cd hne
    rcases ab with ⟨a, b⟩
    rcases cd with ⟨c, d⟩
    by_cases hac : a = c
    · have hbd : b ≠ d := by
        intro hbd
        exact hne (by simp [hac, hbd])
      rw [finiteInner_prod_tensor]
      rw [Dβ.vec_orthogonal b d hbd]
      ring
    · rw [finiteInner_prod_tensor]
      rw [Dα.vec_orthogonal a c hac]
      ring

noncomputable def MeanZeroOrthogonalDecomposition.toMeanZeroSpectralDecomposition
    {ι : Type*} [Fintype ι]
    (D : MeanZeroOrthogonalDecomposition (Ω := Ω) ι)
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (eigenvalue : ι → Rat)
    (hEigen :
      ∀ a : ι, T (D.vec a) = fun x => eigenvalue a * D.vec a x) :
    MeanZeroSpectralDecomposition (Ω := Ω) (fun f => T f) ι where
  vec := D.vec
  eigenvalue := eigenvalue
  coeff := D.coeff
  vec_mean_zero := D.vec_mean_zero
  vec_ne_zero := D.vec_ne_zero
  eigen := hEigen
  norm_decomposition := by
    intro f hf0
    classical
    let V : ι → Ω → Rat := D.vec
    let C : ι → Rat := fun a => D.coeff f a
    have hExpand : (∑ a : ι, C a • V a) = f := by
      simpa [C, V] using D.expansion f hf0
    calc
      finiteInner f f =
          finiteInner (∑ a : ι, C a • V a) (∑ a : ι, C a • V a) := by
            rw [hExpand]
      _ = ∑ a : ι, ∑ b : ι,
            finiteInner (C a • V a) (C b • V b) := by
            rw [finiteInner_sum_left]
            apply Finset.sum_congr rfl
            intro a _
            rw [finiteInner_sum_right]
      _ = ∑ a : ι, C a ^ 2 * finiteInner (V a) (V a) := by
            apply Finset.sum_congr rfl
            intro a _
            have hDiag :
                (∑ b : ι, finiteInner (C a • V a) (C b • V b)) =
                  finiteInner (C a • V a) (C a • V a) := by
              apply Finset.sum_eq_single a
              · intro b _ hba
                have hab : a ≠ b := fun hEq => hba hEq.symm
                rw [finiteInner_smul_smul, D.vec_orthogonal a b hab]
                ring
              · intro hnot
                exact (hnot (Finset.mem_univ a)).elim
            calc
              (∑ b : ι, finiteInner (C a • V a) (C b • V b)) =
                  finiteInner (C a • V a) (C a • V a) := hDiag
              _ = C a ^ 2 * finiteInner (V a) (V a) := by
                  rw [finiteInner_smul_smul]
                  ring
      _ =
          ∑ a : ι,
            (D.coeff f a) ^ 2 * finiteInner (D.vec a) (D.vec a) := by
            simp [C, V]
  operator_inner_decomposition := by
    intro f hf0
    classical
    let V : ι → Ω → Rat := D.vec
    let C : ι → Rat := fun a => D.coeff f a
    have hExpand : (∑ a : ι, C a • V a) = f := by
      simpa [C, V] using D.expansion f hf0
    have hEigenSmul : ∀ a : ι, T (V a) = eigenvalue a • V a := by
      intro a
      funext x
      simpa [V] using congrFun (hEigen a) x
    have hTsum : T f = ∑ a : ι, C a • T (V a) := by
      calc
        T f = T (∑ a : ι, C a • V a) := by rw [hExpand]
        _ = ∑ a : ι, T (C a • V a) := by rw [map_sum]
        _ = ∑ a : ι, C a • T (V a) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [map_smul]
    calc
      finiteInner f (T f) =
          finiteInner (∑ a : ι, C a • V a)
            (∑ a : ι, C a • T (V a)) := by
            rw [hExpand, hTsum]
      _ = ∑ a : ι, ∑ b : ι,
            finiteInner (C a • V a) (C b • T (V b)) := by
            rw [finiteInner_sum_left]
            apply Finset.sum_congr rfl
            intro a _
            rw [finiteInner_sum_right]
      _ = ∑ a : ι,
            eigenvalue a * (C a ^ 2 * finiteInner (V a) (V a)) := by
            apply Finset.sum_congr rfl
            intro a _
            have hDiag :
                (∑ b : ι, finiteInner (C a • V a) (C b • T (V b))) =
                  finiteInner (C a • V a) (C a • T (V a)) := by
              apply Finset.sum_eq_single a
              · intro b _ hba
                have hab : a ≠ b := fun hEq => hba hEq.symm
                rw [hEigenSmul b, smul_smul, finiteInner_smul_smul,
                  D.vec_orthogonal a b hab]
                ring
              · intro hnot
                exact (hnot (Finset.mem_univ a)).elim
            calc
              (∑ b : ι, finiteInner (C a • V a) (C b • T (V b))) =
                  finiteInner (C a • V a) (C a • T (V a)) := hDiag
              _ = eigenvalue a * (C a ^ 2 * finiteInner (V a) (V a)) := by
                  rw [hEigenSmul a, smul_smul, finiteInner_smul_smul]
                  ring
      _ =
          ∑ a : ι,
            eigenvalue a *
              ((D.coeff f a) ^ 2 * finiteInner (D.vec a) (D.vec a)) := by
            simp [C, V]

/-- A finite fine-sector projection decomposition, with a map assigning each
fine sector to a coarser bucket.  In the Johnson application the buckets are
the degree pairs `(ell,m)`. -/
structure FineSectorProjectionResolution
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) where
  bucket : ι → κ
  sector : ι → Submodule Rat (Ω → Rat)
  project : ι → (Ω → Rat) →ₗ[Rat] (Ω → Rat)
  decomposes : ∀ f : Ω → Rat, (∑ a : ι, project a f) = f
  project_mem : ∀ a : ι, ∀ f : Ω → Rat, project a f ∈ sector a
  project_commutes : ∀ a : ι, ∀ f : Ω → Rat, project a (T f) = T (project a f)
  project_orthogonal :
    ∀ a b : ι, a ≠ b →
      ∀ f g : Ω → Rat, finiteInner (project a f) (project b g) = 0

/-- A sector projection resolution only on a distinguished row space `R`.
This is the interface matching the Section 5.3/5.4 harmonic-sector proof after the `R^\perp`
component has been removed: the sector projections need only decompose vectors
lying in `rowSpace`, not the whole ambient function space. -/
structure FineSectorRowSpaceProjectionResolution
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (rowSpace : Submodule Rat (Ω → Rat)) where
  sector : ι → Submodule Rat (Ω → Rat)
  project : ι → (Ω → Rat) →ₗ[Rat] (Ω → Rat)
  decomposes_on :
    ∀ f : Ω → Rat, f ∈ rowSpace → (∑ a : ι, project a f) = f
  project_mem : ∀ a : ι, ∀ f : Ω → Rat, project a f ∈ sector a
  project_commutes_on :
    ∀ a : ι, ∀ f : Ω → Rat, f ∈ rowSpace →
      project a (T f) = T (project a f)

noncomputable def FineSectorRowSpaceProjectionResolution.widenSector
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (R : FineSectorRowSpaceProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace)
    (sector' : ι → Submodule Rat (Ω → Rat))
    (hSector : ∀ a : ι, R.sector a ≤ sector' a) :
    FineSectorRowSpaceProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace where
  sector := sector'
  project := R.project
  decomposes_on := R.decomposes_on
  project_mem := by
    intro a f
    exact hSector a (R.project_mem a f)
  project_commutes_on := R.project_commutes_on

/-- Coarsen a row-space fine resolution by a finite bucket map.  The new
projector for a bucket is the sum of all fine projectors in that bucket; it
still decomposes the row space and still commutes with the operator on row
space. -/
noncomputable def FineSectorRowSpaceProjectionResolution.coarsen
    {κ : Type*} [DecidableEq κ]
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (R : FineSectorRowSpaceProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace)
    (bucket : ι → κ) :
    FineSectorRowSpaceProjectionResolution
      (Ω := Ω)
      (ι := {k : κ // k ∈ (Finset.univ : Finset ι).image bucket})
      T rowSpace where
  sector := fun k =>
    ⨆ a : {a : ι // bucket a = k.1}, R.sector a.1
  project := fun k =>
    ∑ a : ι, if bucket a = k.1 then R.project a else 0
  decomposes_on := by
    classical
    intro f hfRow
    let support : Finset κ :=
      (Finset.univ : Finset ι).image bucket
    change
      (∑ k : {k : κ // k ∈ support},
        (∑ a : ι, if bucket a = k.1 then R.project a else 0) f) = f
    calc
      (∑ k : {k : κ // k ∈ support},
        (∑ a : ι, if bucket a = k.1 then R.project a else 0) f)
          =
        ∑ k ∈ support,
          (∑ a : ι, if bucket a = k then R.project a else 0) f := by
          rw [Finset.univ_eq_attach support]
          exact Finset.sum_attach support
            (fun k => (∑ a : ι, if bucket a = k then R.project a else 0) f)
      _ =
        ∑ k ∈ support,
          ∑ a : ι, if bucket a = k then R.project a f else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [LinearMap.sum_apply]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : bucket a = k
          · simp [ha]
          · simp [ha]
      _ =
        ∑ a : ι,
          ∑ k ∈ support, if bucket a = k then R.project a f else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ a : ι, R.project a f := by
          apply Finset.sum_congr rfl
          intro a _
          have hsingle :
              (∑ k ∈ support,
                if bucket a = k then R.project a f else 0) =
                (if bucket a = bucket a then R.project a f else 0) := by
            apply Finset.sum_eq_single (bucket a)
            · intro k _ hk
              have hne : bucket a ≠ k := fun h => hk h.symm
              simp [hne]
            · intro hnot
              apply False.elim
              apply hnot
              dsimp [support]
              exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
          simpa using hsingle
      _ = f := R.decomposes_on f hfRow
  project_mem := by
    classical
    intro k f
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro a _
    by_cases ha : bucket a = k.1
    · simp [ha]
      exact
        Submodule.mem_iSup_of_mem
          (⟨a, ha⟩ : {a : ι // bucket a = k.1})
          (R.project_mem a f)
    · simp [ha]
  project_commutes_on := by
    classical
    intro k f hfRow
    calc
      ((∑ a : ι, if bucket a = k.1 then R.project a else 0) (T f))
          =
        ∑ a : ι, if bucket a = k.1 then R.project a (T f) else 0 := by
          rw [LinearMap.sum_apply]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : bucket a = k.1
          · simp [ha]
          · simp [ha]
      _ =
        ∑ a : ι, if bucket a = k.1 then T (R.project a f) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : bucket a = k.1
          · simp [ha, R.project_commutes_on a f hfRow]
          · simp [ha]
      _ =
        T (∑ a : ι, if bucket a = k.1 then R.project a f else 0) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : bucket a = k.1
          · simp [ha]
          · simp [ha]
      _ =
        T ((∑ a : ι, if bucket a = k.1 then R.project a else 0) f) := by
          congr 1
          rw [LinearMap.sum_apply]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : bucket a = k.1
          · simp [ha]
          · simp [ha]

/-- Row-space fine-sector projection data with invariance rather than
commutation as a primitive field.  This is the row-space analogue of
`FineSectorInvariantProjectionDecomposition`: once the projections decompose the
row space and the operator preserves each fine sector, commutation on row space
is automatic. -/
structure FineSectorRowSpaceInvariantProjectionResolution
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat))
    (rowSpace : Submodule Rat (Ω → Rat)) where
  sector : ι → Submodule Rat (Ω → Rat)
  project : ι → (Ω → Rat) →ₗ[Rat] (Ω → Rat)
  decomposes_on :
    ∀ f : Ω → Rat, f ∈ rowSpace → (∑ a : ι, project a f) = f
  project_mem : ∀ a : ι, ∀ f : Ω → Rat, project a f ∈ sector a
  project_id_on_sector :
    ∀ a : ι, ∀ f : Ω → Rat, f ∈ sector a → project a f = f
  project_zero_on_other :
    ∀ a b : ι, a ≠ b →
      ∀ f : Ω → Rat, f ∈ sector b → project a f = 0
  operator_preserves_sector :
    ∀ a : ι, ∀ f : Ω → Rat, f ∈ sector a → T f ∈ sector a

omit [Fintype Ω] [DecidableEq Ω] in
theorem FineSectorRowSpaceInvariantProjectionResolution.project_commutes_on
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (D : FineSectorRowSpaceInvariantProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace)
    (a : ι) (f : Ω → Rat) (hfRow : f ∈ rowSpace) :
    D.project a (T f) = T (D.project a f) := by
  classical
  calc
    D.project a (T f)
        = D.project a (T (∑ b : ι, D.project b f)) := by
          rw [D.decomposes_on f hfRow]
    _ = D.project a (∑ b : ι, T (D.project b f)) := by
          rw [map_sum]
    _ = ∑ b : ι, D.project a (T (D.project b f)) := by
          rw [map_sum]
    _ = D.project a (T (D.project a f)) := by
          apply Finset.sum_eq_single a
          · intro b _ hba
            exact D.project_zero_on_other a b (fun hab => hba hab.symm)
              (T (D.project b f))
              (D.operator_preserves_sector b (D.project b f)
                (D.project_mem b f))
          · intro hnot
            exact (hnot (Finset.mem_univ a)).elim
    _ = T (D.project a f) := by
          exact D.project_id_on_sector a (T (D.project a f))
            (D.operator_preserves_sector a (D.project a f)
              (D.project_mem a f))

noncomputable def
    FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (D : FineSectorRowSpaceInvariantProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace) :
    FineSectorRowSpaceProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace where
  sector := D.sector
  project := D.project
  decomposes_on := D.decomposes_on
  project_mem := D.project_mem
  project_commutes_on := D.project_commutes_on

def fineSectorEigenUpper
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (R : FineSectorRowSpaceProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace)
    (bound : Rat) : Prop :=
  ∀ a : ι, ∀ μ : Rat, ∀ f : Ω → Rat,
    f ∈ R.sector a → f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound

def fineSectorEigenUpperOnMeanZero
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    (R : FineSectorRowSpaceProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace)
    (bound : Rat) : Prop :=
  ∀ a : ι, ∀ μ : Rat, ∀ f : Ω → Rat,
    finiteMeanZero f →
      f ∈ R.sector a → f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound

omit [DecidableEq Ω] in
theorem eigenvalueUpperOnMeanZero_of_rowSpaceFineSectorBounds
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    {bound : Rat}
    (R : FineSectorRowSpaceProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace)
    (hRange : ∀ f : Ω → Rat, T f ∈ rowSpace)
    (hZeroBound : (0 : Rat) ≤ bound)
    (hSector : fineSectorEigenUpper R bound) :
    EigenvalueUpperOnMeanZero (Ω := Ω) (fun f => T f) bound := by
  intro μ f _hf0 hfnz hEig
  classical
  by_cases hμ : μ = 0
  · rw [hμ]
    exact hZeroBound
  have hEigT : T f = (fun x => μ * f x) := by
    simpa using hEig
  have hfRow : f ∈ rowSpace := by
    have hTfRow : T f ∈ rowSpace := hRange f
    have hfEq : f = μ⁻¹ • T f := by
      funext x
      change f x = μ⁻¹ * T f x
      rw [hEigT]
      field_simp [hμ]
    rw [hfEq]
    exact rowSpace.smul_mem μ⁻¹ hTfRow
  have hExists : ∃ a : ι, R.project a f ≠ 0 := by
    by_contra hnone
    have hAll : ∀ a : ι, R.project a f = 0 := by
      intro a
      by_contra ha
      exact hnone ⟨a, ha⟩
    have hSumZero : (∑ a : ι, R.project a f) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hAll a
    have hfzero : f = 0 := by
      rw [← R.decomposes_on f hfRow, hSumZero]
    exact hfnz hfzero
  rcases hExists with ⟨a, hproj_ne⟩
  have hProjEig :
      T (R.project a f) = (fun x => μ * R.project a f x) := by
    calc
      T (R.project a f) = R.project a (T f) := by
        rw [← R.project_commutes_on a f hfRow]
      _ = R.project a (fun x => μ * f x) := by
        rw [hEigT]
      _ = μ • R.project a f := by
        change R.project a (μ • f) = μ • R.project a f
        exact (R.project a).map_smul μ f
      _ = (fun x => μ * R.project a f x) := rfl
  exact hSector a μ (R.project a f) (R.project_mem a f) hproj_ne hProjEig

omit [DecidableEq Ω] in
theorem eigenvalueUpperOnMeanZero_of_rowSpaceFineSectorBounds_sectorMeanZero
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    {bound : Rat}
    (R : FineSectorRowSpaceProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace)
    (hRange : ∀ f : Ω → Rat, T f ∈ rowSpace)
    (hZeroBound : (0 : Rat) ≤ bound)
    (hProjectMeanZero :
      ∀ a : ι, ∀ f : Ω → Rat,
        finiteMeanZero f → finiteMeanZero (R.project a f))
    (hSector : fineSectorEigenUpperOnMeanZero R bound) :
    EigenvalueUpperOnMeanZero (Ω := Ω) (fun f => T f) bound := by
  intro μ f hf0 hfnz hEig
  classical
  by_cases hμ : μ = 0
  · rw [hμ]
    exact hZeroBound
  have hEigT : T f = (fun x => μ * f x) := by
    simpa using hEig
  have hfRow : f ∈ rowSpace := by
    have hTfRow : T f ∈ rowSpace := hRange f
    have hfEq : f = μ⁻¹ • T f := by
      funext x
      change f x = μ⁻¹ * T f x
      rw [hEigT]
      field_simp [hμ]
    rw [hfEq]
    exact rowSpace.smul_mem μ⁻¹ hTfRow
  have hExists : ∃ a : ι, R.project a f ≠ 0 := by
    by_contra hnone
    have hAll : ∀ a : ι, R.project a f = 0 := by
      intro a
      by_contra ha
      exact hnone ⟨a, ha⟩
    have hSumZero : (∑ a : ι, R.project a f) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hAll a
    have hfzero : f = 0 := by
      rw [← R.decomposes_on f hfRow, hSumZero]
    exact hfnz hfzero
  rcases hExists with ⟨a, hproj_ne⟩
  have hProjEig :
      T (R.project a f) = (fun x => μ * R.project a f x) := by
    calc
      T (R.project a f) = R.project a (T f) := by
        rw [← R.project_commutes_on a f hfRow]
      _ = R.project a (fun x => μ * f x) := by
        rw [hEigT]
      _ = μ • R.project a f := by
        change R.project a (μ • f) = μ • R.project a f
        exact (R.project a).map_smul μ f
      _ = (fun x => μ * R.project a f x) := rfl
  exact hSector a μ (R.project a f)
    (hProjectMeanZero a f hf0)
    (R.project_mem a f) hproj_ne hProjEig

omit [DecidableEq Ω] in
theorem eigenvalueUpperOnMeanZero_of_rowSpaceFineSectorBounds_sectorMeanZeroOnRowSpace
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    {rowSpace : Submodule Rat (Ω → Rat)}
    {bound : Rat}
    (R : FineSectorRowSpaceProjectionResolution
      (Ω := Ω) (ι := ι) T rowSpace)
    (hRange : ∀ f : Ω → Rat, T f ∈ rowSpace)
    (hZeroBound : (0 : Rat) ≤ bound)
    (hProjectMeanZeroOnRow :
      ∀ a : ι, ∀ f : Ω → Rat,
        f ∈ rowSpace → finiteMeanZero f → finiteMeanZero (R.project a f))
    (hSector : fineSectorEigenUpperOnMeanZero R bound) :
    EigenvalueUpperOnMeanZero (Ω := Ω) (fun f => T f) bound := by
  intro μ f hf0 hfnz hEig
  classical
  by_cases hμ : μ = 0
  · rw [hμ]
    exact hZeroBound
  have hEigT : T f = (fun x => μ * f x) := by
    simpa using hEig
  have hfRow : f ∈ rowSpace := by
    have hTfRow : T f ∈ rowSpace := hRange f
    have hfEq : f = μ⁻¹ • T f := by
      funext x
      change f x = μ⁻¹ * T f x
      rw [hEigT]
      field_simp [hμ]
    rw [hfEq]
    exact rowSpace.smul_mem μ⁻¹ hTfRow
  have hExists : ∃ a : ι, R.project a f ≠ 0 := by
    by_contra hnone
    have hAll : ∀ a : ι, R.project a f = 0 := by
      intro a
      by_contra ha
      exact hnone ⟨a, ha⟩
    have hSumZero : (∑ a : ι, R.project a f) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact hAll a
    have hfzero : f = 0 := by
      rw [← R.decomposes_on f hfRow, hSumZero]
    exact hfnz hfzero
  rcases hExists with ⟨a, hproj_ne⟩
  have hProjEig :
      T (R.project a f) = (fun x => μ * R.project a f x) := by
    calc
      T (R.project a f) = R.project a (T f) := by
        rw [← R.project_commutes_on a f hfRow]
      _ = R.project a (fun x => μ * f x) := by
        rw [hEigT]
      _ = μ • R.project a f := by
        change R.project a (μ • f) = μ • R.project a f
        exact (R.project a).map_smul μ f
      _ = (fun x => μ * R.project a f x) := rfl
  exact hSector a μ (R.project a f)
    (hProjectMeanZeroOnRow a f hfRow hf0)
    (R.project_mem a f) hproj_ne hProjEig

/-- A more primitive finite orthogonal decomposition certificate.  Instead of
assuming that the projections commute with `T`, it assumes the structural facts
that make commutation automatic: each projection is the identity on its own
fine block, kills all other fine blocks, and `T` preserves each fine block. -/
structure FineSectorInvariantProjectionDecomposition
    (T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)) where
  bucket : ι → κ
  sector : ι → Submodule Rat (Ω → Rat)
  project : ι → (Ω → Rat) →ₗ[Rat] (Ω → Rat)
  decomposes : ∀ f : Ω → Rat, (∑ a : ι, project a f) = f
  project_mem : ∀ a : ι, ∀ f : Ω → Rat, project a f ∈ sector a
  project_id_on_sector :
    ∀ a : ι, ∀ f : Ω → Rat, f ∈ sector a → project a f = f
  project_zero_on_other :
    ∀ a b : ι, a ≠ b →
      ∀ f : Ω → Rat, f ∈ sector b → project a f = 0
  project_orthogonal :
    ∀ a b : ι, a ≠ b →
      ∀ f g : Ω → Rat, finiteInner (project a f) (project b g) = 0
  operator_preserves_sector :
    ∀ a : ι, ∀ f : Ω → Rat, f ∈ sector a → T f ∈ sector a

noncomputable def OrthogonalDecomposition.toFineSectorInvariantProjectionDecomposition
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (D : OrthogonalDecomposition (Ω := Ω) ι)
    (bucket : ι → κ)
    (hPreserve :
      ∀ a : ι, ∀ f : Ω → Rat,
        f ∈ D.vectorSubmodule a → T f ∈ D.vectorSubmodule a) :
    FineSectorInvariantProjectionDecomposition
      (Ω := Ω) (ι := ι) (κ := κ) T where
  bucket := bucket
  sector := fun a => D.vectorSubmodule a
  project := D.project
  decomposes := by
    intro f
    simpa [OrthogonalDecomposition.project] using D.expansion f
  project_mem := by
    intro a f
    exact D.project_mem_vectorSubmodule a f
  project_id_on_sector := by
    intro a f hf
    exact D.project_id_on_vectorSubmodule a hf
  project_zero_on_other := by
    intro a b hab f hf
    exact D.project_zero_on_other_vectorSubmodule hab hf
  project_orthogonal := by
    intro a b hab f g
    exact D.project_orthogonal hab f g
  operator_preserves_sector := hPreserve

omit [DecidableEq Ω] [Fintype κ] [DecidableEq κ] in
theorem FineSectorInvariantProjectionDecomposition.project_commutes
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (D : FineSectorInvariantProjectionDecomposition
      (Ω := Ω) (ι := ι) (κ := κ) T)
    (a : ι) (f : Ω → Rat) :
    D.project a (T f) = T (D.project a f) := by
  classical
  calc
    D.project a (T f)
        = D.project a (T (∑ b : ι, D.project b f)) := by
          rw [D.decomposes f]
    _ = D.project a (∑ b : ι, T (D.project b f)) := by
          rw [map_sum]
    _ = ∑ b : ι, D.project a (T (D.project b f)) := by
          rw [map_sum]
    _ = D.project a (T (D.project a f)) := by
          apply Finset.sum_eq_single a
          · intro b _ hba
            exact D.project_zero_on_other a b (fun hab => hba hab.symm)
              (T (D.project b f))
              (D.operator_preserves_sector b (D.project b f)
                (D.project_mem b f))
          · intro hnot
            exact (hnot (by simp)).elim
    _ = T (D.project a f) := by
          exact D.project_id_on_sector a (T (D.project a f))
            (D.operator_preserves_sector a (D.project a f)
              (D.project_mem a f))

noncomputable def FineSectorInvariantProjectionDecomposition.toResolution
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (D : FineSectorInvariantProjectionDecomposition
      (Ω := Ω) (ι := ι) (κ := κ) T) :
    FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T where
  bucket := D.bucket
  sector := D.sector
  project := D.project
  decomposes := D.decomposes
  project_mem := D.project_mem
  project_commutes := D.project_commutes
  project_orthogonal := D.project_orthogonal

noncomputable def coarseSector
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (R : FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T)
    (k : κ) : Submodule Rat (Ω → Rat) :=
  ⨆ a : {a : ι // R.bucket a = k}, R.sector a.1

noncomputable def coarseProject
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (R : FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T)
    (k : κ) : (Ω → Rat) →ₗ[Rat] (Ω → Rat) :=
  ∑ a : ι, if R.bucket a = k then R.project a else 0

omit [DecidableEq Ω] [Fintype κ] in
@[simp]
theorem coarseProject_apply
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (R : FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T)
    (k : κ) (f : Ω → Rat) :
    coarseProject R k f =
      ∑ a : ι, if R.bucket a = k then R.project a f else 0 := by
  ext x
  simp [coarseProject]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : R.bucket a = k <;> simp [ha]

omit [DecidableEq Ω] [Fintype κ] in
theorem coarseProject_mem
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (R : FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T)
    (k : κ) (f : Ω → Rat) :
    coarseProject R k f ∈ coarseSector R k := by
  rw [coarseProject_apply]
  apply Submodule.sum_mem
  intro a _
  by_cases ha : R.bucket a = k
  · simp [ha]
    exact Submodule.mem_iSup_of_mem
      (⟨a, ha⟩ : {a : ι // R.bucket a = k}) (R.project_mem a f)
  · simp [ha]

omit [DecidableEq Ω] in
theorem coarseProject_decomposes
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (R : FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T)
    (f : Ω → Rat) :
    (∑ k : κ, coarseProject R k f) = f := by
  calc
    (∑ k : κ, coarseProject R k f)
        = ∑ k : κ, ∑ a : ι,
            if R.bucket a = k then R.project a f else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [coarseProject_apply]
    _ = ∑ a : ι, ∑ k : κ,
            if R.bucket a = k then R.project a f else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ a : ι, R.project a f := by
          apply Finset.sum_congr rfl
          intro a _
          have hsingle :
              (∑ k ∈ (Finset.univ : Finset κ),
                if R.bucket a = k then R.project a f else 0) =
                (if R.bucket a = R.bucket a then R.project a f else 0) := by
            apply Finset.sum_eq_single (R.bucket a)
            · intro k _ hk
              have hne : R.bucket a ≠ k := fun h => hk h.symm
              simp [hne]
            · intro hnot
              exact (hnot (by simp)).elim
          have hself :
              (if R.bucket a = R.bucket a then R.project a f else 0) =
                R.project a f := by
            simp
          exact hsingle.trans hself
    _ = f := R.decomposes f

omit [DecidableEq Ω] [Fintype κ] in
theorem coarseProject_commutes
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (R : FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T)
    (k : κ) (f : Ω → Rat) :
    coarseProject R k (T f) = T (coarseProject R k f) := by
  calc
    coarseProject R k (T f)
        = ∑ a : ι, if R.bucket a = k then R.project a (T f) else 0 := by
          rw [coarseProject_apply]
    _ = ∑ a : ι, if R.bucket a = k then T (R.project a f) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : R.bucket a = k
          · simp [ha, R.project_commutes a f]
          · simp [ha]
    _ = T (∑ a : ι, if R.bucket a = k then R.project a f else 0) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : R.bucket a = k
          · simp [ha]
          · simp [ha]
    _ = T (coarseProject R k f) := by
          rw [coarseProject_apply]

omit [DecidableEq Ω] [Fintype κ] in
theorem coarseProject_orthogonal
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (R : FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T)
    {k l : κ} (hkl : k ≠ l) (f g : Ω → Rat) :
    finiteInner (coarseProject R k f) (coarseProject R l g) = 0 := by
  rw [coarseProject_apply, coarseProject_apply]
  rw [finiteInner_sum_left]
  apply Finset.sum_eq_zero
  intro a _
  rw [finiteInner_sum_right]
  apply Finset.sum_eq_zero
  intro b _
  by_cases ha : R.bucket a = k
  · by_cases hb : R.bucket b = l
    · have hab : a ≠ b := by
        intro hEq
        subst b
        exact hkl (ha.symm.trans hb)
      simpa [ha, hb] using R.project_orthogonal a b hab f g
    · simp [ha, hb, finiteInner]
  · simp [ha, finiteInner]

def coarseSectorEigenUpper
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)}
    (R : FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T)
    (bound : Rat) : Prop :=
  ∀ k : κ, ∀ μ : Rat, ∀ f : Ω → Rat,
    f ∈ coarseSector R k → f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound

omit [DecidableEq Ω] in
theorem eigenvalueUpperOnMeanZero_of_coarseSectorBounds
    {T : (Ω → Rat) →ₗ[Rat] (Ω → Rat)} {bound : Rat}
    (R : FineSectorProjectionResolution (Ω := Ω) (ι := ι) (κ := κ) T)
    (hSector : coarseSectorEigenUpper R bound) :
    EigenvalueUpperOnMeanZero (Ω := Ω) (fun f => T f) bound := by
  intro μ f _hf0 hfnz hEig
  classical
  have hExists :
      ∃ k : κ, coarseProject R k f ≠ 0 := by
    by_contra hnone
    have hAll : ∀ k : κ, coarseProject R k f = 0 := by
      intro k
      by_contra hk
      exact hnone ⟨k, hk⟩
    have hSumZero : (∑ k : κ, coarseProject R k f) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      exact hAll k
    have hfzero : f = 0 := by
      rw [← coarseProject_decomposes R f, hSumZero]
    exact hfnz hfzero
  rcases hExists with ⟨k, hk_ne⟩
  have hProjEig :
      T (coarseProject R k f) = (fun x => μ * coarseProject R k f x) := by
    change T f = (fun x => μ * f x) at hEig
    calc
      T (coarseProject R k f) = coarseProject R k (T f) := by
        rw [coarseProject_commutes R k f]
      _ = coarseProject R k (fun x => μ * f x) := by
        rw [hEig]
      _ = μ • coarseProject R k f := by
        change coarseProject R k (μ • f) = μ • coarseProject R k f
        exact (coarseProject R k).map_smul μ f
      _ = (fun x => μ * coarseProject R k f x) := rfl
  exact hSector k μ (coarseProject R k f) (coarseProject_mem R k f) hk_ne hProjEig

end FineToCoarseSectors

end SignedAllocationState

end KTV.Johnson
