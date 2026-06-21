import KTV.Johnson.JohnsonHarmonicCore

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Abstract data for the coefficient matrix in Section 5.3.2.  The field
`aSize i s` represents `a_i(s)`, and `normalizer i s` represents `N_i(s)`. -/
structure SectorParams where
  pCard : Nat
  qCard : Nat
  aSize : Fin 3 → Nat → Nat
  normalizer : Fin 3 → Nat → Rat

namespace SectorParams

@[ext]
theorem ext_fields {θ φ : SectorParams}
    (hp : θ.pCard = φ.pCard)
    (hq : θ.qCard = φ.qCard)
    (ha : ∀ i s, θ.aSize i s = φ.aSize i s)
    (hn : ∀ i s, θ.normalizer i s = φ.normalizer i s) :
    θ = φ := by
  rcases θ with ⟨p, q, a, n⟩
  rcases φ with ⟨p', q', a', n'⟩
  simp at hp hq ha hn
  subst p'
  subst q'
  have ha' : a = a' := by
    funext i s
    exact ha i s
  have hn' : n = n' := by
    funext i s
    exact hn i s
  subst a'
  subst n'
  rfl

def feasible (θ : SectorParams) (i : Fin 3) (s : Nat) : Prop :=
  θ.aSize i s ≤ θ.pCard ∧ s ≤ θ.qCard

def active (θ : SectorParams) (ell m : Nat) (i : Fin 3) (s : Nat) : Prop :=
  θ.feasible i s ∧
    ell ≤ θ.aSize i s ∧ ell ≤ θ.pCard - θ.aSize i s ∧
    m ≤ s ∧ m ≤ θ.qCard - s

def canTransition (θ : SectorParams) (i : Fin 3) (s : Nat) (j : Fin 3) (t : Nat) :
    Prop :=
  θ.aSize j t ≤ θ.pCard - θ.aSize i s ∧ t ≤ θ.qCard - s

noncomputable def activeCounts (θ : SectorParams) (ell m : Nat) (i : Fin 3) : Finset Nat :=
  by
    classical
    exact (Finset.range (θ.qCard + 1)).filter fun s => θ.active ell m i s

theorem mem_activeCounts {θ : SectorParams} {ell m : Nat} {i : Fin 3} {s : Nat} :
    s ∈ θ.activeCounts ell m i ↔ θ.active ell m i s := by
  classical
  unfold activeCounts
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hs
    exact hs.2
  · intro hs
    have hs' := hs
    unfold active feasible at hs'
    exact ⟨Nat.lt_succ_of_le hs'.1.2, hs⟩

theorem active_feasible_of_mem_activeCounts {θ : SectorParams}
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (hs : s ∈ θ.activeCounts ell m i) :
    θ.feasible i s :=
  ((mem_activeCounts (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mp hs).1

theorem active_ell_le_aSize_of_mem_activeCounts {θ : SectorParams}
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (hs : s ∈ θ.activeCounts ell m i) :
    ell ≤ θ.aSize i s :=
  ((mem_activeCounts (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mp hs).2.1

theorem active_ell_le_compl_aSize_of_mem_activeCounts {θ : SectorParams}
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (hs : s ∈ θ.activeCounts ell m i) :
    ell ≤ θ.pCard - θ.aSize i s :=
  ((mem_activeCounts (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mp hs).2.2.1

theorem active_m_le_count_of_mem_activeCounts {θ : SectorParams}
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (hs : s ∈ θ.activeCounts ell m i) :
    m ≤ s :=
  ((mem_activeCounts (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mp hs).2.2.2.1

theorem active_m_le_compl_count_of_mem_activeCounts {θ : SectorParams}
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (hs : s ∈ θ.activeCounts ell m i) :
    m ≤ θ.qCard - s :=
  ((mem_activeCounts (θ := θ) (ell := ell) (m := m) (i := i) (s := s)).mp hs).2.2.2.2

def completionWeight (θ : SectorParams) (i : Fin 3) (s : Nat)
    (j : Fin 3) (t : Nat) : Nat :=
  Nat.choose (θ.pCard - θ.aSize i s) (θ.aSize j t) *
    Nat.choose (θ.qCard - s) t

noncomputable def transitionProb (θ : SectorParams) (i : Fin 3) (s : Nat)
    (j : Fin 3) (t : Nat) : Rat :=
  (θ.completionWeight i s j t : Rat) / θ.normalizer i s

theorem completionWeight_eq_zero_of_not_canTransition {θ : SectorParams}
    {i j : Fin 3} {s t : Nat}
    (hnot : ¬ θ.canTransition i s j t) :
    θ.completionWeight i s j t = 0 := by
  unfold canTransition at hnot
  by_cases hA : θ.aSize j t ≤ θ.pCard - θ.aSize i s
  · have hBnot : ¬ t ≤ θ.qCard - s := by
      intro hB
      exact hnot ⟨hA, hB⟩
    have hBlt : θ.qCard - s < t := Nat.lt_of_not_ge hBnot
    unfold completionWeight
    rw [Nat.choose_eq_zero_of_lt hBlt]
    simp
  · have hAlt : θ.pCard - θ.aSize i s < θ.aSize j t :=
      Nat.lt_of_not_ge hA
    unfold completionWeight
    rw [Nat.choose_eq_zero_of_lt hAlt]
    simp

theorem transitionProb_eq_zero_of_not_canTransition {θ : SectorParams}
    {i j : Fin 3} {s t : Nat}
    (hnot : ¬ θ.canTransition i s j t) :
    θ.transitionProb i s j t = 0 := by
  unfold transitionProb
  rw [completionWeight_eq_zero_of_not_canTransition (θ := θ)
    (i := i) (s := s) (j := j) (t := t) hnot]
  simp

noncomputable def sectorCoeff (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) (j : Fin 3) (t : Nat) : Rat :=
  θ.transitionProb i s j t *
    (((θ.aSize j t).descFactorial ell : Rat) /
      ((θ.pCard - θ.aSize i s).descFactorial ell : Rat) *
    ((t.descFactorial m : Rat) / ((θ.qCard - s).descFactorial m : Rat)))

noncomputable def sectorRatio (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) (j : Fin 3) (t : Nat) : Rat :=
  ((θ.aSize j t).descFactorial ell : Rat) /
      ((θ.pCard - θ.aSize i s).descFactorial ell : Rat) *
    ((t.descFactorial m : Rat) / ((θ.qCard - s).descFactorial m : Rat))

theorem sectorCoeff_eq_transitionProb_mul_sectorRatio (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) (j : Fin 3) (t : Nat) :
    θ.sectorCoeff ell m i s j t =
      θ.transitionProb i s j t * θ.sectorRatio ell m i s j t := by
  rfl

noncomputable def signedProjectionCoeff (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) (j : Fin 3) (t : Nat) : Rat :=
  (-1 : Rat) ^ (ell + m) * θ.sectorCoeff ell m i s j t

theorem sectorCoeff_eq_zero_of_not_canTransition {θ : SectorParams}
    {ell m : Nat} {i j : Fin 3} {s t : Nat}
    (hnot : ¬ θ.canTransition i s j t) :
    θ.sectorCoeff ell m i s j t = 0 := by
  unfold sectorCoeff
  rw [transitionProb_eq_zero_of_not_canTransition (θ := θ)
    (i := i) (s := s) (j := j) (t := t) hnot]
  simp

theorem signedProjectionCoeff_eq_zero_of_not_canTransition {θ : SectorParams}
    {ell m : Nat} {i j : Fin 3} {s t : Nat}
    (hnot : ¬ θ.canTransition i s j t) :
    θ.signedProjectionCoeff ell m i s j t = 0 := by
  unfold signedProjectionCoeff
  rw [sectorCoeff_eq_zero_of_not_canTransition (θ := θ)
    (ell := ell) (m := m) (i := i) (s := s) (j := j) (t := t) hnot]
  simp

noncomputable def offDiagonalCoeff (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) (j : Fin 3) (t : Nat) : Rat :=
  if i = j then 0 else θ.sectorCoeff ell m i s j t

@[simp]
theorem offDiagonalCoeff_self (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s t : Nat) :
    θ.offDiagonalCoeff ell m i s i t = 0 := by
  simp [offDiagonalCoeff]

theorem transitionProb_nonneg {θ : SectorParams} {i j : Fin 3} {s t : Nat}
    (hN : 0 ≤ θ.normalizer i s) :
    0 ≤ θ.transitionProb i s j t := by
  unfold transitionProb completionWeight
  exact div_nonneg (Nat.cast_nonneg _) hN

theorem sectorCoeff_nonneg {θ : SectorParams} {ell m : Nat}
    {i j : Fin 3} {s t : Nat} (hN : 0 ≤ θ.normalizer i s) :
    0 ≤ θ.sectorCoeff ell m i s j t := by
  unfold sectorCoeff
  exact mul_nonneg (transitionProb_nonneg (θ := θ) (i := i) (s := s)
    (j := j) (t := t) hN)
    (mul_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem offDiagonalCoeff_nonneg {θ : SectorParams} {ell m : Nat}
    {i j : Fin 3} {s t : Nat} (hN : 0 ≤ θ.normalizer i s) :
    0 ≤ θ.offDiagonalCoeff ell m i s j t := by
  by_cases hij : i = j
  · simp [offDiagonalCoeff, hij]
  · simp [offDiagonalCoeff, hij, sectorCoeff_nonneg (θ := θ) (ell := ell) (m := m)
      (i := i) (s := s) (j := j) (t := t) hN]

theorem sectorRatio_pair_sum_eq_twoRowDescRatio_of_sums
    (θ : SectorParams) {ell m : Nat} {i j k : Fin 3} {s t u : Nat}
    (hA : θ.aSize j t + θ.aSize k u = θ.pCard - θ.aSize i s)
    (hB : t + u = θ.qCard - s) :
    θ.sectorRatio ell m i s j t + θ.sectorRatio ell m i s k u =
      twoRowDescRatio (θ.aSize j t) (θ.aSize k u) t u ell m := by
  unfold sectorRatio twoRowDescRatio
  rw [hA, hB]

theorem sectorRatio_pair_sum_le_one_of_sums
    (θ : SectorParams) {ell m : Nat} {i j k : Fin 3} {s t u : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hEll : ell ≤ θ.pCard - θ.aSize i s)
    (hM : m ≤ θ.qCard - s)
    (hA : θ.aSize j t + θ.aSize k u = θ.pCard - θ.aSize i s)
    (hB : t + u = θ.qCard - s) :
    θ.sectorRatio ell m i s j t + θ.sectorRatio ell m i s k u ≤ 1 := by
  rw [sectorRatio_pair_sum_eq_twoRowDescRatio_of_sums (θ := θ)
    (ell := ell) (m := m) (i := i) (j := j) (k := k)
    (s := s) (t := t) (u := u) hA hB]
  exact twoRowDescRatio_le_one (x := θ.aSize j t) (y := θ.aSize k u)
    (u := t) (v := u) (ell := ell) (m := m)
    hNonScalar (by simpa [hA] using hEll) (by simpa [hB] using hM)

noncomputable def offDiagonalRowSum (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) : Rat :=
  ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
    θ.offDiagonalCoeff ell m i s j t

theorem offDiagonalRowSum_nonneg {θ : SectorParams} {ell m : Nat}
    {i : Fin 3} {s : Nat} (hN : 0 ≤ θ.normalizer i s) :
    0 ≤ θ.offDiagonalRowSum ell m i s := by
  unfold offDiagonalRowSum
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro t _
  exact offDiagonalCoeff_nonneg (θ := θ) (ell := ell) (m := m)
    (i := i) (s := s) (j := j) (t := t) hN

def offDiagonalRowSubstochastic (θ : SectorParams) (ell m : Nat) : Prop :=
  ∀ i : Fin 3, ∀ s : Nat,
    s ∈ θ.activeCounts ell m i → θ.offDiagonalRowSum ell m i s ≤ 1

noncomputable def activeIndexFinset (θ : SectorParams) (ell m : Nat) :
    Finset (Fin 3 × Nat) :=
  Finset.univ.biUnion fun i => (θ.activeCounts ell m i).image fun s => (i, s)

theorem mem_activeIndexFinset {θ : SectorParams} {ell m : Nat}
    {i : Fin 3} {s : Nat} :
    (i, s) ∈ θ.activeIndexFinset ell m ↔ s ∈ θ.activeCounts ell m i := by
  unfold activeIndexFinset
  constructor
  · intro h
    rw [Finset.mem_biUnion] at h
    rcases h with ⟨j, _, hj⟩
    rw [Finset.mem_image] at hj
    rcases hj with ⟨t, ht, hEq⟩
    cases hEq
    exact ht
  · intro hs
    rw [Finset.mem_biUnion]
    refine ⟨i, by simp, ?_⟩
    rw [Finset.mem_image]
    exact ⟨s, hs, rfl⟩

theorem sum_activeIndexFinset_eq_sum_rows_real
    (θ : SectorParams) (ell m : Nat) (F : Fin 3 × Nat → ℝ) :
    (∑ row ∈ θ.activeIndexFinset ell m, F row) =
      ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i, F (i, s) := by
  classical
  unfold activeIndexFinset
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image]
    intro s _ t _ hst
    exact (Prod.mk.inj hst).2
  · intro i _ j _ hij
    change Disjoint
      ((θ.activeCounts ell m i).image fun s => (i, s))
      ((θ.activeCounts ell m j).image fun s => (j, s))
    rw [Finset.disjoint_left]
    intro row hrowi hrowj
    rw [Finset.mem_image] at hrowi hrowj
    rcases hrowi with ⟨s, _hs, hsrow⟩
    rcases hrowj with ⟨t, _ht, htrow⟩
    subst row
    have hijEq : i = j := (Prod.mk.inj htrow).1.symm
    exact hij hijEq

noncomputable def coeffMatrixEntry (θ : SectorParams) (ell m : Nat)
    (row col : Fin 3 × Nat) : Rat :=
  θ.offDiagonalCoeff ell m row.1 row.2 col.1 col.2

theorem coeffMatrixEntry_nonneg {θ : SectorParams} {ell m : Nat}
    {row col : Fin 3 × Nat} (hN : 0 ≤ θ.normalizer row.1 row.2) :
    0 ≤ θ.coeffMatrixEntry ell m row col :=
  offDiagonalCoeff_nonneg (θ := θ) (ell := ell) (m := m)
    (i := row.1) (s := row.2) (j := col.1) (t := col.2) hN

noncomputable def coeffMatrixRowSum (θ : SectorParams) (ell m : Nat)
    (row : Fin 3 × Nat) : Rat :=
  ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
    θ.coeffMatrixEntry ell m row (j, t)

theorem coeffMatrixRowSum_eq_offDiagonalRowSum
    (θ : SectorParams) (ell m : Nat) (i : Fin 3) (s : Nat) :
    θ.coeffMatrixRowSum ell m (i, s) = θ.offDiagonalRowSum ell m i s := by
  rfl

theorem coeffMatrixRowSum_nonneg {θ : SectorParams} {ell m : Nat}
    {row : Fin 3 × Nat} (hN : 0 ≤ θ.normalizer row.1 row.2) :
    0 ≤ θ.coeffMatrixRowSum ell m row := by
  unfold coeffMatrixRowSum
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro t _
  exact coeffMatrixEntry_nonneg (θ := θ) (ell := ell) (m := m)
    (row := row) (col := (j, t)) hN

def coeffMatrixRowSubstochastic (θ : SectorParams) (ell m : Nat) : Prop :=
  ∀ row : Fin 3 × Nat,
    row ∈ θ.activeIndexFinset ell m → θ.coeffMatrixRowSum ell m row ≤ 1

theorem coeffMatrixRowSubstochastic_iff_offDiagonalRowSubstochastic
    (θ : SectorParams) (ell m : Nat) :
    θ.coeffMatrixRowSubstochastic ell m ↔ θ.offDiagonalRowSubstochastic ell m := by
  constructor
  · intro h i s hs
    simpa [coeffMatrixRowSum_eq_offDiagonalRowSum] using
      h (i, s) ((mem_activeIndexFinset (θ := θ) (ell := ell) (m := m)
        (i := i) (s := s)).mpr hs)
  · intro h row hrow
    rcases row with ⟨i, s⟩
    have hs : s ∈ θ.activeCounts ell m i :=
      (mem_activeIndexFinset (θ := θ) (ell := ell) (m := m)
        (i := i) (s := s)).mp hrow
    simpa [coeffMatrixRowSum_eq_offDiagonalRowSum] using h i s hs

theorem offDiagonalRowSum_le_one_of_le_weighted_pair_ratio
    {ι : Type*} {S : Finset ι} (θ : SectorParams)
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (w : ι → Rat) (j k : ι → Fin 3) (t u : ι → Nat)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hEll : ell ≤ θ.pCard - θ.aSize i s)
    (hM : m ≤ θ.qCard - s)
    (hw : ∀ a ∈ S, 0 ≤ w a) (hwsum : (∑ a ∈ S, w a) ≤ 1)
    (hA : ∀ a ∈ S, θ.aSize (j a) (t a) + θ.aSize (k a) (u a) =
      θ.pCard - θ.aSize i s)
    (hB : ∀ a ∈ S, t a + u a = θ.qCard - s)
    (hDom :
      θ.offDiagonalRowSum ell m i s ≤
        ∑ a ∈ S, w a *
          (θ.sectorRatio ell m i s (j a) (t a) +
            θ.sectorRatio ell m i s (k a) (u a))) :
    θ.offDiagonalRowSum ell m i s ≤ 1 := by
  have hWeighted :
      (∑ a ∈ S, w a *
        (θ.sectorRatio ell m i s (j a) (t a) +
          θ.sectorRatio ell m i s (k a) (u a))) ≤ 1 :=
    weighted_sum_le_one_of_nonneg_of_le_one w
      (fun a => θ.sectorRatio ell m i s (j a) (t a) +
        θ.sectorRatio ell m i s (k a) (u a))
      hw
      (fun a ha =>
        sectorRatio_pair_sum_le_one_of_sums (θ := θ) (ell := ell) (m := m)
          (i := i) (j := j a) (k := k a) (s := s) (t := t a) (u := u a)
          hNonScalar hEll hM (hA a ha) (hB a ha))
      hwsum
  exact hDom.trans hWeighted

theorem offDiagonalRowSum_le_one_of_le_weighted_pair_ratio_active
    {ι : Type*} {S : Finset ι} (θ : SectorParams)
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (hs : s ∈ θ.activeCounts ell m i)
    (w : ι → Rat) (j k : ι → Fin 3) (t u : ι → Nat)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hw : ∀ a ∈ S, 0 ≤ w a) (hwsum : (∑ a ∈ S, w a) ≤ 1)
    (hA : ∀ a ∈ S, θ.aSize (j a) (t a) + θ.aSize (k a) (u a) =
      θ.pCard - θ.aSize i s)
    (hB : ∀ a ∈ S, t a + u a = θ.qCard - s)
    (hDom :
      θ.offDiagonalRowSum ell m i s ≤
        ∑ a ∈ S, w a *
          (θ.sectorRatio ell m i s (j a) (t a) +
            θ.sectorRatio ell m i s (k a) (u a))) :
    θ.offDiagonalRowSum ell m i s ≤ 1 :=
  offDiagonalRowSum_le_one_of_le_weighted_pair_ratio (θ := θ)
    (ell := ell) (m := m) (i := i) (s := s)
    w j k t u hNonScalar
    (active_ell_le_compl_aSize_of_mem_activeCounts (θ := θ) hs)
    (active_m_le_compl_count_of_mem_activeCounts (θ := θ) hs)
    hw hwsum hA hB hDom

abbrev RemainingCountConfig := (Fin 3 × Nat) × (Fin 3 × Nat)

def firstRow (c : RemainingCountConfig) : Fin 3 := c.1.1

def firstCount (c : RemainingCountConfig) : Nat := c.1.2

def secondRow (c : RemainingCountConfig) : Fin 3 := c.2.1

def secondCount (c : RemainingCountConfig) : Nat := c.2.2

def rowPairConfig (j k : Fin 3) (u : Nat → Nat) (t : Nat) :
    RemainingCountConfig :=
  ((j, t), (k, u t))

/-- A certificate that the off-diagonal row of `C` is dominated by a genuine
probability distribution over the two remaining rows.  This is the formal
content of the probabilistic step in Section 5.3.2 coefficient-matrix step. -/
structure RowPairDominationData (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) where
  configs : Finset RemainingCountConfig
  weight : RemainingCountConfig → Rat
  weight_nonneg : ∀ c ∈ configs, 0 ≤ weight c
  weight_sum_le_one : (∑ c ∈ configs, weight c) ≤ 1
  plus_sum :
    ∀ c ∈ configs,
      θ.aSize (firstRow c) (firstCount c) +
          θ.aSize (secondRow c) (secondCount c) =
        θ.pCard - θ.aSize i s
  minus_sum :
    ∀ c ∈ configs, firstCount c + secondCount c = θ.qCard - s
  row_sum_dominated :
    θ.offDiagonalRowSum ell m i s ≤
      ∑ c ∈ configs, weight c *
        (θ.sectorRatio ell m i s (firstRow c) (firstCount c) +
          θ.sectorRatio ell m i s (secondRow c) (secondCount c))

/-- A one-parameter distribution over the two rows left after freezing row
`i`.  This is the concrete form used in the three-row model: once the first
remaining row has count `t`, the second remaining row has count `u t`. -/
structure CountPairDominationData (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) where
  counts : Finset Nat
  left : Fin 3
  right : Fin 3
  otherCount : Nat → Nat
  weight : Nat → Rat
  weight_nonneg : ∀ t ∈ counts, 0 ≤ weight t
  weight_sum_le_one : (∑ t ∈ counts, weight t) ≤ 1
  plus_sum :
    ∀ t ∈ counts,
      θ.aSize left t + θ.aSize right (otherCount t) =
        θ.pCard - θ.aSize i s
  minus_sum :
    ∀ t ∈ counts, t + otherCount t = θ.qCard - s
  row_sum_dominated :
    θ.offDiagonalRowSum ell m i s ≤
      ∑ t ∈ counts, weight t *
        (θ.sectorRatio ell m i s left t +
          θ.sectorRatio ell m i s right (otherCount t))

def rowPairDominationData_of_countPairDominationData
    (θ : SectorParams) {ell m : Nat} {i : Fin 3} {s : Nat}
    (D : CountPairDominationData θ ell m i s) :
    RowPairDominationData θ ell m i s where
  configs := D.counts.image (rowPairConfig D.left D.right D.otherCount)
  weight := fun c => D.weight (firstCount c)
  weight_nonneg := by
    intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨t, ht, hEq⟩
    cases hEq
    simpa [rowPairConfig, firstCount] using D.weight_nonneg t ht
  weight_sum_le_one := by
    have hInj :
        ∀ a ∈ D.counts, ∀ b ∈ D.counts,
          rowPairConfig D.left D.right D.otherCount a =
            rowPairConfig D.left D.right D.otherCount b → a = b := by
      intro a _ b _ hEq
      have hCount := congrArg firstCount hEq
      simpa [rowPairConfig, firstCount] using hCount
    rw [Finset.sum_image]
    · simpa [rowPairConfig, firstCount] using D.weight_sum_le_one
    · exact hInj
  plus_sum := by
    intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨t, ht, hEq⟩
    cases hEq
    simpa [rowPairConfig, firstRow, firstCount, secondRow, secondCount]
      using D.plus_sum t ht
  minus_sum := by
    intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨t, ht, hEq⟩
    cases hEq
    simpa [rowPairConfig, firstCount, secondCount] using D.minus_sum t ht
  row_sum_dominated := by
    have hInj :
        ∀ a ∈ D.counts, ∀ b ∈ D.counts,
          rowPairConfig D.left D.right D.otherCount a =
            rowPairConfig D.left D.right D.otherCount b → a = b := by
      intro a _ b _ hEq
      have hCount := congrArg firstCount hEq
      simpa [rowPairConfig, firstCount] using hCount
    rw [Finset.sum_image]
    · simpa [rowPairConfig, firstRow, firstCount, secondRow, secondCount]
        using D.row_sum_dominated
    · exact hInj

theorem offDiagonalRowSum_le_one_of_rowPairDominationData
    (θ : SectorParams) {ell m : Nat} {i : Fin 3} {s : Nat}
    (hs : s ∈ θ.activeCounts ell m i)
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (D : RowPairDominationData θ ell m i s) :
    θ.offDiagonalRowSum ell m i s ≤ 1 :=
  offDiagonalRowSum_le_one_of_le_weighted_pair_ratio_active (θ := θ)
    (ell := ell) (m := m) (i := i) (s := s) hs
    D.weight firstRow secondRow firstCount secondCount hNonScalar
    D.weight_nonneg D.weight_sum_le_one D.plus_sum D.minus_sum D.row_sum_dominated

def HasRowPairDomination (θ : SectorParams) (ell m : Nat) : Type :=
  ∀ i : Fin 3, ∀ s : Nat,
    s ∈ θ.activeCounts ell m i → RowPairDominationData θ ell m i s

def HasCountPairDomination (θ : SectorParams) (ell m : Nat) : Type :=
  ∀ i : Fin 3, ∀ s : Nat,
    s ∈ θ.activeCounts ell m i → CountPairDominationData θ ell m i s

def remainingRows (i : Fin 3) : Finset (Fin 3) :=
  Finset.univ.erase i

theorem ne_of_mem_remainingRows {i j : Fin 3} (hj : j ∈ remainingRows i) :
    j ≠ i := by
  simpa [remainingRows] using hj

theorem mem_remainingRows_of_ne {i j : Fin 3} (hij : i ≠ j) :
    j ∈ remainingRows i := by
  have hji : j ≠ i := fun h => hij h.symm
  simpa [remainingRows] using hji

theorem fin3_eq_left_or_right_of_mem_remaining
    {i left right j : Fin 3}
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right) (hji : j ≠ i) :
    j = left ∨ j = right := by
  fin_cases i <;> fin_cases left <;> fin_cases right <;> fin_cases j <;>
    simp [remainingRows] at hleft hright hlr hji ⊢

theorem fin3_eq_of_ne_two_rows
    {i left right r : Fin 3}
    (hiLeft : i ≠ left) (hiRight : i ≠ right)
    (hLeftRight : left ≠ right)
    (hrLeft : r ≠ left) (hrRight : r ≠ right) :
    r = i := by
  by_contra hri
  have hCases : r = left ∨ r = right :=
    fin3_eq_left_or_right_of_mem_remaining
      (i := i) (left := left) (right := right) (j := r)
      (mem_remainingRows_of_ne hiLeft)
      (mem_remainingRows_of_ne hiRight)
      hLeftRight hri
  exact hCases.elim hrLeft hrRight

def orderedDistinctPairFin3Complement
    (p : OrderedDistinctPair (Fin 3)) : Fin 3 :=
  if p.1.1 = (0 : Fin 3) then
    if p.1.2 = (1 : Fin 3) then (2 : Fin 3) else (1 : Fin 3)
  else if p.1.1 = (1 : Fin 3) then
    if p.1.2 = (0 : Fin 3) then (2 : Fin 3) else (0 : Fin 3)
  else
    if p.1.2 = (0 : Fin 3) then (1 : Fin 3) else (0 : Fin 3)

theorem orderedDistinctPairFin3Complement_ne_left
    (p : OrderedDistinctPair (Fin 3)) :
    orderedDistinctPairFin3Complement p ≠ p.1.1 := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;>
    simp [orderedDistinctPairFin3Complement] at hab ⊢

theorem orderedDistinctPairFin3Complement_ne_right
    (p : OrderedDistinctPair (Fin 3)) :
    orderedDistinctPairFin3Complement p ≠ p.1.2 := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;>
    simp [orderedDistinctPairFin3Complement] at hab ⊢

theorem sum_orderedDistinctPairFin3Complement (F : Fin 3 → Rat) :
    (∑ p : OrderedDistinctPair (Fin 3),
        F (orderedDistinctPairFin3Complement p)) =
      2 * ∑ i : Fin 3, F i := by
  let p01 : OrderedDistinctPair (Fin 3) :=
    ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩
  let p02 : OrderedDistinctPair (Fin 3) :=
    ⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩
  let p10 : OrderedDistinctPair (Fin 3) :=
    ⟨((1 : Fin 3), (0 : Fin 3)), by decide⟩
  let p12 : OrderedDistinctPair (Fin 3) :=
    ⟨((1 : Fin 3), (2 : Fin 3)), by decide⟩
  let p20 : OrderedDistinctPair (Fin 3) :=
    ⟨((2 : Fin 3), (0 : Fin 3)), by decide⟩
  let p21 : OrderedDistinctPair (Fin 3) :=
    ⟨((2 : Fin 3), (1 : Fin 3)), by decide⟩
  have hUniv :
      (Finset.univ : Finset (OrderedDistinctPair (Fin 3))) =
        ({p01, p02, p10, p12, p20, p21} :
          Finset (OrderedDistinctPair (Fin 3))) := by
    ext p
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      simp [p01, p02, p10, p12, p20, p21] at hab ⊢
  change
    (Finset.sum (Finset.univ : Finset (OrderedDistinctPair (Fin 3)))
        (fun p => F (orderedDistinctPairFin3Complement p))) =
      2 * ∑ i : Fin 3, F i
  rw [hUniv]
  simp [p01, p02, p10, p12, p20, p21,
    orderedDistinctPairFin3Complement, Fin.sum_univ_three]
  ring

theorem card_orderedDistinctPairFin3 :
    Fintype.card (OrderedDistinctPair (Fin 3)) = 6 := by
  let p01 : OrderedDistinctPair (Fin 3) :=
    ⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩
  let p02 : OrderedDistinctPair (Fin 3) :=
    ⟨((0 : Fin 3), (2 : Fin 3)), by decide⟩
  let p10 : OrderedDistinctPair (Fin 3) :=
    ⟨((1 : Fin 3), (0 : Fin 3)), by decide⟩
  let p12 : OrderedDistinctPair (Fin 3) :=
    ⟨((1 : Fin 3), (2 : Fin 3)), by decide⟩
  let p20 : OrderedDistinctPair (Fin 3) :=
    ⟨((2 : Fin 3), (0 : Fin 3)), by decide⟩
  let p21 : OrderedDistinctPair (Fin 3) :=
    ⟨((2 : Fin 3), (1 : Fin 3)), by decide⟩
  have hUniv :
      (Finset.univ : Finset (OrderedDistinctPair (Fin 3))) =
        ({p01, p02, p10, p12, p20, p21} :
          Finset (OrderedDistinctPair (Fin 3))) := by
    ext p
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      simp [p01, p02, p10, p12, p20, p21] at hab ⊢
  rw [← Finset.card_univ, hUniv]
  simp [p01, p02, p10, p12, p20, p21]

theorem averageOperator_orderedDistinctPairFin3Complement
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (T : Fin 3 → (Ω → Rat) → (Ω → Rat)) :
    averageOperator (Ω := Ω)
        (fun p : OrderedDistinctPair (Fin 3) =>
          T (orderedDistinctPairFin3Complement p)) =
      averageOperator (Ω := Ω) T := by
  funext f x
  unfold averageOperator
  have hSum :=
    sum_orderedDistinctPairFin3Complement
      (fun i : Fin 3 => T i f x)
  rw [hSum, card_orderedDistinctPairFin3]
  norm_num [Fintype.card_fin]
  ring

theorem offDiagonalRowSum_eq_two_remaining
    (θ : SectorParams) {ell m : Nat} {i left right : Fin 3} {s : Nat}
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right) :
    θ.offDiagonalRowSum ell m i s =
      (∑ t ∈ θ.activeCounts ell m left,
        θ.sectorCoeff ell m i s left t) +
      (∑ t ∈ θ.activeCounts ell m right,
        θ.sectorCoeff ell m i s right t) := by
  fin_cases i <;> fin_cases left <;> fin_cases right <;>
    simp [remainingRows] at hleft hright hlr ⊢ <;>
    simp [offDiagonalRowSum, offDiagonalCoeff, Fin.sum_univ_three] <;>
    ring_nf

/-- The concrete three-row version of the count-pair domination data.  Compared
with `CountPairDominationData`, this records that the two rows used in the
one-dimensional count sum are exactly two distinct rows left after freezing
row `i`. -/
structure ConcreteThreeRowCountPairData (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) where
  data : CountPairDominationData θ ell m i s
  left_mem_remaining : data.left ∈ remainingRows i
  right_mem_remaining : data.right ∈ remainingRows i
  left_ne_right : data.left ≠ data.right

def HasConcreteThreeRowCountPairDomination
    (θ : SectorParams) (ell m : Nat) : Type :=
  ∀ i : Fin 3, ∀ s : Nat,
    s ∈ θ.activeCounts ell m i →
      ConcreteThreeRowCountPairData θ ell m i s

/-- A more concrete form of Section 5.3.2 coefficient-matrix step: after freezing row `i`, the two
off-diagonal row sums are bounded separately by the same one-dimensional
completion distribution. -/
structure TwoRemainingRowsDominationData (θ : SectorParams) (ell m : Nat)
    (i : Fin 3) (s : Nat) where
  counts : Finset Nat
  left : Fin 3
  right : Fin 3
  otherCount : Nat → Nat
  weight : Nat → Rat
  left_mem_remaining : left ∈ remainingRows i
  right_mem_remaining : right ∈ remainingRows i
  left_ne_right : left ≠ right
  weight_nonneg : ∀ t ∈ counts, 0 ≤ weight t
  weight_sum_le_one : (∑ t ∈ counts, weight t) ≤ 1
  plus_sum :
    ∀ t ∈ counts,
      θ.aSize left t + θ.aSize right (otherCount t) =
        θ.pCard - θ.aSize i s
  minus_sum :
    ∀ t ∈ counts, t + otherCount t = θ.qCard - s
  left_row_dominated :
    (∑ t ∈ θ.activeCounts ell m left,
      θ.sectorCoeff ell m i s left t) ≤
      ∑ t ∈ counts, weight t * θ.sectorRatio ell m i s left t
  right_row_dominated :
    (∑ u ∈ θ.activeCounts ell m right,
      θ.sectorCoeff ell m i s right u) ≤
      ∑ t ∈ counts,
        weight t * θ.sectorRatio ell m i s right (otherCount t)

def countPairDominationData_of_twoRemainingRows
    (θ : SectorParams) {ell m : Nat} {i : Fin 3} {s : Nat}
    (D : TwoRemainingRowsDominationData θ ell m i s) :
    CountPairDominationData θ ell m i s where
  counts := D.counts
  left := D.left
  right := D.right
  otherCount := D.otherCount
  weight := D.weight
  weight_nonneg := D.weight_nonneg
  weight_sum_le_one := D.weight_sum_le_one
  plus_sum := D.plus_sum
  minus_sum := D.minus_sum
  row_sum_dominated := by
    rw [offDiagonalRowSum_eq_two_remaining (θ := θ)
      (ell := ell) (m := m) (i := i) (s := s)
      D.left_mem_remaining D.right_mem_remaining D.left_ne_right]
    calc
      (∑ t ∈ θ.activeCounts ell m D.left,
          θ.sectorCoeff ell m i s D.left t) +
        (∑ u ∈ θ.activeCounts ell m D.right,
          θ.sectorCoeff ell m i s D.right u)
          ≤
        (∑ t ∈ D.counts,
          D.weight t * θ.sectorRatio ell m i s D.left t) +
        (∑ t ∈ D.counts,
          D.weight t * θ.sectorRatio ell m i s D.right (D.otherCount t)) := by
          exact add_le_add D.left_row_dominated D.right_row_dominated
      _ =
        ∑ t ∈ D.counts, D.weight t *
          (θ.sectorRatio ell m i s D.left t +
            θ.sectorRatio ell m i s D.right (D.otherCount t)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro t ht
          ring

def concreteThreeRowCountPairData_of_twoRemainingRows
    (θ : SectorParams) {ell m : Nat} {i : Fin 3} {s : Nat}
    (D : TwoRemainingRowsDominationData θ ell m i s) :
    ConcreteThreeRowCountPairData θ ell m i s where
  data := countPairDominationData_of_twoRemainingRows (θ := θ) D
  left_mem_remaining := D.left_mem_remaining
  right_mem_remaining := D.right_mem_remaining
  left_ne_right := D.left_ne_right

def HasTwoRemainingRowsDomination
    (θ : SectorParams) (ell m : Nat) : Type :=
  ∀ i : Fin 3, ∀ s : Nat,
    s ∈ θ.activeCounts ell m i →
      TwoRemainingRowsDominationData θ ell m i s

def hasConcreteThreeRowCountPairDomination_of_twoRemainingRows
    (θ : SectorParams) {ell m : Nat}
    (hDom : HasTwoRemainingRowsDomination θ ell m) :
    HasConcreteThreeRowCountPairDomination θ ell m := by
  intro i s hs
  exact concreteThreeRowCountPairData_of_twoRemainingRows (θ := θ) (hDom i s hs)

def hasCountPairDomination_of_twoRemainingRows
    (θ : SectorParams) {ell m : Nat}
    (hDom : HasTwoRemainingRowsDomination θ ell m) :
    θ.HasCountPairDomination ell m := by
  intro i s hs
  exact countPairDominationData_of_twoRemainingRows (θ := θ) (hDom i s hs)

def countPairDominationData_of_concreteThreeRow
    (θ : SectorParams) {ell m : Nat} {i : Fin 3} {s : Nat}
    (D : ConcreteThreeRowCountPairData θ ell m i s) :
    CountPairDominationData θ ell m i s :=
  D.data

def hasCountPairDomination_of_concreteThreeRow
    (θ : SectorParams) {ell m : Nat}
    (hDom : HasConcreteThreeRowCountPairDomination θ ell m) :
    θ.HasCountPairDomination ell m := by
  intro i s hs
  exact countPairDominationData_of_concreteThreeRow (θ := θ) (hDom i s hs)

def hasRowPairDomination_of_countPairDomination
    (θ : SectorParams) {ell m : Nat}
    (hDom : θ.HasCountPairDomination ell m) :
    θ.HasRowPairDomination ell m := by
  intro i s hs
  exact rowPairDominationData_of_countPairDominationData (θ := θ) (hDom i s hs)

end SectorParams

end KTV.Johnson
