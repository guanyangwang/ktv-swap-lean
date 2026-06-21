import KTV.Johnson.SectorParams.Linear

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SectorParams

/-- Integer total of the three signed row offsets.  This is the mixed-sign
analogue of `fin3Total`. -/
def fin3IntTotal (δ : Fin 3 → Int) : Int :=
  δ 0 + δ 1 + δ 2

theorem fin3IntTotal_eq_frozen_add_remaining
    (δ : Fin 3 → Int) {i left right : Fin 3}
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right) :
    fin3IntTotal δ = δ i + δ left + δ right := by
  fin_cases i <;> fin_cases left <;> fin_cases right <;>
    simp [remainingRows, fin3IntTotal] at hleft hright hlr ⊢ <;>
    omega

def mixedAInt (δ : Fin 3 → Int) (i : Fin 3) (s : Nat) : Int :=
  (s : Int) + δ i

/-- Nat-valued size parameter for a mixed-sign three-row sector.  Infeasible
negative targets are sent to `p + 1`, so they are excluded by
`SectorParams.feasible` and contribute zero to binomial completion weights. -/
def mixedLinearA (p : Nat) (δ : Fin 3 → Int) (i : Fin 3) (s : Nat) : Nat :=
  if 0 ≤ mixedAInt δ i s then Int.toNat (mixedAInt δ i s) else p + 1

theorem mixedLinearA_eq_of_nonneg
    (p : Nat) (δ : Fin 3 → Int) (i : Fin 3) (s : Nat)
    (h : 0 ≤ mixedAInt δ i s) :
    mixedLinearA p δ i s = Int.toNat (mixedAInt δ i s) := by
  simp [mixedLinearA, h]

theorem mixedLinearA_eq_succ_of_not_nonneg
    (p : Nat) (δ : Fin 3 → Int) (i : Fin 3) (s : Nat)
    (h : ¬ 0 ≤ mixedAInt δ i s) :
    mixedLinearA p δ i s = p + 1 := by
  simp [mixedLinearA, h]

def mixedFeasible (p q : Nat) (δ : Fin 3 → Int)
    (i : Fin 3) (s : Nat) : Prop :=
  s ≤ q ∧ 0 ≤ mixedAInt δ i s ∧ mixedAInt δ i s ≤ (p : Int)

theorem mixedLinearA_le_p_iff
    (p : Nat) (δ : Fin 3 → Int) (i : Fin 3) (s : Nat) :
    mixedLinearA p δ i s ≤ p ↔
      0 ≤ mixedAInt δ i s ∧ mixedAInt δ i s ≤ (p : Int) := by
  by_cases hnonneg : 0 ≤ mixedAInt δ i s
  · have hcast :
        (Int.toNat (mixedAInt δ i s) : Int) = mixedAInt δ i s :=
      Int.toNat_of_nonneg hnonneg
    constructor
    · intro hle
      have hleInt :
          (Int.toNat (mixedAInt δ i s) : Int) ≤ (p : Int) := by
        exact_mod_cast (by
          simpa [mixedLinearA_eq_of_nonneg (p := p) (δ := δ)
            (i := i) (s := s) hnonneg] using hle)
      exact ⟨hnonneg, by simpa [hcast] using hleInt⟩
    · intro h
      rw [mixedLinearA_eq_of_nonneg (p := p) (δ := δ)
        (i := i) (s := s) hnonneg]
      have hleInt :
          (Int.toNat (mixedAInt δ i s) : Int) ≤ (p : Int) := by
        simpa [hcast] using h.2
      exact_mod_cast hleInt
  · constructor
    · intro hle
      have hfalse : p + 1 ≤ p := by
        simp [mixedLinearA_eq_succ_of_not_nonneg
          (p := p) (δ := δ) (i := i) (s := s) hnonneg] at hle
      omega
    · intro h
      exact (hnonneg h.1).elim

theorem mixedLinearA_le_bound_iff
    (p : Nat) (δ : Fin 3 → Int) (i : Fin 3) (s B : Nat)
    (hB : B ≤ p) :
    mixedLinearA p δ i s ≤ B ↔
      0 ≤ mixedAInt δ i s ∧ mixedAInt δ i s ≤ (B : Int) := by
  by_cases hnonneg : 0 ≤ mixedAInt δ i s
  · have hcast :
        (Int.toNat (mixedAInt δ i s) : Int) = mixedAInt δ i s :=
      Int.toNat_of_nonneg hnonneg
    constructor
    · intro hle
      have hleInt :
          (Int.toNat (mixedAInt δ i s) : Int) ≤ (B : Int) := by
        exact_mod_cast (by
          simpa [mixedLinearA_eq_of_nonneg (p := p) (δ := δ)
            (i := i) (s := s) hnonneg] using hle)
      exact ⟨hnonneg, by simpa [hcast] using hleInt⟩
    · intro h
      rw [mixedLinearA_eq_of_nonneg (p := p) (δ := δ)
        (i := i) (s := s) hnonneg]
      have hleInt :
          (Int.toNat (mixedAInt δ i s) : Int) ≤ (B : Int) := by
        simpa [hcast] using h.2
      exact_mod_cast hleInt
  · constructor
    · intro hle
      have hp1leB : p + 1 ≤ B := by
        simpa [mixedLinearA_eq_succ_of_not_nonneg
          (p := p) (δ := δ) (i := i) (s := s) hnonneg] using hle
      have hp1lep : p + 1 ≤ p := Nat.le_trans hp1leB hB
      omega
    · intro h
      exact (hnonneg h.1).elim

noncomputable def mixedCompletionNormalizer
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) : Rat :=
  ∑ t ∈ Finset.range (q - s + 1),
    (Nat.choose (p - mixedLinearA p δ i s) (mixedLinearA p δ (left i) t) *
      Nat.choose (q - s) t : Rat)

noncomputable def mixedCompletionWeight
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s t : Nat) : Rat :=
  (Nat.choose (p - mixedLinearA p δ i s) (mixedLinearA p δ (left i) t) *
      Nat.choose (q - s) t : Rat) /
    mixedCompletionNormalizer p q δ left i s

noncomputable def mixedThreeRowParams
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3) :
    SectorParams where
  pCard := p
  qCard := q
  aSize := mixedLinearA p δ
  normalizer := mixedCompletionNormalizer p q δ left

theorem mixedThreeRowParams_feasible_iff_mixedFeasible
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    (mixedThreeRowParams p q δ next).feasible i s ↔
      mixedFeasible p q δ i s := by
  unfold SectorParams.feasible mixedFeasible mixedThreeRowParams
  rw [mixedLinearA_le_p_iff]
  constructor
  · intro h
    exact ⟨h.2, h.1.1, h.1.2⟩
  · intro h
    exact ⟨⟨h.2.1, h.2.2⟩, h.1⟩

theorem mixedCompletionNormalizer_nonneg
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    0 ≤ mixedCompletionNormalizer p q δ left i s := by
  unfold mixedCompletionNormalizer
  apply Finset.sum_nonneg
  intro t _
  exact_mod_cast
    (Nat.zero_le
      (Nat.choose (p - mixedLinearA p δ i s) (mixedLinearA p δ (left i) t) *
        Nat.choose (q - s) t))

theorem mixedCompletionWeight_nonneg
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s t : Nat) :
    0 ≤ mixedCompletionWeight p q δ left i s t := by
  unfold mixedCompletionWeight
  exact div_nonneg (by exact_mod_cast
    (Nat.zero_le
      (Nat.choose (p - mixedLinearA p δ i s) (mixedLinearA p δ (left i) t) *
        Nat.choose (q - s) t)))
    (mixedCompletionNormalizer_nonneg p q δ left i s)

theorem mixedCompletionWeight_sum_le_one
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    (∑ t ∈ Finset.range (q - s + 1),
      mixedCompletionWeight p q δ left i s t) ≤ 1 := by
  unfold mixedCompletionWeight mixedCompletionNormalizer
  rw [← Finset.sum_div]
  exact div_self_le_one_of_nonneg (by
    apply Finset.sum_nonneg
    intro t _
    exact_mod_cast
      (Nat.zero_le
        (Nat.choose (p - mixedLinearA p δ i s) (mixedLinearA p δ (left i) t) *
          Nat.choose (q - s) t)))

theorem mixedThreeRowParams_normalizer_nonneg
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (row : Fin 3 × Nat) :
    0 ≤ (mixedThreeRowParams p q δ left).normalizer row.1 row.2 :=
  mixedCompletionNormalizer_nonneg p q δ left row.1 row.2

theorem fin3IntTotal_eq_fin3Total_of_natOffset
    (d : Fin 3 → Nat) :
    fin3IntTotal (fun i => (d i : Int)) = (fin3Total d : Int) := by
  simp [fin3IntTotal, fin3Total]

theorem mixedAInt_eq_linearA_of_natOffset
    (d : Fin 3 → Nat) (i : Fin 3) (s : Nat) :
    mixedAInt (fun i => (d i : Int)) i s = (linearA d i s : Int) := by
  simp [mixedAInt, linearA]

theorem mixedLinearA_eq_linearA_of_natOffset
    (p : Nat) (d : Fin 3 → Nat) (i : Fin 3) (s : Nat) :
    mixedLinearA p (fun i => (d i : Int)) i s = linearA d i s := by
  have hnonneg : 0 ≤ mixedAInt (fun i => (d i : Int)) i s := by
    unfold mixedAInt
    exact add_nonneg (Int.natCast_nonneg s) (Int.natCast_nonneg (d i))
  rw [mixedLinearA_eq_of_nonneg (p := p) (δ := fun i => (d i : Int))
    (i := i) (s := s) hnonneg]
  rw [mixedAInt_eq_linearA_of_natOffset]
  simp

theorem mixedCompletionNormalizer_eq_linearCompletionNormalizer_of_natOffset
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    mixedCompletionNormalizer p q (fun i => (d i : Int)) left i s =
      linearCompletionNormalizer p q d left i s := by
  simp [mixedCompletionNormalizer, linearCompletionNormalizer,
    mixedLinearA_eq_linearA_of_natOffset]

theorem mixedCompletionWeight_eq_linearCompletionWeight_of_natOffset
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s t : Nat) :
    mixedCompletionWeight p q (fun i => (d i : Int)) left i s t =
      linearCompletionWeight p q d left i s t := by
  simp [mixedCompletionWeight, linearCompletionWeight,
    mixedLinearA_eq_linearA_of_natOffset,
    mixedCompletionNormalizer_eq_linearCompletionNormalizer_of_natOffset]

theorem mixedThreeRowParams_eq_linearThreeRowParams_of_natOffset
    (p q : Nat) (d : Fin 3 → Nat) (left : Fin 3 → Fin 3) :
    mixedThreeRowParams p q (fun i => (d i : Int)) left =
      linearThreeRowParams p q d left := by
  ext i s <;>
    simp [mixedThreeRowParams, linearThreeRowParams,
      mixedLinearA_eq_linearA_of_natOffset,
      mixedCompletionNormalizer_eq_linearCompletionNormalizer_of_natOffset]

/-- Manuscript-facing active set for the mixed-sign sector.  The active set is
still the generic `SectorParams.activeCounts`; infeasible negative integer
targets have already been sent outside the allowed `p` range by
`mixedLinearA`. -/
theorem mixedThreeRowParams_active_iff
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (ell m : Nat) (i : Fin 3) (s : Nat) :
    s ∈ (mixedThreeRowParams p q δ next).activeCounts ell m i ↔
      mixedLinearA p δ i s ≤ p ∧ s ≤ q ∧
        ell ≤ mixedLinearA p δ i s ∧ ell ≤ p - mixedLinearA p δ i s ∧
          m ≤ s ∧ m ≤ q - s := by
  constructor
  · intro hs
    have hactive :=
      (mem_activeCounts
        (θ := mixedThreeRowParams p q δ next)
        (ell := ell) (m := m) (i := i) (s := s)).mp hs
    rcases hactive with ⟨⟨hFeasA, hFeasB⟩, hEllA, hEllCompl, hM, hMCompl⟩
    exact ⟨hFeasA, hFeasB, hEllA, hEllCompl, hM, hMCompl⟩
  · intro h
    rcases h with ⟨hFeasA, hFeasB, hEllA, hEllCompl, hM, hMCompl⟩
    exact
      (mem_activeCounts
        (θ := mixedThreeRowParams p q δ next)
        (ell := ell) (m := m) (i := i) (s := s)).mpr
        ⟨⟨hFeasA, hFeasB⟩, hEllA, hEllCompl, hM, hMCompl⟩

theorem mixedThreeRowParams_active_iff_mixedFeasible
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (ell m : Nat) (i : Fin 3) (s : Nat) :
    s ∈ (mixedThreeRowParams p q δ next).activeCounts ell m i ↔
      mixedFeasible p q δ i s ∧
        ell ≤ mixedLinearA p δ i s ∧
          ell ≤ p - mixedLinearA p δ i s ∧
            m ≤ s ∧ m ≤ q - s := by
  rw [mixedThreeRowParams_active_iff]
  constructor
  · intro h
    rcases h with ⟨hA, hq, hEllA, hEllCompl, hM, hMCompl⟩
    have hFeas :
        mixedFeasible p q δ i s := by
      exact
        (mixedThreeRowParams_feasible_iff_mixedFeasible
          (p := p) (q := q) (δ := δ) (next := next)
          (i := i) (s := s)).mp ⟨hA, hq⟩
    exact ⟨hFeas, hEllA, hEllCompl, hM, hMCompl⟩
  · intro h
    rcases h with ⟨hFeas, hEllA, hEllCompl, hM, hMCompl⟩
    have hFeas' :
        (mixedThreeRowParams p q δ next).feasible i s := by
      exact
        (mixedThreeRowParams_feasible_iff_mixedFeasible
          (p := p) (q := q) (δ := δ) (next := next)
          (i := i) (s := s)).mpr hFeas
    exact ⟨hFeas'.1, hFeas'.2, hEllA, hEllCompl, hM, hMCompl⟩

theorem mixedFeasible_of_mem_mixedThreeRowParams_activeCounts
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (hs : s ∈ (mixedThreeRowParams p q δ next).activeCounts ell m i) :
    mixedFeasible p q δ i s :=
  ((mixedThreeRowParams_active_iff_mixedFeasible
    (p := p) (q := q) (δ := δ) (next := next)
    (ell := ell) (m := m) (i := i) (s := s)).mp hs).1

theorem mixedLinearA_cast_eq_of_mixedFeasible
    {p q : Nat} {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hs : mixedFeasible p q δ i s) :
    (mixedLinearA p δ i s : Int) = mixedAInt δ i s := by
  rw [mixedLinearA_eq_of_nonneg (p := p) (δ := δ)
    (i := i) (s := s) hs.2.1]
  exact Int.toNat_of_nonneg hs.2.1

theorem intCast_p_sub_mixedLinearA_of_mixedFeasible
    {p q : Nat} {δ : Fin 3 → Int} {i : Fin 3} {s : Nat}
    (hs : mixedFeasible p q δ i s) :
    ((p - mixedLinearA p δ i s : Nat) : Int) =
      (p : Int) - mixedAInt δ i s := by
  have hle : mixedLinearA p δ i s ≤ p := by
    exact
      (mixedLinearA_le_p_iff
        (p := p) (δ := δ) (i := i) (s := s)).mpr
        ⟨hs.2.1, hs.2.2⟩
  have hsub :
      ((p - mixedLinearA p δ i s : Nat) : Int) +
          (mixedLinearA p δ i s : Int) =
        (p : Int) := by
    have hnat :
        p - mixedLinearA p δ i s + mixedLinearA p δ i s = p :=
      Nat.sub_add_cancel hle
    exact_mod_cast hnat
  have hcast := mixedLinearA_cast_eq_of_mixedFeasible
    (p := p) (q := q) (δ := δ) (i := i) (s := s) hs
  omega

theorem mixedThreeRowParams_normalizer_eq_completionWeight_sum_left
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    (mixedThreeRowParams p q δ left).normalizer i s =
      ∑ t ∈ Finset.range (q - s + 1),
        ((mixedThreeRowParams p q δ left).completionWeight
          i s (left i) t : Rat) := by
  simp [mixedThreeRowParams, mixedCompletionNormalizer,
    completionWeight, Nat.cast_mul]

theorem mixedThreeRowParams_transitionProb_eq_mixedCompletionWeight_of_left
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {i j : Fin 3} {s t : Nat} (hj : j = left i) :
    (mixedThreeRowParams p q δ left).transitionProb i s j t =
      mixedCompletionWeight p q δ left i s t := by
  subst j
  unfold transitionProb completionWeight mixedCompletionWeight
    mixedThreeRowParams mixedCompletionNormalizer
  simp [Nat.cast_mul]

theorem mixedThreeRowParams_canTransition_iff
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i j : Fin 3) (s t : Nat) :
    (mixedThreeRowParams p q δ left).canTransition i s j t ↔
      mixedLinearA p δ j t ≤ p - mixedLinearA p δ i s ∧ t ≤ q - s := by
  rfl

/-- The actual one-dimensional completion support for the mixed-sign model.
It is the generic `canTransition` support for the designated remaining row. -/
noncomputable def mixedCompletionSupport
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) : Finset Nat := by
  classical
  exact (Finset.range (q - s + 1)).filter fun t =>
    (mixedThreeRowParams p q δ left).canTransition i s (left i) t

theorem mem_mixedCompletionSupport_iff
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s t : Nat) :
    t ∈ mixedCompletionSupport p q δ left i s ↔
      (mixedThreeRowParams p q δ left).canTransition i s (left i) t := by
  classical
  unfold mixedCompletionSupport
  rw [Finset.mem_filter]
  constructor
  · intro h
    exact h.2
  · intro h
    exact
      ⟨by
        simpa [Finset.mem_range, mixedThreeRowParams] using
          (Nat.lt_succ_of_le h.2), h⟩

theorem mem_mixedCompletionSupport_iff_capacity
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s t : Nat) :
    t ∈ mixedCompletionSupport p q δ left i s ↔
      mixedLinearA p δ (left i) t ≤ p - mixedLinearA p δ i s ∧
        t ≤ q - s := by
  rw [mem_mixedCompletionSupport_iff]
  rfl

theorem mixedCompletionSupport_count_le
    {p q : Nat} {δ : Fin 3 → Int} {left : Fin 3 → Fin 3}
    {i : Fin 3} {s t : Nat}
    (ht : t ∈ mixedCompletionSupport p q δ left i s) :
    t ≤ q - s :=
  ((mem_mixedCompletionSupport_iff
    (p := p) (q := q) (δ := δ) (left := left)
    (i := i) (s := s) (t := t)).mp ht).2

theorem mixedCompletionSupport_target_mixedFeasible
    {p q : Nat} {δ : Fin 3 → Int} {left : Fin 3 → Fin 3}
    {i : Fin 3} {s t : Nat}
    (hs : mixedFeasible p q δ i s)
    (ht : t ∈ mixedCompletionSupport p q δ left i s) :
    mixedFeasible p q δ (left i) t := by
  have hcap :=
    (mem_mixedCompletionSupport_iff_capacity
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (s := s) (t := t)).mp ht
  have htq : t ≤ q := by
    have htqs : t ≤ q - s := hcap.2
    have hsq : s ≤ q := hs.1
    omega
  have hAleft_le_p :
      mixedLinearA p δ (left i) t ≤ p := by
    exact Nat.le_trans hcap.1 (Nat.sub_le p (mixedLinearA p δ i s))
  have hInt :=
    (mixedLinearA_le_p_iff
      (p := p) (δ := δ) (i := left i) (s := t)).mp hAleft_le_p
  exact ⟨htq, hInt.1, hInt.2⟩

theorem mixedLinearA_le_remaining_iff_of_source_mixedFeasible
    {p q : Nat} {δ : Fin 3 → Int} {i j : Fin 3} {s t : Nat}
    (hs : mixedFeasible p q δ i s) :
    mixedLinearA p δ j t ≤ p - mixedLinearA p δ i s ↔
      0 ≤ mixedAInt δ j t ∧
        mixedAInt δ i s + mixedAInt δ j t ≤ (p : Int) := by
  have hB : p - mixedLinearA p δ i s ≤ p :=
    Nat.sub_le p (mixedLinearA p δ i s)
  rw [mixedLinearA_le_bound_iff
    (p := p) (δ := δ) (i := j) (s := t)
    (B := p - mixedLinearA p δ i s) hB]
  rw [intCast_p_sub_mixedLinearA_of_mixedFeasible
    (p := p) (q := q) (δ := δ) (i := i) (s := s) hs]
  constructor
  · intro h
    exact ⟨h.1, by omega⟩
  · intro h
    exact ⟨h.1, by omega⟩

theorem mem_mixedCompletionSupport_iff_int_capacity_of_source_mixedFeasible
    {p q : Nat} {δ : Fin 3 → Int} {left : Fin 3 → Fin 3}
    {i : Fin 3} {s t : Nat}
    (hs : mixedFeasible p q δ i s) :
    t ∈ mixedCompletionSupport p q δ left i s ↔
      t ≤ q - s ∧
        0 ≤ mixedAInt δ (left i) t ∧
          mixedAInt δ i s + mixedAInt δ (left i) t ≤ (p : Int) := by
  rw [mem_mixedCompletionSupport_iff_capacity]
  rw [mixedLinearA_le_remaining_iff_of_source_mixedFeasible
    (p := p) (q := q) (δ := δ) (i := i) (j := left i)
    (s := s) (t := t) hs]
  constructor
  · intro h
    exact ⟨h.2, h.1.1, h.1.2⟩
  · intro h
    exact ⟨⟨h.2.1, h.2.2⟩, h.1⟩

theorem mixedAInt_completion_sum_eq_p
    {p q : Nat} {δ : Fin 3 → Int} {i left right : Fin 3}
    {s t : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : left ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left ≠ right) (hsq : s ≤ q) (ht : t ≤ q - s) :
    mixedAInt δ i s + mixedAInt δ left t +
        mixedAInt δ right (q - s - t) =
      (p : Int) := by
  have htotal :=
    fin3IntTotal_eq_frozen_add_remaining δ hleft hright hlr
  have hcount :
      (s : Int) + (t : Int) + ((q - s - t : Nat) : Int) =
        (q : Int) := by
    have hnat : s + t + (q - s - t) = q := by
      omega
    exact_mod_cast hnat
  rw [htotal] at hp
  unfold mixedAInt
  omega

theorem mixedCompletionSupport_other_mixedFeasible
    {p q : Nat} {δ : Fin 3 → Int} {left : Fin 3 → Fin 3}
    {i right : Fin 3} {s t : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : left i ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left i ≠ right)
    (hs : mixedFeasible p q δ i s)
    (ht : t ∈ mixedCompletionSupport p q δ left i s) :
    mixedFeasible p q δ right (q - s - t) := by
  have hcap :=
    (mem_mixedCompletionSupport_iff_int_capacity_of_source_mixedFeasible
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (s := s) (t := t) hs).mp ht
  have htle : t ≤ q - s := hcap.1
  have hsum :=
    mixedAInt_completion_sum_eq_p
      (p := p) (q := q) (δ := δ) (i := i)
      (left := left i) (right := right) (s := s) (t := t)
      hp hleft hright hlr hs.1 htle
  have hleftNonneg : 0 ≤ mixedAInt δ (left i) t := hcap.2.1
  have hpairLe : mixedAInt δ i s + mixedAInt δ (left i) t ≤ (p : Int) :=
    hcap.2.2
  have hrightNonneg : 0 ≤ mixedAInt δ right (q - s - t) := by
    linarith
  have hrightLe : mixedAInt δ right (q - s - t) ≤ (p : Int) := by
    linarith [hs.2.1, hleftNonneg, hsum]
  have hcount : q - s - t ≤ q := by
    omega
  exact ⟨hcount, hrightNonneg, hrightLe⟩

theorem mixedCompletionSupport_linearA_plus_other_eq_remaining
    {p q : Nat} {δ : Fin 3 → Int} {left : Fin 3 → Fin 3}
    {i right : Fin 3} {s t : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : left i ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left i ≠ right)
    (hs : mixedFeasible p q δ i s)
    (ht : t ∈ mixedCompletionSupport p q δ left i s) :
    mixedLinearA p δ (left i) t +
        mixedLinearA p δ right (q - s - t) =
      p - mixedLinearA p δ i s := by
  have hleftFeas :=
    mixedCompletionSupport_target_mixedFeasible
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (s := s) (t := t) hs ht
  have hrightFeas :=
    mixedCompletionSupport_other_mixedFeasible
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (right := right) (s := s) (t := t)
      hp hleft hright hlr hs ht
  have htle : t ≤ q - s :=
    mixedCompletionSupport_count_le
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (s := s) (t := t) ht
  have hsum :=
    mixedAInt_completion_sum_eq_p
      (p := p) (q := q) (δ := δ) (i := i)
      (left := left i) (right := right) (s := s) (t := t)
      hp hleft hright hlr hs.1 htle
  have hsourceCast :=
    mixedLinearA_cast_eq_of_mixedFeasible
      (p := p) (q := q) (δ := δ) (i := i) (s := s) hs
  have hleftCast :=
    mixedLinearA_cast_eq_of_mixedFeasible
      (p := p) (q := q) (δ := δ) (i := left i) (s := t)
      hleftFeas
  have hrightCast :=
    mixedLinearA_cast_eq_of_mixedFeasible
      (p := p) (q := q) (δ := δ) (i := right)
      (s := q - s - t) hrightFeas
  have hnatTotal :
      mixedLinearA p δ i s +
          (mixedLinearA p δ (left i) t +
            mixedLinearA p δ right (q - s - t)) =
        p := by
    have hint :
        (mixedLinearA p δ i s : Int) +
            ((mixedLinearA p δ (left i) t : Int) +
              (mixedLinearA p δ right (q - s - t) : Int)) =
          (p : Int) := by
      rw [hsourceCast, hleftCast, hrightCast]
      omega
    exact_mod_cast hint
  have hsourceLe : mixedLinearA p δ i s ≤ p := by
    exact
      (mixedLinearA_le_p_iff
        (p := p) (δ := δ) (i := i) (s := s)).mpr
        ⟨hs.2.1, hs.2.2⟩
  omega

theorem mixedCompletionWeight_eq_zero_of_not_mem_support
    {p q : Nat} {δ : Fin 3 → Int} {left : Fin 3 → Fin 3}
    {i : Fin 3} {s t : Nat}
    (ht : t ∉ mixedCompletionSupport p q δ left i s) :
    mixedCompletionWeight p q δ left i s t = 0 := by
  have hnot :
      ¬ (mixedThreeRowParams p q δ left).canTransition i s (left i) t := by
    intro hcan
    exact ht
      ((mem_mixedCompletionSupport_iff
        (p := p) (q := q) (δ := δ) (left := left)
        (i := i) (s := s) (t := t)).mpr hcan)
  rw [← mixedThreeRowParams_transitionProb_eq_mixedCompletionWeight_of_left
    (p := p) (q := q) (δ := δ) (left := left) (i := i) (s := s)
    (t := t) rfl]
  exact
    transitionProb_eq_zero_of_not_canTransition
      (θ := mixedThreeRowParams p q δ left)
      (i := i) (s := s) (j := left i) (t := t) hnot

theorem mixedThreeRowParams_sectorCoeff_eq_weight_mul_ratio_of_left
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat} {i j : Fin 3} {s t : Nat} (hj : j = left i) :
    (mixedThreeRowParams p q δ left).sectorCoeff ell m i s j t =
      mixedCompletionWeight p q δ left i s t *
        (mixedThreeRowParams p q δ left).sectorRatio ell m i s j t := by
  rw [sectorCoeff_eq_transitionProb_mul_sectorRatio]
  rw [mixedThreeRowParams_transitionProb_eq_mixedCompletionWeight_of_left
    (p := p) (q := q) (δ := δ) (left := left) hj]

abbrev MixedTwoRemainingRowsDominationData
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (ell m : Nat) (i : Fin 3) (s : Nat) :=
  TwoRemainingRowsDominationData (mixedThreeRowParams p q δ left) ell m i s

def HasMixedTwoRemainingRowsDomination
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (ell m : Nat) : Type :=
  HasTwoRemainingRowsDomination (mixedThreeRowParams p q δ left) ell m

/-- Mixed-sign completion domination interface.  This is the precise Sec. 5/6
target for integer offsets: construct a one-dimensional completion
distribution, prove the two conservation laws on its support, and dominate the
two off-diagonal row sums. -/
structure MixedCompletionDominationData
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (ell m : Nat) (i : Fin 3) (s : Nat) where
  counts : Finset Nat
  leftRow : Fin 3
  rightRow : Fin 3
  otherCount : Nat → Nat
  weight : Nat → Rat
  left_mem_remaining : leftRow ∈ remainingRows i
  right_mem_remaining : rightRow ∈ remainingRows i
  left_ne_right : leftRow ≠ rightRow
  weight_nonneg : ∀ t ∈ counts, 0 ≤ weight t
  weight_sum_le_one : (∑ t ∈ counts, weight t) ≤ 1
  plus_sum :
    ∀ t ∈ counts,
      mixedLinearA p δ leftRow t +
          mixedLinearA p δ rightRow (otherCount t) =
        p - mixedLinearA p δ i s
  minus_sum :
    ∀ t ∈ counts, t + otherCount t = q - s
  left_row_dominated :
    (∑ t ∈ (mixedThreeRowParams p q δ next).activeCounts ell m leftRow,
      (mixedThreeRowParams p q δ next).sectorCoeff ell m i s leftRow t) ≤
      ∑ t ∈ counts,
        weight t * (mixedThreeRowParams p q δ next).sectorRatio ell m i s leftRow t
  right_row_dominated :
    (∑ u ∈ (mixedThreeRowParams p q δ next).activeCounts ell m rightRow,
      (mixedThreeRowParams p q δ next).sectorCoeff ell m i s rightRow u) ≤
      ∑ t ∈ counts,
        weight t *
          (mixedThreeRowParams p q δ next).sectorRatio ell m i s rightRow
            (otherCount t)

noncomputable def MixedCompletionDominationData.toTwoRemainingRows
    {p q : Nat} {δ : Fin 3 → Int} {next : Fin 3 → Fin 3}
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (D : MixedCompletionDominationData p q δ next ell m i s) :
    MixedTwoRemainingRowsDominationData p q δ next ell m i s where
  counts := D.counts
  left := D.leftRow
  right := D.rightRow
  otherCount := D.otherCount
  weight := D.weight
  left_mem_remaining := D.left_mem_remaining
  right_mem_remaining := D.right_mem_remaining
  left_ne_right := D.left_ne_right
  weight_nonneg := D.weight_nonneg
  weight_sum_le_one := D.weight_sum_le_one
  plus_sum := D.plus_sum
  minus_sum := D.minus_sum
  left_row_dominated := D.left_row_dominated
  right_row_dominated := D.right_row_dominated

def HasMixedCompletionDomination
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    (ell m : Nat) : Type :=
  ∀ i : Fin 3, ∀ s : Nat,
    s ∈ (mixedThreeRowParams p q δ next).activeCounts ell m i →
      MixedCompletionDominationData p q δ next ell m i s

noncomputable def hasMixedTwoRemainingRowsDomination_of_completion
    (p q : Nat) (δ : Fin 3 → Int) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hDom : HasMixedCompletionDomination p q δ next ell m) :
    HasMixedTwoRemainingRowsDomination p q δ next ell m := by
  intro i s hs
  exact (hDom i s hs).toTwoRemainingRows

noncomputable def mixedThreeRowParams_hasCountPairDomination_of_twoRemainingRows
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hDom : HasMixedTwoRemainingRowsDomination p q δ left ell m) :
    (mixedThreeRowParams p q δ left).HasCountPairDomination ell m :=
  hasCountPairDomination_of_twoRemainingRows
    (θ := mixedThreeRowParams p q δ left) hDom

noncomputable def mixedThreeRowParams_hasCountPairDomination_of_completion
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hDom : HasMixedCompletionDomination p q δ left ell m) :
    (mixedThreeRowParams p q δ left).HasCountPairDomination ell m :=
  mixedThreeRowParams_hasCountPairDomination_of_twoRemainingRows
    p q δ left
    (hasMixedTwoRemainingRowsDomination_of_completion p q δ left hDom)

/-- Manuscript-facing form of the active index set
`I_{\ell,m}(i)`.  This is just the definition of `activeCounts`
specialized to the linear three-row parameters `a_i(s)=s+d_i`. -/
theorem linearThreeRowParams_active_iff_manuscript
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (ell m : Nat) (i : Fin 3) (s : Nat) :
    s ∈ (linearThreeRowParams p q d next).activeCounts ell m i ↔
      linearA d i s ≤ p ∧ s ≤ q ∧
        ell ≤ linearA d i s ∧ ell ≤ p - linearA d i s ∧
          m ≤ s ∧ m ≤ q - s := by
  constructor
  · intro hs
    have hactive :=
      (mem_activeCounts
        (θ := linearThreeRowParams p q d next)
        (ell := ell) (m := m) (i := i) (s := s)).mp hs
    rcases hactive with ⟨⟨hFeasA, hFeasB⟩, hEllA, hEllCompl, hM, hMCompl⟩
    exact ⟨hFeasA, hFeasB, hEllA, hEllCompl, hM, hMCompl⟩
  · intro h
    rcases h with ⟨hFeasA, hFeasB, hEllA, hEllCompl, hM, hMCompl⟩
    exact
      (mem_activeCounts
        (θ := linearThreeRowParams p q d next)
        (ell := ell) (m := m) (i := i) (s := s)).mpr
        ⟨⟨hFeasA, hFeasB⟩, hEllA, hEllCompl, hM, hMCompl⟩

/-- The normalizer `N_i(s)` is the sum of completion weights for the
designated remaining row `next i`.  The other remaining row is the complementary
choice and is handled by the separate symmetry lemmas. -/
theorem linearThreeRowParams_normalizer_eq_completionWeight_sum_next
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    (linearThreeRowParams p q d next).normalizer i s =
      ∑ t ∈ Finset.range (q - s + 1),
        ((linearThreeRowParams p q d next).completionWeight
          i s (next i) t : Rat) := by
  simp [linearThreeRowParams, linearCompletionNormalizer,
    completionWeight, Nat.cast_mul]

theorem finset_sum_le_sum_of_subset_nonneg {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → Rat} (hst : s ⊆ t)
    (hnonneg : ∀ x ∈ t, 0 ≤ f x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ t, f x := by
  have hdiff : 0 ≤ ∑ x ∈ t \ s, f x := by
    apply Finset.sum_nonneg
    intro x hx
    exact hnonneg x (Finset.mem_sdiff.mp hx).1
  have hsplit :
      (∑ x ∈ t \ s, f x) + (∑ x ∈ s, f x) =
        ∑ x ∈ t, f x := by
    exact Finset.sum_sdiff hst
  linarith

theorem sectorRatio_nonneg {θ : SectorParams} {ell m : Nat}
    {i j : Fin 3} {s t : Nat} :
    0 ≤ θ.sectorRatio ell m i s j t := by
  unfold sectorRatio
  exact mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem mixedCompletionSupport_subset_range
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    mixedCompletionSupport p q δ left i s ⊆ Finset.range (q - s + 1) := by
  intro t ht
  simp [Finset.mem_range]
  exact
    mixedCompletionSupport_count_le
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (s := s) (t := t) ht

theorem mixedCompletionWeight_support_sum_le_one
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    (i : Fin 3) (s : Nat) :
    (∑ t ∈ mixedCompletionSupport p q δ left i s,
      mixedCompletionWeight p q δ left i s t) ≤ 1 := by
  exact le_trans
    (finset_sum_le_sum_of_subset_nonneg
      (s := mixedCompletionSupport p q δ left i s)
      (t := Finset.range (q - s + 1))
      (f := mixedCompletionWeight p q δ left i s)
      (mixedCompletionSupport_subset_range p q δ left i s)
      (by
        intro t _
        exact mixedCompletionWeight_nonneg p q δ left i s t))
    (mixedCompletionWeight_sum_le_one p q δ left i s)

theorem mixedThreeRowParams_sectorCoeff_eq_zero_of_not_mem_support_of_left
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat} {i : Fin 3} {s t : Nat}
    (ht : t ∉ mixedCompletionSupport p q δ left i s) :
    (mixedThreeRowParams p q δ left).sectorCoeff ell m i s (left i) t = 0 := by
  rw [sectorCoeff_eq_transitionProb_mul_sectorRatio]
  rw [mixedThreeRowParams_transitionProb_eq_mixedCompletionWeight_of_left
    (p := p) (q := q) (δ := δ) (left := left)
    (i := i) (s := s) (t := t) rfl]
  rw [mixedCompletionWeight_eq_zero_of_not_mem_support
    (p := p) (q := q) (δ := δ) (left := left)
    (i := i) (s := s) (t := t) ht]
  ring

theorem mixedCompletion_left_row_dominated_of_left
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat} {i leftRow : Fin 3} {s : Nat}
    (hleft : leftRow = left i) :
    (∑ t ∈ (mixedThreeRowParams p q δ left).activeCounts ell m leftRow,
      (mixedThreeRowParams p q δ left).sectorCoeff ell m i s leftRow t) ≤
      ∑ t ∈ mixedCompletionSupport p q δ left i s,
        mixedCompletionWeight p q δ left i s t *
          (mixedThreeRowParams p q δ left).sectorRatio ell m i s leftRow t := by
  subst leftRow
  let R : Finset Nat := mixedCompletionSupport p q δ left i s
  let f : Nat → Rat := fun t =>
    mixedCompletionWeight p q δ left i s t *
      (mixedThreeRowParams p q δ left).sectorRatio ell m i s (left i) t
  have hRewrite :
      (∑ t ∈ (mixedThreeRowParams p q δ left).activeCounts ell m (left i),
        (mixedThreeRowParams p q δ left).sectorCoeff ell m i s (left i) t) =
        ∑ t ∈ (mixedThreeRowParams p q δ left).activeCounts ell m (left i),
          if t ∈ R then f t else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hR : t ∈ R
    · simp [hR, f, R]
      exact mixedThreeRowParams_sectorCoeff_eq_weight_mul_ratio_of_left
        (p := p) (q := q) (δ := δ) (left := left)
        (ell := ell) (m := m) (i := i) (j := left i)
        (s := s) (t := t) rfl
    · simp [hR]
      exact mixedThreeRowParams_sectorCoeff_eq_zero_of_not_mem_support_of_left
        (p := p) (q := q) (δ := δ) (left := left)
        (ell := ell) (m := m) (i := i) (s := s) (t := t) hR
  have hFilter :
      (∑ t ∈ (mixedThreeRowParams p q δ left).activeCounts ell m (left i),
          if t ∈ R then f t else 0) =
        ∑ t ∈ ((mixedThreeRowParams p q δ left).activeCounts ell m (left i)).filter
            (fun t => t ∈ R), f t := by
    rw [← Finset.sum_filter]
  rw [hRewrite, hFilter]
  exact finset_sum_le_sum_of_subset_nonneg
    (s := ((mixedThreeRowParams p q δ left).activeCounts ell m (left i)).filter
      (fun t => t ∈ R))
    (t := R)
    (f := f)
    (by
      intro t ht
      exact (Finset.mem_filter.mp ht).2)
    (by
      intro t ht
      exact mul_nonneg
        (mixedCompletionWeight_nonneg p q δ left i s t)
        (sectorRatio_nonneg
          (θ := mixedThreeRowParams p q δ left)
          (ell := ell) (m := m) (i := i) (j := left i)
          (s := s) (t := t)))

theorem mixedThreeRowParams_sectorCoeff_eq_zero_of_not_canTransition
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat} {i j : Fin 3} {s t : Nat}
    (hnot :
      ¬ (mixedThreeRowParams p q δ left).canTransition i s j t) :
    (mixedThreeRowParams p q δ left).sectorCoeff ell m i s j t = 0 := by
  rw [sectorCoeff_eq_transitionProb_mul_sectorRatio]
  rw [transitionProb_eq_zero_of_not_canTransition
    (θ := mixedThreeRowParams p q δ left)
    (i := i) (s := s) (j := j) (t := t) hnot]
  ring

theorem mixedCompletionSupport_complement_mem_of_canTransition
    {p q : Nat} {δ : Fin 3 → Int} {left : Fin 3 → Fin 3}
    {i right : Fin 3} {s u : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : left i ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left i ≠ right)
    (hs : mixedFeasible p q δ i s)
    (hcan : (mixedThreeRowParams p q δ left).canTransition i s right u) :
    q - s - u ∈ mixedCompletionSupport p q δ left i s := by
  have hcap :=
    (mixedThreeRowParams_canTransition_iff
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (j := right) (s := s) (t := u)).mp hcan
  have hrightInt :=
    (mixedLinearA_le_remaining_iff_of_source_mixedFeasible
      (p := p) (q := q) (δ := δ) (i := i) (j := right)
      (s := s) (t := u) hs).mp hcap.1
  have hu : u ≤ q - s := hcap.2
  have ht : q - s - u ≤ q - s := Nat.sub_le (q - s) u
  have hsum :=
    mixedAInt_completion_sum_eq_p
      (p := p) (q := q) (δ := δ) (i := i)
      (left := left i) (right := right) (s := s) (t := q - s - u)
      hp hleft hright hlr hs.1 ht
  have hsub : q - s - (q - s - u) = u := by
    omega
  rw [hsub] at hsum
  exact
    (mem_mixedCompletionSupport_iff_int_capacity_of_source_mixedFeasible
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (s := s) (t := q - s - u) hs).mpr
      ⟨ht, by omega, by omega⟩

theorem mixedThreeRowParams_transitionProb_eq_mixedCompletionWeight_other_of_canTransition
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {i right : Fin 3} {s u : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : left i ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left i ≠ right)
    (hs : mixedFeasible p q δ i s)
    (hcan : (mixedThreeRowParams p q δ left).canTransition i s right u) :
    (mixedThreeRowParams p q δ left).transitionProb i s right u =
      mixedCompletionWeight p q δ left i s (q - s - u) := by
  have hcap :=
    (mixedThreeRowParams_canTransition_iff
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (j := right) (s := s) (t := u)).mp hcan
  have hu : u ≤ q - s := hcap.2
  have htmem :=
    mixedCompletionSupport_complement_mem_of_canTransition
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (right := right) (s := s) (u := u)
      hp hleft hright hlr hs hcan
  have hplus :=
    mixedCompletionSupport_linearA_plus_other_eq_remaining
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (right := right) (s := s) (t := q - s - u)
      hp hleft hright hlr hs htmem
  have hsub : q - s - (q - s - u) = u := by
    omega
  rw [hsub] at hplus
  have htop :
      p - mixedLinearA p δ i s =
        mixedLinearA p δ right u +
          mixedLinearA p δ (left i) (q - s - u) := by
    omega
  have hChooseA :
      Nat.choose (p - mixedLinearA p δ i s)
          (mixedLinearA p δ right u) =
        Nat.choose (p - mixedLinearA p δ i s)
          (mixedLinearA p δ (left i) (q - s - u)) := by
    exact Nat.choose_symm_of_eq_add htop
  have hq : q - s = u + (q - s - u) := by
    omega
  have hChooseQ :
      Nat.choose (q - s) u =
        Nat.choose (q - s) (q - s - u) := by
    exact Nat.choose_symm_of_eq_add hq
  unfold transitionProb completionWeight mixedCompletionWeight mixedThreeRowParams
  rw [hChooseA, hChooseQ]
  simp [Nat.cast_mul]

theorem mixedThreeRowParams_sectorCoeff_eq_weight_other_mul_ratio_of_canTransition
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat} {i right : Fin 3} {s u : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : left i ∈ remainingRows i) (hright : right ∈ remainingRows i)
    (hlr : left i ≠ right)
    (hs : mixedFeasible p q δ i s)
    (hcan : (mixedThreeRowParams p q δ left).canTransition i s right u) :
    (mixedThreeRowParams p q δ left).sectorCoeff ell m i s right u =
      mixedCompletionWeight p q δ left i s (q - s - u) *
        (mixedThreeRowParams p q δ left).sectorRatio ell m i s right u := by
  rw [sectorCoeff_eq_transitionProb_mul_sectorRatio]
  rw [mixedThreeRowParams_transitionProb_eq_mixedCompletionWeight_other_of_canTransition
    (p := p) (q := q) (δ := δ) (left := left)
    (i := i) (right := right) (s := s) (u := u)
    hp hleft hright hlr hs hcan]

theorem mixedCompletion_right_row_dominated_of_left
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat} {i rightRow : Fin 3} {s : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : left i ∈ remainingRows i)
    (hright : rightRow ∈ remainingRows i)
    (hlr : left i ≠ rightRow)
    (hs : mixedFeasible p q δ i s) :
    (∑ u ∈ (mixedThreeRowParams p q δ left).activeCounts ell m rightRow,
      (mixedThreeRowParams p q δ left).sectorCoeff ell m i s rightRow u) ≤
      ∑ t ∈ mixedCompletionSupport p q δ left i s,
        mixedCompletionWeight p q δ left i s t *
          (mixedThreeRowParams p q δ left).sectorRatio ell m i s rightRow
            (q - s - t) := by
  classical
  let R : Finset Nat := mixedCompletionSupport p q δ left i s
  let C : Nat → Prop := fun u =>
    (mixedThreeRowParams p q δ left).canTransition i s rightRow u
  let S : Finset Nat :=
    ((mixedThreeRowParams p q δ left).activeCounts ell m rightRow).filter C
  let phi : Nat → Nat := fun u => q - s - u
  let g : Nat → Rat := fun t =>
    mixedCompletionWeight p q δ left i s t *
      (mixedThreeRowParams p q δ left).sectorRatio ell m i s rightRow
        (q - s - t)
  have hRewrite :
      (∑ u ∈ (mixedThreeRowParams p q δ left).activeCounts ell m rightRow,
        (mixedThreeRowParams p q δ left).sectorCoeff ell m i s rightRow u) =
        ∑ u ∈ (mixedThreeRowParams p q δ left).activeCounts ell m rightRow,
          if C u then
            mixedCompletionWeight p q δ left i s (q - s - u) *
              (mixedThreeRowParams p q δ left).sectorRatio ell m i s rightRow u
          else 0 := by
    apply Finset.sum_congr rfl
    intro u huActive
    by_cases hcan : C u
    · simp [hcan, C]
      exact mixedThreeRowParams_sectorCoeff_eq_weight_other_mul_ratio_of_canTransition
        (p := p) (q := q) (δ := δ) (left := left)
        (ell := ell) (m := m) (i := i) (right := rightRow)
        (s := s) (u := u) hp hleft hright hlr hs hcan
    · simp [hcan]
      exact mixedThreeRowParams_sectorCoeff_eq_zero_of_not_canTransition
        (p := p) (q := q) (δ := δ) (left := left)
        (ell := ell) (m := m) (i := i) (j := rightRow)
        (s := s) (t := u) hcan
  have hFilter :
      (∑ u ∈ (mixedThreeRowParams p q δ left).activeCounts ell m rightRow,
          if C u then
            mixedCompletionWeight p q δ left i s (q - s - u) *
              (mixedThreeRowParams p q δ left).sectorRatio ell m i s rightRow u
          else 0) =
        ∑ u ∈ S,
            mixedCompletionWeight p q δ left i s (q - s - u) *
              (mixedThreeRowParams p q δ left).sectorRatio ell m i s rightRow u := by
    rw [← Finset.sum_filter]
  have hImage :
      (∑ u ∈ S,
          mixedCompletionWeight p q δ left i s (q - s - u) *
            (mixedThreeRowParams p q δ left).sectorRatio ell m i s rightRow u) =
        ∑ t ∈ S.image phi, g t := by
    have hinj :
        ∀ a ∈ S, ∀ b ∈ S, phi a = phi b → a = b := by
      intro a ha b hb hab
      have hcanA : C a := (Finset.mem_filter.mp ha).2
      have hcanB : C b := (Finset.mem_filter.mp hb).2
      have hcapA :=
        (mixedThreeRowParams_canTransition_iff
          (p := p) (q := q) (δ := δ) (left := left)
          (i := i) (j := rightRow) (s := s) (t := a)).mp hcanA
      have hcapB :=
        (mixedThreeRowParams_canTransition_iff
          (p := p) (q := q) (δ := δ) (left := left)
          (i := i) (j := rightRow) (s := s) (t := b)).mp hcanB
      dsimp [phi] at hab
      omega
    symm
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro u hu
      have hcan : C u := (Finset.mem_filter.mp hu).2
      have hcap :=
        (mixedThreeRowParams_canTransition_iff
          (p := p) (q := q) (δ := δ) (left := left)
          (i := i) (j := rightRow) (s := s) (t := u)).mp hcan
      dsimp [g, phi]
      have hsub : q - s - (q - s - u) = u := by
        omega
      rw [hsub]
    · intro a ha b hb hab
      exact hinj a ha b hb hab
  rw [hRewrite, hFilter, hImage]
  exact finset_sum_le_sum_of_subset_nonneg
    (s := S.image phi)
    (t := R)
    (f := g)
    (by
      intro t ht
      rw [Finset.mem_image] at ht
      rcases ht with ⟨u, hu, rfl⟩
      have hcan : C u := (Finset.mem_filter.mp hu).2
      exact mixedCompletionSupport_complement_mem_of_canTransition
        (p := p) (q := q) (δ := δ) (left := left)
        (i := i) (right := rightRow) (s := s) (u := u)
        hp hleft hright hlr hs hcan)
    (by
      intro t ht
      exact mul_nonneg
        (mixedCompletionWeight_nonneg p q δ left i s t)
        (sectorRatio_nonneg
          (θ := mixedThreeRowParams p q δ left)
          (ell := ell) (m := m) (i := i) (j := rightRow)
          (s := s) (t := q - s - t)))

theorem linearCompletionWeight_eq_zero_of_lt
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i : Fin 3} {s t : Nat} (ht : q - s < t) :
    linearCompletionWeight p q d next i s t = 0 := by
  unfold linearCompletionWeight
  rw [Nat.choose_eq_zero_of_lt ht]
  simp

theorem linearThreeRowParams_transitionProb_eq_linearCompletionWeight_of_next
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i j : Fin 3} {s t : Nat} (hj : j = next i) :
    (linearThreeRowParams p q d next).transitionProb i s j t =
      linearCompletionWeight p q d next i s t := by
  subst j
  unfold transitionProb completionWeight linearCompletionWeight linearThreeRowParams
  simp [Nat.cast_mul]

theorem linearThreeRowParams_sectorCoeff_eq_weight_mul_ratio_of_next
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} {i j : Fin 3} {s t : Nat} (hj : j = next i) :
    (linearThreeRowParams p q d next).sectorCoeff ell m i s j t =
      linearCompletionWeight p q d next i s t *
        (linearThreeRowParams p q d next).sectorRatio ell m i s j t := by
  rw [sectorCoeff_eq_transitionProb_mul_sectorRatio]
  rw [linearThreeRowParams_transitionProb_eq_linearCompletionWeight_of_next
    (p := p) (q := q) (d := d) (next := next) hj]

theorem linearThreeRowParams_transitionProb_eq_zero_of_count_lt
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i j : Fin 3} {s t : Nat} (ht : q - s < t) :
    (linearThreeRowParams p q d next).transitionProb i s j t = 0 := by
  unfold transitionProb completionWeight linearThreeRowParams
  rw [Nat.choose_eq_zero_of_lt ht]
  simp

theorem linearThreeRowParams_sectorCoeff_eq_zero_of_count_lt
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} {i j : Fin 3} {s t : Nat} (ht : q - s < t) :
    (linearThreeRowParams p q d next).sectorCoeff ell m i s j t = 0 := by
  rw [sectorCoeff_eq_transitionProb_mul_sectorRatio]
  rw [linearThreeRowParams_transitionProb_eq_zero_of_count_lt
    (p := p) (q := q) (d := d) (next := next) (i := i) (j := j)
    (s := s) (t := t) ht]
  ring

theorem linearCompletion_left_row_dominated_of_next
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} {i leftRow : Fin 3} {s : Nat}
    (hleft : leftRow = next i) :
    (∑ t ∈ (linearThreeRowParams p q d next).activeCounts ell m leftRow,
      (linearThreeRowParams p q d next).sectorCoeff ell m i s leftRow t) ≤
      ∑ t ∈ Finset.range (q - s + 1),
        linearCompletionWeight p q d next i s t *
          (linearThreeRowParams p q d next).sectorRatio ell m i s leftRow t := by
  let R : Finset Nat := Finset.range (q - s + 1)
  let f : Nat → Rat := fun t =>
    linearCompletionWeight p q d next i s t *
      (linearThreeRowParams p q d next).sectorRatio ell m i s leftRow t
  have hRewrite :
      (∑ t ∈ (linearThreeRowParams p q d next).activeCounts ell m leftRow,
        (linearThreeRowParams p q d next).sectorCoeff ell m i s leftRow t) =
        ∑ t ∈ (linearThreeRowParams p q d next).activeCounts ell m leftRow,
          if t ∈ R then f t else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hR : t ∈ R
    · simp [hR, f, R]
      exact linearThreeRowParams_sectorCoeff_eq_weight_mul_ratio_of_next
        (p := p) (q := q) (d := d) (next := next)
        (ell := ell) (m := m) (i := i) (j := leftRow)
        (s := s) (t := t) hleft
    · have htlt : q - s < t := by
        have hnot : ¬ t < q - s + 1 := by
          simpa [R, Finset.mem_range] using hR
        omega
      simp [hR]
      exact linearThreeRowParams_sectorCoeff_eq_zero_of_count_lt
        (p := p) (q := q) (d := d) (next := next)
        (ell := ell) (m := m) (i := i) (j := leftRow)
        (s := s) (t := t) htlt
  have hFilter :
      (∑ t ∈ (linearThreeRowParams p q d next).activeCounts ell m leftRow,
          if t ∈ R then f t else 0) =
        ∑ t ∈ ((linearThreeRowParams p q d next).activeCounts ell m leftRow).filter
            (fun t => t ∈ R), f t := by
    rw [← Finset.sum_filter]
  rw [hRewrite, hFilter]
  exact finset_sum_le_sum_of_subset_nonneg
    (s := ((linearThreeRowParams p q d next).activeCounts ell m leftRow).filter
      (fun t => t ∈ R))
    (t := R)
    (f := f)
    (by
      intro t ht
      exact (Finset.mem_filter.mp ht).2)
    (by
      intro t ht
      exact mul_nonneg
        (linearCompletionWeight_nonneg p q d next i s t)
        (sectorRatio_nonneg
          (θ := linearThreeRowParams p q d next)
          (ell := ell) (m := m) (i := i) (j := leftRow)
          (s := s) (t := t)))

theorem linearThreeRowParams_transitionProb_eq_linearCompletionWeight_other
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {i leftRow rightRow : Fin 3} {s u : Nat}
    (hp : p = q + fin3Total d) (hsq : s ≤ q)
    (hleft : leftRow = next i)
    (hleftMem : leftRow ∈ remainingRows i)
    (hrightMem : rightRow ∈ remainingRows i)
    (hlr : leftRow ≠ rightRow) (hu : u ≤ q - s) :
    (linearThreeRowParams p q d next).transitionProb i s rightRow u =
      linearCompletionWeight p q d next i s (q - s - u) := by
  have htotal :=
    fin3Total_eq_frozen_add_remaining d hleftMem hrightMem hlr
  have hp' : p = q + (d i + d leftRow + d rightRow) := by
    calc
      p = q + fin3Total d := hp
      _ = q + (d i + d leftRow + d rightRow) := by rw [htotal]
  have htop :
      p - linearA d i s =
        (u + d rightRow) + (q - s - u + d leftRow) := by
    simp [linearA]
    omega
  have hChooseA :
      Nat.choose (p - linearA d i s) (linearA d rightRow u) =
        Nat.choose (p - linearA d i s)
          (linearA d (next i) (q - s - u)) := by
    have hsym := Nat.choose_symm_of_eq_add htop
    simpa [linearA, hleft, add_comm, add_left_comm, add_assoc] using hsym
  have hq : q - s = u + (q - s - u) := by omega
  have hChooseQ :
      Nat.choose (q - s) u = Nat.choose (q - s) (q - s - u) := by
    exact Nat.choose_symm_of_eq_add hq
  unfold transitionProb completionWeight linearCompletionWeight linearThreeRowParams
  rw [hChooseA, hChooseQ]
  simp [Nat.cast_mul]

theorem linearThreeRowParams_sectorCoeff_eq_weight_other_mul_ratio
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} {i leftRow rightRow : Fin 3} {s u : Nat}
    (hp : p = q + fin3Total d) (hsq : s ≤ q)
    (hleft : leftRow = next i)
    (hleftMem : leftRow ∈ remainingRows i)
    (hrightMem : rightRow ∈ remainingRows i)
    (hlr : leftRow ≠ rightRow) (hu : u ≤ q - s) :
    (linearThreeRowParams p q d next).sectorCoeff ell m i s rightRow u =
      linearCompletionWeight p q d next i s (q - s - u) *
        (linearThreeRowParams p q d next).sectorRatio ell m i s rightRow u := by
  rw [sectorCoeff_eq_transitionProb_mul_sectorRatio]
  rw [linearThreeRowParams_transitionProb_eq_linearCompletionWeight_other
    (p := p) (q := q) (d := d) (next := next) (i := i)
    (leftRow := leftRow) (rightRow := rightRow) (s := s) (u := u)
    hp hsq hleft hleftMem hrightMem hlr hu]

theorem linearCompletion_right_row_dominated_of_next
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} {i leftRow rightRow : Fin 3} {s : Nat}
    (hp : p = q + fin3Total d) (hsq : s ≤ q)
    (hleft : leftRow = next i)
    (hleftMem : leftRow ∈ remainingRows i)
    (hrightMem : rightRow ∈ remainingRows i)
    (hlr : leftRow ≠ rightRow) :
    (∑ u ∈ (linearThreeRowParams p q d next).activeCounts ell m rightRow,
      (linearThreeRowParams p q d next).sectorCoeff ell m i s rightRow u) ≤
      ∑ t ∈ Finset.range (q - s + 1),
        linearCompletionWeight p q d next i s t *
          (linearThreeRowParams p q d next).sectorRatio ell m i s rightRow
            (q - s - t) := by
  let R : Finset Nat := Finset.range (q - s + 1)
  let S : Finset Nat :=
    ((linearThreeRowParams p q d next).activeCounts ell m rightRow).filter
      (fun u => u ∈ R)
  let phi : Nat → Nat := fun u => q - s - u
  let g : Nat → Rat := fun t =>
    linearCompletionWeight p q d next i s t *
      (linearThreeRowParams p q d next).sectorRatio ell m i s rightRow
        (q - s - t)
  have hRewrite :
      (∑ u ∈ (linearThreeRowParams p q d next).activeCounts ell m rightRow,
        (linearThreeRowParams p q d next).sectorCoeff ell m i s rightRow u) =
        ∑ u ∈ (linearThreeRowParams p q d next).activeCounts ell m rightRow,
          if u ∈ R then
            linearCompletionWeight p q d next i s (q - s - u) *
              (linearThreeRowParams p q d next).sectorRatio ell m i s rightRow u
          else 0 := by
    apply Finset.sum_congr rfl
    intro u huActive
    by_cases hR : u ∈ R
    · have hu : u ≤ q - s := Nat.le_of_lt_succ (Finset.mem_range.mp hR)
      simp [hR]
      exact linearThreeRowParams_sectorCoeff_eq_weight_other_mul_ratio
        (p := p) (q := q) (d := d) (next := next)
        (ell := ell) (m := m) (i := i) (leftRow := leftRow)
        (rightRow := rightRow) (s := s) (u := u)
        hp hsq hleft hleftMem hrightMem hlr hu
    · have hlt : q - s < u := by
        have hnot : ¬ u < q - s + 1 := by
          simpa [R, Finset.mem_range] using hR
        omega
      simp [hR]
      exact linearThreeRowParams_sectorCoeff_eq_zero_of_count_lt
        (p := p) (q := q) (d := d) (next := next)
        (ell := ell) (m := m) (i := i) (j := rightRow)
        (s := s) (t := u) hlt
  have hFilter :
      (∑ u ∈ (linearThreeRowParams p q d next).activeCounts ell m rightRow,
          if u ∈ R then
            linearCompletionWeight p q d next i s (q - s - u) *
              (linearThreeRowParams p q d next).sectorRatio ell m i s rightRow u
          else 0) =
        ∑ u ∈ S,
            linearCompletionWeight p q d next i s (q - s - u) *
              (linearThreeRowParams p q d next).sectorRatio ell m i s rightRow u := by
    rw [← Finset.sum_filter]
  have hImage :
      (∑ u ∈ S,
          linearCompletionWeight p q d next i s (q - s - u) *
            (linearThreeRowParams p q d next).sectorRatio ell m i s rightRow u) =
        ∑ t ∈ S.image phi, g t := by
    have hinj :
        ∀ a ∈ S, ∀ b ∈ S, phi a = phi b → a = b := by
      intro a ha b hb hab
      have haR : a ∈ R := (Finset.mem_filter.mp ha).2
      have hbR : b ∈ R := (Finset.mem_filter.mp hb).2
      have haLe : a ≤ q - s := Nat.le_of_lt_succ (Finset.mem_range.mp haR)
      have hbLe : b ≤ q - s := Nat.le_of_lt_succ (Finset.mem_range.mp hbR)
      dsimp [phi] at hab
      omega
    symm
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro u hu
      have huR : u ∈ R := (Finset.mem_filter.mp hu).2
      have huLe : u ≤ q - s := Nat.le_of_lt_succ (Finset.mem_range.mp huR)
      dsimp [g, phi]
      have hsub : q - s - (q - s - u) = u := by omega
      rw [hsub]
    · intro a ha b hb hab
      exact hinj a ha b hb hab
  rw [hRewrite, hFilter, hImage]
  exact finset_sum_le_sum_of_subset_nonneg
    (s := S.image phi)
    (t := R)
    (f := g)
    (by
      intro t ht
      rw [Finset.mem_image] at ht
      rcases ht with ⟨u, hu, rfl⟩
      have huR : u ∈ R := (Finset.mem_filter.mp hu).2
      have huLe : u ≤ q - s := Nat.le_of_lt_succ (Finset.mem_range.mp huR)
      simp [R, phi])
    (by
      intro t ht
      exact mul_nonneg
        (linearCompletionWeight_nonneg p q d next i s t)
        (sectorRatio_nonneg
          (θ := linearThreeRowParams p q d next)
          (ell := ell) (m := m) (i := i) (j := rightRow)
          (s := s) (t := q - s - t)))

def otherRemainingRow (i left : Fin 3) : Fin 3 :=
  if i = 0 then
    if left = 1 then 2 else 1
  else if i = 1 then
    if left = 0 then 2 else 0
  else
    if left = 0 then 1 else 0

theorem otherRemainingRow_mem {i left : Fin 3}
    (hleft : left ∈ remainingRows i) :
    otherRemainingRow i left ∈ remainingRows i := by
  fin_cases i <;> fin_cases left <;>
    simp [remainingRows, otherRemainingRow] at hleft ⊢

theorem otherRemainingRow_ne_left {i left : Fin 3}
    (hleft : left ∈ remainingRows i) :
    otherRemainingRow i left ≠ left := by
  fin_cases i <;> fin_cases left <;>
    simp [remainingRows, otherRemainingRow] at hleft ⊢

noncomputable def mixedCompletionDominationData_of_left_remaining
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat} {i : Fin 3} {s : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hs : mixedFeasible p q δ i s)
    (hleft : left i ∈ remainingRows i) :
    MixedCompletionDominationData p q δ left ell m i s where
  counts := mixedCompletionSupport p q δ left i s
  leftRow := left i
  rightRow := otherRemainingRow i (left i)
  otherCount := fun t => q - s - t
  weight := mixedCompletionWeight p q δ left i s
  left_mem_remaining := hleft
  right_mem_remaining := otherRemainingRow_mem hleft
  left_ne_right := (otherRemainingRow_ne_left hleft).symm
  weight_nonneg := by
    intro t _
    exact mixedCompletionWeight_nonneg p q δ left i s t
  weight_sum_le_one :=
    mixedCompletionWeight_support_sum_le_one p q δ left i s
  plus_sum := by
    intro t ht
    exact mixedCompletionSupport_linearA_plus_other_eq_remaining
      (p := p) (q := q) (δ := δ) (left := left)
      (i := i) (right := otherRemainingRow i (left i)) (s := s) (t := t)
      hp hleft (otherRemainingRow_mem hleft)
      ((otherRemainingRow_ne_left hleft).symm) hs ht
  minus_sum := by
    intro t ht
    have htle :=
      mixedCompletionSupport_count_le
        (p := p) (q := q) (δ := δ) (left := left)
        (i := i) (s := s) (t := t) ht
    omega
  left_row_dominated := by
    exact mixedCompletion_left_row_dominated_of_left
      (p := p) (q := q) (δ := δ) (left := left)
      (ell := ell) (m := m) (i := i) (leftRow := left i) (s := s) rfl
  right_row_dominated := by
    exact mixedCompletion_right_row_dominated_of_left
      (p := p) (q := q) (δ := δ) (left := left)
      (ell := ell) (m := m) (i := i)
      (rightRow := otherRemainingRow i (left i)) (s := s)
      hp hleft (otherRemainingRow_mem hleft)
      ((otherRemainingRow_ne_left hleft).symm) hs

noncomputable def hasMixedCompletionDomination_of_left_remaining
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : ∀ i : Fin 3, left i ∈ remainingRows i) :
    HasMixedCompletionDomination p q δ left ell m := by
  intro i s hsActive
  have hs :=
    mixedFeasible_of_mem_mixedThreeRowParams_activeCounts
      (p := p) (q := q) (δ := δ) (next := left)
      (ell := ell) (m := m) (i := i) (s := s) hsActive
  exact mixedCompletionDominationData_of_left_remaining
    (p := p) (q := q) (δ := δ) (left := left)
    (ell := ell) (m := m) (i := i) (s := s)
    hp hs (hleft i)

noncomputable def mixedThreeRowParams_hasCountPairDomination_of_left_remaining
    (p q : Nat) (δ : Fin 3 → Int) (left : Fin 3 → Fin 3)
    {ell m : Nat}
    (hp : (p : Int) = (q : Int) + fin3IntTotal δ)
    (hleft : ∀ i : Fin 3, left i ∈ remainingRows i) :
    (mixedThreeRowParams p q δ left).HasCountPairDomination ell m :=
  mixedThreeRowParams_hasCountPairDomination_of_completion
    p q δ left
    (hasMixedCompletionDomination_of_left_remaining
      p q δ left hp hleft)

theorem linearCompletionNormalizer_eq_shiftedVandermonde
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {i : Fin 3} {s : Nat}
    (hp : p = q + fin3Total d)
    (hnext : next i ∈ remainingRows i)
    (hsq : s ≤ q) :
    linearCompletionNormalizer p q d next i s =
      (Nat.choose
        (2 * (q - s) + d (next i) + d (otherRemainingRow i (next i)))
        ((q - s) + d (next i)) : Rat) :=
  linearCompletionNormalizer_eq_shiftedVandermonde_of_remaining
    (p := p) (q := q) (d := d) (next := next)
    (i := i) (right := otherRemainingRow i (next i)) (s := s)
    hp hnext (otherRemainingRow_mem hnext)
    ((otherRemainingRow_ne_left hnext).symm) hsq

theorem linearCompletionWeight_eq_shiftedVandermonde
    {p q : Nat} {d : Fin 3 → Nat} {next : Fin 3 → Fin 3}
    {i : Fin 3} {s t : Nat}
    (hp : p = q + fin3Total d)
    (hnext : next i ∈ remainingRows i)
    (hsq : s ≤ q) :
    linearCompletionWeight p q d next i s t =
      shiftedHypergeomCompletionWeight
        (q - s) (d (next i)) (d (otherRemainingRow i (next i))) t := by
  have htotal :
      fin3Total d =
        d i + d (next i) + d (otherRemainingRow i (next i)) :=
    fin3Total_eq_frozen_add_remaining d hnext
      (otherRemainingRow_mem hnext)
      ((otherRemainingRow_ne_left hnext).symm)
  have hP :
      p - linearA d i s =
        (q - s) + d (next i) + d (otherRemainingRow i (next i)) := by
    simp [linearA, hp, htotal]
    omega
  unfold linearCompletionWeight
  rw [linearCompletionNormalizer_eq_shiftedVandermonde
    (p := p) (q := q) (d := d) (next := next)
    (i := i) (s := s) hp hnext hsq]
  rw [hP]
  simp [linearA, shiftedHypergeomCompletionWeight, Nat.cast_mul]

end SectorParams

end KTV.Johnson
