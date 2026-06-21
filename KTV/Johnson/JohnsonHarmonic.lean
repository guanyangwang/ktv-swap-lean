import KTV.Johnson.SectorParams

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem lowerShadowZero_zero (h : Slice E 0 → Rat) :
    LowerShadowZero (E := E) 0 h := by
  intro T hT
  omega

theorem lift_congr_on {ell : Nat} {h g : Slice E ell → Rat} {A : Finset E}
    (hEq : ∀ L : Slice E ell, L.1 ⊆ A → h L = g L) :
    lift ell h A = lift ell g A := by
  unfold lift
  apply Finset.sum_congr rfl
  intro L _
  by_cases hSub : L.1 ⊆ A
  · simp [hSub, hEq L hSub]
  · simp [hSub]

theorem lift_zero {ell : Nat} {A : Finset E} :
    lift ell (fun _ : Slice E ell => 0) A = 0 := by
  unfold lift
  simp

theorem lift_eq_zero_of_card_lt {ell : Nat} (h : Slice E ell → Rat) {A : Finset E}
    (hA : A.card < ell) :
    lift ell h A = 0 := by
  unfold lift
  apply Finset.sum_eq_zero
  intro L _
  have hNotSub : ¬ L.1 ⊆ A := by
    intro hSub
    have hCard : L.1.card ≤ A.card := Finset.card_le_card hSub
    omega
  simp [hNotSub]

theorem liftToSliceLinear_eq_zero_of_lt {ell a : Nat} (hLt : a < ell) :
    liftToSliceLinear (E := E) ell a = 0 := by
  apply LinearMap.ext
  intro f
  funext A
  have hA : A.1.card < ell := by
    rw [A.2]
    exact hLt
  simpa using lift_eq_zero_of_card_lt (E := E) f hA

omit [DecidableEq E] in
theorem slice_zero_ext (L M : Slice E 0) : L = M := by
  apply Subtype.ext
  have hL : L.1 = ∅ := Finset.card_eq_zero.mp L.2
  have hM : M.1 = ∅ := Finset.card_eq_zero.mp M.2
  rw [hL, hM]

omit [DecidableEq E] in
theorem zero_slice_functions_constant (h : Slice E 0 → Rat) (L M : Slice E 0) :
    h L = h M := by
  rw [slice_zero_ext L M]

theorem lift_zero_eq (h : Slice E 0 → Rat) (A : Finset E) (L0 : Slice E 0) :
    lift 0 h A = h L0 := by
  classical
  unfold lift
  calc
    (∑ L : Slice E 0, if L.1 ⊆ A then h L else 0)
        = ∑ L : Slice E 0, h L := by
        apply Finset.sum_congr rfl
        intro L _
        have hL : L.1 = ∅ := Finset.card_eq_zero.mp L.2
        simp [hL]
    _ = h L0 := by
        apply Finset.sum_eq_single L0
        · intro L _ hne
          exact (hne (slice_zero_ext (E := E) L L0)).elim
        · intro hnot
          exact (hnot (Finset.mem_univ L0)).elim

theorem lift_zero_congr (h : Slice E 0 → Rat) (A B : Finset E) :
    lift 0 h A = lift 0 h B := by
  classical
  let L0 : Slice E 0 := ⟨∅, by simp⟩
  rw [lift_zero_eq (E := E) h A L0, lift_zero_eq (E := E) h B L0]

/-- Johnson harmonics of degree `ell` form a linear subspace of functions on
the `ell`-slice. -/
noncomputable def harmonicSubmodule (E : Type*) [Fintype E] [DecidableEq E] (ell : Nat) :
    Submodule Rat (Slice E ell → Rat) where
  carrier := {h | LowerShadowZero (E := E) ell h}
  zero_mem' := by
    intro T hT
    unfold lowerShadowSum
    simp
  add_mem' := by
    intro f g hf hg T hT
    have hfT := hf T hT
    have hgT := hg T hT
    unfold lowerShadowSum at hfT hgT ⊢
    calc
      (∑ L : Slice E ell, if T ⊆ L.1 then (f + g) L else 0)
          = (∑ L : Slice E ell, if T ⊆ L.1 then f L else 0)
            + (∑ L : Slice E ell, if T ⊆ L.1 then g L else 0) := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro L _
              by_cases hSub : T ⊆ L.1 <;> simp [hSub]
      _ = 0 := by
              rw [hfT, hgT, add_zero]
  smul_mem' := by
    intro a f hf T hT
    have hfT := hf T hT
    unfold lowerShadowSum at hfT ⊢
    calc
      (∑ L : Slice E ell, if T ⊆ L.1 then (a • f) L else 0)
          = a • (∑ L : Slice E ell, if T ⊆ L.1 then f L else 0) := by
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro L _
              by_cases hSub : T ⊆ L.1 <;> simp [hSub]
      _ = 0 := by
              rw [hfT, smul_zero]

theorem mem_harmonicSubmodule {ell : Nat} {h : Slice E ell → Rat} :
    h ∈ harmonicSubmodule E ell ↔ LowerShadowZero (E := E) ell h := Iff.rfl

theorem harmonicSubmodule_le_ker_lowerShadowSliceLinear {ell : Nat}
    (hEll : 0 < ell) :
    harmonicSubmodule E ell ≤
      LinearMap.ker (lowerShadowSliceLinear (E := E) ell) := by
  intro h hh
  exact lowerShadowSliceLinear_eq_zero_of_lowerShadowZero
    (E := E) (ell := ell) hEll ((mem_harmonicSubmodule (E := E)).mp hh)

theorem mem_ker_lowerShadowSliceLinear_iff_lowerShadowZero {ell : Nat}
    (hEll : 0 < ell) {h : Slice E ell → Rat} :
    h ∈ LinearMap.ker (lowerShadowSliceLinear (E := E) ell) ↔
      LowerShadowZero (E := E) ell h := by
  rw [LinearMap.mem_ker]
  exact lowerShadowSliceLinear_eq_zero_iff_lowerShadowZero (E := E) hEll

theorem harmonicSubmodule_eq_ker_lowerShadowSliceLinear {ell : Nat}
    (hEll : 0 < ell) :
    harmonicSubmodule E ell =
      LinearMap.ker (lowerShadowSliceLinear (E := E) ell) := by
  ext h
  rw [mem_harmonicSubmodule]
  exact (mem_ker_lowerShadowSliceLinear_iff_lowerShadowZero
    (E := E) (ell := ell) hEll).symm

theorem finrank_ker_eq_sub_of_surjective
    {V W : Type*} [AddCommGroup V] [Module Rat V]
    [AddCommGroup W] [Module Rat W] [FiniteDimensional Rat V]
    (T : V →ₗ[Rat] W) (hSurj : Function.Surjective T) :
    Module.finrank Rat (LinearMap.ker T) =
      Module.finrank Rat V - Module.finrank Rat W := by
  have hRank := LinearMap.finrank_range_add_finrank_ker T
  have hRange : LinearMap.range T = ⊤ := (LinearMap.range_eq_top).mpr hSurj
  rw [hRange] at hRank
  have hRank' :
      Module.finrank Rat W + Module.finrank Rat (LinearMap.ker T) =
        Module.finrank Rat V := by
    simpa using hRank
  omega

theorem finrank_harmonicSubmodule_of_lowerShadowSliceLinear_surjective {ell : Nat}
    (hEll : 0 < ell)
    (hSurj :
      Function.Surjective (lowerShadowSliceLinear (E := E) ell)) :
    Module.finrank Rat (harmonicSubmodule E ell) =
      Nat.choose (Fintype.card E) ell -
        Nat.choose (Fintype.card E) (ell - 1) := by
  classical
  rw [harmonicSubmodule_eq_ker_lowerShadowSliceLinear (E := E) hEll]
  rw [finrank_ker_eq_sub_of_surjective
    (T := lowerShadowSliceLinear (E := E) ell) hSurj]
  rw [finrank_slice_functions (E := E) ell,
    finrank_slice_functions (E := E) (ell - 1)]

theorem slicePull_mem_harmonicSubmodule {ell : Nat} (σ : Equiv.Perm E)
    {h : Slice E ell → Rat}
    (hh : h ∈ harmonicSubmodule E ell) :
    slicePullLinearEquiv (E := E) σ ell h ∈ harmonicSubmodule E ell :=
  lowerShadowZero_slicePull (E := E) σ hh

theorem harmonicSubmodule_comap_slicePull {ell : Nat} (σ : Equiv.Perm E) :
    Submodule.comap (slicePullLinearEquiv (E := E) σ ell).toLinearMap
        (harmonicSubmodule E ell) =
      harmonicSubmodule E ell := by
  apply Submodule.ext
  intro h
  constructor
  · intro hh
    change slicePullLinearEquiv (E := E) σ ell h ∈ harmonicSubmodule E ell at hh
    have hh' :
        slicePullLinearEquiv (E := E) σ.symm ell
            (slicePullLinearEquiv (E := E) σ ell h) ∈ harmonicSubmodule E ell :=
      slicePull_mem_harmonicSubmodule (E := E) σ.symm hh
    simpa using hh'
  · intro hh
    change slicePullLinearEquiv (E := E) σ ell h ∈ harmonicSubmodule E ell
    exact slicePull_mem_harmonicSubmodule (E := E) σ hh

/-- The permutation pullback restricted to the Johnson harmonic subspace. -/
noncomputable def harmonicPullLinearEquiv {ell : Nat} (σ : Equiv.Perm E) :
    harmonicSubmodule E ell ≃ₗ[Rat] harmonicSubmodule E ell where
  toFun h :=
    ⟨slicePullLinearEquiv (E := E) σ ell h.1,
      slicePull_mem_harmonicSubmodule (E := E) σ h.2⟩
  invFun h :=
    ⟨slicePullLinearEquiv (E := E) σ.symm ell h.1,
      slicePull_mem_harmonicSubmodule (E := E) σ.symm h.2⟩
  left_inv h := by
    apply Subtype.ext
    funext L
    simp
  right_inv h := by
    apply Subtype.ext
    funext L
    simp
  map_add' f g := by
    apply Subtype.ext
    funext L
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext L
    rfl

@[simp]
theorem harmonicPullLinearEquiv_one {ell : Nat} :
    harmonicPullLinearEquiv (E := E) (ell := ell) (1 : Equiv.Perm E) =
      LinearEquiv.refl Rat (harmonicSubmodule E ell) := by
  ext h L
  simp [harmonicPullLinearEquiv]

theorem harmonicPullLinearEquiv_mul {ell : Nat} (σ τ : Equiv.Perm E) :
    harmonicPullLinearEquiv (E := E) (ell := ell) (σ * τ) =
      (harmonicPullLinearEquiv (E := E) (ell := ell) τ).trans
        (harmonicPullLinearEquiv (E := E) (ell := ell) σ) := by
  ext h L
  simp [harmonicPullLinearEquiv, slicePullLinearEquiv_mul]

/-- The subspace on the `a`-slice obtained by lifting degree-`ell` Johnson
harmonics. -/
noncomputable def liftedHarmonicSubmodule
    (E : Type*) [Fintype E] [DecidableEq E] (ell a : Nat) :
    Submodule Rat (Slice E a → Rat) :=
  Submodule.map (liftToSliceLinear (E := E) ell a) (harmonicSubmodule E ell)

theorem mem_liftedHarmonicSubmodule {ell a : Nat} {g : Slice E a → Rat} :
    g ∈ liftedHarmonicSubmodule E ell a ↔
      ∃ h : Slice E ell → Rat,
        h ∈ harmonicSubmodule E ell ∧ liftToSliceLinear (E := E) ell a h = g := by
  rw [liftedHarmonicSubmodule, Submodule.mem_map]

theorem range_liftToSliceLinear_restrict_harmonicSubmodule_eq_liftedHarmonicSubmodule
    {ell a : Nat} :
    LinearMap.range
        ((liftToSliceLinear (E := E) ell a).comp
          (Submodule.subtype (harmonicSubmodule E ell))) =
      liftedHarmonicSubmodule E ell a := by
  ext g
  constructor
  · intro hg
    rcases hg with ⟨h, hh⟩
    rw [mem_liftedHarmonicSubmodule]
    exact ⟨h.1, h.2, hh⟩
  · intro hg
    rw [mem_liftedHarmonicSubmodule] at hg
    rcases hg with ⟨h, hh, hLift⟩
    exact ⟨⟨h, hh⟩, hLift⟩

theorem liftToSliceLinear_restrict_harmonicSubmodule_injective_of_supported
    {ell a : Nat}
    (hEllA : ell ≤ a) (hACard : a ≤ Fintype.card E)
    (hEllComp : ell ≤ Fintype.card E - a) :
    Function.Injective
      ((liftToSliceLinear (E := E) ell a).comp
        (Submodule.subtype (harmonicSubmodule E ell))) := by
  classical
  intro h g hEq
  apply Subtype.ext
  let hs : {h : Slice E ell → Rat // LowerShadowZero (E := E) ell h} :=
    ⟨h.1, (mem_harmonicSubmodule (E := E)).mp h.2⟩
  let gs : {h : Slice E ell → Rat // LowerShadowZero (E := E) ell h} :=
    ⟨g.1, (mem_harmonicSubmodule (E := E)).mp g.2⟩
  have hLift :
      liftToSliceLinear (E := E) ell a hs.1 =
        liftToSliceLinear (E := E) ell a gs.1 := hEq
  have hSubtypeEq :
      hs = gs :=
    liftToSliceLinear_injective_on_lowerShadowZero_of_supported
      (E := E) (ell := ell) (k := a)
      hEllA hACard hEllComp hLift
  exact congrArg Subtype.val hSubtypeEq

theorem finrank_liftedHarmonicSubmodule_of_lowerShadowSliceLinear_surjective
    {ell a : Nat}
    (hEll : 0 < ell)
    (hSurj :
      Function.Surjective (lowerShadowSliceLinear (E := E) ell))
    (hEllA : ell ≤ a) (hACard : a ≤ Fintype.card E)
    (hEllComp : ell ≤ Fintype.card E - a) :
    Module.finrank Rat (liftedHarmonicSubmodule E ell a) =
      Nat.choose (Fintype.card E) ell -
        Nat.choose (Fintype.card E) (ell - 1) := by
  classical
  let L : harmonicSubmodule E ell →ₗ[Rat] (Slice E a → Rat) :=
    (liftToSliceLinear (E := E) ell a).comp
      (Submodule.subtype (harmonicSubmodule E ell))
  have hRange :
      LinearMap.range L = liftedHarmonicSubmodule E ell a :=
    range_liftToSliceLinear_restrict_harmonicSubmodule_eq_liftedHarmonicSubmodule
      (E := E) (ell := ell) (a := a)
  have hInj : Function.Injective L :=
    liftToSliceLinear_restrict_harmonicSubmodule_injective_of_supported
      (E := E) (ell := ell) (a := a) hEllA hACard hEllComp
  calc
    Module.finrank Rat (liftedHarmonicSubmodule E ell a)
        = Module.finrank Rat (LinearMap.range L) := by rw [hRange]
    _ = Module.finrank Rat (harmonicSubmodule E ell) :=
        LinearMap.finrank_range_of_inj hInj
    _ = Nat.choose (Fintype.card E) ell -
        Nat.choose (Fintype.card E) (ell - 1) :=
        finrank_harmonicSubmodule_of_lowerShadowSliceLinear_surjective
          (E := E) hEll hSurj

theorem finrank_harmonicSubmodule_of_pred_lt_complement {ell : Nat}
    (hEll : 0 < ell)
    (hPredComp : ell - 1 < Fintype.card E - (ell - 1)) :
    Module.finrank Rat (harmonicSubmodule E ell) =
      Nat.choose (Fintype.card E) ell -
        Nat.choose (Fintype.card E) (ell - 1) :=
  finrank_harmonicSubmodule_of_lowerShadowSliceLinear_surjective
    (E := E) (ell := ell) hEll
    (lowerShadowSliceLinear_surjective_of_pred_lt_complement
      (E := E) (ell := ell) hEll hPredComp)

theorem finrank_liftedHarmonicSubmodule_of_pred_lt_complement
    {ell a : Nat}
    (hEll : 0 < ell)
    (hPredComp : ell - 1 < Fintype.card E - (ell - 1))
    (hEllA : ell ≤ a) (hACard : a ≤ Fintype.card E)
    (hEllComp : ell ≤ Fintype.card E - a) :
    Module.finrank Rat (liftedHarmonicSubmodule E ell a) =
      Nat.choose (Fintype.card E) ell -
        Nat.choose (Fintype.card E) (ell - 1) :=
  finrank_liftedHarmonicSubmodule_of_lowerShadowSliceLinear_surjective
    (E := E) (ell := ell) (a := a) hEll
    (lowerShadowSliceLinear_surjective_of_pred_lt_complement
      (E := E) (ell := ell) hEll hPredComp)
    hEllA hACard hEllComp

theorem finrank_liftedHarmonicSubmodule_of_pos_supported
    {ell a : Nat}
    (hEll : 0 < ell)
    (hEllA : ell ≤ a) (hACard : a ≤ Fintype.card E)
    (hEllComp : ell ≤ Fintype.card E - a) :
    Module.finrank Rat (liftedHarmonicSubmodule E ell a) =
      Nat.choose (Fintype.card E) ell -
        Nat.choose (Fintype.card E) (ell - 1) := by
  have hPredComp : ell - 1 < Fintype.card E - (ell - 1) := by
    omega
  exact
    finrank_liftedHarmonicSubmodule_of_pred_lt_complement
      (E := E) (ell := ell) (a := a)
      hEll hPredComp hEllA hACard hEllComp

theorem choose_telescoping_lower_half {n k : Nat}
    (hk : k ≤ n - k) :
    1 + (∑ i ∈ Finset.range k,
        (Nat.choose n (i + 1) - Nat.choose n i)) =
      Nat.choose n k := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hkprev : k ≤ n - k := by
        omega
      have hmono : Nat.choose n k ≤ Nat.choose n (k + 1) := by
        exact Nat.choose_le_succ_of_lt_half_left (by omega)
      have ih' := ih hkprev
      calc
        1 + (∑ i ∈ Finset.range k,
              (Nat.choose n (i + 1) - Nat.choose n i) +
              (Nat.choose n (k + 1) - Nat.choose n k))
            =
          (1 + ∑ i ∈ Finset.range k,
              (Nat.choose n (i + 1) - Nat.choose n i)) +
            (Nat.choose n (k + 1) - Nat.choose n k) := by
            omega
        _ = Nat.choose n k +
              (Nat.choose n (k + 1) - Nat.choose n k) := by
            rw [ih']
        _ = Nat.choose n (k + 1) :=
            Nat.add_sub_cancel' hmono

/-- If the target slice is smaller than the harmonic degree, the lifted
harmonic subspace is zero. -/
theorem liftedHarmonicSubmodule_eq_bot_of_level_lt_degree {ell a : Nat}
    (hLt : a < ell) :
    liftedHarmonicSubmodule E ell a = ⊥ := by
  apply Submodule.ext
  intro g
  constructor
  · intro hg
    rw [mem_liftedHarmonicSubmodule] at hg
    rcases hg with ⟨h, _hh, hLift⟩
    rw [liftToSliceLinear_eq_zero_of_lt (E := E) (ell := ell) (a := a) hLt]
      at hLift
    simpa using hLift.symm
  · intro hg
    rw [hg]
    exact Submodule.zero_mem (liftedHarmonicSubmodule E ell a)

theorem liftedHarmonicSubmodule_eq_bot_of_not_degree_le_level {ell a : Nat}
    (hNot : ¬ ell ≤ a) :
    liftedHarmonicSubmodule E ell a = ⊥ :=
  liftedHarmonicSubmodule_eq_bot_of_level_lt_degree
    (E := E) (ell := ell) (a := a) (Nat.lt_of_not_ge hNot)

omit [DecidableEq E] in
theorem slice_function_eq_zero_of_card_lt {a : Nat}
    (hCard : Fintype.card E < a) (g : Slice E a → Rat) :
    g = 0 := by
  funext A
  have hAcardLe : A.1.card ≤ Fintype.card E := by
    simpa [Finset.card_univ] using Finset.card_le_univ A.1
  have hFalse : False := by
    omega
  exact False.elim hFalse

theorem liftedHarmonicSubmodule_eq_bot_of_card_lt_level {ell a : Nat}
    (hCard : Fintype.card E < a) :
    liftedHarmonicSubmodule E ell a = ⊥ := by
  apply Submodule.ext
  intro g
  constructor
  · intro _hg
    have hzero : g = 0 :=
      slice_function_eq_zero_of_card_lt (E := E) hCard g
    simp [hzero]
  · intro hg
    have hzero : g = 0 := by
      simpa using hg
    rw [hzero]
    exact Submodule.zero_mem (liftedHarmonicSubmodule E ell a)

theorem liftToSliceLinear_eq_zero_of_complement_lt_degree {ell a : Nat}
    {h : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h)
    (hComp : Fintype.card E - a < ell) :
    liftToSliceLinear (E := E) ell a h = 0 := by
  classical
  funext A
  have hComplCard : A.1ᶜ.card = Fintype.card E - a := by
    rw [Finset.card_compl, A.2]
  have hComplZero : lift ell h A.1ᶜ = 0 := by
    exact lift_eq_zero_of_card_lt (E := E) h (by
      rw [hComplCard]
      exact hComp)
  have hSignedZero : (-1 : Rat) ^ ell * lift ell h A.1 = 0 := by
    rw [← lift_compl_eq_sign_lift_of_lowerShadowZero
      (E := E) (ell := ell) (h := h) hh A.1]
    exact hComplZero
  have hSignNe : (-1 : Rat) ^ ell ≠ 0 := by
    exact pow_ne_zero ell (by norm_num)
  have hLiftZero : lift ell h A.1 = 0 :=
    (mul_eq_zero.mp hSignedZero).resolve_left hSignNe
  simpa [liftToSliceLinear_apply] using hLiftZero

theorem liftedHarmonicSubmodule_eq_bot_of_complement_lt_degree {ell a : Nat}
    (hComp : Fintype.card E - a < ell) :
    liftedHarmonicSubmodule E ell a = ⊥ := by
  apply Submodule.ext
  intro g
  constructor
  · intro hg
    rw [mem_liftedHarmonicSubmodule] at hg
    rcases hg with ⟨h, hh, hLift⟩
    have hh0 : LowerShadowZero (E := E) ell h :=
      (mem_harmonicSubmodule (E := E)).mp hh
    rw [liftToSliceLinear_eq_zero_of_complement_lt_degree
      (E := E) (ell := ell) (a := a) (h := h) hh0 hComp] at hLift
    simpa using hLift.symm
  · intro hg
    have hzero : g = 0 := by
      simpa using hg
    rw [hzero]
    exact Submodule.zero_mem (liftedHarmonicSubmodule E ell a)

theorem degree_le_level_of_mem_liftedHarmonicSubmodule_ne_zero {ell a : Nat}
    {g : Slice E a → Rat}
    (hg : g ∈ liftedHarmonicSubmodule E ell a)
    (hne : g ≠ 0) :
    ell ≤ a := by
  by_contra hNot
  have hgBot : g ∈ (⊥ : Submodule Rat (Slice E a → Rat)) := by
    rw [← liftedHarmonicSubmodule_eq_bot_of_not_degree_le_level
      (E := E) (ell := ell) (a := a) hNot]
    exact hg
  exact hne (by simpa using hgBot)

theorem degree_le_complement_of_mem_liftedHarmonicSubmodule_ne_zero {ell a : Nat}
    {g : Slice E a → Rat}
    (hg : g ∈ liftedHarmonicSubmodule E ell a)
    (hne : g ≠ 0) :
    ell ≤ Fintype.card E - a := by
  by_contra hNot
  have hgBot : g ∈ (⊥ : Submodule Rat (Slice E a → Rat)) := by
    rw [← liftedHarmonicSubmodule_eq_bot_of_complement_lt_degree
      (E := E) (ell := ell) (a := a) (Nat.lt_of_not_ge hNot)]
    exact hg
  exact hne (by simpa using hgBot)

theorem liftedHarmonicSubmodule_degreeBlocks_orthogonal
    {ell m k : Nat} (hne : ell ≠ m)
    (f : Slice E k → Rat) (hf : f ∈ liftedHarmonicSubmodule E ell k)
    (g : Slice E k → Rat) (hg : g ∈ liftedHarmonicSubmodule E m k) :
    finiteInner f g = 0 := by
  classical
  by_cases hf0 : f = 0
  · simp [hf0, finiteInner]
  by_cases hg0 : g = 0
  · simp [hg0, finiteInner]
  have hEllK : ell ≤ k :=
    degree_le_level_of_mem_liftedHarmonicSubmodule_ne_zero
      (E := E) hf hf0
  have hMK : m ≤ k :=
    degree_le_level_of_mem_liftedHarmonicSubmodule_ne_zero
      (E := E) hg hg0
  have hEllComp : ell ≤ Fintype.card E - k :=
    degree_le_complement_of_mem_liftedHarmonicSubmodule_ne_zero
      (E := E) hf hf0
  have hMComp : m ≤ Fintype.card E - k :=
    degree_le_complement_of_mem_liftedHarmonicSubmodule_ne_zero
      (E := E) hg hg0
  have hkCard : k ≤ Fintype.card E := by
    by_contra hNot
    have hCardLt : Fintype.card E < k := Nat.lt_of_not_ge hNot
    exact hf0 (slice_function_eq_zero_of_card_lt (E := E) hCardLt f)
  have hk0 : 0 < k := by
    by_contra hNot
    have hkEq : k = 0 := Nat.eq_zero_of_not_pos hNot
    have hEll0 : ell = 0 := by omega
    have hM0 : m = 0 := by omega
    exact hne (by omega)
  have hkLt : k < Fintype.card E := by
    by_contra hNot
    have hkEq : k = Fintype.card E :=
      le_antisymm hkCard (Nat.le_of_not_gt hNot)
    have hEll0 : ell = 0 := by omega
    have hM0 : m = 0 := by omega
    exact hne (by omega)
  let lamEll : Rat := johnsonMovingHarmonicEigenvalue (Fintype.card E) k ell
  let lamM : Rat := johnsonMovingHarmonicEigenvalue (Fintype.card E) k m
  have hLamNe : lamEll ≠ lamM :=
    johnsonMovingHarmonicEigenvalue_ne_of_degree_ne_of_supported
      (n := Fintype.card E) (k := k) (r := ell) (s := m)
      hk0 hkLt hEllK hEllComp hMK hMComp hne
  rw [mem_liftedHarmonicSubmodule] at hf hg
  rcases hf with ⟨h, hhSub, hLift⟩
  rcases hg with ⟨q, hqSub, qLift⟩
  have hh : LowerShadowZero (E := E) ell h :=
    (mem_harmonicSubmodule (E := E)).mp hhSub
  have hq : LowerShadowZero (E := E) m q :=
    (mem_harmonicSubmodule (E := E)).mp hqSub
  let T := sliceCrossingOrderedDistinctSwapOperator (E := E) k
  have hTf : T f = fun L => lamEll * f L := by
    rw [← hLift]
    funext L
    exact
      sliceCrossingOrderedDistinctSwapOperator_liftToSliceLinear_apply
        (E := E) (ell := ell) (k := k) hk0 hkLt
        hEllK hEllComp (h := h) hh L
  have hTg : T g = fun L => lamM * g L := by
    rw [← qLift]
    funext L
    exact
      sliceCrossingOrderedDistinctSwapOperator_liftToSliceLinear_apply
        (E := E) (ell := m) (k := k) hk0 hkLt
        hMK hMComp (h := q) hq L
  have hSelf :=
    sliceCrossingOrderedDistinctSwapOperator_selfAdjoint
      (E := E) k f g
  change finiteInner f (T g) = finiteInner (T f) g at hSelf
  rw [hTg, hTf] at hSelf
  change finiteInner f (lamM • g) = finiteInner (lamEll • f) g at hSelf
  rw [finiteInner_smul_right, finiteInner_smul_left] at hSelf
  have hCoeff :
      (lamM - lamEll) * finiteInner f g = 0 := by
    calc
      (lamM - lamEll) * finiteInner f g =
          lamM * finiteInner f g - lamEll * finiteInner f g := by
            ring
      _ = 0 := by
            rw [hSelf]
            ring
  have hCoeffNe : lamM - lamEll ≠ 0 := by
    intro hzero
    apply hLamNe
    exact (sub_eq_zero.mp hzero).symm
  exact (mul_eq_zero.mp hCoeff).resolve_left hCoeffNe

/-- Orthogonal basis of one lifted Johnson harmonic block, chosen by the
finite-dimensional rational inner product on the ambient slice. -/
noncomputable def liftedHarmonicSubmoduleOrthogonalBasis (ell a : Nat) :
    Module.Basis
      (Fin (Module.finrank Rat (liftedHarmonicSubmodule E ell a))) Rat
      (liftedHarmonicSubmodule E ell a) :=
  finiteInnerSubmoduleOrthogonalBasis
    (Ω := Slice E a) (liftedHarmonicSubmodule E ell a)

theorem liftedHarmonicSubmoduleOrthogonalBasis_mem {ell a : Nat}
    (i : Fin (Module.finrank Rat (liftedHarmonicSubmodule E ell a))) :
    (((liftedHarmonicSubmoduleOrthogonalBasis (E := E) ell a i :
      liftedHarmonicSubmodule E ell a) : Slice E a → Rat)) ∈
      liftedHarmonicSubmodule E ell a :=
  (liftedHarmonicSubmoduleOrthogonalBasis (E := E) ell a i).2

theorem liftedHarmonicSubmoduleOrthogonalBasis_ne_zero {ell a : Nat}
    (i : Fin (Module.finrank Rat (liftedHarmonicSubmodule E ell a))) :
    (((liftedHarmonicSubmoduleOrthogonalBasis (E := E) ell a i :
      liftedHarmonicSubmodule E ell a) : Slice E a → Rat)) ≠ 0 :=
  finiteInnerSubmoduleOrthogonalBasis_ne_zero
    (Ω := Slice E a) (liftedHarmonicSubmodule E ell a) i

theorem liftedHarmonicSubmoduleOrthogonalBasis_orthogonal {ell a : Nat}
    {i j : Fin (Module.finrank Rat (liftedHarmonicSubmodule E ell a))}
    (hij : i ≠ j) :
    finiteInner
        (((liftedHarmonicSubmoduleOrthogonalBasis (E := E) ell a i :
          liftedHarmonicSubmodule E ell a) : Slice E a → Rat))
        (((liftedHarmonicSubmoduleOrthogonalBasis (E := E) ell a j :
          liftedHarmonicSubmodule E ell a) : Slice E a → Rat)) =
      0 :=
  finiteInnerSubmoduleOrthogonalBasis_orthogonal
    (Ω := Slice E a) (liftedHarmonicSubmodule E ell a) hij

theorem liftedHarmonicSubmoduleOrthogonalBasis_span {ell a : Nat} :
    Submodule.span Rat
        (Set.range
          (fun i : Fin (Module.finrank Rat (liftedHarmonicSubmodule E ell a)) =>
            ((liftedHarmonicSubmoduleOrthogonalBasis (E := E) ell a i :
              liftedHarmonicSubmodule E ell a) : Slice E a → Rat))) =
      liftedHarmonicSubmodule E ell a :=
  finiteInnerSubmoduleOrthogonalBasis_span
    (Ω := Slice E a) (liftedHarmonicSubmodule E ell a)

theorem degree_le_level_of_liftedHarmonicSubmoduleOrthogonalBasis
    {ell a : Nat}
    (i : Fin (Module.finrank Rat (liftedHarmonicSubmodule E ell a))) :
    ell ≤ a :=
  degree_le_level_of_mem_liftedHarmonicSubmodule_ne_zero
    (E := E)
    (liftedHarmonicSubmoduleOrthogonalBasis_mem (E := E) i)
    (liftedHarmonicSubmoduleOrthogonalBasis_ne_zero (E := E) i)

theorem degree_le_complement_of_liftedHarmonicSubmoduleOrthogonalBasis
    {ell a : Nat}
    (i : Fin (Module.finrank Rat (liftedHarmonicSubmodule E ell a))) :
    ell ≤ Fintype.card E - a :=
  degree_le_complement_of_mem_liftedHarmonicSubmodule_ne_zero
    (E := E)
    (liftedHarmonicSubmoduleOrthogonalBasis_mem (E := E) i)
    (liftedHarmonicSubmoduleOrthogonalBasis_ne_zero (E := E) i)

theorem liftedHarmonicSubmodule_zero_constant {a : Nat}
    {g : Slice E a → Rat}
    (hg : g ∈ liftedHarmonicSubmodule E 0 a) :
    ∀ A B : Slice E a, g A = g B := by
  rw [mem_liftedHarmonicSubmodule] at hg
  rcases hg with ⟨h, _hh, hLift⟩
  intro A B
  have hA := congrFun hLift A
  have hB := congrFun hLift B
  rw [← hA, ← hB]
  exact lift_zero_congr (E := E) h A.1 B.1

/-- Conversely, every constant function on a slice is a degree-zero lifted
harmonic.  This is the boundary case of the Johnson decomposition where the
degree-zero block is the constant direction. -/
theorem constant_mem_liftedHarmonicSubmodule_zero {a : Nat}
    {g : Slice E a → Rat}
    (hg : ∀ A B : Slice E a, g A = g B) :
    g ∈ liftedHarmonicSubmodule E 0 a := by
  classical
  let L0 : Slice E 0 := ⟨∅, by simp⟩
  let c : Rat :=
    if hne : Nonempty (Slice E a) then g (Classical.choice hne) else 0
  let h : Slice E 0 → Rat := fun _ => c
  rw [mem_liftedHarmonicSubmodule]
  refine ⟨h, lowerShadowZero_zero (E := E) h, ?_⟩
  ext A
  rw [liftToSliceLinear_apply, lift_zero_eq (E := E) h A.1 L0]
  dsimp [h, c]
  by_cases hne : Nonempty (Slice E a)
  · simp [hne, hg (Classical.choice hne) A]
  · exact (hne ⟨A⟩).elim

theorem mem_liftedHarmonicSubmodule_zero_iff_constant {a : Nat}
    {g : Slice E a → Rat} :
    g ∈ liftedHarmonicSubmodule E 0 a ↔
      ∀ A B : Slice E a, g A = g B :=
  ⟨liftedHarmonicSubmodule_zero_constant (E := E),
    constant_mem_liftedHarmonicSubmodule_zero (E := E)⟩

/-- The degree-zero lifted Johnson harmonic subspace is exactly the constant
functions on the slice. -/
theorem liftedHarmonicSubmodule_zero_eq_constantFunctionSubmodule {a : Nat} :
    liftedHarmonicSubmodule E 0 a =
      constantFunctionSubmodule (Slice E a) := by
  apply Submodule.ext
  intro g
  exact mem_liftedHarmonicSubmodule_zero_iff_constant (E := E) (a := a)

theorem finrank_liftedHarmonicSubmodule_zero_of_level_le_card {a : Nat}
    (ha : a ≤ Fintype.card E) :
    Module.finrank Rat (liftedHarmonicSubmodule E 0 a) = 1 := by
  classical
  letI : Nonempty (Slice E a) :=
    nonempty_slice_of_le_card (E := E) (k := a) ha
  rw [liftedHarmonicSubmodule_zero_eq_constantFunctionSubmodule (E := E)]
  exact finrank_constantFunctionSubmodule (Ω := Slice E a)

theorem finrank_liftedHarmonicSubmodule_of_card_lt_level
    {ell a : Nat} (hCard : Fintype.card E < a) :
    Module.finrank Rat (liftedHarmonicSubmodule E ell a) = 0 := by
  rw [liftedHarmonicSubmodule_eq_bot_of_card_lt_level
    (E := E) (ell := ell) (a := a) hCard]
  exact finrank_bot Rat (Slice E a → Rat)

theorem finrank_liftedHarmonicSubmodule_of_level_lt_degree
    {ell a : Nat} (hLt : a < ell) :
    Module.finrank Rat (liftedHarmonicSubmodule E ell a) = 0 := by
  rw [liftedHarmonicSubmodule_eq_bot_of_level_lt_degree
    (E := E) (ell := ell) (a := a) hLt]
  exact finrank_bot Rat (Slice E a → Rat)

theorem finrank_liftedHarmonicSubmodule_of_complement_lt_degree
    {ell a : Nat} (hComp : Fintype.card E - a < ell) :
    Module.finrank Rat (liftedHarmonicSubmodule E ell a) = 0 := by
  rw [liftedHarmonicSubmodule_eq_bot_of_complement_lt_degree
    (E := E) (ell := ell) (a := a) hComp]
  exact finrank_bot Rat (Slice E a → Rat)

/-- Explicit dimension of the degree-`ell` lifted Johnson harmonic block on the
`k`-slice of an `n`-point ground set.  The definition is phrased without a
`Fintype` instance so it can be used as a class-independent index type in the
projection-resolution data structures. -/
def johnsonLiftedHarmonicBlockDim (n k ell : Nat) : Nat :=
  if k ≤ n ∧ ell ≤ k ∧ ell ≤ n - k then
    if ell = 0 then 1
    else Nat.choose n ell - Nat.choose n (ell - 1)
  else 0

theorem finrank_liftedHarmonicSubmodule_eq_johnsonLiftedHarmonicBlockDim
    {ell a : Nat} :
    Module.finrank Rat (liftedHarmonicSubmodule E ell a) =
      johnsonLiftedHarmonicBlockDim (Fintype.card E) a ell := by
  classical
  unfold johnsonLiftedHarmonicBlockDim
  by_cases hSupp : a ≤ Fintype.card E ∧ ell ≤ a ∧ ell ≤ Fintype.card E - a
  · rw [if_pos hSupp]
    by_cases hZero : ell = 0
    · subst ell
      rw [if_pos rfl]
      exact finrank_liftedHarmonicSubmodule_zero_of_level_le_card
        (E := E) (a := a) hSupp.1
    · rw [if_neg hZero]
      exact
        finrank_liftedHarmonicSubmodule_of_pos_supported
          (E := E) (ell := ell) (a := a)
          (Nat.pos_of_ne_zero hZero) hSupp.2.1 hSupp.1 hSupp.2.2
  · rw [if_neg hSupp]
    by_cases hACard : a ≤ Fintype.card E
    · by_cases hEllA : ell ≤ a
      · have hCompNot : ¬ ell ≤ Fintype.card E - a := by
          intro hEllComp
          exact hSupp ⟨hACard, hEllA, hEllComp⟩
        exact finrank_liftedHarmonicSubmodule_of_complement_lt_degree
          (E := E) (ell := ell) (a := a)
          (Nat.lt_of_not_ge hCompNot)
      · exact finrank_liftedHarmonicSubmodule_of_level_lt_degree
          (E := E) (ell := ell) (a := a)
          (Nat.lt_of_not_ge hEllA)
    · exact finrank_liftedHarmonicSubmodule_of_card_lt_level
        (E := E) (ell := ell) (a := a)
        (Nat.lt_of_not_ge hACard)

/-- Class-independent labels for the canonical orthogonal basis of one lifted
Johnson degree block. -/
abbrev canonicalLiftedHarmonicBlockBasisIndex
    (F : Type*) (k ell : Nat) : Type :=
  Fin (johnsonLiftedHarmonicBlockDim (Nat.card F) k ell)

theorem johnsonLiftedHarmonicBlockDim_natCard_eq_finrank
    (F : Type*) [Fintype F] [DecidableEq F] (k ell : Nat) :
    johnsonLiftedHarmonicBlockDim (Nat.card F) k ell =
      Module.finrank Rat (liftedHarmonicSubmodule F ell k) := by
  rw [Nat.card_eq_fintype_card]
  exact
    (finrank_liftedHarmonicSubmodule_eq_johnsonLiftedHarmonicBlockDim
      (E := F) (ell := ell) (a := k)).symm

theorem johnsonLiftedHarmonicBlockDim_natCard_self_eq_finrank_harmonicSubmodule
    (F : Type*) [Fintype F] [DecidableEq F] {ell : Nat}
    (hSupp : ell ≤ Fintype.card F - ell) :
    johnsonLiftedHarmonicBlockDim (Nat.card F) ell ell =
      Module.finrank Rat (harmonicSubmodule F ell) := by
  classical
  let L : harmonicSubmodule F ell →ₗ[Rat] (Slice F ell → Rat) :=
    (liftToSliceLinear (E := F) ell ell).comp
      (Submodule.subtype (harmonicSubmodule F ell))
  have hRange :
      LinearMap.range L = liftedHarmonicSubmodule F ell ell :=
    range_liftToSliceLinear_restrict_harmonicSubmodule_eq_liftedHarmonicSubmodule
      (E := F) (ell := ell) (a := ell)
  have hInj : Function.Injective L :=
    liftToSliceLinear_restrict_harmonicSubmodule_injective_of_supported
      (E := F) (ell := ell) (a := ell)
      (by omega) (by omega) hSupp
  calc
    johnsonLiftedHarmonicBlockDim (Nat.card F) ell ell
        = Module.finrank Rat (liftedHarmonicSubmodule F ell ell) :=
          johnsonLiftedHarmonicBlockDim_natCard_eq_finrank F ell ell
    _ = Module.finrank Rat (LinearMap.range L) := by rw [hRange]
    _ = Module.finrank Rat (harmonicSubmodule F ell) :=
          LinearMap.finrank_range_of_inj hInj

noncomputable def canonicalLiftedHarmonicBlockBasisVec
    (F : Type*) [Fintype F] [DecidableEq F] (k ell : Nat)
    (i : canonicalLiftedHarmonicBlockBasisIndex F k ell) :
    Slice F k → Rat :=
  let j : Fin (Module.finrank Rat (liftedHarmonicSubmodule F ell k)) :=
    Fin.cast (johnsonLiftedHarmonicBlockDim_natCard_eq_finrank F k ell) i
  ((liftedHarmonicSubmoduleOrthogonalBasis (E := F) ell k j :
    liftedHarmonicSubmodule F ell k) : Slice F k → Rat)

theorem canonicalLiftedHarmonicBlockBasisVec_mem
    (F : Type*) [Fintype F] [DecidableEq F] (k ell : Nat)
    (i : canonicalLiftedHarmonicBlockBasisIndex F k ell) :
    canonicalLiftedHarmonicBlockBasisVec F k ell i ∈
      liftedHarmonicSubmodule F ell k := by
  classical
  simp [canonicalLiftedHarmonicBlockBasisVec]

theorem canonicalLiftedHarmonicBlockBasisVec_ne_zero
    (F : Type*) [Fintype F] [DecidableEq F] (k ell : Nat)
    (i : canonicalLiftedHarmonicBlockBasisIndex F k ell) :
    canonicalLiftedHarmonicBlockBasisVec F k ell i ≠ 0 := by
  classical
  simpa [canonicalLiftedHarmonicBlockBasisVec] using
    liftedHarmonicSubmoduleOrthogonalBasis_ne_zero
      (E := F)
      (ell := ell) (a := k)
      (Fin.cast (johnsonLiftedHarmonicBlockDim_natCard_eq_finrank F k ell) i)

theorem canonicalLiftedHarmonicBlockBasisVec_orthogonal
    (F : Type*) [Fintype F] [DecidableEq F] (k ell : Nat)
    {i j : canonicalLiftedHarmonicBlockBasisIndex F k ell}
    (hij : i ≠ j) :
    finiteInner
        (canonicalLiftedHarmonicBlockBasisVec F k ell i)
        (canonicalLiftedHarmonicBlockBasisVec F k ell j) = 0 := by
  classical
  let hDim := johnsonLiftedHarmonicBlockDim_natCard_eq_finrank F k ell
  have hcast :
      Fin.cast hDim i ≠ Fin.cast hDim j := by
    intro h
    apply hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  simpa [canonicalLiftedHarmonicBlockBasisVec] using
    liftedHarmonicSubmoduleOrthogonalBasis_orthogonal
      (E := F) (ell := ell) (a := k) hcast

theorem canonicalLiftedHarmonicBlockBasisVec_span
    (F : Type*) [Fintype F] [DecidableEq F] (k ell : Nat) :
    Submodule.span Rat
        (Set.range (canonicalLiftedHarmonicBlockBasisVec F k ell)) =
      liftedHarmonicSubmodule F ell k := by
  classical
  let hDim := johnsonLiftedHarmonicBlockDim_natCard_eq_finrank F k ell
  have hRange :
      Set.range (canonicalLiftedHarmonicBlockBasisVec F k ell) =
        Set.range
          (fun j : Fin (Module.finrank Rat (liftedHarmonicSubmodule F ell k)) =>
            ((liftedHarmonicSubmoduleOrthogonalBasis (E := F) ell k j :
              liftedHarmonicSubmodule F ell k) : Slice F k → Rat)) := by
    ext v
    constructor
    · intro hv
      rcases hv with ⟨i, rfl⟩
      exact ⟨Fin.cast hDim i, by
        simp [canonicalLiftedHarmonicBlockBasisVec]⟩
    · intro hv
      rcases hv with ⟨j, rfl⟩
      refine ⟨Fin.cast hDim.symm j, ?_⟩
      simp [canonicalLiftedHarmonicBlockBasisVec]
  rw [hRange]
  exact liftedHarmonicSubmoduleOrthogonalBasis_span (E := F)
    (ell := ell) (a := k)

theorem liftedHarmonicSubmodule_degreeBlocks_prefix_finrank_sum
    {a k : Nat}
    (hACard : a ≤ Fintype.card E)
    (hkA : k ≤ a) (hkComp : k ≤ Fintype.card E - a) :
    (∑ ell : Fin (k + 1),
      Module.finrank Rat (liftedHarmonicSubmodule E ell.1 a)) =
        Nat.choose (Fintype.card E) k := by
  classical
  have hZero :
      Module.finrank Rat (liftedHarmonicSubmodule E 0 a) = 1 :=
    finrank_liftedHarmonicSubmodule_zero_of_level_le_card
      (E := E) (a := a) hACard
  have hPos :
      (∑ i ∈ Finset.range k,
        Module.finrank Rat (liftedHarmonicSubmodule E (i + 1) a)) =
        ∑ i ∈ Finset.range k,
          (Nat.choose (Fintype.card E) (i + 1) -
            Nat.choose (Fintype.card E) i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiLt : i < k := Finset.mem_range.mp hi
    have hSuccK : i + 1 ≤ k := Nat.succ_le_of_lt hiLt
    have hSuccA : i + 1 ≤ a := hSuccK.trans hkA
    have hSuccComp : i + 1 ≤ Fintype.card E - a := hSuccK.trans hkComp
    simpa using
      finrank_liftedHarmonicSubmodule_of_pos_supported
        (E := E) (ell := i + 1) (a := a)
        (Nat.succ_pos i) hSuccA hACard hSuccComp
  have hkHalf : k ≤ Fintype.card E - k := by
    omega
  calc
    (∑ ell : Fin (k + 1),
        Module.finrank Rat (liftedHarmonicSubmodule E ell.1 a))
        =
      ∑ ell ∈ Finset.range (k + 1),
        Module.finrank Rat (liftedHarmonicSubmodule E ell a) := by
        exact
          Fin.sum_univ_eq_sum_range
            (fun ell : Nat =>
              Module.finrank Rat (liftedHarmonicSubmodule E ell a))
            (k + 1)
    _ =
      (∑ i ∈ Finset.range k,
        Module.finrank Rat (liftedHarmonicSubmodule E (i + 1) a)) +
        Module.finrank Rat (liftedHarmonicSubmodule E 0 a) := by
        exact
          Finset.sum_range_succ'
            (fun ell : Nat =>
              Module.finrank Rat (liftedHarmonicSubmodule E ell a)) k
    _ =
      (∑ i ∈ Finset.range k,
          (Nat.choose (Fintype.card E) (i + 1) -
            Nat.choose (Fintype.card E) i)) + 1 := by
        rw [hPos, hZero]
    _ =
      1 + (∑ i ∈ Finset.range k,
          (Nat.choose (Fintype.card E) (i + 1) -
            Nat.choose (Fintype.card E) i)) := by
        omega
    _ = Nat.choose (Fintype.card E) k :=
        choose_telescoping_lower_half (n := Fintype.card E) hkHalf

theorem liftedHarmonicSubmodule_degreeBlocks_finrank_sum_of_level_le_complement
    {a : Nat}
    (hACard : a ≤ Fintype.card E)
    (hAComp : a ≤ Fintype.card E - a) :
    (∑ ell : Fin (a + 1),
      Module.finrank Rat (liftedHarmonicSubmodule E ell.1 a)) =
        Module.finrank Rat (Slice E a → Rat) := by
  classical
  have hZero :
      Module.finrank Rat (liftedHarmonicSubmodule E 0 a) = 1 :=
    finrank_liftedHarmonicSubmodule_zero_of_level_le_card
      (E := E) (a := a) hACard
  have hPos :
      (∑ i ∈ Finset.range a,
        Module.finrank Rat (liftedHarmonicSubmodule E (i + 1) a)) =
        ∑ i ∈ Finset.range a,
          (Nat.choose (Fintype.card E) (i + 1) -
            Nat.choose (Fintype.card E) i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiLt : i < a := Finset.mem_range.mp hi
    have hSuccA : i + 1 ≤ a := Nat.succ_le_of_lt hiLt
    have hSuccComp : i + 1 ≤ Fintype.card E - a :=
      hSuccA.trans hAComp
    simpa using
      finrank_liftedHarmonicSubmodule_of_pos_supported
        (E := E) (ell := i + 1) (a := a)
        (Nat.succ_pos i) hSuccA hACard hSuccComp
  calc
    (∑ ell : Fin (a + 1),
        Module.finrank Rat (liftedHarmonicSubmodule E ell.1 a))
        =
      ∑ ell ∈ Finset.range (a + 1),
        Module.finrank Rat (liftedHarmonicSubmodule E ell a) := by
        exact
          Fin.sum_univ_eq_sum_range
            (fun ell : Nat =>
              Module.finrank Rat (liftedHarmonicSubmodule E ell a))
            (a + 1)
    _ =
      (∑ i ∈ Finset.range a,
        Module.finrank Rat (liftedHarmonicSubmodule E (i + 1) a)) +
        Module.finrank Rat (liftedHarmonicSubmodule E 0 a) := by
        exact
          Finset.sum_range_succ'
            (fun ell : Nat =>
              Module.finrank Rat (liftedHarmonicSubmodule E ell a)) a
    _ =
      (∑ i ∈ Finset.range a,
          (Nat.choose (Fintype.card E) (i + 1) -
            Nat.choose (Fintype.card E) i)) + 1 := by
        rw [hPos, hZero]
    _ =
      1 + (∑ i ∈ Finset.range a,
          (Nat.choose (Fintype.card E) (i + 1) -
            Nat.choose (Fintype.card E) i)) := by
        omega
    _ = Nat.choose (Fintype.card E) a :=
        choose_telescoping_lower_half (n := Fintype.card E) hAComp
    _ = Module.finrank Rat (Slice E a → Rat) := by
        rw [finrank_slice_functions (E := E) a]

theorem liftedHarmonicSubmodule_degreeBlocks_finrank_sum_of_complement_lt_level
    {a : Nat}
    (hACard : a ≤ Fintype.card E)
    (hCompLt : Fintype.card E - a < a) :
    (∑ ell : Fin (a + 1),
      Module.finrank Rat (liftedHarmonicSubmodule E ell.1 a)) =
        Module.finrank Rat (Slice E a → Rat) := by
  classical
  let r := Fintype.card E - a
  let f : Nat → Nat :=
    fun ell => Module.finrank Rat (liftedHarmonicSubmodule E ell a)
  have hrA : r ≤ a := Nat.le_of_lt hCompLt
  have hPrefix :
      (∑ ell : Fin (r + 1), f ell.1) =
        Nat.choose (Fintype.card E) r := by
    simpa [f, r] using
      liftedHarmonicSubmodule_degreeBlocks_prefix_finrank_sum
        (E := E) (a := a) (k := r) hACard hrA (by simp [r])
  have hTail :
      (∑ x ∈ Finset.range (a - r), f (r + 1 + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _hx
    have hComp : Fintype.card E - a < r + 1 + x := by
      dsimp [r]
      omega
    exact
      finrank_liftedHarmonicSubmodule_of_complement_lt_degree
        (E := E) (ell := r + 1 + x) (a := a) hComp
  have hAdd : r + 1 + (a - r) = a + 1 := by
    omega
  calc
    (∑ ell : Fin (a + 1),
        Module.finrank Rat (liftedHarmonicSubmodule E ell.1 a))
        =
      ∑ ell ∈ Finset.range (a + 1), f ell := by
        simpa [f] using
          Fin.sum_univ_eq_sum_range
            (fun ell : Nat =>
              Module.finrank Rat (liftedHarmonicSubmodule E ell a))
            (a + 1)
    _ =
      ∑ ell ∈ Finset.range (r + 1 + (a - r)), f ell := by
        rw [hAdd]
    _ =
      (∑ ell ∈ Finset.range (r + 1), f ell) +
        ∑ x ∈ Finset.range (a - r), f (r + 1 + x) := by
        exact Finset.sum_range_add f (r + 1) (a - r)
    _ =
      (∑ ell : Fin (r + 1), f ell.1) + 0 := by
        rw [hTail]
        congr 1
        exact
          (Fin.sum_univ_eq_sum_range
            (fun ell : Nat => f ell) (r + 1)).symm
    _ = Nat.choose (Fintype.card E) r := by
        rw [hPrefix, add_zero]
    _ = Nat.choose (Fintype.card E) a := by
        exact Nat.choose_symm hACard
    _ = Module.finrank Rat (Slice E a → Rat) := by
        rw [finrank_slice_functions (E := E) a]

theorem liftedHarmonicSubmodule_degreeBlocks_finrank_sum (a : Nat) :
    (∑ ell : Fin (a + 1),
      Module.finrank Rat (liftedHarmonicSubmodule E ell.1 a)) =
        Module.finrank Rat (Slice E a → Rat) := by
  classical
  by_cases hACard : a ≤ Fintype.card E
  · by_cases hAComp : a ≤ Fintype.card E - a
    · exact
        liftedHarmonicSubmodule_degreeBlocks_finrank_sum_of_level_le_complement
          (E := E) hACard hAComp
    · exact
        liftedHarmonicSubmodule_degreeBlocks_finrank_sum_of_complement_lt_level
          (E := E) hACard (Nat.lt_of_not_ge hAComp)
  · have hCard : Fintype.card E < a := Nat.lt_of_not_ge hACard
    have hLeft :
        (∑ ell : Fin (a + 1),
          Module.finrank Rat (liftedHarmonicSubmodule E ell.1 a)) = 0 := by
      apply Finset.sum_eq_zero
      intro ell _hell
      exact
        finrank_liftedHarmonicSubmodule_of_card_lt_level
          (E := E) (ell := ell.1) (a := a) hCard
    have hRight :
        Module.finrank Rat (Slice E a → Rat) = 0 := by
      rw [finrank_slice_functions (E := E) a]
      exact Nat.choose_eq_zero_of_lt hCard
    rw [hLeft, hRight]

/-- On a subsingleton slice, every `piSingle` vector is constant and therefore
belongs to the degree-zero lifted harmonic subspace. -/
theorem piSingle_mem_liftedHarmonicSubmodule_zero_of_subsingleton {a : Nat}
    [Subsingleton (Slice E a)] (A : Slice E a) :
    piSingleRat (Ω := Slice E a) A ∈ liftedHarmonicSubmodule E 0 a := by
  exact
    constant_mem_liftedHarmonicSubmodule_zero (E := E)
      (a := a) (g := piSingleRat (Ω := Slice E a) A)
      (by
        intro B C
        rw [Subsingleton.elim B A, Subsingleton.elim C A])

omit [DecidableEq E] in
theorem sum_slice_eq_sum_powersetCardSubtype (a : Nat) (F : Slice E a → Rat) :
    (∑ A : Slice E a, F A) =
      ∑ A : {A : Finset E // A ∈
          (Finset.univ : Finset E).powersetCard a},
        F ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ := by
  classical
  let S : Finset (Finset E) := (Finset.univ : Finset E).powersetCard a
  let e : Slice E a ≃ {A : Finset E // A ∈ S} :=
    { toFun := fun A =>
        ⟨A.1, by
          dsimp [S]
          exact Finset.mem_powersetCard.mpr ⟨by simp, A.2⟩⟩
      invFun := fun A =>
        ⟨A.1,
          by
            have hA : A.1 ∈ (Finset.univ : Finset E).powersetCard a := by
              exact A.2
            exact (Finset.mem_powersetCard.mp hA).2⟩
      left_inv := by
        intro A
        rfl
      right_inv := by
        intro A
        rfl }
  calc
    (∑ A : Slice E a, F A)
        =
      ∑ A : {A : Finset E // A ∈ S},
        F ⟨A.1,
          by
            have hA : A.1 ∈ (Finset.univ : Finset E).powersetCard a := by
              exact A.2
            exact (Finset.mem_powersetCard.mp hA).2⟩ := by
        exact Fintype.sum_equiv e F
          (fun A : {A : Finset E // A ∈ S} =>
            F ⟨A.1,
              by
                have hA : A.1 ∈ (Finset.univ : Finset E).powersetCard a := by
                  exact A.2
                exact (Finset.mem_powersetCard.mp hA).2⟩)
          (by intro A; rfl)
    _ =
      ∑ A : {A : Finset E // A ∈
          (Finset.univ : Finset E).powersetCard a},
        F ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ := by
        apply Fintype.sum_congr
        intro A
        rfl

theorem sum_sliceProduct_eq_sum_powersetCardSubtype
    {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (T : Slice P a × Slice Q b → Rat) :
    (∑ z : Slice P a × Slice Q b, T z) =
      ∑ A : {A : Finset P // A ∈
          (Finset.univ : Finset P).powersetCard a},
        ∑ B : {B : Finset Q // B ∈
            (Finset.univ : Finset Q).powersetCard b},
          T
            (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
              ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩) := by
  classical
  rw [Fintype.sum_prod_type]
  rw [sum_slice_eq_sum_powersetCardSubtype
    (E := P) (a := a)
    (F := fun A : Slice P a => ∑ B : Slice Q b, T (A, B))]
  apply Fintype.sum_congr
  intro A
  rw [sum_slice_eq_sum_powersetCardSubtype
    (E := Q) (a := b)
    (F := fun B : Slice Q b =>
      T (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩, B))]

theorem finiteInner_sliceProduct_eq_sum_powersetCardSubtype
    {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (a b : Nat)
    (F H : Slice P a × Slice Q b → Rat) :
    finiteInner F H =
      ∑ A : {A : Finset P // A ∈
          (Finset.univ : Finset P).powersetCard a},
        ∑ B : {B : Finset Q // B ∈
            (Finset.univ : Finset Q).powersetCard b},
          F (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
            ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩) *
          H (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩,
            ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩) := by
  classical
  unfold finiteInner
  rw [Fintype.sum_prod_type]
  rw [sum_slice_eq_sum_powersetCardSubtype
    (E := P) (a := a)
    (F := fun A : Slice P a =>
      ∑ B : Slice Q b, F (A, B) * H (A, B))]
  apply Fintype.sum_congr
  intro A
  rw [sum_slice_eq_sum_powersetCardSubtype
    (E := Q) (a := b)
    (F := fun B : Slice Q b =>
      F (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩, B) *
        H (⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩, B))]

theorem sum_powersetCard_succ_if_superset_eq_sum_compl_powersetCard_one
    {k : Nat} (B : Finset E) (hBcard : B.card = k)
    (F : Finset E → Rat) :
    (∑ A ∈ (Finset.univ : Finset E).powersetCard (k + 1),
        if B ⊆ A then F A else 0) =
      ∑ C ∈ Bᶜ.powersetCard 1, F (B ∪ C) := by
  classical
  let S := ((Finset.univ : Finset E).powersetCard (k + 1)).filter
    (fun A => B ⊆ A)
  have hFilter :
      (∑ A ∈ (Finset.univ : Finset E).powersetCard (k + 1),
          if B ⊆ A then F A else 0) =
        ∑ A ∈ S, F A := by
    rw [← Finset.sum_filter]
  rw [hFilter]
  refine Finset.sum_bij'
    (s := S) (t := Bᶜ.powersetCard 1)
    (f := F) (g := fun C => F (B ∪ C))
    (i := fun A _ => A \ B)
    (j := fun C _ => B ∪ C)
    ?_ ?_ ?_ ?_ ?_
  · intro A hA
    have hAmem := Finset.mem_filter.mp hA
    have hAcard : A.card = k + 1 :=
      (Finset.mem_powersetCard.mp hAmem.1).2
    have hBA : B ⊆ A := hAmem.2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      have hxNotB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      simpa using hxNotB
    · rw [Finset.card_sdiff_of_subset hBA, hAcard, hBcard]
      omega
  · intro C hC
    have hCmem := Finset.mem_powersetCard.mp hC
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        simp
      · have hDisj : Disjoint B C := by
          rw [Finset.disjoint_left]
          intro x hxB hxC
          have hxComp : x ∈ Bᶜ := hCmem.1 hxC
          have hxNotB : x ∉ B := by simpa using hxComp
          exact hxNotB hxB
        rw [Finset.card_union_of_disjoint hDisj, hBcard, hCmem.2]
    · exact Finset.subset_union_left
  · intro A hA
    apply Finset.ext
    intro x
    have hAmem := Finset.mem_filter.mp hA
    have hBA : B ⊆ A := hAmem.2
    by_cases hxB : x ∈ B
    · have hxA : x ∈ A := hBA hxB
      simp [hxB, hxA]
    · simp [hxB]
  · intro C hC
    apply Finset.ext
    intro x
    have hCmem := Finset.mem_powersetCard.mp hC
    constructor
    · intro hx
      have hxUnion : x ∈ B ∪ C := (Finset.mem_sdiff.mp hx).1
      have hxNotB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      rcases Finset.mem_union.mp hxUnion with hxB | hxC
      · exact False.elim (hxNotB hxB)
      · exact hxC
    · intro hxC
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact Finset.mem_union_right B hxC
      · have hxComp : x ∈ Bᶜ := hCmem.1 hxC
        simpa using hxComp
  · intro A hA
    have hEq : B ∪ (A \ B) = A := by
      apply Finset.ext
      intro x
      have hAmem := Finset.mem_filter.mp hA
      have hBA : B ⊆ A := hAmem.2
      by_cases hxB : x ∈ B
      · have hxA : x ∈ A := hBA hxB
        simp [hxB, hxA]
      · simp [hxB]
    simp [hEq]

theorem lowerShadowSliceLinear_liftToSliceLinear_succ_eq_scalar
    {ell k : Nat}
    (hKCardSucc : k + 1 ≤ Fintype.card E)
    (hEllCompSucc : ell ≤ Fintype.card E - (k + 1))
    {h : Slice E ell → Rat} (hh : LowerShadowZero (E := E) ell h) :
    lowerShadowSliceLinear (E := E) (k + 1)
        (liftToSliceLinear (E := E) ell (k + 1) h) =
      ((Fintype.card E - k - ell : Nat) : Rat) •
        ((liftToSliceLinear (E := E) ell (k + 1 - 1)) h) := by
  classical
  funext B
  have hBcard : B.1.card = k := by
    simpa using B.2
  have hCompCard : B.1ᶜ.card = Fintype.card E - k := by
    rw [Finset.card_compl, hBcard]
  have hCompPos : 0 < B.1ᶜ.card := by
    rw [hCompCard]
    omega
  have hEllCompPred : ell ≤ B.1ᶜ.card - 1 := by
    rw [hCompCard]
    omega
  have hLowerAsExtensions :
      lowerShadowSliceLinear (E := E) (k + 1)
          (liftToSliceLinear (E := E) ell (k + 1) h) B =
        ∑ C ∈ B.1ᶜ.powersetCard 1, lift ell h (B.1 ∪ C) := by
    rw [lowerShadowSliceLinear_apply]
    unfold lowerShadowSum
    have hSlice :
        (∑ A : Slice E (k + 1),
            if B.1 ⊆ A.1 then
              liftToSliceLinear (E := E) ell (k + 1) h A
            else 0) =
          ∑ A : {A : Finset E //
              A ∈ (Finset.univ : Finset E).powersetCard (k + 1)},
            if B.1 ⊆ A.1 then lift ell h A.1 else 0 := by
      rw [sum_slice_eq_sum_powersetCardSubtype (E := E) (a := k + 1)]
      apply Fintype.sum_congr
      intro A
      by_cases hSub : B.1 ⊆ A.1 <;> simp [hSub, liftToSliceLinear_apply]
    have hSubtypeToFinset :
        (∑ A : {A : Finset E //
              A ∈ (Finset.univ : Finset E).powersetCard (k + 1)},
            if B.1 ⊆ A.1 then lift ell h A.1 else 0) =
          ∑ A ∈ (Finset.univ : Finset E).powersetCard (k + 1),
            if B.1 ⊆ A then lift ell h A else 0 := by
      let S : Finset (Finset E) :=
        (Finset.univ : Finset E).powersetCard (k + 1)
      rw [Finset.univ_eq_attach S]
      change (∑ A ∈ S.attach,
          if B.1 ⊆ A.1 then lift ell h A.1 else 0) =
        ∑ A ∈ (Finset.univ : Finset E).powersetCard (k + 1),
          if B.1 ⊆ A then lift ell h A else 0
      simpa [S] using
        (Finset.sum_attach S
          (fun A => if B.1 ⊆ A then lift ell h A else 0))
    calc
      (∑ A : Slice E (k + 1),
          if B.1 ⊆ A.1 then
            liftToSliceLinear (E := E) ell (k + 1) h A
          else 0)
          =
        ∑ A ∈ (Finset.univ : Finset E).powersetCard (k + 1),
          if B.1 ⊆ A then lift ell h A else 0 := by
            rw [hSlice, hSubtypeToFinset]
      _ = ∑ C ∈ B.1ᶜ.powersetCard 1, lift ell h (B.1 ∪ C) := by
            exact
              sum_powersetCard_succ_if_superset_eq_sum_compl_powersetCard_one
                (E := E) (k := k) B.1 hBcard (fun A => lift ell h A)
  rw [hLowerAsExtensions]
  rw [sum_lift_over_onePointExtensions_eq_sub_mul_lift
    (E := E) (ell := ell) (h := h) hh B.1 hCompPos hEllCompPred]
  change ((B.1ᶜ.card - ell : Nat) : Rat) * lift ell h B.1 =
    ((Fintype.card E - k - ell : Nat) : Rat) * lift ell h B.1
  rw [hCompCard]

theorem liftToSliceLinear_liftToSliceLinear_pred_succ_eq_scalar {ell k : Nat}
    (hEllK : ell ≤ k) (h : Slice E ell → Rat) (A : Slice E (k + 1)) :
    liftToSliceLinear (E := E) (k + 1 - 1) (k + 1)
        ((liftToSliceLinear (E := E) ell (k + 1 - 1)) h) A =
      ((k + 1 - ell : Nat) : Rat) *
        liftToSliceLinear (E := E) ell (k + 1) h A := by
  have hkpred : k + 1 - 1 = k := by omega
  cases hkpred
  exact
    liftToSliceLinear_liftToSliceLinear_succ_eq_scalar
      (E := E) (ell := ell) (k := k) hEllK h A

theorem finiteInner_liftToSliceLinear_succ_relation
    {ell k : Nat}
    (hEllK : ell ≤ k)
    (hKCardSucc : k + 1 ≤ Fintype.card E)
    (hEllCompSucc : ell ≤ Fintype.card E - (k + 1))
    {h g : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h) :
    ((Fintype.card E - k - ell : Nat) : Rat) *
        finiteInner
          (((liftToSliceLinear (E := E) ell (k + 1 - 1)) h))
          (((liftToSliceLinear (E := E) ell (k + 1 - 1)) g)) =
      ((k + 1 - ell : Nat) : Rat) *
        finiteInner
          (((liftToSliceLinear (E := E) ell (k + 1)) h))
          (((liftToSliceLinear (E := E) ell (k + 1)) g)) := by
  classical
  let Hpred : Slice E (k + 1 - 1) → Rat :=
    (liftToSliceLinear (E := E) ell (k + 1 - 1)) h
  let Gpred : Slice E (k + 1 - 1) → Rat :=
    (liftToSliceLinear (E := E) ell (k + 1 - 1)) g
  let Hsucc : Slice E (k + 1) → Rat :=
    (liftToSliceLinear (E := E) ell (k + 1)) h
  let Gsucc : Slice E (k + 1) → Rat :=
    (liftToSliceLinear (E := E) ell (k + 1)) g
  have hLower :
      lowerShadowSliceLinear (E := E) (k + 1) Hsucc =
        ((Fintype.card E - k - ell : Nat) : Rat) • Hpred := by
    simpa [Hsucc, Hpred] using
      lowerShadowSliceLinear_liftToSliceLinear_succ_eq_scalar
        (E := E) (ell := ell) (k := k)
        hKCardSucc hEllCompSucc (h := h) hh
  have hTwo :
      liftToSliceLinear (E := E) (k + 1 - 1) (k + 1) Gpred =
        ((k + 1 - ell : Nat) : Rat) • Gsucc := by
    funext A
    change
      liftToSliceLinear (E := E) (k + 1 - 1) (k + 1) Gpred A =
        ((k + 1 - ell : Nat) : Rat) * Gsucc A
    simpa [Gpred, Gsucc] using
      liftToSliceLinear_liftToSliceLinear_pred_succ_eq_scalar
        (E := E) (ell := ell) (k := k) hEllK g A
  have hAdj :=
    finiteInner_lowerShadowSliceLinear_eq_liftToSliceLinear
      (E := E) (ell := k + 1) Hsucc Gpred
  calc
    ((Fintype.card E - k - ell : Nat) : Rat) *
        finiteInner Hpred Gpred
        = finiteInner
            (((Fintype.card E - k - ell : Nat) : Rat) • Hpred) Gpred := by
            rw [finiteInner_smul_left]
    _ = finiteInner
          (lowerShadowSliceLinear (E := E) (k + 1) Hsucc) Gpred := by
            rw [hLower]
    _ = finiteInner Hsucc
          (liftToSliceLinear (E := E) (k + 1 - 1) (k + 1) Gpred) := hAdj
    _ = finiteInner Hsucc (((k + 1 - ell : Nat) : Rat) • Gsucc) := by
            rw [hTwo]
    _ = ((k + 1 - ell : Nat) : Rat) * finiteInner Hsucc Gsucc := by
            rw [finiteInner_smul_right]

theorem finiteInner_liftToSliceLinear_succ_eq_zero_of_prev_zero
    {ell k : Nat}
    (hEllK : ell ≤ k)
    (hKCardSucc : k + 1 ≤ Fintype.card E)
    (hEllCompSucc : ell ≤ Fintype.card E - (k + 1))
    {h g : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h)
    (hprev :
      finiteInner
        (((liftToSliceLinear (E := E) ell (k + 1 - 1)) h))
        (((liftToSliceLinear (E := E) ell (k + 1 - 1)) g)) = 0) :
    finiteInner
      (((liftToSliceLinear (E := E) ell (k + 1)) h))
      (((liftToSliceLinear (E := E) ell (k + 1)) g)) = 0 := by
  have hRel :=
    finiteInner_liftToSliceLinear_succ_relation
      (E := E) (ell := ell) (k := k)
      hEllK hKCardSucc hEllCompSucc (h := h) (g := g) hh
  have hzero :
      ((k + 1 - ell : Nat) : Rat) *
          finiteInner
            (((liftToSliceLinear (E := E) ell (k + 1)) h))
            (((liftToSliceLinear (E := E) ell (k + 1)) g)) = 0 := by
    calc
      ((k + 1 - ell : Nat) : Rat) *
          finiteInner
            (((liftToSliceLinear (E := E) ell (k + 1)) h))
            (((liftToSliceLinear (E := E) ell (k + 1)) g))
          =
        ((Fintype.card E - k - ell : Nat) : Rat) *
          finiteInner
            (((liftToSliceLinear (E := E) ell (k + 1 - 1)) h))
            (((liftToSliceLinear (E := E) ell (k + 1 - 1)) g)) := hRel.symm
      _ = ((Fintype.card E - k - ell : Nat) : Rat) * 0 := by
            rw [hprev]
      _ = 0 := by ring
  have hCoeffNe : ((k + 1 - ell : Nat) : Rat) ≠ 0 := by
    have hPos : 0 < k + 1 - ell := by omega
    exact_mod_cast (Nat.ne_of_gt hPos)
  exact (mul_eq_zero.mp hzero).resolve_left hCoeffNe

theorem finiteInner_liftToSliceLinear_add_eq_zero_of_base_zero
    {ell d : Nat}
    (hKCard : ell + d ≤ Fintype.card E)
    (hEllComp : ell ≤ Fintype.card E - (ell + d))
    {h g : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h)
    (hbase : finiteInner h g = 0) :
    finiteInner
      (((liftToSliceLinear (E := E) ell (ell + d)) h))
      (((liftToSliceLinear (E := E) ell (ell + d)) g)) = 0 := by
  induction d with
  | zero =>
      have hSelfH : ((liftToSliceLinear (E := E) ell ell) h) = h := by
        funext A
        rw [liftToSliceLinear_apply]
        exact lift_eq_self_of_card_eq (E := E) h A.1 A.2
      have hSelfG : ((liftToSliceLinear (E := E) ell ell) g) = g := by
        funext A
        rw [liftToSliceLinear_apply]
        exact lift_eq_self_of_card_eq (E := E) g A.1 A.2
      simpa [Nat.add_zero, hSelfH, hSelfG] using hbase
  | succ d ih =>
      have hPrev :
          finiteInner
            (((liftToSliceLinear (E := E) ell (ell + d)) h))
            (((liftToSliceLinear (E := E) ell (ell + d)) g)) = 0 :=
        ih (by omega) (by omega)
      have hPrev' :
          finiteInner
            (((liftToSliceLinear (E := E) ell ((ell + d) + 1 - 1)) h))
            (((liftToSliceLinear (E := E) ell ((ell + d) + 1 - 1)) g)) = 0 := by
        have hpred : (ell + d) + 1 - 1 = ell + d := by omega
        cases hpred
        exact hPrev
      have hStep :=
        finiteInner_liftToSliceLinear_succ_eq_zero_of_prev_zero
          (E := E) (ell := ell) (k := ell + d)
          (by omega) (by omega) (by omega)
          (h := h) (g := g) hh hPrev'
      have hadd : ell + (d + 1) = ell + d + 1 := by omega
      rw [hadd]
      exact hStep

theorem finiteInner_liftToSliceLinear_eq_zero_of_base_zero
    {ell k : Nat}
    (hEllK : ell ≤ k)
    (hKCard : k ≤ Fintype.card E)
    (hEllComp : ell ≤ Fintype.card E - k)
    {h g : Slice E ell → Rat}
    (hh : LowerShadowZero (E := E) ell h)
    (hbase : finiteInner h g = 0) :
    finiteInner
      (((liftToSliceLinear (E := E) ell k) h))
      (((liftToSliceLinear (E := E) ell k) g)) = 0 := by
  have hk : k = ell + (k - ell) := by omega
  rw [hk]
  exact
    finiteInner_liftToSliceLinear_add_eq_zero_of_base_zero
      (E := E) (ell := ell) (d := k - ell)
      (by omega) (by omega) (h := h) (g := g) hh hbase

theorem finiteMeanZero_of_mem_liftedHarmonicSubmodule_of_pos
    {ell a : Nat} (hPos : 0 < ell) {g : Slice E a → Rat}
    (hg : g ∈ liftedHarmonicSubmodule E ell a) :
    finiteMeanZero g := by
  classical
  rw [mem_liftedHarmonicSubmodule] at hg
  rcases hg with ⟨h, hh, hLift⟩
  have hhLower : LowerShadowZero (E := E) ell h :=
    (mem_harmonicSubmodule (E := E)).mp hh
  let S : Finset (Finset E) := (Finset.univ : Finset E).powersetCard a
  have hSubtypeToFinset :
      (∑ A : {A : Finset E // A ∈ S}, lift ell h A.1) =
        ∑ A ∈ (Finset.univ : Finset E).powersetCard a, lift ell h A := by
    rw [Finset.univ_eq_attach S]
    change (∑ A ∈ S.attach, lift ell h A.1) =
      ∑ A ∈ (Finset.univ : Finset E).powersetCard a, lift ell h A
    simpa [S] using
      (Finset.sum_attach S (fun A => lift ell h A))
  have hPowerSum :
      (∑ A ∈ (Finset.univ : Finset E).powersetCard a, lift ell h A) = 0 := by
    by_cases hEllA : ell ≤ a
    · rw [sum_lift_over_powersetCard_eq_choose_mul_lift
        (E := E) (ell := ell) (b := a) hEllA h
        (Finset.univ : Finset E)]
      rw [lift_univ_eq_zero_of_lowerShadowZero
        (E := E) (ell := ell) (h := h) hhLower hPos]
      ring
    · have hLt : a < ell := Nat.lt_of_not_ge hEllA
      apply Finset.sum_eq_zero
      intro A hA
      have hAcard : A.card = a := (Finset.mem_powersetCard.mp hA).2
      exact lift_eq_zero_of_card_lt (E := E) (ell := ell) h (by
        rw [hAcard]
        exact hLt)
  unfold finiteMeanZero
  calc
    (∑ A : Slice E a, g A)
        = ∑ A : Slice E a, lift ell h A.1 := by
          apply Finset.sum_congr rfl
          intro A _
          exact (congrFun hLift A).symm
    _ =
      ∑ A : {A : Finset E // A ∈ S}, lift ell h A.1 := by
        rw [sum_slice_eq_sum_powersetCardSubtype (E := E) a
          (fun A : Slice E a => lift ell h A.1)]
    _ = ∑ A ∈ (Finset.univ : Finset E).powersetCard a, lift ell h A :=
      hSubtypeToFinset
    _ = 0 := hPowerSum

theorem liftedHarmonicSubmodule_le_finiteMeanZeroSubmodule_of_pos
    {ell a : Nat} (hPos : 0 < ell) :
    liftedHarmonicSubmodule E ell a ≤
      finiteMeanZeroSubmodule (Ω := Slice E a) := by
  intro g hg
  exact finiteMeanZero_of_mem_liftedHarmonicSubmodule_of_pos
    (E := E) (ell := ell) (a := a) hPos hg

/-- A finite sum of positive-degree lifted harmonic subspaces is still contained
in the mean-zero subspace. -/
theorem liftedHarmonicSubmodule_positiveSupport_iSup_le_finiteMeanZeroSubmodule
    (a : Nat) (support : Finset Nat)
    (hPos : ∀ ell : Nat, ell ∈ support → 0 < ell) :
    (⨆ ell : {ell : Nat // ell ∈ support},
        liftedHarmonicSubmodule E ell.1 a) ≤
      finiteMeanZeroSubmodule (Ω := Slice E a) := by
  classical
  rw [iSup_le_iff]
  intro ell
  exact
    liftedHarmonicSubmodule_le_finiteMeanZeroSubmodule_of_pos
      (E := E) (ell := ell.1) (a := a) (hPos ell.1 ell.2)

theorem slicePull_mem_liftedHarmonicSubmodule {ell a : Nat} (σ : Equiv.Perm E)
    {g : Slice E a → Rat}
    (hg : g ∈ liftedHarmonicSubmodule E ell a) :
    slicePullLinearEquiv (E := E) σ a g ∈ liftedHarmonicSubmodule E ell a := by
  rw [mem_liftedHarmonicSubmodule] at hg ⊢
  rcases hg with ⟨h, hh, hEq⟩
  refine ⟨slicePullLinearEquiv (E := E) σ ell h,
    slicePull_mem_harmonicSubmodule (E := E) σ hh, ?_⟩
  rw [← hEq]
  exact liftToSliceLinear_slicePull (E := E) (ell := ell) (a := a) σ h

theorem liftedHarmonicSubmodule_comap_slicePull {ell a : Nat} (σ : Equiv.Perm E) :
    Submodule.comap (slicePullLinearEquiv (E := E) σ a).toLinearMap
        (liftedHarmonicSubmodule E ell a) =
      liftedHarmonicSubmodule E ell a := by
  apply Submodule.ext
  intro g
  constructor
  · intro hg
    change slicePullLinearEquiv (E := E) σ a g ∈
      liftedHarmonicSubmodule E ell a at hg
    have hg' :
        slicePullLinearEquiv (E := E) σ.symm a
            (slicePullLinearEquiv (E := E) σ a g) ∈
          liftedHarmonicSubmodule E ell a :=
      slicePull_mem_liftedHarmonicSubmodule (E := E) σ.symm hg
    simpa using hg'
  · intro hg
    change slicePullLinearEquiv (E := E) σ a g ∈ liftedHarmonicSubmodule E ell a
    exact slicePull_mem_liftedHarmonicSubmodule (E := E) σ hg

/-- The permutation pullback restricted to the lifted harmonic subspace. -/
noncomputable def liftedHarmonicPullLinearEquiv {ell a : Nat} (σ : Equiv.Perm E) :
    liftedHarmonicSubmodule E ell a ≃ₗ[Rat] liftedHarmonicSubmodule E ell a where
  toFun g :=
    ⟨slicePullLinearEquiv (E := E) σ a g.1,
      slicePull_mem_liftedHarmonicSubmodule (E := E) σ g.2⟩
  invFun g :=
    ⟨slicePullLinearEquiv (E := E) σ.symm a g.1,
      slicePull_mem_liftedHarmonicSubmodule (E := E) σ.symm g.2⟩
  left_inv g := by
    apply Subtype.ext
    funext A
    simp
  right_inv g := by
    apply Subtype.ext
    funext A
    simp
  map_add' f g := by
    apply Subtype.ext
    funext A
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext A
    rfl

@[simp]
theorem liftedHarmonicPullLinearEquiv_one {ell a : Nat} :
    liftedHarmonicPullLinearEquiv (E := E) (ell := ell) (a := a) (1 : Equiv.Perm E) =
      LinearEquiv.refl Rat (liftedHarmonicSubmodule E ell a) := by
  ext g A
  simp [liftedHarmonicPullLinearEquiv]

theorem liftedHarmonicPullLinearEquiv_mul {ell a : Nat} (σ τ : Equiv.Perm E) :
    liftedHarmonicPullLinearEquiv (E := E) (ell := ell) (a := a) (σ * τ) =
      (liftedHarmonicPullLinearEquiv (E := E) (ell := ell) (a := a) τ).trans
        (liftedHarmonicPullLinearEquiv (E := E) (ell := ell) (a := a) σ) := by
  ext g A
  simp [liftedHarmonicPullLinearEquiv, slicePullLinearEquiv_mul]

/-- A bundled Johnson harmonic function of degree `ell`. -/
structure Harmonic (E : Type*) [Fintype E] [DecidableEq E] (ell : Nat) where
  toFun : Slice E ell → Rat
  lowerShadow_zero : LowerShadowZero (E := E) ell toFun

instance {ell : Nat} : CoeFun (Harmonic E ell) (fun _ => Slice E ell → Rat) where
  coe h := h.toFun

noncomputable def Harmonic.pull {ell : Nat} (σ : Equiv.Perm E) (h : Harmonic E ell) :
    Harmonic E ell where
  toFun := slicePullLinearEquiv (E := E) σ ell h.toFun
  lowerShadow_zero := lowerShadowZero_slicePull (E := E) σ h.lowerShadow_zero

@[simp]
theorem Harmonic.pull_apply {ell : Nat} (σ : Equiv.Perm E)
    (h : Harmonic E ell) (L : Slice E ell) :
    Harmonic.pull (E := E) σ h L =
      h ((permuteSliceEquiv (E := E) σ.symm ell) L) := rfl

noncomputable def Harmonic.lift {ell : Nat} (h : Harmonic E ell) (A : Finset E) : Rat :=
  KTV.Johnson.lift ell h A

theorem Harmonic.lift_mem_liftedHarmonicSubmodule {ell k : Nat}
    (h : Harmonic E ell) :
    (fun A : Slice E k => h.lift A.1) ∈
      liftedHarmonicSubmodule E ell k := by
  classical
  rw [mem_liftedHarmonicSubmodule]
  refine ⟨h.toFun, (mem_harmonicSubmodule (E := E)).mpr h.lowerShadow_zero, ?_⟩
  funext A
  simp [Harmonic.lift]

/-- Class-independent labels for a canonical orthogonal basis of the
degree-`ell` Johnson harmonic subspace.  The dimension is expressed as the
self-lifted Johnson block dimension, which is zero outside the supported
half-range. -/
abbrev canonicalHarmonicBasisIndex (F : Type*) (ell : Nat) : Type :=
  Fin (johnsonLiftedHarmonicBlockDim (Nat.card F) ell ell)

noncomputable def canonicalHarmonicBasisVector
    (F : Type*) [Fintype F] [DecidableEq F] (ell : Nat)
    (i : canonicalHarmonicBasisIndex F ell) : Harmonic F ell := by
  classical
  by_cases hSupp : ell ≤ Fintype.card F - ell
  · let j : Fin (Module.finrank Rat (harmonicSubmodule F ell)) :=
      Fin.cast
        (johnsonLiftedHarmonicBlockDim_natCard_self_eq_finrank_harmonicSubmodule
          F hSupp) i
    let b := finiteInnerSubmoduleOrthogonalBasis
      (Ω := Slice F ell) (harmonicSubmodule F ell)
    exact
      { toFun := ((b j : harmonicSubmodule F ell) : Slice F ell → Rat)
        lowerShadow_zero := (mem_harmonicSubmodule (E := F)).mp (b j).2 }
  · have hDim0 : johnsonLiftedHarmonicBlockDim (Nat.card F) ell ell = 0 := by
      rw [Nat.card_eq_fintype_card]
      unfold johnsonLiftedHarmonicBlockDim
      have hNot :
          ¬ (ell ≤ Fintype.card F ∧ ell ≤ ell ∧
              ell ≤ Fintype.card F - ell) := by
        intro hs
        exact hSupp hs.2.2
      rw [if_neg hNot]
    exact False.elim (Fin.elim0 (Fin.cast hDim0 i))

theorem canonicalHarmonicBasisVector_toFun_of_supported
    (F : Type*) [Fintype F] [DecidableEq F] {ell : Nat}
    (hSupp : ell ≤ Fintype.card F - ell)
    (i : canonicalHarmonicBasisIndex F ell) :
    (canonicalHarmonicBasisVector F ell i).toFun =
      ((finiteInnerSubmoduleOrthogonalBasis
          (Ω := Slice F ell) (harmonicSubmodule F ell)
          (Fin.cast
            (johnsonLiftedHarmonicBlockDim_natCard_self_eq_finrank_harmonicSubmodule
              F hSupp) i) :
        harmonicSubmodule F ell) : Slice F ell → Rat) := by
  classical
  simp [canonicalHarmonicBasisVector, hSupp]

theorem canonicalHarmonicBasisVector_ne_zero
    (F : Type*) [Fintype F] [DecidableEq F] (ell : Nat)
    (i : canonicalHarmonicBasisIndex F ell) :
    (canonicalHarmonicBasisVector F ell i).toFun ≠ 0 := by
  classical
  by_cases hSupp : ell ≤ Fintype.card F - ell
  · rw [canonicalHarmonicBasisVector_toFun_of_supported F hSupp i]
    exact finiteInnerSubmoduleOrthogonalBasis_ne_zero
      (Ω := Slice F ell) (harmonicSubmodule F ell)
      (Fin.cast
        (johnsonLiftedHarmonicBlockDim_natCard_self_eq_finrank_harmonicSubmodule
          F hSupp) i)
  · have hDim0 : johnsonLiftedHarmonicBlockDim (Nat.card F) ell ell = 0 := by
      rw [Nat.card_eq_fintype_card]
      unfold johnsonLiftedHarmonicBlockDim
      have hNot :
          ¬ (ell ≤ Fintype.card F ∧ ell ≤ ell ∧
              ell ≤ Fintype.card F - ell) := by
        intro hs
        exact hSupp hs.2.2
      rw [if_neg hNot]
    exact False.elim (Fin.elim0 (Fin.cast hDim0 i))

theorem canonicalHarmonicBasisVector_orthogonal
    (F : Type*) [Fintype F] [DecidableEq F] {ell : Nat}
    (hSupp : ell ≤ Fintype.card F - ell)
    {i j : canonicalHarmonicBasisIndex F ell} (hij : i ≠ j) :
    finiteInner
        (canonicalHarmonicBasisVector F ell i).toFun
        (canonicalHarmonicBasisVector F ell j).toFun = 0 := by
  classical
  let hDim :=
    johnsonLiftedHarmonicBlockDim_natCard_self_eq_finrank_harmonicSubmodule
      F hSupp
  have hcast :
      Fin.cast hDim i ≠ Fin.cast hDim j := by
    intro h
    apply hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  rw [canonicalHarmonicBasisVector_toFun_of_supported F hSupp i]
  rw [canonicalHarmonicBasisVector_toFun_of_supported F hSupp j]
  exact finiteInnerSubmoduleOrthogonalBasis_orthogonal
    (Ω := Slice F ell) (harmonicSubmodule F ell) hcast

theorem canonicalHarmonicBasisVector_span
    (F : Type*) [Fintype F] [DecidableEq F] {ell : Nat}
    (hSupp : ell ≤ Fintype.card F - ell) :
    Submodule.span Rat
        (Set.range
          (fun i : canonicalHarmonicBasisIndex F ell =>
            (canonicalHarmonicBasisVector F ell i).toFun)) =
      harmonicSubmodule F ell := by
  classical
  let hDim :=
    johnsonLiftedHarmonicBlockDim_natCard_self_eq_finrank_harmonicSubmodule
      F hSupp
  have hRange :
      Set.range
          (fun i : canonicalHarmonicBasisIndex F ell =>
            (canonicalHarmonicBasisVector F ell i).toFun) =
        Set.range
          (fun j : Fin (Module.finrank Rat (harmonicSubmodule F ell)) =>
            ((finiteInnerSubmoduleOrthogonalBasis
              (Ω := Slice F ell) (harmonicSubmodule F ell) j :
              harmonicSubmodule F ell) : Slice F ell → Rat)) := by
    ext v
    constructor
    · intro hv
      rcases hv with ⟨i, rfl⟩
      refine ⟨Fin.cast hDim i, ?_⟩
      change
        ((finiteInnerSubmoduleOrthogonalBasis
          (Ω := Slice F ell) (harmonicSubmodule F ell) (Fin.cast hDim i) :
          harmonicSubmodule F ell) : Slice F ell → Rat) =
          (canonicalHarmonicBasisVector F ell i).toFun
      rw [← canonicalHarmonicBasisVector_toFun_of_supported F hSupp i]
    · intro hv
      rcases hv with ⟨j, rfl⟩
      refine ⟨Fin.cast hDim.symm j, ?_⟩
      change
        (canonicalHarmonicBasisVector F ell (Fin.cast hDim.symm j)).toFun =
          ((finiteInnerSubmoduleOrthogonalBasis
            (Ω := Slice F ell) (harmonicSubmodule F ell) j :
            harmonicSubmodule F ell) : Slice F ell → Rat)
      rw [canonicalHarmonicBasisVector_toFun_of_supported
        F hSupp (Fin.cast hDim.symm j)]
      simp
  rw [hRange]
  exact finiteInnerSubmoduleOrthogonalBasis_span
    (Ω := Slice F ell) (harmonicSubmodule F ell)

theorem canonicalHarmonicBasisVector_lift_orthogonal
    (F : Type*) [Fintype F] [DecidableEq F] {ell k : Nat}
    (hKCard : k ≤ Fintype.card F) (hEllK : ell ≤ k)
    (hEllComp : ell ≤ Fintype.card F - k)
    {i j : canonicalHarmonicBasisIndex F ell} (hij : i ≠ j) :
    finiteInner
        (fun A : Slice F k => (canonicalHarmonicBasisVector F ell i).lift A.1)
        (fun A : Slice F k => (canonicalHarmonicBasisVector F ell j).lift A.1) = 0 := by
  classical
  have hSuppBase : ell ≤ Fintype.card F - ell := by omega
  have hbase :
      finiteInner
        (canonicalHarmonicBasisVector F ell i).toFun
        (canonicalHarmonicBasisVector F ell j).toFun = 0 :=
    canonicalHarmonicBasisVector_orthogonal F hSuppBase hij
  have hLift :=
    finiteInner_liftToSliceLinear_eq_zero_of_base_zero
      (E := F) (ell := ell) (k := k)
      hEllK hKCard hEllComp
      (h := (canonicalHarmonicBasisVector F ell i).toFun)
      (g := (canonicalHarmonicBasisVector F ell j).toFun)
      (canonicalHarmonicBasisVector F ell i).lowerShadow_zero
      hbase
  change
    finiteInner
      (((liftToSliceLinear (E := F) ell k)
        (canonicalHarmonicBasisVector F ell i).toFun))
      (((liftToSliceLinear (E := F) ell k)
        (canonicalHarmonicBasisVector F ell j).toFun)) = 0
  exact hLift

theorem canonicalHarmonicBasisVector_lift_span
    (F : Type*) [Fintype F] [DecidableEq F] {ell k : Nat}
    (hKCard : k ≤ Fintype.card F) (hEllK : ell ≤ k)
    (hEllComp : ell ≤ Fintype.card F - k) :
    Submodule.span Rat
        (Set.range
          (fun i : canonicalHarmonicBasisIndex F ell =>
            fun A : Slice F k =>
              (canonicalHarmonicBasisVector F ell i).lift A.1)) =
      liftedHarmonicSubmodule F ell k := by
  classical
  have hSuppBase : ell ≤ Fintype.card F - ell := by omega
  let W : Submodule Rat (Slice F k → Rat) :=
    Submodule.span Rat
      (Set.range
        (fun i : canonicalHarmonicBasisIndex F ell =>
          fun A : Slice F k =>
            (canonicalHarmonicBasisVector F ell i).lift A.1))
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro v hv
    rcases hv with ⟨i, rfl⟩
    exact Harmonic.lift_mem_liftedHarmonicSubmodule
      (E := F) (ell := ell) (k := k)
      (canonicalHarmonicBasisVector F ell i)
  · intro f hf
    rw [mem_liftedHarmonicSubmodule] at hf
    rcases hf with ⟨h, hh, hLift⟩
    rw [← hLift]
    have hSpan :
        h ∈ Submodule.span Rat
          (Set.range
            (fun i : canonicalHarmonicBasisIndex F ell =>
              (canonicalHarmonicBasisVector F ell i).toFun)) := by
      rw [canonicalHarmonicBasisVector_span F hSuppBase]
      exact hh
    let U : Submodule Rat (Slice F ell → Rat) :=
      { carrier := {x | liftToSliceLinear (E := F) ell k x ∈ W}
        zero_mem' := by
          change liftToSliceLinear (E := F) ell k 0 ∈ W
          simp
        add_mem' := by
          intro x y hx hy
          change liftToSliceLinear (E := F) ell k (x + y) ∈ W
          rw [map_add]
          exact W.add_mem hx hy
        smul_mem' := by
          intro c x hx
          change liftToSliceLinear (E := F) ell k (c • x) ∈ W
          rw [map_smul]
          exact W.smul_mem c hx }
    have hSpanLe :
        Submodule.span Rat
          (Set.range
            (fun i : canonicalHarmonicBasisIndex F ell =>
              (canonicalHarmonicBasisVector F ell i).toFun)) ≤ U := by
      refine Submodule.span_le.mpr ?_
      intro v hv
      rcases hv with ⟨i, rfl⟩
      change liftToSliceLinear (E := F) ell k
        (canonicalHarmonicBasisVector F ell i).toFun ∈ W
      exact Submodule.subset_span
        (show
          (liftToSliceLinear (E := F) ell k
              (canonicalHarmonicBasisVector F ell i).toFun) ∈
            Set.range
              (fun i : canonicalHarmonicBasisIndex F ell =>
                fun A : Slice F k =>
                  (canonicalHarmonicBasisVector F ell i).lift A.1) from
          ⟨i, by
            funext A
            simp [Harmonic.lift, liftToSliceLinear_apply]⟩)
    exact hSpanLe hSpan

theorem Harmonic.ext_of_lift_eq_on_supported {ell k : Nat}
    (h g : Harmonic E ell)
    (hEllK : ell ≤ k) (hKCard : k ≤ Fintype.card E)
    (hEllComp : ell ≤ Fintype.card E - k)
    (hLift :
      (fun A : Slice E k => h.lift A.1) =
        fun A : Slice E k => g.lift A.1) :
    h = g := by
  classical
  let hs : {f : Slice E ell → Rat // LowerShadowZero (E := E) ell f} :=
    ⟨h.toFun, h.lowerShadow_zero⟩
  let gs : {f : Slice E ell → Rat // LowerShadowZero (E := E) ell f} :=
    ⟨g.toFun, g.lowerShadow_zero⟩
  have hLiftLinear :
      liftToSliceLinear (E := E) ell k hs.1 =
        liftToSliceLinear (E := E) ell k gs.1 := by
    funext A
    have hA := congrFun hLift A
    simpa [hs, gs, Harmonic.lift, liftToSliceLinear_apply] using hA
  have hSubtype :
      hs = gs :=
    liftToSliceLinear_injective_on_lowerShadowZero_of_supported
      (E := E) (ell := ell) (k := k) hEllK hKCard hEllComp hLiftLinear
  have hFun : h.toFun = g.toFun := congrArg Subtype.val hSubtype
  cases h
  cases g
  cases hFun
  rfl

theorem Harmonic.lift_zero_eq (h : Harmonic E 0) (A : Finset E) (L0 : Slice E 0) :
    h.lift A = h L0 := by
  simpa [Harmonic.lift] using KTV.Johnson.lift_zero_eq (E := E) h.toFun A L0

theorem Harmonic.lift_zero_congr (h : Harmonic E 0) (A B : Finset E) :
    h.lift A = h.lift B := by
  simpa [Harmonic.lift] using KTV.Johnson.lift_zero_congr (E := E) h.toFun A B

theorem Harmonic.sum_lift_over_univ_powersetCard_eq_zero_of_pos {ell a : Nat}
    (hPos : 0 < ell) (h : Harmonic E ell) :
    (∑ A ∈ (Finset.univ : Finset E).powersetCard a, h.lift A) = 0 := by
  classical
  by_cases hEllA : ell ≤ a
  · rw [show
        (∑ A ∈ (Finset.univ : Finset E).powersetCard a, h.lift A) =
          (Nat.choose ((Finset.univ : Finset E).card - ell) (a - ell) : Rat) *
            KTV.Johnson.lift ell h.toFun (Finset.univ : Finset E) by
        simpa [Harmonic.lift] using
          (sum_lift_over_powersetCard_eq_choose_mul_lift
            (E := E) (ell := ell) (b := a) hEllA h.toFun
            (Finset.univ : Finset E))]
    rw [lift_univ_eq_zero_of_lowerShadowZero
      (E := E) (ell := ell) (h := h.toFun) h.lowerShadow_zero hPos]
    ring
  · have hLt : a < ell := Nat.lt_of_not_ge hEllA
    apply Finset.sum_eq_zero
    intro A hA
    have hAcard : A.card = a := (Finset.mem_powersetCard.mp hA).2
    rw [Harmonic.lift]
    exact lift_eq_zero_of_card_lt (E := E) (ell := ell) h.toFun (by
      rw [hAcard]
      exact hLt)

theorem Harmonic.pull_lift {ell : Nat} (σ : Equiv.Perm E)
    (h : Harmonic E ell) (A : Finset E) :
    (Harmonic.pull (E := E) σ h).lift A = h.lift (A.image σ.symm) := by
  simpa [Harmonic.pull, Harmonic.lift] using
    (lift_slicePull (E := E) (ell := ell) σ h.toFun A)

theorem Harmonic.lift_compl_eq_sign_lift {ell : Nat}
    (h : Harmonic E ell) (A : Finset E) :
    h.lift Aᶜ = (-1 : Rat) ^ ell * h.lift A := by
  simpa [Harmonic.lift] using
    (lift_compl_eq_sign_lift_of_lowerShadowZero (E := E)
      (ell := ell) (h := h.toFun) h.lowerShadow_zero A)

theorem Harmonic.sum_lift_over_compl_powersetCard {ell b : Nat}
    (hEllB : ell ≤ b) (h : Harmonic E ell) (A : Finset E) :
    (∑ B ∈ Aᶜ.powersetCard b, h.lift B) =
      (Nat.choose (Aᶜ.card - ell) (b - ell) : Rat) *
        ((-1 : Rat) ^ ell * h.lift A) := by
  simpa [Harmonic.lift] using
    (sum_lift_over_compl_powersetCard_eq_choose_sign_lift (E := E)
      (ell := ell) (b := b) hEllB (h := h.toFun) h.lowerShadow_zero A)

theorem Harmonic.powersetCardAverage_lift_compl_eq_choose_ratio {ell b : Nat}
    (hEllB : ell ≤ b) (h : Harmonic E ell) (A : Finset E) :
    powersetCardAverage (E := E) b Aᶜ (fun B => h.lift B) =
      ((Nat.choose (Aᶜ.card - ell) (b - ell) : Rat) /
          (Nat.choose Aᶜ.card b : Rat)) *
        ((-1 : Rat) ^ ell * h.lift A) := by
  simpa [Harmonic.lift] using
    (powersetCardAverage_lift_compl_eq_choose_ratio_sign_lift (E := E)
      (ell := ell) (b := b) hEllB (h := h.toFun) h.lowerShadow_zero A)

theorem Harmonic.powersetCardAverage_lift_compl_eq_descFactorial_ratio
    {ell b : Nat} (hEllB : ell ≤ b) (h : Harmonic E ell)
    (A : Finset E) (hB : b ≤ Aᶜ.card) :
    powersetCardAverage (E := E) b Aᶜ (fun B => h.lift B) =
      ((b.descFactorial ell : Rat) / (Aᶜ.card.descFactorial ell : Rat)) *
        ((-1 : Rat) ^ ell * h.lift A) := by
  simpa [Harmonic.lift] using
    (powersetCardAverage_lift_compl_eq_descFactorial_ratio_sign_lift (E := E)
      (ell := ell) (b := b) hEllB (h := h.toFun) h.lowerShadow_zero A hB)

section HarmonicProductAverage

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

theorem Harmonic.sum_product_lift_over_univ_powersetCard_eq_zero_of_nonScalar
    {ell m a b : Nat} (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (h : Harmonic P ell) (g : Harmonic Q m) :
    (∑ A ∈ (Finset.univ : Finset P).powersetCard a,
      ∑ B ∈ (Finset.univ : Finset Q).powersetCard b,
        h.lift A * g.lift B) = 0 := by
  classical
  have hFactor :
      (∑ A ∈ (Finset.univ : Finset P).powersetCard a,
        ∑ B ∈ (Finset.univ : Finset Q).powersetCard b,
          h.lift A * g.lift B) =
        (∑ A ∈ (Finset.univ : Finset P).powersetCard a, h.lift A) *
          (∑ B ∈ (Finset.univ : Finset Q).powersetCard b, g.lift B) := by
    calc
      (∑ A ∈ (Finset.univ : Finset P).powersetCard a,
        ∑ B ∈ (Finset.univ : Finset Q).powersetCard b,
          h.lift A * g.lift B)
          = ∑ A ∈ (Finset.univ : Finset P).powersetCard a,
              h.lift A *
                (∑ B ∈ (Finset.univ : Finset Q).powersetCard b,
                  g.lift B) := by
              apply Finset.sum_congr rfl
              intro A _
              rw [Finset.mul_sum]
      _ = (∑ A ∈ (Finset.univ : Finset P).powersetCard a, h.lift A) *
            (∑ B ∈ (Finset.univ : Finset Q).powersetCard b, g.lift B) := by
              rw [Finset.sum_mul]
  rw [hFactor]
  rcases hNonScalar with hEll | hM
  · rw [Harmonic.sum_lift_over_univ_powersetCard_eq_zero_of_pos
      (E := P) (ell := ell) (a := a) (Nat.pos_of_ne_zero hEll) h]
    ring
  · rw [Harmonic.sum_lift_over_univ_powersetCard_eq_zero_of_pos
      (E := Q) (ell := m) (a := b) (Nat.pos_of_ne_zero hM) g]
    ring

theorem Harmonic.productPowersetCardAverage_univ_lift_eq_zero_of_nonScalar
    {ell m a b : Nat} (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (h : Harmonic P ell) (g : Harmonic Q m) :
    productPowersetCardAverage (P := P) (Q := Q) a b
        (Finset.univ : Finset P) (Finset.univ : Finset Q)
        (fun A B => h.lift A * g.lift B) = 0 := by
  unfold productPowersetCardAverage
  rw [Harmonic.sum_product_lift_over_univ_powersetCard_eq_zero_of_nonScalar
    (P := P) (Q := Q) (ell := ell) (m := m) (a := a) (b := b)
    hNonScalar h g]
  simp

theorem Harmonic.productPowersetCardAverage_lift_compl_eq_descFactorial_ratio
    {ell m a b : Nat} (hEllA : ell ≤ a) (hMB : m ≤ b)
    (h : Harmonic P ell) (g : Harmonic Q m)
    (A : Finset P) (B : Finset Q) (ha : a ≤ Aᶜ.card) (hb : b ≤ Bᶜ.card) :
    productPowersetCardAverage (P := P) (Q := Q) a b Aᶜ Bᶜ
        (fun A' B' => h.lift A' * g.lift B') =
      (((a.descFactorial ell : Rat) / (Aᶜ.card.descFactorial ell : Rat)) *
          ((b.descFactorial m : Rat) / (Bᶜ.card.descFactorial m : Rat))) *
        (((-1 : Rat) ^ (ell + m)) * (h.lift A * g.lift B)) := by
  simpa [Harmonic.lift] using
    (KTV.Johnson.productPowersetCardAverage_lift_compl_eq_descFactorial_ratio
      (P := P) (Q := Q) (ell := ell) (m := m) (a := a) (b := b)
      hEllA hMB (h := h.toFun) h.lowerShadow_zero
      (g := g.toFun) g.lowerShadow_zero A B ha hb)

theorem Harmonic.transitionProb_mul_productAverage_lift_compl_eq_signedProjectionCoeff
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {s t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (A : Finset P) (B : Finset Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hAcard : A.card = θ.aSize i s) (hBcard : B.card = s)
    (hEll : ell ≤ θ.aSize j t) (hM : m ≤ t)
    (hAvailA : θ.aSize j t ≤ Aᶜ.card) (hAvailB : t ≤ Bᶜ.card) :
    θ.transitionProb i s j t *
        productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t Aᶜ Bᶜ
          (fun A' B' => h.lift A' * g.lift B') =
      θ.signedProjectionCoeff ell m i s j t *
        (h.lift A * g.lift B) := by
  simpa [Harmonic.lift] using
    (SectorParams.transitionProb_mul_productAverage_lift_compl_eq_signedProjectionCoeff
      (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
      (s := s) (t := t) (h := h.toFun) h.lowerShadow_zero
      (g := g.toFun) g.lowerShadow_zero A B hCardP hCardQ
      hAcard hBcard hEll hM hAvailA hAvailB)

theorem Harmonic.sum_transitionProb_mul_productAverage_lift_compl_eq_sum_signedProjectionCoeff
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (AOf : Nat → Finset P) (BOf : Nat → Finset Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hAcard : ∀ s ∈ θ.activeCounts ell m i, (AOf s).card = θ.aSize i s)
    (hBcard : ∀ s ∈ θ.activeCounts ell m i, (BOf s).card = s)
    (hEll : ell ≤ θ.aSize j t) (hM : m ≤ t)
    (hAvailA : ∀ s ∈ θ.activeCounts ell m i, θ.aSize j t ≤ (AOf s)ᶜ.card)
    (hAvailB : ∀ s ∈ θ.activeCounts ell m i, t ≤ (BOf s)ᶜ.card) :
    (∑ s ∈ θ.activeCounts ell m i,
      θ.transitionProb i s j t *
        productPowersetCardAverage (P := P) (Q := Q) (θ.aSize j t) t
          (AOf s)ᶜ (BOf s)ᶜ
          (fun A' B' => h.lift A' * g.lift B')) =
      ∑ s ∈ θ.activeCounts ell m i,
        θ.signedProjectionCoeff ell m i s j t *
          (h.lift (AOf s) * g.lift (BOf s)) := by
  simpa [Harmonic.lift] using
    (SectorParams.sum_transitionProb_mul_productAverage_lift_compl_eq_sum_signedProjectionCoeff
      (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
      (t := t) (h := h.toFun) h.lowerShadow_zero
      (g := g.toFun) g.lowerShadow_zero AOf BOf hCardP hCardQ
      hAcard hBcard hEll hM hAvailA hAvailB)

end HarmonicProductAverage

/-- A signed-allocation state encoded by assigning each plus-column in `P` and
minus-column in `Q` to one of the three rows.  This is equivalent to the ordered
partitions `A_1 ⊔ A_2 ⊔ A_3 = P` and `B_1 ⊔ B_2 ⊔ B_3 = Q`. -/
structure SignedAllocationState (P Q : Type*) where
  plusOwner : P → Fin 3
  minusOwner : Q → Fin 3

noncomputable instance instDecidableEqSignedAllocationState :
    DecidableEq (SignedAllocationState P Q) :=
  Classical.decEq _

def signedAllocationStateEquivProd :
    SignedAllocationState P Q ≃ (P → Fin 3) × (Q → Fin 3) where
  toFun x := (x.plusOwner, x.minusOwner)
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl


end KTV.Johnson
