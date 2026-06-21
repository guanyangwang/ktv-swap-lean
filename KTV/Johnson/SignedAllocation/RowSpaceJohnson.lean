import KTV.Johnson.SignedAllocation.RowSpaceJohnson.Decomposition

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace SignedAllocationState

variable {P Q : Type*}

open SectorParams

/-- The corrected off-diagonal fiber-counting target: for compatible states and
active source/target counts, the actual finite conditional expectation over the
compatible fiber agrees with the product-powerset completion formula.  This is
the remaining raw counting/bijection statement; unlike the full-state version,
it has the right state space for the manuscript's row-size constraints. -/
def CompatibleOffDiagonalBlockProjectionAgreementOnActive
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m) : Prop :=
  ∀ x : CompatibleSignedAllocationState P Q θ,
    ∀ i j : Fin 3, ∀ t : Nat,
      i ≠ j →
        x.1.rowBCount i ∈ θ.activeCounts ell m i →
          t ∈ θ.activeCounts ell m j →
            θ.canTransition i (x.1.rowBCount i) j t →
              finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
                  (compatibleBlockGenerator θ h g j t) x =
                compatibleConditionalBlockProjection θ i j t h g x

/-- All-case compatible off-diagonal projection agreement.  The target count is
still restricted to the active sector because sector combinations only sum over
active target blocks, but the source count and transition feasibility are
handled internally by the zero-weight cases. -/
def CompatibleOffDiagonalBlockProjectionAgreement
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m) : Prop :=
  ∀ x : CompatibleSignedAllocationState P Q θ,
    ∀ i j : Fin 3, ∀ t : Nat,
      i ≠ j →
        t ∈ θ.activeCounts ell m j →
          finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
              (compatibleBlockGenerator θ h g j t) x =
            compatibleConditionalBlockProjection θ i j t h g x

/-- Fully finite counting form of the compatible off-diagonal projection
formula.  For each active source/target count, it asks for exactly the two
combinatorial identities needed by `finiteCondExp`: the cardinality of the
compatible fiber and the sum of the block generator over that fiber. -/
def CompatibleOffDiagonalFiberCountingOnActive
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m) : Prop :=
  ∀ x : CompatibleSignedAllocationState P Q θ,
    ∀ i j : Fin 3, ∀ t : Nat,
      i ≠ j →
        x.1.rowBCount i ∈ θ.activeCounts ell m i →
          t ∈ θ.activeCounts ell m j →
            θ.canTransition i (x.1.rowBCount i) j t →
              let fiber :=
                fiberFinset (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
                  (compatibleRowSigmaKey (P := P) (Q := Q) θ i x)
              ((fiber.card : Nat) : Rat) = θ.normalizer i (x.1.rowBCount i) ∧
                (∑ y ∈ fiber, compatibleBlockGenerator θ h g j t y) =
                  (θ.completionWeight i (x.1.rowBCount i) j t : Rat) *
                    productPowersetCardAverage
                      (P := P) (Q := Q) (θ.aSize j t) t
                      (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
                      (fun A' B' => h.lift A' * g.lift B')

theorem CompatibleOffDiagonalBlockProjectionAgreementOnActive_of_fiberCounting
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hCount : CompatibleOffDiagonalFiberCountingOnActive θ h g) :
    CompatibleOffDiagonalBlockProjectionAgreementOnActive θ h g := by
  intro x i j t hij hSourceActive hTargetActive hTrans
  rcases hCount x i j t hij hSourceActive hTargetActive hTrans with
    ⟨hFiberCard, hFiberSum⟩
  unfold finiteCondExp finsetAverage
  unfold compatibleConditionalBlockProjection conditionalBlockProjection conditionalBlockAverage
  unfold SectorParams.transitionProb
  rw [hFiberSum, hFiberCard]
  ring_nf

theorem linearThreeRowParams_compatibleOffDiagonalFiberCountingOnActive
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    CompatibleOffDiagonalFiberCountingOnActive
      (P := P) (Q := Q) (linearThreeRowParams p q d next) h g := by
  intro x i j t hij _hSourceActive _hTargetActive _hTrans
  have htarget : j ∈ remainingRows i := mem_remainingRows_of_ne hij
  dsimp
  constructor
  · exact linearNextFiber_card_eq_normalizer
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ (hnext i)
  · simpa [linearThreeRowParams] using
      linearTargetFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage_all
        (P := P) (Q := Q) p q d next x h g i j t
        hp hCardP hCardQ htarget

theorem linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreementOnActive
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    CompatibleOffDiagonalBlockProjectionAgreementOnActive
      (P := P) (Q := Q) (linearThreeRowParams p q d next) h g :=
  CompatibleOffDiagonalBlockProjectionAgreementOnActive_of_fiberCounting
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
    (ell := ell) (m := m) h g
    (linearThreeRowParams_compatibleOffDiagonalFiberCountingOnActive
      (P := P) (Q := Q) p q d next h g hp hCardP hCardQ hnext)

theorem linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    CompatibleOffDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) (linearThreeRowParams p q d next) h g := by
  intro x i j t hij _hTargetActive
  have htarget : j ∈ remainingRows i := mem_remainingRows_of_ne hij
  have hFiberCard :
      (((fiberFinset
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i x)).card : Nat) :
          Rat) =
        (linearThreeRowParams p q d next).normalizer i (x.1.rowBCount i) :=
    linearNextFiber_card_eq_normalizer
      (P := P) (Q := Q) p q d next x i hp hCardP hCardQ (hnext i)
  have hFiberSum :
      (∑ y ∈ fiberFinset
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
          (compatibleRowSigmaKey
            (P := P) (Q := Q) (linearThreeRowParams p q d next) i x),
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g j t y) =
        (((linearThreeRowParams p q d next).completionWeight
          i (x.1.rowBCount i) j t : Nat) : Rat) *
          productPowersetCardAverage
            (P := P) (Q := Q) (linearA d j t) t
            (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
            (fun A' B' => h.lift A' * g.lift B') := by
    simpa [linearThreeRowParams] using
      linearTargetFiber_sum_blockGenerator_eq_completionWeight_mul_productAverage_all
        (P := P) (Q := Q) p q d next x h g i j t
        hp hCardP hCardQ htarget
  unfold finiteCondExp finsetAverage
  unfold compatibleConditionalBlockProjection conditionalBlockProjection conditionalBlockAverage
  unfold SectorParams.transitionProb
  rw [hFiberSum, hFiberCard]
  simp [linearThreeRowParams]
  ring_nf

/-- Section 5.3.2, diagonal part of Formula (4): conditioning on row `j`
fixes the block generator `F_{j,t}^{h,g}`. -/
theorem harmonicSector_rowProjection_blockGenerator_self
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (j : Fin 3) (t : Nat) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ j)
        (compatibleBlockGenerator θ h g j t) =
      compatibleBlockGenerator θ h g j t :=
  compatible_finiteCondExp_rowSigmaKey_blockGenerator_self
    (P := P) (Q := Q) θ h g j t

/-- Section 5.3.2, off-diagonal product-average form of Formula (4), specialized
to the concrete linear three-row model. -/
theorem linearThreeRowParams_harmonicSector_offDiagonal_product_average
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {i j : Fin 3} {t : Nat}
    (hij : i ≠ j)
    (hTargetActive :
      t ∈ (linearThreeRowParams p q d next).activeCounts ell m j) :
    finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h g j t) x =
      (linearThreeRowParams p q d next).transitionProb
          i (x.1.rowBCount i) j t *
        productPowersetCardAverage
          (P := P) (Q := Q) (linearA d j t) t
          (x.1.rowA i)ᶜ (x.1.rowB i)ᶜ
          (fun A' B' => h.lift A' * g.lift B') := by
  have hOff :=
    linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) p q d next h g hp hCardP hCardQ hnext
  simpa [compatibleConditionalBlockProjection, conditionalBlockProjection,
    conditionalBlockAverage, linearThreeRowParams] using
    hOff x i j t hij hTargetActive

/-- Section 5.3.2, off-diagonal signed-coefficient form of Formula (4): the
actual conditional expectation equals the active source-block expansion with
the signed coefficient from Lemma 5.6. -/
theorem linearThreeRowParams_harmonicSector_intertwining_offDiagonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    {i j : Fin 3} {t : Nat}
    (hij : i ≠ j)
    (hTargetActive :
      t ∈ (linearThreeRowParams p q d next).activeCounts ell m j) :
    finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h g j t) x =
      projectedBlockExpansion
        (linearThreeRowParams p q d next) i j t h g x.1 := by
  have hOff :=
    linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) p q d next h g hp hCardP hCardQ hnext
  calc
    finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h g j t) x
        =
      compatibleConditionalBlockProjection
        (linearThreeRowParams p q d next) i j t h g x := by
        exact hOff x i j t hij hTargetActive
    _ =
      conditionalBlockProjection
        (linearThreeRowParams p q d next) i j t h g x.1 := rfl
    _ =
      projectedBlockExpansion
        (linearThreeRowParams p q d next) i j t h g x.1 := by
        unfold conditionalBlockProjection conditionalBlockAverage
        unfold projectedBlockExpansion
        exact
          transitionProb_mul_productAverage_eq_sum_signedCoeff_blockGenerator_all
            (P := P) (Q := Q) (linearThreeRowParams p q d next)
            (ell := ell) (m := m) (i := i) (j := j)
            (s := x.1.rowBCount i) (t := t)
            h g x.1 hCardP hCardQ
            (matchesRow_rowBCount (P := P) (Q := Q) (x.2 i))
            hTargetActive

/-- Section 5.3.2 Formula (4), in the exact diagonal/off-diagonal split used in
the manuscript, specialized to the linear three-row model. -/
theorem linearThreeRowParams_harmonicSector_intertwining_formula
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next))
    (i j : Fin 3) (t : Nat)
    (hTargetActive :
      t ∈ (linearThreeRowParams p q d next).activeCounts ell m j) :
    finiteCondExp
        (compatibleRowSigmaKey
          (P := P) (Q := Q) (linearThreeRowParams p q d next) i)
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h g j t) x =
      if i = j then
        compatibleBlockGenerator (linearThreeRowParams p q d next) h g j t x
      else
        projectedBlockExpansion
          (linearThreeRowParams p q d next) i j t h g x.1 := by
  by_cases hij : i = j
  · subst i
    rw [if_pos rfl]
    exact congrFun
      (harmonicSector_rowProjection_blockGenerator_self
        (P := P) (Q := Q) (linearThreeRowParams p q d next)
        (ell := ell) (m := m) h g j t) x
  · rw [if_neg hij]
    exact linearThreeRowParams_harmonicSector_intertwining_offDiagonal
      (P := P) (Q := Q) p q d next h g
      hp hCardP hCardQ hnext x hij hTargetActive

/-- Section 5.3.2 orthogonality transport bridge.  If a block on `row,s` is
orthogonal to every active source block of another harmonic pair on the same
row, then it is orthogonal to the target block on any row `row',t`.  The
off-diagonal case is exactly the conditional-expectation/self-adjointness
argument plus Formula (4). -/
theorem compatibleBlockGenerator_inner_eq_zero_of_same_row_active_inner_zero_linearThreeRowParams
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell ell' m m' : Nat}
    (h : Harmonic P ell) (h' : Harmonic P ell')
    (g : Harmonic Q m) (g' : Harmonic Q m')
    (row row' : Fin 3) (s t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hActive' :
      t ∈ (linearThreeRowParams p q d next).activeCounts ell' m' row')
    (hSameRow :
      ∀ u : Nat,
        u ∈ (linearThreeRowParams p q d next).activeCounts ell' m' row →
          finiteInner
            (compatibleBlockGenerator (linearThreeRowParams p q d next) h g row s)
            (compatibleBlockGenerator (linearThreeRowParams p q d next) h' g' row u) = 0) :
    finiteInner
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h g row s)
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h' g' row' t) = 0 := by
  classical
  let θ := linearThreeRowParams p q d next
  by_cases hrow : row = row'
  · subst row'
    exact hSameRow t hActive'
  · let f : CompatibleSignedAllocationState P Q θ → Rat :=
      compatibleBlockGenerator θ h g row s
    let kfun : CompatibleSignedAllocationState P Q θ → Rat :=
      compatibleBlockGenerator θ h' g' row' t
    let key := compatibleRowSigmaKey (P := P) (Q := Q) θ row
    have hSelf : finiteCondExp key f = f := by
      dsimp [f, key]
      exact compatible_finiteCondExp_rowSigmaKey_blockGenerator_self
        (P := P) (Q := Q) θ h g row s
    have hAdj :=
      finiteInner_finiteCondExp_eq_finiteCondExp_left
        (Ω := CompatibleSignedAllocationState P Q θ) key f kfun
    have hMove :
        finiteInner f kfun = finiteInner f (finiteCondExp key kfun) := by
      rw [hSelf] at hAdj
      exact hAdj.symm
    rw [hMove]
    have hCond :
        finiteCondExp key kfun =
          fun x : CompatibleSignedAllocationState P Q θ =>
            projectedBlockExpansion θ row row' t h' g' x.1 := by
      funext x
      dsimp [key, kfun]
      simpa [θ] using
        linearThreeRowParams_harmonicSector_intertwining_offDiagonal
          (P := P) (Q := Q) p q d next h' g'
          hp hCardP hCardQ hnext x hrow hActive'
    rw [hCond]
    have hExpansion :
        (fun x : CompatibleSignedAllocationState P Q θ =>
            projectedBlockExpansion θ row row' t h' g' x.1) =
          ∑ u ∈ θ.activeCounts ell' m' row,
            θ.signedProjectionCoeff ell' m' row u row' t •
              compatibleBlockGenerator θ h' g' row u := by
      funext x
      simp [projectedBlockExpansion, compatibleBlockGenerator, Finset.sum_apply,
        smul_eq_mul]
    rw [hExpansion, finiteInner_finset_sum_right]
    apply Finset.sum_eq_zero
    intro u hu
    rw [finiteInner_smul_right]
    have hZero : finiteInner f (compatibleBlockGenerator θ h' g' row u) = 0 := by
      dsimp [f]
      exact hSameRow u (by simpa [θ] using hu)
    rw [hZero, mul_zero]

/-- The same-row residual condition is enough for the full same-degree residual
condition in the concrete three-row model.  Raw same-row fine-block witnesses
are discharged by the already-proved Johnson fine-block orthogonality; all
other target rows are reached by the Section 5.3.2 conditional-expectation
transport bridge. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal_of_sameRowResidual_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hSameRowResidual :
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeSameRowResidualActiveBlockOrthogonal
        G P Q (linearThreeRowParams p q d next)) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal
      G P Q (linearThreeRowParams p q d next) := by
  classical
  intro idx idx' hidx hidx' hne hdeg row row' _hNoWitness
  let θ := linearThreeRowParams p q d next
  have hActive' :
      row'.1.2 ∈ θ.activeCounts idx'.1 idx'.2.1 row'.1.1 :=
    (SectorParams.mem_activeIndexFinset
      (θ := θ) (ell := idx'.1) (m := idx'.2.1)
      (i := row'.1.1) (s := row'.1.2)).mp row'.2
  have hSameRow :
      ∀ u : Nat,
        u ∈ θ.activeCounts idx'.1 idx'.2.1 row.1.1 →
          finiteInner
            (compatibleBlockGenerator θ
              idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
            (compatibleBlockGenerator θ
              idx'.2.2.1 idx'.2.2.2 row.1.1 u) = 0 := by
    intro u hu
    have hActiveLeft :
        row.1.2 ∈ θ.activeCounts idx.1 idx.2.1 row.1.1 :=
      (SectorParams.mem_activeIndexFinset
        (θ := θ) (ell := idx.1) (m := idx.2.1)
        (i := row.1.1) (s := row.1.2)).mp row.2
    by_cases hWitness :
        ∃ a b :
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineIndex
            G P Q θ,
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q θ a = idx ∧
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabel
              G P Q θ b = idx' ∧
            a.1 = b.1 ∧
            row.1.1 = a.1 ∧
            row.1.2 = a.2.1.1 ∧
            row.1.1 = b.1 ∧
            u = b.2.1.1
    · rcases hWitness with
        ⟨a, b, hlabel, hlabel', hrawRow, hrowLeft, hcountLeft,
          hrowRight, hcountRight⟩
      let rowRight : ActiveSectorIndex θ idx'.1 idx'.2.1 :=
        ⟨(row.1.1, u),
          (SectorParams.mem_activeIndexFinset
            (θ := θ) (ell := idx'.1) (m := idx'.2.1)
            (i := row.1.1) (s := u)).mpr hu⟩
      exact
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineBlockGenerator_inner_eq_zero_of_same_raw_row_witness_linearThreeRowParams
          (G := G) (P := P) (Q := Q)
          p q d next hp hCardP hCardQ hnext
          idx idx' a b hlabel hlabel' hne hrawRow
          row rowRight hrowLeft hcountLeft hrowRight hcountRight
    · exact
        hSameRowResidual idx idx'
          (by simpa [θ] using hidx)
          (by simpa [θ] using hidx')
          hne hdeg row.1.1 row.1.2 hActiveLeft u hu
          (by simpa [θ] using hWitness)
  exact
    compatibleBlockGenerator_inner_eq_zero_of_same_row_active_inner_zero_linearThreeRowParams
      (P := P) (Q := Q)
      p q d next
      idx.2.2.1 idx'.2.2.1 idx.2.2.2 idx'.2.2.2
      row.1.1 row'.1.1 row.1.2 row'.1.2
      hp hCardP hCardQ hnext
      (by simpa [θ] using hActive') hSameRow

/-- Different Johnson degree pairs give orthogonal active block generators in the
concrete linear three-row model, assuming only the degree-block Johnson slice
decomposition.  The same-row case is the direct tensor-product slice
orthogonality above; the off-row case conditions onto the first row and uses the
Section 5.3.2 signed-coefficient expansion. -/
theorem SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_active_degree_ne_linearThreeRowParams
    (B : SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell ell' m m' : Nat}
    (h : Harmonic P ell) (h' : Harmonic P ell')
    (g : Harmonic Q m) (g' : Harmonic Q m')
    (row row' : Fin 3) (s t : Nat)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hActive :
      s ∈ (linearThreeRowParams p q d next).activeCounts ell m row)
    (hActive' :
      t ∈ (linearThreeRowParams p q d next).activeCounts ell' m' row')
    (hdeg : (ell, m) ≠ (ell', m')) :
    finiteInner
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h g row s)
        (compatibleBlockGenerator (linearThreeRowParams p q d next) h' g' row' t) = 0 := by
  classical
  let θ := linearThreeRowParams p q d next
  by_cases hrow : row = row'
  · subst row'
    exact
      SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_same_row_active_degree_ne_linearThreeRowParams
        (B := B) P Q p q d next h h' g g' row s t
        hp hCardP hCardQ (hnext row) hActive hActive' hdeg
  · let f : CompatibleSignedAllocationState P Q θ → Rat :=
      compatibleBlockGenerator θ h g row s
    let kfun : CompatibleSignedAllocationState P Q θ → Rat :=
      compatibleBlockGenerator θ h' g' row' t
    let key := compatibleRowSigmaKey (P := P) (Q := Q) θ row
    have hSelf : finiteCondExp key f = f := by
      dsimp [f, key]
      exact compatible_finiteCondExp_rowSigmaKey_blockGenerator_self
        (P := P) (Q := Q) θ h g row s
    have hAdj :=
      finiteInner_finiteCondExp_eq_finiteCondExp_left
        (Ω := CompatibleSignedAllocationState P Q θ) key f kfun
    have hMove :
        finiteInner f kfun = finiteInner f (finiteCondExp key kfun) := by
      rw [hSelf] at hAdj
      exact hAdj.symm
    rw [hMove]
    have hCond :
        finiteCondExp key kfun =
          fun x : CompatibleSignedAllocationState P Q θ =>
            projectedBlockExpansion θ row row' t h' g' x.1 := by
      funext x
      dsimp [key, kfun]
      simpa [θ] using
        linearThreeRowParams_harmonicSector_intertwining_offDiagonal
          (P := P) (Q := Q) p q d next h' g'
          hp hCardP hCardQ hnext x hrow hActive'
    rw [hCond]
    have hExpansion :
        (fun x : CompatibleSignedAllocationState P Q θ =>
            projectedBlockExpansion θ row row' t h' g' x.1) =
          ∑ s' ∈ θ.activeCounts ell' m' row,
            θ.signedProjectionCoeff ell' m' row s' row' t •
              compatibleBlockGenerator θ h' g' row s' := by
      funext x
      simp [projectedBlockExpansion, compatibleBlockGenerator, Finset.sum_apply,
        smul_eq_mul]
    rw [hExpansion, finiteInner_finset_sum_right]
    apply Finset.sum_eq_zero
    intro s' hs'
    rw [finiteInner_smul_right]
    have hSame :
        finiteInner f (compatibleBlockGenerator θ h' g' row s') = 0 := by
      dsimp [f]
      simpa [θ] using
        SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_same_row_active_degree_ne_linearThreeRowParams
          (B := B) P Q p q d next h h' g g' row s s'
          hp hCardP hCardQ (hnext row) hActive
          (by simpa [θ] using hs') hdeg
    rw [hSame, mul_zero]

/-- For a coherent Johnson degree-block package, all residual active-block
orthogonality required by the row-space projection-resolution route is generated
internally in the linear three-row model.  Different degree pairs are
orthogonal by the degree-block Johnson decomposition; the same-degree residual
part is reduced to the vacuous same-row coherent-support statement above. -/
theorem SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_linearThreeRowParams
    (C : SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal
      (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
      P Q (linearThreeRowParams p q d next) := by
  classical
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineResidualActiveBlockOrthogonal_of_degreeBlockOrthogonal_sameDegreeResidual
      (G := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
      (P := P) (Q := Q) (θ := linearThreeRowParams p q d next)
      (by
        intro idx idx' hdeg row row'
        have hActive :
            row.1.2 ∈
              (linearThreeRowParams p q d next).activeCounts
                idx.1 idx.2.1 row.1.1 :=
          (SectorParams.mem_activeIndexFinset
            (θ := linearThreeRowParams p q d next)
            (ell := idx.1) (m := idx.2.1)
            (i := row.1.1) (s := row.1.2)).mp row.2
        have hActive' :
            row'.1.2 ∈
              (linearThreeRowParams p q d next).activeCounts
                idx'.1 idx'.2.1 row'.1.1 :=
          (SectorParams.mem_activeIndexFinset
            (θ := linearThreeRowParams p q d next)
            (ell := idx'.1) (m := idx'.2.1)
            (i := row'.1.1) (s := row'.1.2)).mp row'.2
        exact
          SliceJohnsonFullLiftedHarmonicDegreeBlockBasisData.compatibleBlockGenerator_inner_eq_zero_of_active_degree_ne_linearThreeRowParams
            (B := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toDegreeBlockBasisData C)
            P Q p q d next
            idx.2.2.1 idx'.2.2.1 idx.2.2.2 idx'.2.2.2
            row.1.1 row'.1.1 row.1.2 row'.1.2
            hp hCardP hCardQ hnext hActive hActive' hdeg)
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineSameDegreeResidualActiveBlockOrthogonal_of_sameRowResidual_linearThreeRowParams
        (G := SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.toFullData C)
        (P := P) (Q := Q)
        p q d next hp hCardP hCardQ hnext
        (SliceJohnsonFullLiftedHarmonicCoherentDegreeBlockBasisData.compatibleAllRowProductFineSameDegreeSameRowResidualActiveBlockOrthogonal_linearThreeRowParams
          (C := C) (P := P) (Q := Q)
          p q d next hCardP hCardQ))

theorem compatible_finiteCondExp_rowSigmaKey_blockGenerator_eq_rowProjectionBlockModel_on_state
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreementOnActive θ h g)
    (x : CompatibleSignedAllocationState P Q θ)
    (i j : Fin 3) (t : Nat)
    (hSourceActive : x.1.rowBCount i ∈ θ.activeCounts ell m i)
    (hTargetActive : t ∈ θ.activeCounts ell m j)
    (hTrans : θ.canTransition i (x.1.rowBCount i) j t) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleBlockGenerator θ h g j t) x =
      compatibleRowProjectionBlockModel θ i j t h g x := by
  by_cases hij : i = j
  · subst i
    rw [congrFun
      (compatible_finiteCondExp_rowSigmaKey_blockGenerator_self
        (P := P) (Q := Q) θ h g j t) x]
    simp [compatibleRowProjectionBlockModel]
  · rw [hOff x i j t hij hSourceActive hTargetActive hTrans]
    simp [compatibleRowProjectionBlockModel, hij]

theorem compatible_finiteCondExp_rowSigmaKey_blockGenerator_eq_rowProjectionBlockModel_on_state_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (x : CompatibleSignedAllocationState P Q θ)
    (i j : Fin 3) (t : Nat)
    (hTargetActive : t ∈ θ.activeCounts ell m j) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleBlockGenerator θ h g j t) x =
      compatibleRowProjectionBlockModel θ i j t h g x := by
  by_cases hij : i = j
  · subst i
    rw [congrFun
      (compatible_finiteCondExp_rowSigmaKey_blockGenerator_self
        (P := P) (Q := Q) θ h g j t) x]
    simp [compatibleRowProjectionBlockModel]
  · rw [hOff x i j t hij hTargetActive]
    simp [compatibleRowProjectionBlockModel, hij]

theorem compatible_finiteCondExp_rowSigmaKey_sectorCombination_eq_sum_rowProjectionBlockModel_on_state
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreementOnActive θ h g)
    (i : Fin 3) (coeff : Fin 3 → Nat → Rat)
    (x : CompatibleSignedAllocationState P Q θ)
    (hSourceActive : x.1.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        θ.canTransition i (x.1.rowBCount i) j t) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleSectorCombination θ h g coeff) x =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
  calc
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleSectorCombination θ h g coeff) x =
      (finiteCondExpLinear (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleSectorCombination θ h g coeff)) x := rfl
    _ =
      (finiteCondExpLinear (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t • compatibleBlockGenerator θ h g j t)) x := by
        rw [compatibleSectorCombination_eq_sum_smul_blockGenerator
          (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff]
    _ =
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t •
          finiteCondExpLinear (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
            (compatibleBlockGenerator θ h g j t)) x := by
        have hLinear :
            finiteCondExpLinear (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
            (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
              coeff j t • compatibleBlockGenerator θ h g j t) =
            (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
              coeff j t •
                finiteCondExpLinear
                  (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
                  (compatibleBlockGenerator θ h g j t)) := by
          simp
        exact congrFun hLinear x
    _ =
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t •
          finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
            (compatibleBlockGenerator θ h g j t)) x := rfl
    _ =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
        simp only [Finset.sum_apply, Pi.smul_apply]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro t ht
        rw [compatible_finiteCondExp_rowSigmaKey_blockGenerator_eq_rowProjectionBlockModel_on_state
          (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff x i j t
          hSourceActive ht (hTrans j t ht)]
        simp

theorem compatible_finiteCondExp_rowSigmaKey_sectorCombination_eq_sum_rowProjectionBlockModel_on_state_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (i : Fin 3) (coeff : Fin 3 → Nat → Rat)
    (x : CompatibleSignedAllocationState P Q θ) :
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleSectorCombination θ h g coeff) x =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
  calc
    finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleSectorCombination θ h g coeff) x =
      (finiteCondExpLinear (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleSectorCombination θ h g coeff)) x := rfl
    _ =
      (finiteCondExpLinear (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t • compatibleBlockGenerator θ h g j t)) x := by
        rw [compatibleSectorCombination_eq_sum_smul_blockGenerator
          (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff]
    _ =
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t •
          finiteCondExpLinear (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
            (compatibleBlockGenerator θ h g j t)) x := by
        have hLinear :
            finiteCondExpLinear (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
            (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
              coeff j t • compatibleBlockGenerator θ h g j t) =
            (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
              coeff j t •
                finiteCondExpLinear
                  (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
                  (compatibleBlockGenerator θ h g j t)) := by
          simp
        exact congrFun hLinear x
    _ =
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t •
          finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
            (compatibleBlockGenerator θ h g j t)) x := rfl
    _ =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
        simp only [Finset.sum_apply, Pi.smul_apply]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro t ht
        rw [compatible_finiteCondExp_rowSigmaKey_blockGenerator_eq_rowProjectionBlockModel_on_state_all
          (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff x i j t ht]
        simp

theorem sum_compatibleRowProjectionBlockModel_eq_threeProjectionBlockOperator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : CompatibleSignedAllocationState P Q θ) :
    (∑ i : Fin 3, compatibleRowProjectionBlockModel θ i j t h g x) =
      threeProjectionBlockOperator θ j t h g x.1 := by
  unfold threeProjectionBlockOperator
  rw [sum_univ_eq_self_add_ne j
    (fun i : Fin 3 => compatibleRowProjectionBlockModel θ i j t h g x)]
  dsimp [compatibleRowProjectionBlockModel, compatibleBlockGenerator,
    compatibleConditionalBlockProjection]
  simp only [if_true]
  apply congrArg (fun z => blockGenerator h g j t x.1 + z)
  apply Finset.sum_congr rfl
  intro i hi
  have hij : ¬i = j := by simpa using hi
  simp [hij, compatibleConditionalBlockProjection]

theorem compatibleThreeProjectionSectorModelAgreement_of_offDiagonalBlockProjectionAgreement
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreementOnActive θ h g)
    (hActive :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ i : Fin 3, x.1.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ i j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
          θ.canTransition i (x.1.rowBCount i) j t) :
    ∀ coeff : Fin 3 → Nat → Rat,
      compatibleSignedThreeProjectionAverageLinear θ
          (compatibleSectorCombination θ h g coeff) =
        ((1 : Rat) / 3) • compatibleThreeProjectionSectorOperator θ h g coeff := by
  intro coeff
  funext x
  change
    (∑ i : Fin 3,
      finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleSectorCombination θ h g coeff) x) / 3 =
      ((1 : Rat) / 3) *
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * threeProjectionBlockOperator θ j t h g x.1)
  have hCondSum :
      (∑ i : Fin 3,
        finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
          (compatibleSectorCombination θ h g coeff) x) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [compatible_finiteCondExp_rowSigmaKey_sectorCombination_eq_sum_rowProjectionBlockModel_on_state
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff i coeff x
      (hActive x i)
      (fun j t ht => hTrans x i j t ht)]
  have hSwap :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * compatibleRowProjectionBlockModel θ i j t h g x) =
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * threeProjectionBlockOperator θ j t h g x.1 := by
    calc
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * compatibleRowProjectionBlockModel θ i j t h g x)
          =
        ∑ j : Fin 3, ∑ i : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
          rw [Finset.sum_comm]
      _ =
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j, ∑ i : Fin 3,
          coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
      _ =
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t *
            ∑ i : Fin 3, compatibleRowProjectionBlockModel θ i j t h g x := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.mul_sum]
      _ =
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * threeProjectionBlockOperator θ j t h g x.1 := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro t _
          rw [sum_compatibleRowProjectionBlockModel_eq_threeProjectionBlockOperator
            (P := P) (Q := Q) θ (ell := ell) (m := m) j t h g x]
  rw [hCondSum, hSwap]
  ring

theorem compatibleThreeProjectionSectorModelAgreement_of_offDiagonalBlockProjectionAgreement_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g) :
    ∀ coeff : Fin 3 → Nat → Rat,
      compatibleSignedThreeProjectionAverageLinear θ
          (compatibleSectorCombination θ h g coeff) =
        ((1 : Rat) / 3) • compatibleThreeProjectionSectorOperator θ h g coeff := by
  intro coeff
  funext x
  change
    (∑ i : Fin 3,
      finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
        (compatibleSectorCombination θ h g coeff) x) / 3 =
      ((1 : Rat) / 3) *
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * threeProjectionBlockOperator θ j t h g x.1)
  have hCondSum :
      (∑ i : Fin 3,
        finiteCondExp (compatibleRowSigmaKey (P := P) (Q := Q) θ i)
          (compatibleSectorCombination θ h g coeff) x) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [compatible_finiteCondExp_rowSigmaKey_sectorCombination_eq_sum_rowProjectionBlockModel_on_state_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff i coeff x]
  have hSwap :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * compatibleRowProjectionBlockModel θ i j t h g x) =
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * threeProjectionBlockOperator θ j t h g x.1 := by
    calc
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * compatibleRowProjectionBlockModel θ i j t h g x)
          =
        ∑ j : Fin 3, ∑ i : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
          rw [Finset.sum_comm]
      _ =
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j, ∑ i : Fin 3,
          coeff j t * compatibleRowProjectionBlockModel θ i j t h g x := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
      _ =
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t *
            ∑ i : Fin 3, compatibleRowProjectionBlockModel θ i j t h g x := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.mul_sum]
      _ =
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * threeProjectionBlockOperator θ j t h g x.1 := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro t _
          rw [sum_compatibleRowProjectionBlockModel_eq_threeProjectionBlockOperator
            (P := P) (Q := Q) θ (ell := ell) (m := m) j t h g x]
  rw [hCondSum, hSwap]
  ring

def OffDiagonalBlockProjectionAgreement
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m) : Prop :=
  ∀ i j : Fin 3, ∀ t : Nat,
    i ≠ j →
      t ∈ θ.activeCounts ell m j →
        finiteCondExp (rowSigmaKey (P := P) (Q := Q) i)
            (blockGenerator h g j t) =
          conditionalBlockProjection θ i j t h g

theorem finiteCondExp_rowSigmaKey_blockGenerator_eq_rowProjectionBlockModel
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : OffDiagonalBlockProjectionAgreement θ h g)
    (i j : Fin 3) (t : Nat)
    (hActive : t ∈ θ.activeCounts ell m j) :
    finiteCondExp (rowSigmaKey (P := P) (Q := Q) i)
        (blockGenerator h g j t) =
      rowProjectionBlockModel θ i j t h g := by
  by_cases hij : i = j
  · subst i
    simp [rowProjectionBlockModel,
      finiteCondExp_rowSigmaKey_blockGenerator_self (P := P) (Q := Q) h g j t]
  · simp [rowProjectionBlockModel, hij, hOff i j t hij hActive]

theorem finiteCondExp_rowSigmaKey_sectorCombination_eq_sum_rowProjectionBlockModel
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : OffDiagonalBlockProjectionAgreement θ h g)
    (i : Fin 3) (coeff : Fin 3 → Nat → Rat) :
    finiteCondExp (rowSigmaKey (P := P) (Q := Q) i)
        (sectorCombination θ h g coeff) =
      fun x =>
        ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t * rowProjectionBlockModel θ i j t h g x := by
  funext x
  calc
    finiteCondExp (rowSigmaKey (P := P) (Q := Q) i)
        (sectorCombination θ h g coeff) x =
      (finiteCondExpLinear (rowSigmaKey (P := P) (Q := Q) i)
        (sectorCombination θ h g coeff)) x := rfl
    _ =
      (finiteCondExpLinear (rowSigmaKey (P := P) (Q := Q) i)
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          coeff j t • blockGenerator h g j t)) x := by
        rw [sectorCombination_eq_sum_smul_blockGenerator
          (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff]
    _ =
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t •
          finiteCondExpLinear (rowSigmaKey (P := P) (Q := Q) i)
            (blockGenerator h g j t)) x := by
        have hLinear :
            finiteCondExpLinear (rowSigmaKey (P := P) (Q := Q) i)
            (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
              coeff j t • blockGenerator h g j t) =
            (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
              coeff j t •
                finiteCondExpLinear (rowSigmaKey (P := P) (Q := Q) i)
                  (blockGenerator h g j t)) := by
          simp
        exact congrFun hLinear x
    _ =
      (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t •
          finiteCondExp (rowSigmaKey (P := P) (Q := Q) i)
            (blockGenerator h g j t)) x := rfl
    _ =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * rowProjectionBlockModel θ i j t h g x := by
        simp only [Finset.sum_apply, Pi.smul_apply]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro t ht
        rw [finiteCondExp_rowSigmaKey_blockGenerator_eq_rowProjectionBlockModel
          (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff i j t ht]
        simp

theorem sum_rowProjectionBlockModel_eq_threeProjectionBlockOperator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} (j : Fin 3) (t : Nat)
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q) :
    (∑ i : Fin 3, rowProjectionBlockModel θ i j t h g x) =
      threeProjectionBlockOperator θ j t h g x := by
  unfold threeProjectionBlockOperator
  rw [sum_univ_eq_self_add_ne j
    (fun i : Fin 3 => rowProjectionBlockModel θ i j t h g x)]
  dsimp [rowProjectionBlockModel]
  simp only [if_true]
  apply congrArg (fun z => blockGenerator h g j t x + z)
  apply Finset.sum_congr rfl
  intro i hi
  have hij : ¬i = j := by simpa using hi
  simp [hij]

theorem conditionalBlockAverage_eq_sum_signedCoeff_blockGenerator
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat : x.rowCompatible θ i)
    (hActive : x.rowBCount i ∈ θ.activeCounts ell m i)
    (hEll : ell ≤ θ.aSize j t) (hM : m ≤ t)
    (hTrans : θ.canTransition i (x.rowBCount i) j t) :
    conditionalBlockAverage θ i j t h g x =
      projectedBlockExpansion θ i j t h g x := by
  unfold conditionalBlockAverage
  unfold projectedBlockExpansion
  exact transitionProb_mul_productAverage_eq_sum_signedCoeff_blockGenerator
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (s := x.rowBCount i) (t := t) h g x hCardP hCardQ hActive
    (matchesRow_rowBCount (P := P) (Q := Q) hCompat) hEll hM hTrans

theorem conditionalBlockAverage_eq_sum_signedCoeff_blockGenerator_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat : x.rowCompatible θ i)
    (hTargetActive : t ∈ θ.activeCounts ell m j) :
    conditionalBlockAverage θ i j t h g x =
      projectedBlockExpansion θ i j t h g x := by
  unfold conditionalBlockAverage
  unfold projectedBlockExpansion
  exact transitionProb_mul_productAverage_eq_sum_signedCoeff_blockGenerator_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (s := x.rowBCount i) (t := t) h g x hCardP hCardQ
    (matchesRow_rowBCount (P := P) (Q := Q) hCompat) hTargetActive

theorem conditionalBlockProjection_eq_projectedBlockExpansion_on_state
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat : x.rowCompatible θ i)
    (hActive : x.rowBCount i ∈ θ.activeCounts ell m i)
    (hTargetActive : t ∈ θ.activeCounts ell m j)
    (hTrans : θ.canTransition i (x.rowBCount i) j t) :
    conditionalBlockProjection θ i j t h g x =
      projectedBlockExpansion θ i j t h g x := by
  unfold conditionalBlockProjection
  exact conditionalBlockAverage_eq_sum_signedCoeff_blockGenerator
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (t := t) h g x hCardP hCardQ hCompat hActive
    (SectorParams.active_ell_le_aSize_of_mem_activeCounts (θ := θ)
      (ell := ell) (m := m) (i := j) (s := t) hTargetActive)
    (SectorParams.active_m_le_count_of_mem_activeCounts (θ := θ)
      (ell := ell) (m := m) (i := j) (s := t) hTargetActive)
    hTrans

theorem conditionalBlockProjection_eq_projectedBlockExpansion_on_state_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {i j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat : x.rowCompatible θ i)
    (hTargetActive : t ∈ θ.activeCounts ell m j) :
    conditionalBlockProjection θ i j t h g x =
      projectedBlockExpansion θ i j t h g x := by
  unfold conditionalBlockProjection
  exact conditionalBlockAverage_eq_sum_signedCoeff_blockGenerator_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (t := t) h g x hCardP hCardQ hCompat hTargetActive

theorem threeProjectionBlockOperator_eq_threeProjectionBlockExpansion_on_state
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hTargetActive : t ∈ θ.activeCounts ell m j)
    (hCompat : ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i)
    (hActive : ∀ i : Fin 3, i ≠ j → x.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans : ∀ i : Fin 3, i ≠ j → θ.canTransition i (x.rowBCount i) j t) :
    threeProjectionBlockOperator θ j t h g x =
      threeProjectionBlockExpansion θ j t h g x := by
  unfold threeProjectionBlockOperator threeProjectionBlockExpansion
  apply congrArg (fun z => blockGenerator h g j t x + z)
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i ≠ j := by simpa using hi
  exact conditionalBlockProjection_eq_projectedBlockExpansion_on_state
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (t := t) h g x hCardP hCardQ (hCompat i hne) (hActive i hne)
    hTargetActive (hTrans i hne)

theorem threeProjectionBlockOperator_eq_threeProjectionBlockExpansion_on_state_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hTargetActive : t ∈ θ.activeCounts ell m j)
    (hCompat : ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i) :
    threeProjectionBlockOperator θ j t h g x =
      threeProjectionBlockExpansion θ j t h g x := by
  unfold threeProjectionBlockOperator threeProjectionBlockExpansion
  apply congrArg (fun z => blockGenerator h g j t x + z)
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i ≠ j := by simpa using hi
  exact conditionalBlockProjection_eq_projectedBlockExpansion_on_state_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) (i := i) (j := j)
    (t := t) h g x hCardP hCardQ (hCompat i hne) hTargetActive

theorem threeProjectionBlockOperator_eq_sectorCombination_basisAction_on_state
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hTargetActive : t ∈ θ.activeCounts ell m j)
    (hCompat : ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i)
    (hActive : ∀ i : Fin 3, i ≠ j → x.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans : ∀ i : Fin 3, i ≠ j → θ.canTransition i (x.rowBCount i) j t) :
    threeProjectionBlockOperator θ j t h g x =
      sectorCombination θ h g (sectorBasisActionCoeff θ ell m j t) x := by
  rw [threeProjectionBlockOperator_eq_threeProjectionBlockExpansion_on_state
    (P := P) (Q := Q) θ (ell := ell) (m := m) (j := j) (t := t)
    h g x hCardP hCardQ hTargetActive hCompat hActive hTrans]
  exact threeProjectionBlockExpansion_eq_sectorCombination_basisAction
    (P := P) (Q := Q) θ (ell := ell) (m := m) (j := j) (t := t)
    h g x hTargetActive

theorem threeProjectionBlockOperator_eq_sectorCombination_basisAction_on_state_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hTargetActive : t ∈ θ.activeCounts ell m j)
    (hCompat : ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i) :
    threeProjectionBlockOperator θ j t h g x =
      sectorCombination θ h g (sectorBasisActionCoeff θ ell m j t) x := by
  rw [threeProjectionBlockOperator_eq_threeProjectionBlockExpansion_on_state_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) (j := j) (t := t)
    h g x hCardP hCardQ hTargetActive hCompat]
  exact threeProjectionBlockExpansion_eq_sectorCombination_basisAction
    (P := P) (Q := Q) θ (ell := ell) (m := m) (j := j) (t := t)
    h g x hTargetActive

theorem threeProjectionBlockOperator_mem_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hTargetActive : t ∈ θ.activeCounts ell m j)
    (hCompat :
      ∀ x : SignedAllocationState P Q, ∀ i : Fin 3,
        i ≠ j → x.rowCompatible θ i)
    (hActive :
      ∀ x : SignedAllocationState P Q, ∀ i : Fin 3,
        i ≠ j → x.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ x : SignedAllocationState P Q, ∀ i : Fin 3,
        i ≠ j → θ.canTransition i (x.rowBCount i) j t) :
    threeProjectionBlockOperator θ j t h g ∈
      harmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorBasisActionCoeff θ ell m j t, ?_⟩
  funext x
  exact (threeProjectionBlockOperator_eq_sectorCombination_basisAction_on_state
    (P := P) (Q := Q) θ (ell := ell) (m := m) (j := j) (t := t)
    h g x hCardP hCardQ hTargetActive (hCompat x) (hActive x) (hTrans x)).symm

theorem threeProjectionBlockOperator_mem_harmonicPairSectorSubmodule_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat} {j : Fin 3} {t : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hTargetActive : t ∈ θ.activeCounts ell m j)
    (hCompat :
      ∀ x : SignedAllocationState P Q, ∀ i : Fin 3,
        i ≠ j → x.rowCompatible θ i) :
    threeProjectionBlockOperator θ j t h g ∈
      harmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorBasisActionCoeff θ ell m j t, ?_⟩
  funext x
  exact (threeProjectionBlockOperator_eq_sectorCombination_basisAction_on_state_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) (j := j) (t := t)
    h g x hCardP hCardQ hTargetActive (hCompat x)).symm

theorem threeProjectionSectorOperator_eq_sectorCombination_sectorCoeffAction_on_state
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat :
      ∀ j : Fin 3, ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i)
    (hActive :
      ∀ j : Fin 3, ∀ i : Fin 3,
        i ≠ j → x.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        ∀ i : Fin 3, i ≠ j →
          θ.canTransition i (x.rowBCount i) j t) :
    threeProjectionSectorOperator θ h g coeff x =
      sectorCombination θ h g (sectorCoeffAction θ ell m coeff) x := by
  unfold threeProjectionSectorOperator
  calc
    (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * threeProjectionBlockOperator θ j t h g x)
        =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t *
          sectorCombination θ h g (sectorBasisActionCoeff θ ell m j t) x := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro t ht
        rw [threeProjectionBlockOperator_eq_sectorCombination_basisAction_on_state
          (P := P) (Q := Q) θ (ell := ell) (m := m)
          (j := j) (t := t) h g x hCardP hCardQ ht
          (hCompat j) (hActive j) (hTrans j t ht)]
    _ =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * sectorBasisColumnExpansion θ j t h g x := by
        rfl
    _ = sectorCombination θ h g (sectorCoeffAction θ ell m coeff) x := by
        exact (sectorCombination_sectorCoeffAction
          (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff x).symm

theorem threeProjectionSectorOperator_eq_sectorCombination_sectorCoeffAction_on_state_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat :
      ∀ j : Fin 3, ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i) :
    threeProjectionSectorOperator θ h g coeff x =
      sectorCombination θ h g (sectorCoeffAction θ ell m coeff) x := by
  unfold threeProjectionSectorOperator
  calc
    (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * threeProjectionBlockOperator θ j t h g x)
        =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t *
          sectorCombination θ h g (sectorBasisActionCoeff θ ell m j t) x := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro t ht
        rw [threeProjectionBlockOperator_eq_sectorCombination_basisAction_on_state_all
          (P := P) (Q := Q) θ (ell := ell) (m := m)
          (j := j) (t := t) h g x hCardP hCardQ ht (hCompat j)]
    _ =
      ∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
        coeff j t * sectorBasisColumnExpansion θ j t h g x := by
        rfl
    _ = sectorCombination θ h g (sectorCoeffAction θ ell m coeff) x := by
        exact (sectorCombination_sectorCoeffAction
          (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff x).symm

theorem compatibleThreeProjectionSectorOperator_eq_compatibleSectorCombination_sectorCoeffAction_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard) :
    compatibleThreeProjectionSectorOperator θ h g coeff =
      compatibleSectorCombination θ h g (sectorCoeffAction θ ell m coeff) := by
  funext x
  simpa [compatibleThreeProjectionSectorOperator, compatibleSectorCombination] using
    threeProjectionSectorOperator_eq_sectorCombination_sectorCoeffAction_on_state_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff x.1
      hCardP hCardQ (fun _j i _hij => x.2 i)

theorem compatibleSignedThreeProjectionAverageLinear_activeSectorCombination_intertwines_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (coeff : ActiveSectorIndex θ ell m → Rat) :
    compatibleSignedThreeProjectionAverageLinear θ
        (compatibleActiveSectorCombinationLinear θ h g coeff) =
      ((1 : Rat) / 3) •
        compatibleActiveSectorCombinationLinear θ h g
          (activeSectorCoeffActionLinear θ ell m coeff) := by
  let fullCoeff := activeCoeffToFull θ ell m coeff
  have hModel :=
    compatibleThreeProjectionSectorModelAgreement_of_offDiagonalBlockProjectionAgreement_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff fullCoeff
  have hSector :=
    compatibleThreeProjectionSectorOperator_eq_compatibleSectorCombination_sectorCoeffAction_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g fullCoeff
      hCardP hCardQ
  have hActive :
      compatibleSectorCombination θ h g
          (sectorCoeffAction θ ell m fullCoeff) =
        compatibleActiveSectorCombinationLinear θ h g
          (activeSectorCoeffActionLinear θ ell m coeff) := by
    change compatibleSectorCombination θ h g
        (sectorCoeffAction θ ell m fullCoeff) =
      compatibleSectorCombination θ h g
        (activeCoeffToFull θ ell m
          (activeSectorCoeffActionLinear θ ell m coeff))
    exact compatibleSectorCombination_congr_active
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g
      (by
        intro i s hs
        rw [activeCoeffToFull_apply_active
          (θ := θ)
          (coeff := activeSectorCoeffActionLinear θ ell m coeff) hs]
        simp [fullCoeff])
  calc
    compatibleSignedThreeProjectionAverageLinear θ
        (compatibleActiveSectorCombinationLinear θ h g coeff)
        =
      compatibleSignedThreeProjectionAverageLinear θ
        (compatibleSectorCombination θ h g fullCoeff) := rfl
    _ = ((1 : Rat) / 3) •
        compatibleThreeProjectionSectorOperator θ h g fullCoeff := hModel
    _ = ((1 : Rat) / 3) •
        compatibleSectorCombination θ h g
          (sectorCoeffAction θ ell m fullCoeff) := by
        rw [hSector]
    _ = ((1 : Rat) / 3) •
        compatibleActiveSectorCombinationLinear θ h g
          (activeSectorCoeffActionLinear θ ell m coeff) := by
        rw [hActive]

/-- Realified form of the active-sector intertwining identity.  This transports
the rational Section 5.3.2 calculation to arbitrary real coefficient vectors,
which is the bridge needed for canonical real spectral arguments. -/
theorem compatibleSignedThreeProjectionAverageReal_activeSectorCombination_intertwines_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (coeff : ActiveSectorIndex θ ell m → ℝ) :
    ratLinearMapRealExtension
        (compatibleSignedThreeProjectionAverageLinear θ)
        (ratLinearMapRealExtension
          (compatibleActiveSectorCombinationLinear θ h g) coeff) =
      ((1 : ℝ) / 3) •
        ratLinearMapRealExtension
          (compatibleActiveSectorCombinationLinear θ h g)
          (ratLinearMapRealExtension
            (activeSectorCoeffActionLinear θ ell m) coeff) := by
  classical
  let T := compatibleSignedThreeProjectionAverageLinear
    (P := P) (Q := Q) θ
  let L := compatibleActiveSectorCombinationLinear
    (P := P) (Q := Q) θ h g
  let Mlin := activeSectorCoeffActionLinear θ ell m
  have hMap : T.comp L = ((1 : Rat) / 3) • (L.comp Mlin) := by
    apply LinearMap.ext
    intro coeffRat
    exact compatibleSignedThreeProjectionAverageLinear_activeSectorCombination_intertwines_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g
      hOff hCardP hCardQ coeffRat
  calc
    ratLinearMapRealExtension T (ratLinearMapRealExtension L coeff)
        =
      ratLinearMapRealExtension (T.comp L) coeff := by
        have hComp :=
          congrArg (fun A => A coeff)
            (ratLinearMapRealExtension_comp T L)
        exact hComp.symm
    _ = ratLinearMapRealExtension (((1 : Rat) / 3) • (L.comp Mlin)) coeff := by
        rw [hMap]
    _ =
      (((1 : Rat) / 3 : Rat) : ℝ) •
        ratLinearMapRealExtension (L.comp Mlin) coeff := by
        have hSmul :=
          congrArg (fun A => A coeff)
            (ratLinearMapRealExtension_smul ((1 : Rat) / 3) (L.comp Mlin))
        exact hSmul
    _ =
      ((1 : ℝ) / 3) •
        ratLinearMapRealExtension (L.comp Mlin) coeff := by
        norm_num
    _ =
      ((1 : ℝ) / 3) •
        ((ratLinearMapRealExtension L).comp
          (ratLinearMapRealExtension Mlin)) coeff := by
        congr 1
        have hComp :=
          congrArg (fun A => A coeff)
            (ratLinearMapRealExtension_comp L Mlin)
        exact hComp
    _ =
      ((1 : ℝ) / 3) •
        ratLinearMapRealExtension L
          (ratLinearMapRealExtension Mlin coeff) := rfl

theorem threeProjectionSectorOperator_eq_affine_sectorCombination_of_offDiagonal_eigen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    {epsilon mu : Rat}
    (hParity : (-1 : Rat) ^ (ell + m) = epsilon)
    (hOffEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          θ.offDiagonalCoeff ell m i s j t * coeff j t) =
            mu * coeff i s)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat :
      ∀ j : Fin 3, ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i)
    (hActive :
      ∀ j : Fin 3, ∀ i : Fin 3,
        i ≠ j → x.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        ∀ i : Fin 3, i ≠ j →
          θ.canTransition i (x.rowBCount i) j t) :
    threeProjectionSectorOperator θ h g coeff x =
      (1 + epsilon * mu) * sectorCombination θ h g coeff x := by
  rw [threeProjectionSectorOperator_eq_sectorCombination_sectorCoeffAction_on_state
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff x
    hCardP hCardQ hCompat hActive hTrans]
  unfold sectorCombination
  calc
    (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
      sectorCoeffAction θ ell m coeff i s * blockGenerator h g i s x)
        =
      ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
        ((1 + epsilon * mu) * coeff i s) * blockGenerator h g i s x := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro s hs
        rw [sectorCoeffAction_eq_affine_of_offDiagonal_eigen_on_active
          (θ := θ) (ell := ell) (m := m) (epsilon := epsilon) (mu := mu)
          (coeff := coeff) hParity hOffEig hs]
    _ =
      (1 + epsilon * mu) *
        (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
          coeff i s * blockGenerator h g i s x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring

theorem threeProjectionSectorOperator_eq_affine_sectorCombination_of_offDiagonal_eigen_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    {epsilon mu : Rat}
    (hParity : (-1 : Rat) ^ (ell + m) = epsilon)
    (hOffEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          θ.offDiagonalCoeff ell m i s j t * coeff j t) =
            mu * coeff i s)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat :
      ∀ j : Fin 3, ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i) :
    threeProjectionSectorOperator θ h g coeff x =
      (1 + epsilon * mu) * sectorCombination θ h g coeff x := by
  rw [threeProjectionSectorOperator_eq_sectorCombination_sectorCoeffAction_on_state_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff x
    hCardP hCardQ hCompat]
  unfold sectorCombination
  calc
    (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
      sectorCoeffAction θ ell m coeff i s * blockGenerator h g i s x)
        =
      ∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
        ((1 + epsilon * mu) * coeff i s) * blockGenerator h g i s x := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro s hs
        rw [sectorCoeffAction_eq_affine_of_offDiagonal_eigen_on_active
          (θ := θ) (ell := ell) (m := m) (epsilon := epsilon) (mu := mu)
          (coeff := coeff) hParity hOffEig hs]
    _ =
      (1 + epsilon * mu) *
        (∑ i : Fin 3, ∑ s ∈ θ.activeCounts ell m i,
          coeff i s * blockGenerator h g i s x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring

theorem threeProjectionSectorOperator_eq_lambda_sectorCombination_of_offDiagonal_eigen
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    {epsilon mu lambdaS : Rat}
    (hParity : (-1 : Rat) ^ (ell + m) = epsilon)
    (hOffEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          θ.offDiagonalCoeff ell m i s j t * coeff j t) =
            mu * coeff i s)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat :
      ∀ j : Fin 3, ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i)
    (hActive :
      ∀ j : Fin 3, ∀ i : Fin 3,
        i ≠ j → x.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
        ∀ i : Fin 3, i ≠ j →
          θ.canTransition i (x.rowBCount i) j t) :
    threeProjectionSectorOperator θ h g coeff x =
      lambdaS * sectorCombination θ h g coeff x := by
  rw [threeProjectionSectorOperator_eq_affine_sectorCombination_of_offDiagonal_eigen
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff
    hParity hOffEig x hCardP hCardQ hCompat hActive hTrans]
  rw [hLambdaS]

theorem threeProjectionSectorOperator_eq_lambda_sectorCombination_of_offDiagonal_eigen_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    {epsilon mu lambdaS : Rat}
    (hParity : (-1 : Rat) ^ (ell + m) = epsilon)
    (hOffEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          θ.offDiagonalCoeff ell m i s j t * coeff j t) =
            mu * coeff i s)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (x : SignedAllocationState P Q)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat :
      ∀ j : Fin 3, ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i) :
    threeProjectionSectorOperator θ h g coeff x =
      lambdaS * sectorCombination θ h g coeff x := by
  rw [threeProjectionSectorOperator_eq_affine_sectorCombination_of_offDiagonal_eigen_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff
    hParity hOffEig x hCardP hCardQ hCompat]
  rw [hLambdaS]

theorem threeProjectionSectorOperator_mem_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat :
      ∀ x : SignedAllocationState P Q,
        ∀ j : Fin 3, ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i)
    (hActive :
      ∀ x : SignedAllocationState P Q,
        ∀ j : Fin 3, ∀ i : Fin 3,
          i ≠ j → x.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ x : SignedAllocationState P Q,
        ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
          ∀ i : Fin 3, i ≠ j →
            θ.canTransition i (x.rowBCount i) j t) :
    threeProjectionSectorOperator θ h g coeff ∈
      harmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorCoeffAction θ ell m coeff, ?_⟩
  funext x
  exact (threeProjectionSectorOperator_eq_sectorCombination_sectorCoeffAction_on_state
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff x
    hCardP hCardQ (hCompat x) (hActive x) (hTrans x)).symm

theorem threeProjectionSectorOperator_mem_harmonicPairSectorSubmodule_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hCompat :
      ∀ x : SignedAllocationState P Q,
        ∀ j : Fin 3, ∀ i : Fin 3, i ≠ j → x.rowCompatible θ i) :
    threeProjectionSectorOperator θ h g coeff ∈
      harmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorCoeffAction θ ell m coeff, ?_⟩
  funext x
  exact (threeProjectionSectorOperator_eq_sectorCombination_sectorCoeffAction_on_state_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff x
    hCardP hCardQ (hCompat x)).symm

theorem compatibleThreeProjectionSectorOperator_mem_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hActive :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ j : Fin 3, ∀ i : Fin 3,
          i ≠ j → x.1.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
          ∀ i : Fin 3, i ≠ j →
            θ.canTransition i (x.1.rowBCount i) j t) :
    compatibleThreeProjectionSectorOperator θ h g coeff ∈
      compatibleHarmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorCoeffAction θ ell m coeff, ?_⟩
  funext x
  exact (threeProjectionSectorOperator_eq_sectorCombination_sectorCoeffAction_on_state
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff x.1
    hCardP hCardQ
    (fun _j i _hij => x.2 i)
    (hActive x)
    (hTrans x)).symm

theorem compatibleThreeProjectionSectorOperator_mem_harmonicPairSectorSubmodule_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard) :
    compatibleThreeProjectionSectorOperator θ h g coeff ∈
      compatibleHarmonicPairSectorSubmodule θ h g := by
  refine ⟨sectorCoeffAction θ ell m coeff, ?_⟩
  funext x
  exact (threeProjectionSectorOperator_eq_sectorCombination_sectorCoeffAction_on_state_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff x.1
    hCardP hCardQ
    (fun _j i _hij => x.2 i)).symm

theorem compatibleSignedThreeProjectionAverageLinear_sectorCombination_eq_lambda_of_offDiagonal_eigen_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (coeff : Fin 3 → Nat → Rat)
    {epsilon mu lambdaS lambdaK : Rat}
    (hParity : (-1 : Rat) ^ (ell + m) = epsilon)
    (hOffEig :
      ∀ i : Fin 3, ∀ s ∈ θ.activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈ θ.activeCounts ell m j,
          θ.offDiagonalCoeff ell m i s j t * coeff j t) =
            mu * coeff i s)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard) :
    compatibleSignedThreeProjectionAverageLinear θ
        (compatibleSectorCombination θ h g coeff) =
      fun x => lambdaK * compatibleSectorCombination θ h g coeff x := by
  funext x
  have hModel := congrFun
    (compatibleThreeProjectionSectorModelAgreement_of_offDiagonalBlockProjectionAgreement_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff coeff) x
  have hSector :
      compatibleThreeProjectionSectorOperator θ h g coeff x =
        lambdaS * compatibleSectorCombination θ h g coeff x := by
    simpa [compatibleThreeProjectionSectorOperator, compatibleSectorCombination] using
      threeProjectionSectorOperator_eq_lambda_sectorCombination_of_offDiagonal_eigen_all
        (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff
        hParity hOffEig hLambdaS x.1 hCardP hCardQ
        (fun _j i _hij => x.2 i)
  calc
    compatibleSignedThreeProjectionAverageLinear θ
        (compatibleSectorCombination θ h g coeff) x =
      ((1 : Rat) / 3) * compatibleThreeProjectionSectorOperator θ h g coeff x := by
        simpa using hModel
    _ = ((1 : Rat) / 3) *
        (lambdaS * compatibleSectorCombination θ h g coeff x) := by
        rw [hSector]
    _ = lambdaK * compatibleSectorCombination θ h g coeff x := by
        rw [hLambdaK]
        ring

theorem linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_sectorCombination_eq_lambda
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (coeff : Fin 3 → Nat → Rat)
    {epsilon mu lambdaS lambdaK : Rat}
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hParity : (-1 : Rat) ^ (ell + m) = epsilon)
    (hOffEig :
      ∀ i : Fin 3, ∀ s ∈
          (linearThreeRowParams p q d next).activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
          (linearThreeRowParams p q d next).offDiagonalCoeff ell m i s j t *
            coeff j t) =
            mu * coeff i s)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    compatibleSignedThreeProjectionAverageLinear (linearThreeRowParams p q d next)
        (compatibleSectorCombination (linearThreeRowParams p q d next) h g coeff) =
      fun x =>
        lambdaK *
          compatibleSectorCombination (linearThreeRowParams p q d next) h g coeff x :=
  compatibleSignedThreeProjectionAverageLinear_sectorCombination_eq_lambda_of_offDiagonal_eigen_all
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
    (ell := ell) (m := m) h g
    (linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) p q d next h g hp hCardP hCardQ hnext)
    coeff hParity hOffEig hLambdaS hLambdaK
    (by simpa [linearThreeRowParams] using hCardP)
    (by simpa [linearThreeRowParams] using hCardQ)

theorem linearThreeRowParams_compatibleCoefficientEigenvalue_le_two_thirds
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {coeff : Fin 3 → Nat → Rat}
    {mu M epsilon lambdaS lambdaK : Rat}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d next).activeIndexFinset ell m)
    (hOffEig :
      ∀ i : Fin 3, ∀ s ∈
          (linearThreeRowParams p q d next).activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
          (linearThreeRowParams p q d next).offDiagonalCoeff ell m i s j t *
            coeff j t) =
            mu * coeff i s)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |coeff j t| ≤ M)
    (hAt : |coeff row0.1 row0.2| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : Rat) / 3 := by
  let v : Fin 3 × Nat → Rat := fun row => coeff row.1 row.2
  have hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
        (linearThreeRowParams p q d next).coeffMatrixEntry ell m row0 (j, t) *
          v (j, t)) =
          mu * v row0 := by
    have hrow0Active :
        row0.2 ∈ (linearThreeRowParams p q d next).activeCounts ell m row0.1 :=
      (SectorParams.mem_activeIndexFinset
        (θ := linearThreeRowParams p q d next)
        (ell := ell) (m := m) (i := row0.1) (s := row0.2)).mp hrow0
    simpa [v, SectorParams.coeffMatrixEntry] using
      hOffEig row0.1 row0.2 hrow0Active
  have hMaxV :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |v (j, t)| ≤ M := by
    intro j t ht
    exact hMax j t ht
  have hAtV : |v row0| = M := by
    simpa [v] using hAt
  exact linearThreeRowParams_k3Eigenvalue_le_two_thirds_of_next_remaining
    p q d next hNonScalar hp hnext
    (v := v) (mu := mu) (M := M) (epsilon := epsilon)
    (lambdaS := lambdaS) (lambdaK := lambdaK) (row0 := row0)
    hEpsilon hrow0 hEig hMaxV hAtV hMpos hLambdaS hLambdaK

theorem linearThreeRowParams_compatibleRealCoefficientEigenvalue_le_two_thirds
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat}
    (hNonScalar : ell ≠ 0 ∨ m ≠ 0)
    (hp : p = q + fin3Total d)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    {coeff : Fin 3 → Nat → ℝ}
    {mu M epsilon lambdaS lambdaK : ℝ}
    {row0 : Fin 3 × Nat}
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hrow0 : row0 ∈ (linearThreeRowParams p q d next).activeIndexFinset ell m)
    (hOffEig :
      ∀ i : Fin 3, ∀ s ∈
          (linearThreeRowParams p q d next).activeCounts ell m i,
        (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
          ((linearThreeRowParams p q d next).offDiagonalCoeff ell m i s j t : ℝ) *
            coeff j t) =
            mu * coeff i s)
    (hMax :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |coeff j t| ≤ M)
    (hAt : |coeff row0.1 row0.2| = M) (hMpos : 0 < M)
    (hLambdaS : lambdaS = 1 + epsilon * mu)
    (hLambdaK : lambdaK = lambdaS / 3) :
    lambdaK ≤ (2 : ℝ) / 3 := by
  let v : Fin 3 × Nat → ℝ := fun row => coeff row.1 row.2
  have hEig :
      (∑ j : Fin 3, ∑ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
        ((linearThreeRowParams p q d next).coeffMatrixEntry ell m row0 (j, t) : ℝ) *
          v (j, t)) =
          mu * v row0 := by
    have hrow0Active :
        row0.2 ∈ (linearThreeRowParams p q d next).activeCounts ell m row0.1 :=
      (SectorParams.mem_activeIndexFinset
        (θ := linearThreeRowParams p q d next)
        (ell := ell) (m := m) (i := row0.1) (s := row0.2)).mp hrow0
    simpa [v, SectorParams.coeffMatrixEntry] using
      hOffEig row0.1 row0.2 hrow0Active
  have hMaxV :
      ∀ j : Fin 3, ∀ t ∈
        (linearThreeRowParams p q d next).activeCounts ell m j,
        |v (j, t)| ≤ M := by
    intro j t ht
    exact hMax j t ht
  have hAtV : |v row0| = M := by
    simpa [v] using hAt
  exact linearThreeRowParams_k3RealEigenvalue_le_two_thirds_of_next_remaining
    p q d next hNonScalar hp hnext
    (v := v) (mu := mu) (M := M) (epsilon := epsilon)
    (lambdaS := lambdaS) (lambdaK := lambdaK) (row0 := row0)
    hEpsilon hrow0 hEig hMaxV hAtV hMpos hLambdaS hLambdaK

theorem compatibleSignedThreeProjectionAverageLinear_sectorCombination_mem_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreementOnActive θ h g)
    (coeff : Fin 3 → Nat → Rat)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hActive :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ i : Fin 3, x.1.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ i j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
          θ.canTransition i (x.1.rowBCount i) j t) :
    compatibleSignedThreeProjectionAverageLinear θ
        (compatibleSectorCombination θ h g coeff) ∈
      compatibleHarmonicPairSectorSubmodule θ h g := by
  rw [compatibleThreeProjectionSectorModelAgreement_of_offDiagonalBlockProjectionAgreement
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff hActive hTrans coeff]
  exact (compatibleHarmonicPairSectorSubmodule θ h g).smul_mem ((1 : Rat) / 3)
    (compatibleThreeProjectionSectorOperator_mem_harmonicPairSectorSubmodule
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff
      hCardP hCardQ
      (fun x _j i _hij => hActive x i)
      (fun x j t ht i _hij => hTrans x i j t ht))

theorem compatibleSignedThreeProjectionAverageLinear_sectorCombination_mem_harmonicPairSectorSubmodule_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (coeff : Fin 3 → Nat → Rat)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard) :
    compatibleSignedThreeProjectionAverageLinear θ
        (compatibleSectorCombination θ h g coeff) ∈
      compatibleHarmonicPairSectorSubmodule θ h g := by
  rw [compatibleThreeProjectionSectorModelAgreement_of_offDiagonalBlockProjectionAgreement_all
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff coeff]
  exact (compatibleHarmonicPairSectorSubmodule θ h g).smul_mem ((1 : Rat) / 3)
    (compatibleThreeProjectionSectorOperator_mem_harmonicPairSectorSubmodule_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g coeff
      hCardP hCardQ)

theorem compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreementOnActive θ h g)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hActive :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ i : Fin 3, x.1.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ i j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
          θ.canTransition i (x.1.rowBCount i) j t)
    (f : CompatibleSignedAllocationState P Q θ → Rat)
    (hf : f ∈ compatibleHarmonicPairSectorSubmodule θ h g) :
    compatibleSignedThreeProjectionAverageLinear θ f ∈
      compatibleHarmonicPairSectorSubmodule θ h g := by
  rcases hf with ⟨coeff, hcoeff⟩
  rw [← hcoeff]
  change compatibleSignedThreeProjectionAverageLinear θ
      (compatibleSectorCombination θ h g coeff) ∈
    compatibleHarmonicPairSectorSubmodule θ h g
  exact
    compatibleSignedThreeProjectionAverageLinear_sectorCombination_mem_harmonicPairSectorSubmodule
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff coeff
      hCardP hCardQ hActive hTrans

theorem compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hOff : CompatibleOffDiagonalBlockProjectionAgreement θ h g)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (f : CompatibleSignedAllocationState P Q θ → Rat)
    (hf : f ∈ compatibleHarmonicPairSectorSubmodule θ h g) :
    compatibleSignedThreeProjectionAverageLinear θ f ∈
      compatibleHarmonicPairSectorSubmodule θ h g := by
  rcases hf with ⟨coeff, hcoeff⟩
  rw [← hcoeff]
  change compatibleSignedThreeProjectionAverageLinear θ
      (compatibleSectorCombination θ h g coeff) ∈
    compatibleHarmonicPairSectorSubmodule θ h g
  exact
    compatibleSignedThreeProjectionAverageLinear_sectorCombination_mem_harmonicPairSectorSubmodule_all
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g hOff coeff
      hCardP hCardQ

theorem compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_of_fiberCounting
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (θ : SectorParams) {ell m : Nat}
    (h : Harmonic P ell) (g : Harmonic Q m)
    (hCount : CompatibleOffDiagonalFiberCountingOnActive θ h g)
    (hCardP : Fintype.card P = θ.pCard)
    (hCardQ : Fintype.card Q = θ.qCard)
    (hActive :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ i : Fin 3, x.1.rowBCount i ∈ θ.activeCounts ell m i)
    (hTrans :
      ∀ x : CompatibleSignedAllocationState P Q θ,
        ∀ i j : Fin 3, ∀ t ∈ θ.activeCounts ell m j,
          θ.canTransition i (x.1.rowBCount i) j t)
    (f : CompatibleSignedAllocationState P Q θ → Rat)
    (hf : f ∈ compatibleHarmonicPairSectorSubmodule θ h g) :
    compatibleSignedThreeProjectionAverageLinear θ f ∈
      compatibleHarmonicPairSectorSubmodule θ h g :=
  compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule
    (P := P) (Q := Q) θ (ell := ell) (m := m) h g
    (CompatibleOffDiagonalBlockProjectionAgreementOnActive_of_fiberCounting
      (P := P) (Q := Q) θ (ell := ell) (m := m) h g hCount)
    hCardP hCardQ hActive hTrans f hf

theorem linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hActive :
      ∀ x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next),
        ∀ i : Fin 3,
          x.1.rowBCount i ∈
            (linearThreeRowParams p q d next).activeCounts ell m i)
    (hTrans :
      ∀ x : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next),
        ∀ i j : Fin 3, ∀ t ∈
          (linearThreeRowParams p q d next).activeCounts ell m j,
          (linearThreeRowParams p q d next).canTransition
            i (x.1.rowBCount i) j t)
    (f : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) → Rat)
    (hf : f ∈ compatibleHarmonicPairSectorSubmodule
      (linearThreeRowParams p q d next) h g) :
    compatibleSignedThreeProjectionAverageLinear
        (linearThreeRowParams p q d next) f ∈
      compatibleHarmonicPairSectorSubmodule
        (linearThreeRowParams p q d next) h g :=
  compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
    (ell := ell) (m := m) h g
    (linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreementOnActive
      (P := P) (Q := Q) p q d next h g hp hCardP hCardQ hnext)
    (by simpa [linearThreeRowParams] using hCardP)
    (by simpa [linearThreeRowParams] using hCardQ)
    hActive hTrans f hf

theorem linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    {ell m : Nat} (h : Harmonic P ell) (g : Harmonic Q m)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (f : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) → Rat)
    (hf : f ∈ compatibleHarmonicPairSectorSubmodule
      (linearThreeRowParams p q d next) h g) :
    compatibleSignedThreeProjectionAverageLinear
        (linearThreeRowParams p q d next) f ∈
      compatibleHarmonicPairSectorSubmodule
        (linearThreeRowParams p q d next) h g :=
  compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
    (P := P) (Q := Q) (linearThreeRowParams p q d next)
    (ell := ell) (m := m) h g
    (linearThreeRowParams_compatibleOffDiagonalBlockProjectionAgreement
      (P := P) (Q := Q) p q d next h g hp hCardP hCardQ hnext)
    (by simpa [linearThreeRowParams] using hCardP)
    (by simpa [linearThreeRowParams] using hCardQ)
    f hf

/-- The concrete three-row projection average preserves every coarser
`(ell,m)` degree bucket.  This is obtained by preserving each concrete
harmonic-pair sector inside the bucket and then using linearity across the
`iSup` defining the bucket. -/
theorem linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairDegreeSector_all
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (deg : HarmonicPairDegreeIndex)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (f : CompatibleSignedAllocationState P Q (linearThreeRowParams p q d next) → Rat)
    (hf : f ∈ compatibleHarmonicPairDegreeSector
      (P := P) (Q := Q) (linearThreeRowParams p q d next) deg) :
    compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next) f ∈
      compatibleHarmonicPairDegreeSector
        (P := P) (Q := Q) (linearThreeRowParams p q d next) deg := by
  classical
  let θ := linearThreeRowParams p q d next
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  dsimp [compatibleHarmonicPairDegreeSector] at hf ⊢
  refine
    Submodule.iSup_induction
      (p := fun idx : {idx : HarmonicPairSectorIndex P Q //
          idx.1 = deg.1 ∧ idx.2.1 = deg.2} =>
        compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1)
      (motive := fun f => T f ∈
        ⨆ idx : {idx : HarmonicPairSectorIndex P Q //
          idx.1 = deg.1 ∧ idx.2.1 = deg.2},
          compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1)
      hf ?mem ?zero ?add
  · intro idx f hfidx
    exact
      Submodule.mem_iSup_of_mem idx
        (by
          exact
            linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
              (P := P) (Q := Q) p q d next
              idx.1.2.2.1 idx.1.2.2.2
              hp hCardP hCardQ hnext f hfidx)
  · change T 0 ∈
      ⨆ idx : {idx : HarmonicPairSectorIndex P Q //
        idx.1 = deg.1 ∧ idx.2.1 = deg.2},
        compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro f g hfT hgT
    change T (f + g) ∈
      ⨆ idx : {idx : HarmonicPairSectorIndex P Q //
        idx.1 = deg.1 ∧ idx.2.1 = deg.2},
        compatibleHarmonicPairSectorOfIndex (P := P) (Q := Q) θ idx.1
    rw [map_add]
    exact Submodule.add_mem _ hfT hgT

/-- The concrete three-row projection average preserves every harmonic-pair
sector that occurs in the all-row Johnson product fine-label support. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport_preserves_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i) :
    compatibleRowSpaceSupportSectorPreserves
      (P := P) (Q := Q) (linearThreeRowParams p q d next)
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
        G P Q (linearThreeRowParams p q d next)) := by
  intro idx f hf
  exact
    linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairSectorSubmodule_all
      (P := P) (Q := Q) p q d next
      idx.1.2.2.1 idx.1.2.2.2
      hp hCardP hCardQ hnext f hf

/-- Closed concrete Johnson-support row-space invariant resolution from
projection-resolution data and pairwise orthogonality. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_of_preserves_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext hOrth
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport_preserves_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext)

/-- Projection-resolution form of the closed pairwise-orthogonal
Johnson-support row-space construction. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceProjectionResolution_pairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceProjectionResolution_pairwiseOrthogonal_of_preserves_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext hOrth
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport_preserves_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext)

/-- Concrete row-space invariant resolution indexed by the coarser Johnson
degree buckets `(ell,m)`.  This is the corrected projection-resolution row-space projection
layer: it does not split different basis choices inside the same harmonic
degree. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    FineSectorRowSpaceInvariantProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι :=
        {deg : HarmonicPairDegreeIndex //
          deg ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
              G P Q (linearThreeRowParams p q d next)})
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
      G P Q θ
  let rowSpace := compatibleRowSpaceSubmodule (P := P) (Q := Q) θ
  let T := compatibleSignedThreeProjectionAverageLinear (P := P) (Q := Q) θ
  let sector :
      {deg : HarmonicPairDegreeIndex // deg ∈ support} →
        Submodule Rat (CompatibleSignedAllocationState P Q θ → Rat) :=
    fun deg => compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg.1
  refine
    rowSpaceInternalInvariantResolution
      (Ω := CompatibleSignedAllocationState P Q θ)
      (ι := {deg : HarmonicPairDegreeIndex // deg ∈ support})
      rowSpace T sector ?hInternal ?hSector_le_rowSpace ?hPreserve
  · have hInternal' :
        DirectSum.IsInternal
          (fun deg : {deg : HarmonicPairDegreeIndex // deg ∈ support} =>
            (compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg.1).comap
              rowSpace.subtype) := by
      simpa [rowSpace, θ, support] using
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_isInternal_allRowProductFineDegreeSupport_pairwiseOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q)
          p q d next hp hCardP hCardQ hOrth
    change
      DirectSum.IsInternal
        (fun deg : {deg : HarmonicPairDegreeIndex // deg ∈ support} =>
          (compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg.1).comap
            rowSpace.subtype)
    exact hInternal'
  · intro deg f hf
    have hRowEq :
        rowSpace =
          ⨆ deg : {deg : HarmonicPairDegreeIndex // deg ∈ support},
            compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ deg.1 := by
      simpa [rowSpace, θ, support] using
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleRowSpaceSubmodule_eq_iSup_allRowProductFineDegreeSupport_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ
    rw [hRowEq]
    exact Submodule.mem_iSup_of_mem deg hf
  · intro deg f hf
    exact
      linearThreeRowParams_compatibleSignedThreeProjectionAverageLinear_preserves_harmonicPairDegreeSector_all
        (P := P) (Q := Q) p q d next deg.1
        hp hCardP hCardQ hnext f hf

/-- Projection-resolution form of the degree-bucket Johnson row-space
construction. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceProjectionResolution_pairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι :=
        {deg : HarmonicPairDegreeIndex //
          deg ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
              G P Q (linearThreeRowParams p q d next)})
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :=
  FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution
    (Ω := CompatibleSignedAllocationState P Q
      (linearThreeRowParams p q d next))
    (ι :=
      {deg : HarmonicPairDegreeIndex //
        deg ∈
          SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
            G P Q (linearThreeRowParams p q d next)})
    (T := compatibleSignedThreeProjectionAverageLinear
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (rowSpace := compatibleRowSpaceSubmodule
      (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hOrth)

/-- Degree-bucket row-space invariant resolution with the different-degree
orthogonality checked directly on active block generators.  This is the
first-principles input that implies the coarser `(ell,m)` sector
orthogonality used by the internal direct-sum construction. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_degreeBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hDegreeBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        (idx.1, idx.2.1) ≠ (idx'.1, idx'.2.1) →
          ∀ row : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    FineSectorRowSpaceInvariantProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι :=
        {deg : HarmonicPairDegreeIndex //
          deg ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
              G P Q (linearThreeRowParams p q d next)})
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext
    (compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal_of_activeBlockGenerator_degree_orthogonal
      (P := P) (Q := Q) (linearThreeRowParams p q d next) hDegreeBlock)

/-- Projection-resolution form of the active-block-generator degree-bucket
row-space construction. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceProjectionResolution_degreeBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hDegreeBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        (idx.1, idx.2.1) ≠ (idx'.1, idx'.2.1) →
          ∀ row : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx.1 idx.2.1,
          ∀ row' : ActiveSectorIndex
              (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
            finiteInner
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
              (compatibleBlockGenerator
                (linearThreeRowParams p q d next)
                idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :
    FineSectorRowSpaceProjectionResolution
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
      (ι :=
        {deg : HarmonicPairDegreeIndex //
          deg ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
              G P Q (linearThreeRowParams p q d next)})
      (compatibleSignedThreeProjectionAverageLinear
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
      (compatibleRowSpaceSubmodule
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :=
  FineSectorRowSpaceInvariantProjectionResolution.toProjectionResolution
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_degreeBlockOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hDegreeBlock)

/-- Closed concrete Johnson-support row-space invariant resolution from
projection-resolution data and support-local active-block orthogonality. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_of_preserves_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext hBlock
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport_preserves_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext)

/-- Projection-resolution form of the closed support-local active-block
Johnson-support row-space construction. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceProjectionResolution_activeBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0) :=
  SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceProjectionResolution_activeBlockOrthogonal_of_preserves_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext hBlock
    (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport_preserves_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next hp hCardP hCardQ hnext)

/-- Row-space fine-invariant projection-resolution data generated from the concrete
Johnson all-row product support and pairwise orthogonality of the supported
harmonic-pair sectors.  At this row-space level the projector laws and
commutation are constructed internally; the only remaining scalar-sensitive
input is mean-zero preservation of the generated projectors. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_pairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hProjectMeanZero :
      let θ := linearThreeRowParams p q d next
      let support :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ
      let R :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext hOrth
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (R.project idx f)) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next where
  Index :=
    {idx : HarmonicPairSectorIndex P Q //
      idx ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next)}
  index_fintype := by
    classical
    infer_instance
  label := fun idx => idx.1
  invariantResolution :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hOrth
  sector_le := by
    intro idx
    exact le_rfl
  project_mean_zero := by
    intro idx f hf0
    exact hProjectMeanZero idx f hf0
  johnson :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.toMeanZeroData G

/-- Row-space fine-resolution form of the preceding pairwise-orthogonal
Johnson-support constructor. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineResolutionData_pairwiseOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hProjectMeanZero :
      let θ := linearThreeRowParams p q d next
      let support :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ
      let R :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext hOrth
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (R.project idx f)) :
    ProjectionResolutionLinearThreeRowRowSpaceFineResolutionData
      (P := P) (Q := Q) p q d next :=
  (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_pairwiseOrthogonal_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext hOrth hProjectMeanZero).toFineResolutionData
    (P := P) (Q := Q) p q d next

/-- Row-space fine-invariant projection-resolution data generated from the concrete
Johnson all-row product support and support-local active-block orthogonality.
This is the support-local version of the pairwise-orthogonal constructor above.
-/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_activeBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0)
    (hProjectMeanZero :
      let θ := linearThreeRowParams p q d next
      let support :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ
      let R :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext hBlock
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (R.project idx f)) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next where
  Index :=
    {idx : HarmonicPairSectorIndex P Q //
      idx ∈
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q (linearThreeRowParams p q d next)}
  index_fintype := by
    classical
    infer_instance
  label := fun idx => idx.1
  invariantResolution :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hBlock
  sector_le := by
    intro idx
    exact le_rfl
  project_mean_zero := by
    intro idx f hf0
    exact hProjectMeanZero idx f hf0
  johnson :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.toMeanZeroData G

/-- Row-space fine-resolution form of the support-local active-block
Johnson-support constructor. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineResolutionData_activeBlockOrthogonal_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0)
    (hProjectMeanZero :
      let θ := linearThreeRowParams p q d next
      let support :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ
      let R :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext hBlock
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (R.project idx f)) :
    ProjectionResolutionLinearThreeRowRowSpaceFineResolutionData
      (P := P) (Q := Q) p q d next :=
  (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_activeBlockOrthogonal_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext hBlock hProjectMeanZero).toFineResolutionData
    (P := P) (Q := Q) p q d next

/-- For a linear three-row row-space fine resolution whose fine blocks lie
inside labelled harmonic-pair sectors, projector mean-zero preservation is
automatic on non-scalar labels.  Thus the only genuine mean-zero input is the
scalar/count-sector projector behavior. -/
theorem FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_of_linearThreeRow_scalarProject
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (R :
      FineSectorRowSpaceInvariantProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next) (label a))
    (hScalarProject :
      ∀ a : ι,
        harmonicPairSectorIndexScalar (P := P) (Q := Q) (label a) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f → finiteMeanZero (R.project a f)) :
    ∀ a : ι,
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        finiteMeanZero f → finiteMeanZero (R.project a f) := by
  intro a f hf0
  rcases harmonicPairSectorIndex_scalar_or_nonScalar
      (P := P) (Q := Q) (label a) with hScalar | hNonScalar
  · exact hScalarProject a hScalar f hf0
  · exact
      linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext
        (label a) hNonScalar
        (hSector_le a (R.project_mem a f))

/-- Degree-bucket analogue of
`project_mean_zero_of_linearThreeRow_scalarProject`.  Non-scalar degree
buckets are mean-zero as whole buckets; hence only the `(0,0)` bucket needs a
separate scalar/count-sector projector input. -/
theorem FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_of_linearThreeRow_degreeScalarProject
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairDegreeIndex)
    (R :
      FineSectorRowSpaceInvariantProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairDegreeSector
            (P := P) (Q := Q) (linearThreeRowParams p q d next) (label a))
    (hScalarProject :
      ∀ a : ι,
        label a = (0, 0) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            finiteMeanZero f → finiteMeanZero (R.project a f)) :
    ∀ a : ι,
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        finiteMeanZero f → finiteMeanZero (R.project a f) := by
  intro a f hf0
  by_cases hScalar : label a = (0, 0)
  · exact hScalarProject a hScalar f hf0
  · have hNonScalar : (label a).1 ≠ 0 ∨ (label a).2 ≠ 0 := by
      by_cases hleft : (label a).1 = 0
      · exact Or.inr (by
          intro hright
          exact hScalar (by ext <;> simp [hleft, hright]))
      · exact Or.inl hleft
    exact
      linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairDegreeSector_nonScalar
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext
        (label a) hNonScalar
        (hSector_le a (R.project_mem a f))

/-- Row-space scoped degree-bucket mean-zero bridge.  This is the scope needed
by the spectral argument: eigenvectors with nonzero eigenvalue are first moved
into the compatible row space, and projector mean-zero preservation is only
used there. -/
theorem FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_on_rowSpace_of_linearThreeRow_degreeScalarProject
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairDegreeIndex)
    (R :
      FineSectorRowSpaceInvariantProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairDegreeSector
            (P := P) (Q := Q) (linearThreeRowParams p q d next) (label a))
    (hScalarProjectOnRow :
      ∀ a : ι,
        label a = (0, 0) →
          ∀ f : CompatibleSignedAllocationState P Q
              (linearThreeRowParams p q d next) → Rat,
            f ∈ compatibleRowSpaceSubmodule
              (P := P) (Q := Q) (linearThreeRowParams p q d next) →
            finiteMeanZero f → finiteMeanZero (R.project a f)) :
    ∀ a : ι,
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        f ∈ compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next) →
        finiteMeanZero f → finiteMeanZero (R.project a f) := by
  intro a f hfRow hf0
  by_cases hScalar : label a = (0, 0)
  · exact hScalarProjectOnRow a hScalar f hfRow hf0
  · have hNonScalar : (label a).1 ≠ 0 ∨ (label a).2 ≠ 0 := by
      by_cases hleft : (label a).1 = 0
      · exact Or.inr (by
          intro hright
          exact hScalar (by ext <;> simp [hleft, hright]))
      · exact Or.inl hleft
    exact
      linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairDegreeSector_nonScalar
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext
      (label a) hNonScalar
      (hSector_le a (R.project_mem a f))

/-- Degree-support row-space projector mean-zero bridge with no separate scalar
input.  If the projector family is indexed by a finite set of degree buckets,
then the `(0,0)` projector is also mean-zero on the row space: the total
decomposition equals the original mean-zero vector, while every other degree
bucket is non-scalar and therefore already mean-zero. -/
theorem FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_on_rowSpace_of_linearThreeRow_degreeSupport
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (support : Finset HarmonicPairDegreeIndex)
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (R :
      FineSectorRowSpaceInvariantProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := {deg : HarmonicPairDegreeIndex // deg ∈ support})
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : {deg : HarmonicPairDegreeIndex // deg ∈ support},
        R.sector a ≤
          compatibleHarmonicPairDegreeSector
            (P := P) (Q := Q) (linearThreeRowParams p q d next) a.1) :
    ∀ a : {deg : HarmonicPairDegreeIndex // deg ∈ support},
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        f ∈ compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next) →
        finiteMeanZero f → finiteMeanZero (R.project a f) := by
  classical
  intro a f hfRow hf0
  by_cases hScalar : a.1 = (0, 0)
  · let Z := finiteMeanZeroSubmodule
      (Ω := CompatibleSignedAllocationState P Q
        (linearThreeRowParams p q d next))
    change R.project a f ∈ Z
    have hsum0 :
        (∑ b : {deg : HarmonicPairDegreeIndex // deg ∈ support},
          R.project b f) ∈ Z := by
      change finiteMeanZero
        (∑ b : {deg : HarmonicPairDegreeIndex // deg ∈ support},
          R.project b f)
      rw [R.decomposes_on f hfRow]
      exact hf0
    have hothers0 :
        (∑ b ∈
            ((Finset.univ :
              Finset {deg : HarmonicPairDegreeIndex // deg ∈ support}).erase a),
          R.project b f) ∈ Z := by
      apply Submodule.sum_mem
      intro b hb
      have hne : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbNotScalar : b.1 ≠ (0, 0) := by
        intro hbScalar
        exact hne (Subtype.ext (by simp [hbScalar, hScalar]))
      have hbNonScalar : b.1.1 ≠ 0 ∨ b.1.2 ≠ 0 := by
        by_cases hleft : b.1.1 = 0
        · exact Or.inr (by
            intro hright
            exact hbNotScalar (by ext <;> simp [hleft, hright]))
        · exact Or.inl hleft
      change finiteMeanZero (R.project b f)
      exact
        linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairDegreeSector_nonScalar
          (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext
          b.1 hbNonScalar
          (hSector_le b (R.project_mem b f))
    have hsplit :
        (∑ b : {deg : HarmonicPairDegreeIndex // deg ∈ support},
          R.project b f) =
          (∑ b ∈
              ((Finset.univ :
                Finset {deg : HarmonicPairDegreeIndex // deg ∈ support}).erase a),
            R.project b f) + R.project a f := by
      exact
        (Finset.sum_erase_add
          (s := (Finset.univ :
            Finset {deg : HarmonicPairDegreeIndex // deg ∈ support}))
          (f := fun b => R.project b f) (a := a) (Finset.mem_univ a)).symm
    have hproj :
        R.project a f =
          (∑ b : {deg : HarmonicPairDegreeIndex // deg ∈ support},
            R.project b f) -
            (∑ b ∈
                ((Finset.univ :
                  Finset {deg : HarmonicPairDegreeIndex // deg ∈ support}).erase a),
              R.project b f) := by
      rw [hsplit]
      ext x
      simp [Pi.sub_apply, add_comm]
    rw [hproj]
    exact Submodule.sub_mem Z hsum0 hothers0
  · have hNonScalar : a.1.1 ≠ 0 ∨ a.1.2 ≠ 0 := by
      by_cases hleft : a.1.1 = 0
      · exact Or.inr (by
          intro hright
          exact hScalar (by ext <;> simp [hleft, hright]))
      · exact Or.inl hleft
    exact
      linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairDegreeSector_nonScalar
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext
        a.1 hNonScalar
        (hSector_le a (R.project_mem a f))

/-- Specialization of the degree-bucket mean-zero bridge to the full Johnson
degree-support row-space resolution.  After the full lifted Johnson
decomposition supplies the degree buckets and degree orthogonality supplies the
internal direct sum, the only remaining mean-zero input is the scalar
`(0,0)` degree projector on the row space. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_project_mean_zero_on_rowSpace_of_scalarProject_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProjectOnRow :
      let θ := linearThreeRowParams p q d next
      let support :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
          G P Q θ
      let R :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext hOrth
      ∀ a : {deg : HarmonicPairDegreeIndex // deg ∈ support},
        a.1 = (0, 0) →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            f ∈ compatibleRowSpaceSubmodule (P := P) (Q := Q) θ →
            finiteMeanZero f → finiteMeanZero (R.project a f)) :
    let θ := linearThreeRowParams p q d next
    let support :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
        G P Q θ
    let R :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext hOrth
    ∀ a : {deg : HarmonicPairDegreeIndex // deg ∈ support},
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleRowSpaceSubmodule (P := P) (Q := Q) θ →
        finiteMeanZero f → finiteMeanZero (R.project a f) := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
      G P Q θ
  let R :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hOrth
  have hSector_le :
      ∀ a : {deg : HarmonicPairDegreeIndex // deg ∈ support},
        R.sector a ≤
          compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ a.1 := by
    intro a f hf
    simpa [
      R,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams,
      rowSpaceInternalInvariantResolution] using hf
  exact
    FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_on_rowSpace_of_linearThreeRow_degreeScalarProject
      (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext
      (fun a : {deg : HarmonicPairDegreeIndex // deg ∈ support} => a.1)
      R hSector_le
      (by
        simpa [θ, support, R] using hScalarProjectOnRow)

/-- Full-Johnson degree-support row-space mean-zero preservation with no
separate scalar-projector input.  The scalar `(0,0)` projector is recovered
from the row-space decomposition: all other degree buckets are non-scalar and
already mean-zero, while the sum of all projectors is the original mean-zero
row-space vector. -/
theorem SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_project_mean_zero_on_rowSpace_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairDegreeSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    let θ := linearThreeRowParams p q d next
    let support :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
        G P Q θ
    let R :=
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
        (G := G) (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext hOrth
    ∀ a : {deg : HarmonicPairDegreeIndex // deg ∈ support},
      ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
        f ∈ compatibleRowSpaceSubmodule (P := P) (Q := Q) θ →
        finiteMeanZero f → finiteMeanZero (R.project a f) := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupport
      G P Q θ
  let R :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hOrth
  have hSector_le :
      ∀ a : {deg : HarmonicPairDegreeIndex // deg ∈ support},
        R.sector a ≤
          compatibleHarmonicPairDegreeSector (P := P) (Q := Q) θ a.1 := by
    intro a f hf
    simpa [
      R,
      SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineDegreeSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams,
      rowSpaceInternalInvariantResolution] using hf
  exact
    FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_on_rowSpace_of_linearThreeRow_degreeSupport
      (P := P) (Q := Q) support p q d next
      hp hCardP hCardQ hnext R hSector_le

/-- For a row-space invariant projection resolution whose sectors are labelled
by pairwise-orthogonal harmonic-pair sectors, mean-zero preservation is
automatic on the compatible row space.  Scalar labels use the linear three-row
constant/zero classification; non-scalar labels are mean-zero by sector
membership. -/
theorem FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_on_rowSpace_of_linearThreeRow_pairwiseOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (hLabelInjective : Function.Injective label)
    (R :
      FineSectorRowSpaceInvariantProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next) (label a))
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next)) :
    ∀ a : ι,
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        f ∈ compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          finiteMeanZero f → finiteMeanZero (R.project a f) := by
  classical
  let θ := linearThreeRowParams p q d next
  intro a f hfRow hf0
  rcases harmonicPairSectorIndex_scalar_or_nonScalar
      (P := P) (Q := Q) (label a) with hScalar | hNonScalar
  · rcases
      linearThreeRowParams_compatibleHarmonicPairSectorOfIndex_scalar_constantOrZero
        (P := P) (Q := Q) p q d next hCardP hCardQ
        (label a) hScalar with hOne | hZero
    · let one : CompatibleSignedAllocationState P Q θ → Rat := fun _ => 1
      have hOne' :
          one ∈ compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) θ (label a) := by
        simpa [one, θ] using hOne
      have hfInner : finiteInner f one = 0 := by
        simpa [finiteMeanZero, finiteInner, one, θ] using hf0
      have hDecompInner :
          finiteInner f one =
            ∑ b : ι, finiteInner (R.project b f) one := by
        calc
          finiteInner f one =
              finiteInner (∑ b : ι, R.project b f) one := by
                rw [R.decomposes_on f hfRow]
          _ = ∑ b : ι, finiteInner (R.project b f) one := by
                exact finiteInner_sum_left
                  (Ω := CompatibleSignedAllocationState P Q θ)
                  (ι := ι) (fun b => R.project b f) one
      have hOnly :
          (∑ b : ι, finiteInner (R.project b f) one) =
            finiteInner (R.project a f) one := by
        apply Finset.sum_eq_single a
        · intro b _ hb
          have hLabelNe : label b ≠ label a := by
            intro hEq
            exact hb (hLabelInjective hEq)
          exact
            hOrth (label b) (label a) hLabelNe
              (R.project b f) (hSector_le b (R.project_mem b f))
              one hOne'
        · intro hnot
          exact (hnot (Finset.mem_univ a)).elim
      have hTargetInner : finiteInner (R.project a f) one = 0 := by
        calc
          finiteInner (R.project a f) one =
              ∑ b : ι, finiteInner (R.project b f) one := hOnly.symm
          _ = finiteInner f one := hDecompInner.symm
          _ = 0 := hfInner
      simpa [finiteMeanZero, finiteInner, one, θ] using hTargetInner
    · have hProjZero : R.project a f = 0 :=
        hZero (R.project a f) (hSector_le a (R.project_mem a f))
      rw [hProjZero]
      simp [finiteMeanZero]
  · exact
      linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext
        (label a) hNonScalar
        (hSector_le a (R.project_mem a f))

/-- Support-local active-block orthogonality is enough for the row-space
mean-zero bridge.  This is the finite-support analogue of
`project_mean_zero_on_rowSpace_of_linearThreeRow_pairwiseOrthogonal`: scalar
labels are handled by testing the `1` direction against the finitely many
supported labels, and non-scalar labels are mean-zero from sector membership. -/
theorem FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_on_rowSpace_of_linearThreeRow_activeBlockOrthogonal
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ι : Type*} [Fintype ι]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (label : ι → HarmonicPairSectorIndex P Q)
    (hLabelInjective : Function.Injective label)
    (R :
      FineSectorRowSpaceInvariantProjectionResolution
        (Ω := CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next))
        (ι := ι)
        (compatibleSignedThreeProjectionAverageLinear
          (P := P) (Q := Q) (linearThreeRowParams p q d next))
        (compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next)))
    (hSector_le :
      ∀ a : ι,
        R.sector a ≤
          compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) (linearThreeRowParams p q d next) (label a))
    (hBlock :
      ∀ a b : ι, a ≠ b →
        ∀ row : ActiveSectorIndex
            (linearThreeRowParams p q d next) (label a).1 (label a).2.1,
        ∀ row' : ActiveSectorIndex
            (linearThreeRowParams p q d next) (label b).1 (label b).2.1,
          finiteInner
            (compatibleBlockGenerator
              (linearThreeRowParams p q d next)
              (label a).2.2.1 (label a).2.2.2 row.1.1 row.1.2)
            (compatibleBlockGenerator
              (linearThreeRowParams p q d next)
              (label b).2.2.1 (label b).2.2.2 row'.1.1 row'.1.2) = 0) :
    ∀ a : ι,
      ∀ f : CompatibleSignedAllocationState P Q
          (linearThreeRowParams p q d next) → Rat,
        f ∈ compatibleRowSpaceSubmodule
          (P := P) (Q := Q) (linearThreeRowParams p q d next) →
          finiteMeanZero f → finiteMeanZero (R.project a f) := by
  classical
  let θ := linearThreeRowParams p q d next
  intro a f hfRow hf0
  rcases harmonicPairSectorIndex_scalar_or_nonScalar
      (P := P) (Q := Q) (label a) with hScalar | hNonScalar
  · rcases
      linearThreeRowParams_compatibleHarmonicPairSectorOfIndex_scalar_constantOrZero
        (P := P) (Q := Q) p q d next hCardP hCardQ
        (label a) hScalar with hOne | hZero
    · let one : CompatibleSignedAllocationState P Q θ → Rat := fun _ => 1
      have hOne' :
          one ∈ compatibleHarmonicPairSectorOfIndex
            (P := P) (Q := Q) θ (label a) := by
        simpa [one, θ] using hOne
      have hfInner : finiteInner f one = 0 := by
        simpa [finiteMeanZero, finiteInner, one, θ] using hf0
      have hDecompInner :
          finiteInner f one =
            ∑ b : ι, finiteInner (R.project b f) one := by
        calc
          finiteInner f one =
              finiteInner (∑ b : ι, R.project b f) one := by
                rw [R.decomposes_on f hfRow]
          _ = ∑ b : ι, finiteInner (R.project b f) one := by
                exact finiteInner_sum_left
                  (Ω := CompatibleSignedAllocationState P Q θ)
                  (ι := ι) (fun b => R.project b f) one
      have hOnly :
          (∑ b : ι, finiteInner (R.project b f) one) =
            finiteInner (R.project a f) one := by
        apply Finset.sum_eq_single a
        · intro b _ hb
          have hLabelNe : label b ≠ label a := by
            intro hEq
            exact hb (hLabelInjective hEq)
          exact
            compatibleHarmonicPairSectors_orthogonal_of_activeBlockGenerator_orthogonal
              (P := P) (Q := Q) θ (label b) (label a) hLabelNe
              (by
                intro row row'
                exact hBlock b a hb row row')
              (R.project b f) (hSector_le b (R.project_mem b f))
              one hOne'
        · intro hnot
          exact (hnot (Finset.mem_univ a)).elim
      have hTargetInner : finiteInner (R.project a f) one = 0 := by
        calc
          finiteInner (R.project a f) one =
              ∑ b : ι, finiteInner (R.project b f) one := hOnly.symm
          _ = finiteInner f one := hDecompInner.symm
          _ = 0 := hfInner
      simpa [finiteMeanZero, finiteInner, one, θ] using hTargetInner
    · have hProjZero : R.project a f = 0 :=
        hZero (R.project a f) (hSector_le a (R.project_mem a f))
      rw [hProjZero]
      simp [finiteMeanZero]
  · exact
      linearThreeRowParams_finiteMeanZero_of_mem_compatibleHarmonicPairSectorOfIndex_nonScalar
        (P := P) (Q := Q) p q d next
        hp hCardP hCardQ hnext
        (label a) hNonScalar
        (hSector_le a (R.project_mem a f))

/-- Pairwise-orthogonal Johnson-support row-space projection-resolution constructor with
the mean-zero input reduced to scalar labels.  Non-scalar projector
mean-zero is proved from sector membership. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_pairwiseOrthogonal_scalarProject_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProject :
      let θ := linearThreeRowParams p q d next
      let support :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ
      let R :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext hOrth
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        harmonicPairSectorIndexScalar (P := P) (Q := Q) idx.1 →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → finiteMeanZero (R.project idx f)) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q θ
  let R :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hOrth
  have hScalarProject' :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        harmonicPairSectorIndexScalar (P := P) (Q := Q) idx.1 →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → finiteMeanZero (R.project idx f) := by
    simpa [θ, support, R] using hScalarProject
  have hProjectMeanZero' :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (R.project idx f) :=
    FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_of_linearThreeRow_scalarProject
      (P := P) (Q := Q)
      (ι := {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
      p q d next hp hCardP hCardQ hnext
      (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} => idx.1)
      R (by intro idx; exact le_rfl) hScalarProject'
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_pairwiseOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hOrth
      (by simpa [θ, support, R] using hProjectMeanZero')

noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineResolutionData_pairwiseOrthogonal_scalarProject_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hOrth :
      compatibleHarmonicPairSectorsPairwiseOrthogonal
        (P := P) (Q := Q) (linearThreeRowParams p q d next))
    (hScalarProject :
      let θ := linearThreeRowParams p q d next
      let support :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ
      let R :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_pairwiseOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext hOrth
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        harmonicPairSectorIndexScalar (P := P) (Q := Q) idx.1 →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → finiteMeanZero (R.project idx f)) :
    ProjectionResolutionLinearThreeRowRowSpaceFineResolutionData
      (P := P) (Q := Q) p q d next :=
  (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_pairwiseOrthogonal_scalarProject_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext hOrth hScalarProject).toFineResolutionData
    (P := P) (Q := Q) p q d next

/-- Support-local active-block Johnson-support row-space projection-resolution constructor
with the mean-zero input reduced to scalar labels. -/
noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_activeBlockOrthogonal_scalarProject_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0)
    (hScalarProject :
      let θ := linearThreeRowParams p q d next
      let support :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ
      let R :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext hBlock
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        harmonicPairSectorIndexScalar (P := P) (Q := Q) idx.1 →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → finiteMeanZero (R.project idx f)) :
    ProjectionResolutionLinearThreeRowRowSpaceFineInvariantData
      (P := P) (Q := Q) p q d next := by
  classical
  let θ := linearThreeRowParams p q d next
  let support :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
      G P Q θ
  let R :=
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hBlock
  have hScalarProject' :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        harmonicPairSectorIndexScalar (P := P) (Q := Q) idx.1 →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → finiteMeanZero (R.project idx f) := by
    simpa [θ, support, R] using hScalarProject
  have hProjectMeanZero' :
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
          finiteMeanZero f → finiteMeanZero (R.project idx f) :=
    FineSectorRowSpaceInvariantProjectionResolution.project_mean_zero_of_linearThreeRow_scalarProject
      (P := P) (Q := Q)
      (ι := {idx : HarmonicPairSectorIndex P Q // idx ∈ support})
      p q d next hp hCardP hCardQ hnext
      (fun idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support} => idx.1)
      R (by intro idx; exact le_rfl) hScalarProject'
  exact
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_activeBlockOrthogonal_linearThreeRowParams
      (G := G) (P := P) (Q := Q) p q d next
      hp hCardP hCardQ hnext hBlock
      (by simpa [θ, support, R] using hProjectMeanZero')

noncomputable def
    SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineResolutionData_activeBlockOrthogonal_scalarProject_linearThreeRowParams
    (G : SliceJohnsonFullLiftedHarmonicOrthogonalData.{uSlice})
    (P Q : Type uSlice) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]
    [DecidableEq (HarmonicPairSectorIndex P Q)]
    (p q : Nat) (d : Fin 3 → Nat) (next : Fin 3 → Fin 3)
    (hp : p = q + fin3Total d)
    (hCardP : Fintype.card P = p) (hCardQ : Fintype.card Q = q)
    (hnext : ∀ i : Fin 3, next i ∈ remainingRows i)
    (hBlock :
      ∀ idx idx' : HarmonicPairSectorIndex P Q,
        idx ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx' ∈
            SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
              G P Q (linearThreeRowParams p q d next) →
          idx ≠ idx' →
            ∀ row : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx.1 idx.2.1,
            ∀ row' : ActiveSectorIndex
                (linearThreeRowParams p q d next) idx'.1 idx'.2.1,
              finiteInner
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx.2.2.1 idx.2.2.2 row.1.1 row.1.2)
                (compatibleBlockGenerator
                  (linearThreeRowParams p q d next)
                  idx'.2.2.1 idx'.2.2.2 row'.1.1 row'.1.2) = 0)
    (hScalarProject :
      let θ := linearThreeRowParams p q d next
      let support :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupport
          G P Q θ
      let R :=
        SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceInvariantResolution_activeBlockOrthogonal_linearThreeRowParams
          (G := G) (P := P) (Q := Q) p q d next
          hp hCardP hCardQ hnext hBlock
      ∀ idx : {idx : HarmonicPairSectorIndex P Q // idx ∈ support},
        harmonicPairSectorIndexScalar (P := P) (Q := Q) idx.1 →
          ∀ f : CompatibleSignedAllocationState P Q θ → Rat,
            finiteMeanZero f → finiteMeanZero (R.project idx f)) :
    ProjectionResolutionLinearThreeRowRowSpaceFineResolutionData
      (P := P) (Q := Q) p q d next :=
  (SliceJohnsonFullLiftedHarmonicOrthogonalData.compatibleAllRowProductFineLabelSupportRowSpaceFineInvariantData_activeBlockOrthogonal_scalarProject_linearThreeRowParams
    (G := G) (P := P) (Q := Q) p q d next
    hp hCardP hCardQ hnext hBlock hScalarProject).toFineResolutionData
    (P := P) (Q := Q) p q d next


end SignedAllocationState

end KTV.Johnson
