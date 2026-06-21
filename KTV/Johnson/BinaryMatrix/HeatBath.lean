import KTV.Johnson.BinaryMatrix.TopActive

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

section BinaryMatrixModel

variable {Row Col : Type*} [Fintype Row] [DecidableEq Row]
  [Fintype Col] [DecidableEq Col]

noncomputable def fixedMarginRowPairHeatBathOperator
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  finiteCondExp (fixedMarginRowPairOutsideKey (M := M) p)

theorem fixedMarginRowPairHeatBathOperator_apply_eq_topActive_average
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (X : FixedMarginState M)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathOperator (M := M) p f X =
      (∑ S : {S : Finset Col //
          S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
            S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card},
        f (fixedMarginRowPairStateWithTopActive (M := M) p X S)) /
      (Fintype.card {S : Finset Col //
          S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
            S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card} : Rat) := by
  classical
  let key := fixedMarginRowPairOutsideKey (M := M) p
  let C :=
    {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card}
  let e :
      {Y : FixedMarginState M // key Y = key X} ≃ C :=
    fixedMarginRowPairFiberTopActiveFixedCardEquiv (M := M) p X
  have hSum :
      (∑ Y : {Y : FixedMarginState M // key Y = key X}, f Y.1) =
        ∑ S : C, f (fixedMarginRowPairStateWithTopActive (M := M) p X S) := by
    calc
      (∑ Y : {Y : FixedMarginState M // key Y = key X}, f Y.1) =
          ∑ S : C, f ((e.symm S).1) := by
            refine Fintype.sum_equiv e
              (fun Y : {Y : FixedMarginState M // key Y = key X} => f Y.1)
              (fun S : C => f ((e.symm S).1)) ?_
            intro Y
            simp [e]
      _ = ∑ S : C,
          f (fixedMarginRowPairStateWithTopActive (M := M) p X S) := by
            apply Finset.sum_congr rfl
            intro S _
            rw [fixedMarginRowPairFiberTopActiveFixedCardEquiv_symm_apply_val]
  have hFiberCard :
      Fintype.card {Y : FixedMarginState M // key Y = key X} =
        (fiberFinset key (key X)).card := by
    simpa [key, fiberFinset] using
      (Fintype.card_subtype
        (fun Y : FixedMarginState M => key Y = key X))
  have hEquivCard :
      Fintype.card {Y : FixedMarginState M // key Y = key X} =
        Fintype.card C :=
    Fintype.card_congr e
  have hDen :
      ((fiberFinset key (key X)).card : Rat) =
        (Fintype.card C : Rat) := by
    exact_mod_cast hFiberCard.symm.trans hEquivCard
  unfold fixedMarginRowPairHeatBathOperator finiteCondExp finsetAverage
  change (∑ Y ∈ fiberFinset key (key X), f Y) /
      ((fiberFinset key (key X)).card : Rat) =
    (∑ S : C, f (fixedMarginRowPairStateWithTopActive (M := M) p X S)) /
      (Fintype.card C : Rat)
  rw [sum_fiberFinset_eq_subtype key (key X) f, hSum, hDen]

theorem fixedMarginRowPairHeatBathOperator_apply_after_disjoint_topActive
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
    (X : FixedMarginState M)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card})
    (f : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathOperator (M := M) q f
        (fixedMarginRowPairStateWithTopActive (M := M) p X S) =
      (∑ T : {T : Finset Col //
          T ⊆ fixedMarginRowPairActiveColumns X.1 q ∧
            T.card = (fixedMarginRowPairTopActiveColumns X.1 q).card},
        f (fixedMarginRowPairStateWithTopActive (M := M) q
          (fixedMarginRowPairStateWithTopActive (M := M) p X S)
          (fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
            (M := M) p q hpq X S T))) /
      (Fintype.card {T : Finset Col //
          T ⊆ fixedMarginRowPairActiveColumns X.1 q ∧
            T.card = (fixedMarginRowPairTopActiveColumns X.1 q).card} :
        Rat) := by
  classical
  let Xp : FixedMarginState M :=
    fixedMarginRowPairStateWithTopActive (M := M) p X S
  let C :=
    {T : Finset Col //
      T ⊆ fixedMarginRowPairActiveColumns X.1 q ∧
        T.card = (fixedMarginRowPairTopActiveColumns X.1 q).card}
  let D :=
    {T : Finset Col //
      T ⊆ fixedMarginRowPairActiveColumns Xp.1 q ∧
        T.card = (fixedMarginRowPairTopActiveColumns Xp.1 q).card}
  have hActive :
      fixedMarginRowPairActiveColumns Xp.1 q =
        fixedMarginRowPairActiveColumns X.1 q := by
    dsimp [Xp]
    simpa [fixedMarginRowPairStateWithTopActive] using
      fixedMarginRowPairActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
        X.1 p q S.1 hpq
  have hTopCard :
      (fixedMarginRowPairTopActiveColumns Xp.1 q).card =
        (fixedMarginRowPairTopActiveColumns X.1 q).card := by
    dsimp [Xp]
    have hTop :
        fixedMarginRowPairTopActiveColumns
            (fixedMarginRowPairStateWithTopActive (M := M) p X S).1 q =
          fixedMarginRowPairTopActiveColumns X.1 q := by
      simpa [fixedMarginRowPairStateWithTopActive] using
        fixedMarginRowPairTopActiveColumns_rowPairSetTopActive_of_disjoint_rowSet
          X.1 p q S.1 hpq
    exact congrArg Finset.card hTop
  let e : C ≃ D :=
    fixedMarginRowPairTopActiveSubtypeEquiv (M := M) q X Xp
      hActive hTopCard
  have hSum :
      (∑ T' : D,
        f (fixedMarginRowPairStateWithTopActive (M := M) q Xp T')) =
      ∑ T : C,
        f (fixedMarginRowPairStateWithTopActive (M := M) q Xp (e T)) := by
    refine Fintype.sum_equiv e.symm
      (fun T' : D =>
        f (fixedMarginRowPairStateWithTopActive (M := M) q Xp T'))
      (fun T : C =>
        f (fixedMarginRowPairStateWithTopActive (M := M) q Xp (e T))) ?_
    intro T'
    simp [e]
  have hSumCast :
      (∑ T : C,
        f (fixedMarginRowPairStateWithTopActive (M := M) q Xp (e T))) =
      ∑ T : C,
        f (fixedMarginRowPairStateWithTopActive (M := M) q Xp
          (fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
            (M := M) p q hpq X S T)) := by
    apply Finset.sum_congr rfl
    intro T _
    have hCast :
        e T =
          fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
            (M := M) p q hpq X S T := by
      apply Subtype.ext
      rfl
    rw [hCast]
  have hDen :
      (Fintype.card D : Rat) = (Fintype.card C : Rat) := by
    exact_mod_cast (Fintype.card_congr e).symm
  rw [fixedMarginRowPairHeatBathOperator_apply_eq_topActive_average
    (M := M) q Xp f]
  change
    (∑ T' : D,
      f (fixedMarginRowPairStateWithTopActive (M := M) q Xp T')) /
        (Fintype.card D : Rat) =
      (∑ T : C,
        f (fixedMarginRowPairStateWithTopActive (M := M) q Xp
          (fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
            (M := M) p q hpq X S T))) /
        (Fintype.card C : Rat)
  rw [hSum, hSumCast, hDen]

theorem fixedMarginRowPairStateWithTopActive_commute_of_disjoint_rowSet
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
    (X : FixedMarginState M)
    (S : {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card})
    (T : {T : Finset Col //
      T ⊆ fixedMarginRowPairActiveColumns X.1 q ∧
        T.card = (fixedMarginRowPairTopActiveColumns X.1 q).card}) :
    fixedMarginRowPairStateWithTopActive (M := M) q
        (fixedMarginRowPairStateWithTopActive (M := M) p X S)
        (fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
          (M := M) p q hpq X S T) =
      fixedMarginRowPairStateWithTopActive (M := M) p
        (fixedMarginRowPairStateWithTopActive (M := M) q X T)
        (fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
          (M := M) q p (disjoint_comm.mp hpq) X T S) := by
  apply Subtype.ext
  simpa [fixedMarginRowPairStateWithTopActive] using
    rowPairSetTopActive_commute_of_disjoint_rowSet
      X.1 p q S.1 T.1 hpq

theorem fixedMarginRowPairHeatBathOperator_commute_of_disjoint_rowSet
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
    (f : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathOperator (M := M) p
        (fixedMarginRowPairHeatBathOperator (M := M) q f) =
      fixedMarginRowPairHeatBathOperator (M := M) q
        (fixedMarginRowPairHeatBathOperator (M := M) p f) := by
  classical
  funext X
  let Cp :=
    {S : Finset Col //
      S ⊆ fixedMarginRowPairActiveColumns X.1 p ∧
        S.card = (fixedMarginRowPairTopActiveColumns X.1 p).card}
  let Cq :=
    {T : Finset Col //
      T ⊆ fixedMarginRowPairActiveColumns X.1 q ∧
        T.card = (fixedMarginRowPairTopActiveColumns X.1 q).card}
  let dp : Rat := Fintype.card Cp
  let dq : Rat := Fintype.card Cq
  let leftState (S : Cp) (T : Cq) : FixedMarginState M :=
    fixedMarginRowPairStateWithTopActive (M := M) q
      (fixedMarginRowPairStateWithTopActive (M := M) p X S)
      (fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
        (M := M) p q hpq X S T)
  let rightState (T : Cq) (S : Cp) : FixedMarginState M :=
    fixedMarginRowPairStateWithTopActive (M := M) p
      (fixedMarginRowPairStateWithTopActive (M := M) q X T)
      (fixedMarginRowPairTopActiveSubtypeCastAfterDisjoint
        (M := M) q p (disjoint_comm.mp hpq) X T S)
  have hNum :
      (∑ S : Cp, ∑ T : Cq, f (leftState S T)) =
        ∑ T : Cq, ∑ S : Cp, f (rightState T S) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    apply Finset.sum_congr rfl
    intro S _
    dsimp [leftState, rightState]
    rw [fixedMarginRowPairStateWithTopActive_commute_of_disjoint_rowSet
      (M := M) p q hpq X S T]
  have hLeft :
      fixedMarginRowPairHeatBathOperator (M := M) p
          (fixedMarginRowPairHeatBathOperator (M := M) q f) X =
        ((∑ S : Cp, ∑ T : Cq, f (leftState S T)) / dq) / dp := by
    calc
      fixedMarginRowPairHeatBathOperator (M := M) p
          (fixedMarginRowPairHeatBathOperator (M := M) q f) X =
          (∑ S : Cp,
            fixedMarginRowPairHeatBathOperator (M := M) q f
              (fixedMarginRowPairStateWithTopActive (M := M) p X S)) / dp := by
            dsimp [Cp, dp]
            rw [fixedMarginRowPairHeatBathOperator_apply_eq_topActive_average]
      _ =
          (∑ S : Cp,
            (∑ T : Cq, f (leftState S T)) / dq) / dp := by
            apply congrArg (fun z => z / dp)
            apply Finset.sum_congr rfl
            intro S _
            dsimp [Cq, dq, leftState]
            rw [fixedMarginRowPairHeatBathOperator_apply_after_disjoint_topActive
              (M := M) p q hpq X S f]
      _ = ((∑ S : Cp, ∑ T : Cq, f (leftState S T)) / dq) / dp := by
            apply congrArg (fun z => z / dp)
            rw [Finset.sum_div]
  have hRight :
      fixedMarginRowPairHeatBathOperator (M := M) q
          (fixedMarginRowPairHeatBathOperator (M := M) p f) X =
        ((∑ T : Cq, ∑ S : Cp, f (rightState T S)) / dp) / dq := by
    calc
      fixedMarginRowPairHeatBathOperator (M := M) q
          (fixedMarginRowPairHeatBathOperator (M := M) p f) X =
          (∑ T : Cq,
            fixedMarginRowPairHeatBathOperator (M := M) p f
              (fixedMarginRowPairStateWithTopActive (M := M) q X T)) / dq := by
            dsimp [Cq, dq]
            rw [fixedMarginRowPairHeatBathOperator_apply_eq_topActive_average]
      _ =
          (∑ T : Cq,
            (∑ S : Cp, f (rightState T S)) / dp) / dq := by
            apply congrArg (fun z => z / dq)
            apply Finset.sum_congr rfl
            intro T _
            dsimp [Cp, dp, rightState]
            rw [fixedMarginRowPairHeatBathOperator_apply_after_disjoint_topActive
              (M := M) q p (disjoint_comm.mp hpq) X T f]
      _ = ((∑ T : Cq, ∑ S : Cp, f (rightState T S)) / dp) / dq := by
            apply congrArg (fun z => z / dq)
            rw [Finset.sum_div]
  rw [hLeft, hRight, hNum]
  ring

theorem fixedMarginRowPairHeatBathOperator_eq_zero_iff_fiber_sum_eq_zero
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (g : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathOperator (M := M) p g = 0 ↔
      ∀ X : FixedMarginState M,
        (∑ Y ∈
          fiberFinset (fixedMarginRowPairOutsideKey (M := M) p)
            (fixedMarginRowPairOutsideKey (M := M) p X),
          g Y) = 0 := by
  unfold fixedMarginRowPairHeatBathOperator
  exact
    finiteCondExp_eq_zero_iff_fiber_sum_eq_zero
      (Ω := FixedMarginState M)
      (key := fixedMarginRowPairOutsideKey (M := M) p) g

noncomputable def fixedMarginRowPairHeatBathGenerator
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  projectionGenerator (fixedMarginRowPairOutsideKey (M := M) p)

noncomputable def fixedMarginRowPairHeatBathResidual
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row)
    (f : FixedMarginState M → Rat) : FixedMarginState M → Rat :=
  finiteCondExpResidual (fixedMarginRowPairOutsideKey (M := M) p) f

noncomputable def fixedMarginRowPairHeatBathResidualLinear
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) :
    (FixedMarginState M → Rat) →ₗ[Rat] (FixedMarginState M → Rat) where
  toFun f := fixedMarginRowPairHeatBathResidual (M := M) p f
  map_add' f g := by
    funext X
    unfold fixedMarginRowPairHeatBathResidual finiteCondExpResidual
    change
      ((f + g) -
          finiteCondExpLinear (fixedMarginRowPairOutsideKey (M := M) p) (f + g)) X =
        ((f - finiteCondExpLinear (fixedMarginRowPairOutsideKey (M := M) p) f) +
          (g - finiteCondExpLinear (fixedMarginRowPairOutsideKey (M := M) p) g)) X
    rw [(finiteCondExpLinear (fixedMarginRowPairOutsideKey (M := M) p)).map_add]
    simp [Pi.sub_apply, Pi.add_apply]
    ring
  map_smul' c f := by
    funext X
    unfold fixedMarginRowPairHeatBathResidual finiteCondExpResidual
    change
      ((c • f) -
          finiteCondExpLinear (fixedMarginRowPairOutsideKey (M := M) p) (c • f)) X =
        (c • (f -
          finiteCondExpLinear (fixedMarginRowPairOutsideKey (M := M) p) f)) X
    rw [(finiteCondExpLinear (fixedMarginRowPairOutsideKey (M := M) p)).map_smul]
    simp [Pi.sub_apply]
    ring

@[simp]
theorem fixedMarginRowPairHeatBathResidualLinear_apply
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (f : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathResidualLinear (M := M) p f =
      fixedMarginRowPairHeatBathResidual (M := M) p f := rfl

theorem fixedMarginRowPairHeatBathResidualLinear_eq_finiteCondExpResidualLinear
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) :
    fixedMarginRowPairHeatBathResidualLinear (M := M) p =
      finiteCondExpResidualLinear (fixedMarginRowPairOutsideKey (M := M) p) := by
  apply LinearMap.ext
  intro f
  rfl

theorem ratLinearMapRealExtension_fixedMarginRowPairHeatBathResidualLinear
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) :
    ratLinearMapRealExtension
        (fixedMarginRowPairHeatBathResidualLinear (M := M) p) =
      finiteCondExpResidualRealLinear
        (fixedMarginRowPairOutsideKey (M := M) p) := by
  rw [fixedMarginRowPairHeatBathResidualLinear_eq_finiteCondExpResidualLinear,
    ratLinearMapRealExtension_finiteCondExpResidualLinear]

theorem fixedMarginRowPairHeatBathResidualLinear_real_eq_finiteCondExpResidualReal
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (F : FixedMarginState M → ℝ) :
    ratLinearMapRealExtension
        (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F =
      finiteCondExpResidualReal
        (fixedMarginRowPairOutsideKey (M := M) p) F := by
  have h :=
    congrArg (fun L => L F)
      (ratLinearMapRealExtension_fixedMarginRowPairHeatBathResidualLinear
        (M := M) p)
  simpa using h

theorem fixedMarginRowPairHeatBathResidualLinear_real_eq_zero_constant_on_fiber
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (F : FixedMarginState M → ℝ)
    (hR :
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F = 0)
    {X Y : FixedMarginState M}
    (hXY :
      fixedMarginRowPairOutsideKey (M := M) p X =
        fixedMarginRowPairOutsideKey (M := M) p Y) :
    F X = F Y := by
  have hResidual :
      finiteCondExpResidualReal
          (fixedMarginRowPairOutsideKey (M := M) p) F = 0 := by
    rw [← fixedMarginRowPairHeatBathResidualLinear_real_eq_finiteCondExpResidualReal
      (M := M) p F]
    exact hR
  exact
    finiteCondExpResidualReal_eq_zero_constant_on_fiber
      (Ω := FixedMarginState M) hResidual hXY

theorem fixedMarginRowPairHeatBathResidualLinear_selfAdjoint
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (f g : FixedMarginState M → Rat) :
    finiteInner f (fixedMarginRowPairHeatBathResidualLinear (M := M) p g) =
      finiteInner (fixedMarginRowPairHeatBathResidualLinear (M := M) p f) g := by
  unfold fixedMarginRowPairHeatBathResidualLinear
  simp
  exact
    finiteInner_finiteCondExpResidual_eq_residual_left
      (Ω := FixedMarginState M)
      (fixedMarginRowPairOutsideKey (M := M) p) f g

theorem fixedMarginRowPairHeatBathResidualLinear_idempotent
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) :
    (fixedMarginRowPairHeatBathResidualLinear (M := M) p).comp
        (fixedMarginRowPairHeatBathResidualLinear (M := M) p) =
      fixedMarginRowPairHeatBathResidualLinear (M := M) p := by
  apply LinearMap.ext
  intro f
  funext X
  unfold fixedMarginRowPairHeatBathResidualLinear fixedMarginRowPairHeatBathResidual
  exact
    congrFun
      (finiteCondExpResidual_idempotent
        (Ω := FixedMarginState M)
        (fixedMarginRowPairOutsideKey (M := M) p) f) X

theorem fixedMarginRowPairHeatBathResidualLinear_real_inner_eq_norm
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (F : FixedMarginState M → ℝ) :
    finiteInnerReal F
        (ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F) =
      finiteInnerReal
        (ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F)
        (ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F) := by
  let L := fixedMarginRowPairHeatBathResidualLinear (M := M) p
  let LR := ratLinearMapRealExtension L
  have hIdemRat : L.comp L = L := by
    simpa [L] using fixedMarginRowPairHeatBathResidualLinear_idempotent (M := M) p
  have hIdemReal : LR (LR F) = LR F := by
    have h := congrArg (fun A => ratLinearMapRealExtension A F) hIdemRat
    rw [ratLinearMapRealExtension_comp] at h
    simpa [L, LR, LinearMap.comp_apply] using h
  calc
    finiteInnerReal F (LR F) =
        finiteInnerReal F (LR (LR F)) := by rw [hIdemReal]
    _ = finiteInnerReal (LR F) (LR F) := by
        exact
          ratLinearMapRealExtension_selfAdjoint
            (Ω := FixedMarginState M) L
            (by
              intro f g
              simpa [L] using
                fixedMarginRowPairHeatBathResidualLinear_selfAdjoint
                  (M := M) p f g)
            F (LR F)

theorem fixedMarginRowPairHeatBathResidual_sum_eq_zero
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (f : FixedMarginState M → Rat) :
    (∑ X : FixedMarginState M,
        fixedMarginRowPairHeatBathResidual (M := M) p f X) = 0 := by
  unfold fixedMarginRowPairHeatBathResidual finiteCondExpResidual
  simp only [Pi.sub_apply]
  rw [Finset.sum_sub_distrib,
    finiteCondExp_sum_eq (Ω := FixedMarginState M)
      (fixedMarginRowPairOutsideKey (M := M) p) f]
  ring

theorem finiteInner_fixedMarginRowPairHeatBathResidual_right_eq_dirichlet
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (f : FixedMarginState M → Rat) :
    finiteInner f (fixedMarginRowPairHeatBathResidual (M := M) p f) =
      finiteOperatorDirichlet
        (fixedMarginRowPairHeatBathOperator (M := M) p) f := by
  unfold fixedMarginRowPairHeatBathResidual fixedMarginRowPairHeatBathOperator
  exact
    finiteInner_finiteCondExpResidual_right_eq_dirichlet
      (Ω := FixedMarginState M)
      (fixedMarginRowPairOutsideKey (M := M) p) f

theorem finiteInner_fixedMarginRowPairHeatBathResidual_self_eq_dirichlet
    {M : FixedMarginModel Row Col}
    (p : OrderedDistinctPair Row) (f : FixedMarginState M → Rat) :
    finiteInner
        (fixedMarginRowPairHeatBathResidual (M := M) p f)
        (fixedMarginRowPairHeatBathResidual (M := M) p f) =
      finiteOperatorDirichlet
        (fixedMarginRowPairHeatBathOperator (M := M) p) f := by
  unfold fixedMarginRowPairHeatBathResidual fixedMarginRowPairHeatBathOperator
  exact
    finiteInner_finiteCondExpResidual_self_eq_dirichlet
      (Ω := FixedMarginState M)
      (fixedMarginRowPairOutsideKey (M := M) p) f

theorem fixedMarginRowPairHeatBathResidual_cross_nonneg_of_disjoint_rowSet
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : Disjoint (orderedPairRowSet p) (orderedPairRowSet q))
    (f : FixedMarginState M → Rat) :
    0 ≤ finiteInner
        (fixedMarginRowPairHeatBathResidual (M := M) p f)
        (fixedMarginRowPairHeatBathResidual (M := M) q f) := by
  unfold fixedMarginRowPairHeatBathResidual
  exact
    finiteInner_finiteCondExpResidual_cross_nonneg_of_commute
      (Ω := FixedMarginState M)
      (fixedMarginRowPairOutsideKey (M := M) p)
      (fixedMarginRowPairOutsideKey (M := M) q)
      (fun g => by
        simpa [fixedMarginRowPairHeatBathOperator] using
          fixedMarginRowPairHeatBathOperator_commute_of_disjoint_rowSet
            (M := M) p q hpq g)
      f

theorem fixedMarginRowPairOutsideKey_eq_of_orderedPairRowSet_eq
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : orderedPairRowSet p = orderedPairRowSet q) :
    fixedMarginRowPairOutsideKey (M := M) p =
      fixedMarginRowPairOutsideKey (M := M) q := by
  funext X r c
  have hmem :
      (r = p.1.1 ∨ r = p.1.2) ↔
        (r = q.1.1 ∨ r = q.1.2) := by
    have h :
        r ∈ orderedPairRowSet p ↔ r ∈ orderedPairRowSet q := by
      rw [hpq]
    simpa [orderedPairRowSet] using h
  by_cases hp : r = p.1.1 ∨ r = p.1.2
  · have hq : r = q.1.1 ∨ r = q.1.2 := hmem.mp hp
    simp [fixedMarginRowPairOutsideKey, hp, hq]
  · have hq : ¬(r = q.1.1 ∨ r = q.1.2) := fun h => hp (hmem.mpr h)
    simp [fixedMarginRowPairOutsideKey, hp, hq]

theorem fixedMarginRowPairHeatBathOperator_eq_of_orderedPairRowSet_eq
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : orderedPairRowSet p = orderedPairRowSet q) :
    fixedMarginRowPairHeatBathOperator (M := M) p =
      fixedMarginRowPairHeatBathOperator (M := M) q := by
  unfold fixedMarginRowPairHeatBathOperator
  rw [fixedMarginRowPairOutsideKey_eq_of_orderedPairRowSet_eq
    (M := M) p q hpq]

theorem fixedMarginRowPairHeatBathResidual_eq_of_orderedPairRowSet_eq
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : orderedPairRowSet p = orderedPairRowSet q)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathResidual (M := M) p f =
      fixedMarginRowPairHeatBathResidual (M := M) q f := by
  unfold fixedMarginRowPairHeatBathResidual
  rw [fixedMarginRowPairOutsideKey_eq_of_orderedPairRowSet_eq
    (M := M) p q hpq]

theorem fixedMarginRowPairHeatBathResidual_cross_nonneg_of_sameUnorderedPair
    {M : FixedMarginModel Row Col}
    (p q : OrderedDistinctPair Row)
    (hpq : sameUnorderedPair p q)
    (f : FixedMarginState M → Rat) :
    0 ≤ finiteInner
        (fixedMarginRowPairHeatBathResidual (M := M) p f)
        (fixedMarginRowPairHeatBathResidual (M := M) q f) := by
  rw [← fixedMarginRowPairHeatBathResidual_eq_of_orderedPairRowSet_eq
    (M := M) p q hpq f]
  exact finiteInner_self_nonneg (Ω := FixedMarginState M) _

noncomputable def fixedMarginRowPairHeatBathResidualSum
    (M : FixedMarginModel Row Col)
    (f : FixedMarginState M → Rat) : FixedMarginState M → Rat :=
  ∑ p : OrderedDistinctPair Row,
    fixedMarginRowPairHeatBathResidual (M := M) p f

noncomputable def fixedMarginRowPairHeatBathResidualSumLinear
    (M : FixedMarginModel Row Col) :
    (FixedMarginState M → Rat) →ₗ[Rat] (FixedMarginState M → Rat) :=
  ∑ p : OrderedDistinctPair Row,
    fixedMarginRowPairHeatBathResidualLinear (M := M) p

@[simp]
theorem fixedMarginRowPairHeatBathResidualSumLinear_apply
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathResidualSumLinear M f =
      fixedMarginRowPairHeatBathResidualSum M f := by
  unfold fixedMarginRowPairHeatBathResidualSumLinear
    fixedMarginRowPairHeatBathResidualSum
  ext X
  simp [Finset.sum_apply]

theorem fixedMarginRowPairHeatBathResidualSumLinear_selfAdjoint
    (M : FixedMarginModel Row Col)
    (f g : FixedMarginState M → Rat) :
    finiteInner f (fixedMarginRowPairHeatBathResidualSumLinear M g) =
      finiteInner (fixedMarginRowPairHeatBathResidualSumLinear M f) g := by
  classical
  unfold fixedMarginRowPairHeatBathResidualSumLinear
  simp only [LinearMap.sum_apply]
  rw [finiteInner_fintype_sum_right, finiteInner_fintype_sum_left]
  apply Finset.sum_congr rfl
  intro p _hp
  exact fixedMarginRowPairHeatBathResidualLinear_selfAdjoint (M := M) p f g

theorem fixedMarginRowPairHeatBathResidualSumLinear_real_nonneg
    (M : FixedMarginModel Row Col) (F : FixedMarginState M → ℝ) :
    0 ≤ finiteInnerReal F
      (ratLinearMapRealExtension
        (fixedMarginRowPairHeatBathResidualSumLinear M) F) := by
  classical
  let L : OrderedDistinctPair Row →
      (FixedMarginState M → Rat) →ₗ[Rat] (FixedMarginState M → Rat) :=
    fun p => fixedMarginRowPairHeatBathResidualLinear (M := M) p
  have hExt :
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) F =
        ∑ p : OrderedDistinctPair Row,
          ratLinearMapRealExtension (L p) F := by
    unfold fixedMarginRowPairHeatBathResidualSumLinear
    rw [ratLinearMapRealExtension_sum]
    simp [L]
  rw [hExt, finiteInnerReal_fintype_sum_right]
  apply Finset.sum_nonneg
  intro p _hp
  have hNorm :=
    fixedMarginRowPairHeatBathResidualLinear_real_inner_eq_norm
      (M := M) p F
  rw [hNorm]
  exact finiteInnerReal_self_nonneg (Ω := FixedMarginState M) _

theorem fixedMarginRowPairHeatBathResidualSumLinear_real_inner_eq_sum_norm
    (M : FixedMarginModel Row Col) (F : FixedMarginState M → ℝ) :
    finiteInnerReal F
        (ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) F) =
      ∑ p : OrderedDistinctPair Row,
        finiteInnerReal
          (ratLinearMapRealExtension
            (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F)
          (ratLinearMapRealExtension
            (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F) := by
  classical
  let L : OrderedDistinctPair Row →
      (FixedMarginState M → Rat) →ₗ[Rat] (FixedMarginState M → Rat) :=
    fun p => fixedMarginRowPairHeatBathResidualLinear (M := M) p
  have hExt :
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) F =
        ∑ p : OrderedDistinctPair Row,
          ratLinearMapRealExtension (L p) F := by
    unfold fixedMarginRowPairHeatBathResidualSumLinear
    rw [ratLinearMapRealExtension_sum]
    simp [L]
  rw [hExt, finiteInnerReal_fintype_sum_right]
  apply Finset.sum_congr rfl
  intro p _hp
  simpa [L] using
    fixedMarginRowPairHeatBathResidualLinear_real_inner_eq_norm
      (M := M) p F

theorem fixedMarginRowPairHeatBathResidualLinear_real_eq_zero_of_sum_zero
    (M : FixedMarginModel Row Col) (F : FixedMarginState M → ℝ)
    (hQ :
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0)
    (p : OrderedDistinctPair Row) :
    ratLinearMapRealExtension
        (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F = 0 := by
  classical
  have hEnergy :=
    fixedMarginRowPairHeatBathResidualSumLinear_real_inner_eq_sum_norm
      (M := M) F
  have hLeftZero :
      finiteInnerReal F
          (ratLinearMapRealExtension
            (fixedMarginRowPairHeatBathResidualSumLinear M) F) = 0 := by
    rw [hQ]
    simp [finiteInnerReal]
  have hSumZero :
      (∑ p : OrderedDistinctPair Row,
        finiteInnerReal
          (ratLinearMapRealExtension
            (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F)
          (ratLinearMapRealExtension
            (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F)) = 0 := by
    rwa [← hEnergy]
  have hNonneg :
      ∀ q ∈ (Finset.univ : Finset (OrderedDistinctPair Row)),
        0 ≤
          finiteInnerReal
            (ratLinearMapRealExtension
              (fixedMarginRowPairHeatBathResidualLinear (M := M) q) F)
            (ratLinearMapRealExtension
              (fixedMarginRowPairHeatBathResidualLinear (M := M) q) F) := by
    intro q _hq
    exact finiteInnerReal_self_nonneg (Ω := FixedMarginState M) _
  have hpZero :=
    (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSumZero p
      (Finset.mem_univ p)
  exact
    (finiteInnerReal_self_eq_zero_iff (Ω := FixedMarginState M)
      (ratLinearMapRealExtension
        (fixedMarginRowPairHeatBathResidualLinear (M := M) p) F)).mp hpZero

theorem fixedMarginRowPairHeatBathResidualSumLinear_real_eq_zero_constant_on_rowPair_fiber
    (M : FixedMarginModel Row Col) (F : FixedMarginState M → ℝ)
    (hQ :
      ratLinearMapRealExtension
          (fixedMarginRowPairHeatBathResidualSumLinear M) F = 0)
    (p : OrderedDistinctPair Row)
    {X Y : FixedMarginState M}
    (hXY :
      fixedMarginRowPairOutsideKey (M := M) p X =
        fixedMarginRowPairOutsideKey (M := M) p Y) :
    F X = F Y := by
  exact
    fixedMarginRowPairHeatBathResidualLinear_real_eq_zero_constant_on_fiber
      (M := M) p F
      (fixedMarginRowPairHeatBathResidualLinear_real_eq_zero_of_sum_zero
        (M := M) F hQ p)
      hXY

theorem fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_nonneg
    (M : FixedMarginModel Row Col) :
    ∀ F : EuclideanSpace ℝ (FixedMarginState M),
      finiteMeanZeroEuclidean F →
        0 ≤ finiteInnerEuclidean F
          (ratLinearMapEuclideanExtension
            (Ω := FixedMarginState M)
            (fixedMarginRowPairHeatBathResidualSumLinear M) F) := by
  intro F _hF
  have hReal :=
    fixedMarginRowPairHeatBathResidualSumLinear_real_nonneg
      (M := M) (euclideanToFunction F)
  change
    0 ≤ finiteInnerReal (euclideanToFunction F)
      (euclideanToFunction
        (ratLinearMapEuclideanExtension
          (Ω := FixedMarginState M)
          (fixedMarginRowPairHeatBathResidualSumLinear M) F))
  rw [euclideanToFunction_ratLinearMapEuclideanExtension]
  exact hReal

theorem fixedMarginRowPairHeatBathResidualSum_sum_eq_zero
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat) :
    (∑ X : FixedMarginState M,
        fixedMarginRowPairHeatBathResidualSum M f X) = 0 := by
  classical
  unfold fixedMarginRowPairHeatBathResidualSum
  have hExpand :
      (∑ X : FixedMarginState M,
          (∑ p : OrderedDistinctPair Row,
            fixedMarginRowPairHeatBathResidual (M := M) p f) X) =
        ∑ X : FixedMarginState M,
          ∑ p : OrderedDistinctPair Row,
            fixedMarginRowPairHeatBathResidual (M := M) p f X := by
    apply Finset.sum_congr rfl
    intro X _hX
    simp only [Finset.sum_apply]
  rw [hExpand]
  rw [Finset.sum_comm]
  exact
    Finset.sum_eq_zero fun p _hp =>
      fixedMarginRowPairHeatBathResidual_sum_eq_zero (M := M) p f

theorem fixedMarginRowPairHeatBathResidualSumLinear_preserves_finiteMeanZero
    (M : FixedMarginModel Row Col) :
    ∀ f : FixedMarginState M → Rat,
      finiteMeanZero f →
        finiteMeanZero (fixedMarginRowPairHeatBathResidualSumLinear M f) := by
  intro f _hf
  unfold finiteMeanZero
  rw [fixedMarginRowPairHeatBathResidualSumLinear_apply]
  exact fixedMarginRowPairHeatBathResidualSum_sum_eq_zero M f

theorem fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_preserves_finiteMeanZero
    (M : FixedMarginModel Row Col) :
    ∀ F : EuclideanSpace ℝ (FixedMarginState M),
      finiteMeanZeroEuclidean F →
        finiteMeanZeroEuclidean
          (ratLinearMapEuclideanExtension
            (Ω := FixedMarginState M)
            (fixedMarginRowPairHeatBathResidualSumLinear M) F) :=
  ratLinearMapEuclideanExtension_preserves_finiteMeanZeroEuclidean_of_preserves_finiteMeanZero
    (Ω := FixedMarginState M)
    (fixedMarginRowPairHeatBathResidualSumLinear M)
    (fixedMarginRowPairHeatBathResidualSumLinear_preserves_finiteMeanZero M)

theorem fixedMarginRowPairHeatBathResidualSum_inner_eq_sum_dirichlet
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat) :
    finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) =
      ∑ p : OrderedDistinctPair Row,
        finiteOperatorDirichlet
          (fixedMarginRowPairHeatBathOperator (M := M) p) f := by
  unfold fixedMarginRowPairHeatBathResidualSum
  rw [finiteInner_fintype_sum_right]
  apply Finset.sum_congr rfl
  intro p _
  exact
    finiteInner_fixedMarginRowPairHeatBathResidual_right_eq_dirichlet
      (M := M) p f

theorem fixedMarginRowPairHeatBathResidualSum_norm_eq_double_cross
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat) :
    finiteInner
        (fixedMarginRowPairHeatBathResidualSum M f)
        (fixedMarginRowPairHeatBathResidualSum M f) =
      ∑ p : OrderedDistinctPair Row,
        ∑ q : OrderedDistinctPair Row,
          finiteInner
            (fixedMarginRowPairHeatBathResidual (M := M) p f)
            (fixedMarginRowPairHeatBathResidual (M := M) q f) := by
  unfold fixedMarginRowPairHeatBathResidualSum
  rw [finiteInner_fintype_sum_left]
  apply Finset.sum_congr rfl
  intro p _
  rw [finiteInner_fintype_sum_right]

theorem fixedMarginRowPairHeatBathResidualSum_norm_ge_inner_of_properIntersecting_sum_nonneg
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat)
    (hProper :
      0 ≤ ∑ p : OrderedDistinctPair Row,
        ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
          (fun q => properIntersectingPairs p q)),
          finiteInner
            (fixedMarginRowPairHeatBathResidual (M := M) p f)
            (fixedMarginRowPairHeatBathResidual (M := M) q f)) :
    finiteInner
        (fixedMarginRowPairHeatBathResidualSum M f)
        (fixedMarginRowPairHeatBathResidualSum M f) ≥
      finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) := by
  classical
  let C : OrderedDistinctPair Row → OrderedDistinctPair Row → Rat :=
    fun p q =>
      finiteInner
        (fixedMarginRowPairHeatBathResidual (M := M) p f)
        (fixedMarginRowPairHeatBathResidual (M := M) q f)
  have hCross :
      (∑ p : OrderedDistinctPair Row,
          ∑ q : OrderedDistinctPair Row, C p q) ≥
        ∑ p : OrderedDistinctPair Row, C p p :=
    orderedPairDoubleCrossSum_ge_diagonal_of_properIntersecting_sum_nonneg
      (α := Row) C
      (by
        intro p q _hpqNe hpqSame
        exact
          fixedMarginRowPairHeatBathResidual_cross_nonneg_of_sameUnorderedPair
            (M := M) p q hpqSame f)
      (by
        intro p q hpqDisjoint
        exact
          fixedMarginRowPairHeatBathResidual_cross_nonneg_of_disjoint_rowSet
            (M := M) p q hpqDisjoint f)
      (by
        simpa [C] using hProper)
  calc
    finiteInner
        (fixedMarginRowPairHeatBathResidualSum M f)
        (fixedMarginRowPairHeatBathResidualSum M f) =
        ∑ p : OrderedDistinctPair Row,
          ∑ q : OrderedDistinctPair Row, C p q := by
          rw [fixedMarginRowPairHeatBathResidualSum_norm_eq_double_cross]
    _ ≥ ∑ p : OrderedDistinctPair Row, C p p := hCross
    _ = ∑ p : OrderedDistinctPair Row,
          finiteOperatorDirichlet
            (fixedMarginRowPairHeatBathOperator (M := M) p) f := by
          apply Finset.sum_congr rfl
          intro p _hp
          dsimp [C]
          exact
            finiteInner_fixedMarginRowPairHeatBathResidual_self_eq_dirichlet
              (M := M) p f
    _ = finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) := by
          rw [fixedMarginRowPairHeatBathResidualSum_inner_eq_sum_dirichlet]

theorem fixedMarginRowPairHeatBathResidualSum_norm_ge_inner_of_triple_local_orderedPair_double_lower
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat)
    (hLocal :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        (2 : Rat) *
          (∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
            (fun p => orderedPairRowSet p ⊆ T)),
            finiteInner
              (fixedMarginRowPairHeatBathResidual (M := M) p f)
              (fixedMarginRowPairHeatBathResidual (M := M) p f)) ≤
          ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
            (fun p => orderedPairRowSet p ⊆ T)),
            ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
              (fun q => orderedPairRowSet q ⊆ T)),
              finiteInner
                (fixedMarginRowPairHeatBathResidual (M := M) p f)
                (fixedMarginRowPairHeatBathResidual (M := M) q f)) :
    finiteInner
        (fixedMarginRowPairHeatBathResidualSum M f)
        (fixedMarginRowPairHeatBathResidualSum M f) ≥
      finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) := by
  classical
  let C : OrderedDistinctPair Row → OrderedDistinctPair Row → Rat :=
    fun p q =>
      finiteInner
        (fixedMarginRowPairHeatBathResidual (M := M) p f)
        (fixedMarginRowPairHeatBathResidual (M := M) q f)
  have hProper :
      0 ≤ ∑ p : OrderedDistinctPair Row,
        ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
          (fun q => properIntersectingPairs p q)), C p q :=
    properIntersecting_sum_nonneg_of_triple_local_orderedPair_double_lower
      (α := Row) C
      (by
        intro p q hpq
        dsimp [C]
        rw [← fixedMarginRowPairHeatBathResidual_eq_of_orderedPairRowSet_eq
          (M := M) p q hpq f])
      (by
        intro T hT
        simpa [C] using hLocal T hT)
  exact
    fixedMarginRowPairHeatBathResidualSum_norm_ge_inner_of_properIntersecting_sum_nonneg
      (M := M) f (by simpa [C] using hProper)

noncomputable def fixedMarginRowPairHeatBathResidualSumOnRowSet
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (f : FixedMarginState M → Rat) : FixedMarginState M → Rat :=
  ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
    (fun p => orderedPairRowSet p ⊆ T)),
    fixedMarginRowPairHeatBathResidual (M := M) p f

noncomputable def fixedMarginRowPairHeatBathResidualSumOnRowSetLinear
    (M : FixedMarginModel Row Col) (T : Finset Row) :
    (FixedMarginState M → Rat) →ₗ[Rat] (FixedMarginState M → Rat) :=
  ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
    (fun p => orderedPairRowSet p ⊆ T)),
    fixedMarginRowPairHeatBathResidualLinear (M := M) p

@[simp]
theorem fixedMarginRowPairHeatBathResidualSumOnRowSetLinear_apply
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T f =
      fixedMarginRowPairHeatBathResidualSumOnRowSet M T f := by
  unfold fixedMarginRowPairHeatBathResidualSumOnRowSetLinear
    fixedMarginRowPairHeatBathResidualSumOnRowSet
  ext X
  simp [Finset.sum_apply]

abbrev OrderedDistinctPairInRowSet (Row : Type*) [Fintype Row] [DecidableEq Row]
    (T : Finset Row) :=
  {p : OrderedDistinctPair Row // orderedPairRowSet p ⊆ T}

noncomputable def orderedDistinctPairInRowSetEquivSubtype
    (Row : Type*) [Fintype Row] [DecidableEq Row] (T : Finset Row) :
    OrderedDistinctPairInRowSet Row T ≃
      OrderedDistinctPair {r : Row // r ∈ T} where
  toFun := by
    intro p
    refine ⟨(⟨p.1.1.1, ?_⟩, ⟨p.1.1.2, ?_⟩), ?_⟩
    · exact p.2 (mem_orderedPairRowSet_left p.1)
    · exact p.2 (mem_orderedPairRowSet_right p.1)
    · intro h
      exact p.1.2 (congrArg Subtype.val h)
  invFun := by
    intro p
    refine ⟨⟨(p.1.1.1, p.1.2.1), ?_⟩, ?_⟩
    · intro h
      exact p.2 (Subtype.ext h)
    · intro x hx
      simp [orderedPairRowSet] at hx
      rcases hx with hx | hx
      · rw [hx]
        exact p.1.1.2
      · rw [hx]
        exact p.1.2.2
  left_inv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    ext <;> rfl
  right_inv := by
    intro p
    apply Subtype.ext
    ext <;> rfl

theorem orderedDistinctPairInRowSet_card
    (Row : Type*) [Fintype Row] [DecidableEq Row] (T : Finset Row) :
    Fintype.card (OrderedDistinctPairInRowSet Row T) =
      T.card * (T.card - 1) := by
  classical
  calc
    Fintype.card (OrderedDistinctPairInRowSet Row T) =
        Fintype.card (OrderedDistinctPair {r : Row // r ∈ T}) := by
          exact Fintype.card_congr
            (orderedDistinctPairInRowSetEquivSubtype Row T)
    _ = Fintype.card {r : Row // r ∈ T} *
          (Fintype.card {r : Row // r ∈ T} - 1) := by
          exact orderedDistinctPair_card {r : Row // r ∈ T}
    _ = T.card * (T.card - 1) := by
          have hCard :
              Fintype.card {r : Row // r ∈ T} = T.card := by
            simp
          rw [hCard]

theorem orderedDistinctPairInRowSet_card_of_powersetCard_three
    (Row : Type*) [Fintype Row] [DecidableEq Row] {T : Finset Row}
    (hT : T ∈ (Finset.univ : Finset Row).powersetCard 3) :
    Fintype.card (OrderedDistinctPairInRowSet Row T) = 6 := by
  have hCard : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
  rw [orderedDistinctPairInRowSet_card, hCard]

noncomputable def fixedMarginRowPairHeatBathAverageOnRowSet
    (M : FixedMarginModel Row Col) (T : Finset Row) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  averageOperator
    (fun p : OrderedDistinctPairInRowSet Row T =>
      fixedMarginRowPairHeatBathOperator (M := M) p.1)

noncomputable def fixedMarginRowPairHeatBathAverageOnRowSetLinear
    (M : FixedMarginModel Row Col) (T : Finset Row) :
    (FixedMarginState M → Rat) →ₗ[Rat] (FixedMarginState M → Rat) :=
  ((1 : Rat) / (Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat)) •
    (∑ p : OrderedDistinctPairInRowSet Row T,
      finiteCondExpLinear (fixedMarginRowPairOutsideKey (M := M) p.1))

noncomputable def fixedMarginRowPairHeatBathGeneratorOnRowSet
    (M : FixedMarginModel Row Col) (T : Finset Row) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  averageOperator
    (fun p : OrderedDistinctPairInRowSet Row T =>
      projectionGenerator (fixedMarginRowPairOutsideKey (M := M) p.1))

theorem fixedMarginRowPairHeatBathGeneratorOnRowSet_relation
    (M : FixedMarginModel Row Col) {T : Finset Row}
    (hT : T ∈ (Finset.univ : Finset Row).powersetCard 3) :
    OperatorGeneratorRelation
      (fixedMarginRowPairHeatBathAverageOnRowSet M T)
      (fixedMarginRowPairHeatBathGeneratorOnRowSet M T) := by
  have hCard : Fintype.card (OrderedDistinctPairInRowSet Row T) = 6 :=
    orderedDistinctPairInRowSet_card_of_powersetCard_three Row hT
  haveI : Nonempty (OrderedDistinctPairInRowSet Row T) := by
    exact Fintype.card_pos_iff.mp (by rw [hCard]; norm_num)
  unfold fixedMarginRowPairHeatBathAverageOnRowSet
    fixedMarginRowPairHeatBathGeneratorOnRowSet fixedMarginRowPairHeatBathOperator
  exact
    averageProjectionGenerator_relation
      (Ω := FixedMarginState M)
      (fun p : OrderedDistinctPairInRowSet Row T =>
        fixedMarginRowPairOutsideKey (M := M) p.1)

@[simp]
theorem fixedMarginRowPairHeatBathAverageOnRowSetLinear_apply
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathAverageOnRowSetLinear M T f =
      fixedMarginRowPairHeatBathAverageOnRowSet M T f := by
  unfold fixedMarginRowPairHeatBathAverageOnRowSetLinear
    fixedMarginRowPairHeatBathAverageOnRowSet fixedMarginRowPairHeatBathOperator
    averageOperator
  ext X
  simp [Finset.sum_apply, div_eq_mul_inv, mul_comm]

noncomputable def fixedMarginRowSetHeatBathOperator
    (M : FixedMarginModel Row Col) (T : Finset Row) :
    (FixedMarginState M → Rat) → (FixedMarginState M → Rat) :=
  finiteCondExp (fixedMarginRowSetOutsideKey (M := M) T)

noncomputable def fixedMarginRowSetHeatBathOperatorLinear
    (M : FixedMarginModel Row Col) (T : Finset Row) :
    (FixedMarginState M → Rat) →ₗ[Rat] (FixedMarginState M → Rat) :=
  finiteCondExpLinear (fixedMarginRowSetOutsideKey (M := M) T)

@[simp]
theorem fixedMarginRowSetHeatBathOperatorLinear_apply
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowSetHeatBathOperatorLinear M T f =
      fixedMarginRowSetHeatBathOperator M T f := by
  rfl

theorem fixedMarginRowSetHeatBathOperator_rowPairHeatBathOperator
    (M : FixedMarginModel Row Col) {T : Finset Row}
    {p : OrderedDistinctPair Row} (hpT : orderedPairRowSet p ⊆ T)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowSetHeatBathOperator M T
        (fixedMarginRowPairHeatBathOperator (M := M) p f) =
      fixedMarginRowSetHeatBathOperator M T f := by
  exact
    finiteCondExp_tower_of_refines
      (Ω := FixedMarginState M)
      (keyCoarse := fixedMarginRowSetOutsideKey (M := M) T)
      (keyFine := fixedMarginRowPairOutsideKey (M := M) p)
      (by
        intro X Y hXY
        exact
          fixedMarginRowSetOutsideKey_eq_of_rowPairOutsideKey_eq
            (M := M) hpT hXY)
      f

theorem fixedMarginRowSetHeatBathOperator_averageOnRowSetLinear
    (M : FixedMarginModel Row Col) {T : Finset Row}
    (hT : T ∈ (Finset.univ : Finset Row).powersetCard 3)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowSetHeatBathOperatorLinear M T
        (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T f) =
      fixedMarginRowSetHeatBathOperatorLinear M T f := by
  classical
  let P := OrderedDistinctPairInRowSet Row T
  let rowL := fixedMarginRowSetHeatBathOperatorLinear M T
  let pairL : P → (FixedMarginState M → Rat) →ₗ[Rat]
      (FixedMarginState M → Rat) :=
    fun p => finiteCondExpLinear (fixedMarginRowPairOutsideKey (M := M) p.1)
  have hCardNat : Fintype.card P = 6 :=
    orderedDistinctPairInRowSet_card_of_powersetCard_three Row hT
  have hCardNe : (Fintype.card P : Rat) ≠ 0 := by
    rw [hCardNat]
    norm_num
  have hEach : ∀ p : P, rowL (pairL p f) = rowL f := by
    intro p
    change
      fixedMarginRowSetHeatBathOperator M T
          (fixedMarginRowPairHeatBathOperator (M := M) p.1 f) =
        fixedMarginRowSetHeatBathOperator M T f
    exact
      fixedMarginRowSetHeatBathOperator_rowPairHeatBathOperator
        (M := M) p.2 f
  unfold fixedMarginRowPairHeatBathAverageOnRowSetLinear
  change
    rowL ((((1 : Rat) / (Fintype.card P : Rat)) •
      (∑ p : P, pairL p)) f) = rowL f
  calc
    rowL ((((1 : Rat) / (Fintype.card P : Rat)) •
        (∑ p : P, pairL p)) f) =
        ((1 : Rat) / (Fintype.card P : Rat)) •
          (∑ p : P, rowL (pairL p f)) := by
          rw [LinearMap.smul_apply, map_smul]
          simp only [LinearMap.sum_apply]
          rw [map_sum]
    _ =
        ((1 : Rat) / (Fintype.card P : Rat)) •
          (∑ _p : P, rowL f) := by
          congr 1
          apply Finset.sum_congr rfl
          intro p _hp
          exact hEach p
    _ = rowL f := by
          ext X
          change
            ((1 : Rat) / (Fintype.card P : Rat)) *
                ((∑ _p : P, rowL f) X) =
              rowL f X
          simp only [Finset.sum_apply]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hCardNe]

theorem fixedMarginRowSetHeatBathOperator_euclidean_averageOnRowSet
    (M : FixedMarginModel Row Col) {T : Finset Row}
    (hT : T ∈ (Finset.univ : Finset Row).powersetCard 3)
    (F : EuclideanSpace ℝ (FixedMarginState M)) :
    ratLinearMapEuclideanExtension
        (Ω := FixedMarginState M)
        (fixedMarginRowSetHeatBathOperatorLinear M T)
        (ratLinearMapEuclideanExtension
          (Ω := FixedMarginState M)
          (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) F) =
      ratLinearMapEuclideanExtension
        (Ω := FixedMarginState M)
        (fixedMarginRowSetHeatBathOperatorLinear M T) F := by
  let rowL := fixedMarginRowSetHeatBathOperatorLinear M T
  let avgL := fixedMarginRowPairHeatBathAverageOnRowSetLinear M T
  have hCompRat : rowL.comp avgL = rowL := by
    apply LinearMap.ext
    intro f
    exact
      fixedMarginRowSetHeatBathOperator_averageOnRowSetLinear
        (M := M) hT f
  calc
    ratLinearMapEuclideanExtension (Ω := FixedMarginState M) rowL
        (ratLinearMapEuclideanExtension (Ω := FixedMarginState M) avgL F) =
        ((ratLinearMapEuclideanExtension (Ω := FixedMarginState M) rowL).comp
          (ratLinearMapEuclideanExtension (Ω := FixedMarginState M) avgL)) F := by
          rfl
    _ =
        ratLinearMapEuclideanExtension
          (Ω := FixedMarginState M) (rowL.comp avgL) F := by
          rw [ratLinearMapEuclideanExtension_comp]
    _ =
        ratLinearMapEuclideanExtension
          (Ω := FixedMarginState M) rowL F := by
          rw [hCompRat]

theorem fixedMarginRowSetHeatBathOperatorLinear_sum_eq
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (f : FixedMarginState M → Rat) :
    (∑ X : FixedMarginState M,
      fixedMarginRowSetHeatBathOperatorLinear M T f X) =
      ∑ X : FixedMarginState M, f X := by
  change
    (∑ X : FixedMarginState M,
      fixedMarginRowSetHeatBathOperator M T f X) =
      ∑ X : FixedMarginState M, f X
  exact
    finiteCondExp_sum_eq
      (Ω := FixedMarginState M)
      (fixedMarginRowSetOutsideKey (M := M) T) f

theorem fixedMarginRowSet_centered_average_rayleigh_of_operatorSpectralGapAtLeast
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (hGap :
      OperatorSpectralGapAtLeast
        (Ω := FixedMarginState M)
        (fixedMarginRowPairHeatBathAverageOnRowSet M T)
        ((1 : Rat) / 3)) :
    ∀ F : EuclideanSpace ℝ (FixedMarginState M),
      ratLinearMapEuclideanExtension
          (Ω := FixedMarginState M)
          (fixedMarginRowSetHeatBathOperatorLinear M T) F = 0 →
        finiteInnerEuclidean F
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) F) ≤
          ((2 : ℝ) / 3) * finiteInnerEuclidean F F := by
  intro F hCenter
  let rowL := fixedMarginRowSetHeatBathOperatorLinear M T
  let avgL := fixedMarginRowPairHeatBathAverageOnRowSetLinear M T
  have hMean : finiteMeanZeroEuclidean F := by
    exact
      finiteMeanZeroEuclidean_of_ratLinearMapEuclideanExtension_eq_zero_of_sum_eq
        (Ω := FixedMarginState M) rowL
        (fixedMarginRowSetHeatBathOperatorLinear_sum_eq (M := M) T)
        (by simpa [rowL] using hCenter)
  have hGapLinear :
      OperatorSpectralGapAtLeast
        (Ω := FixedMarginState M)
        (fun f => avgL f)
        ((1 : Rat) / 3) := by
    intro f hf0
    simpa [avgL, fixedMarginRowPairHeatBathAverageOnRowSetLinear_apply]
      using hGap f hf0
  have hRay :=
    ratLinearMapEuclideanExtension_rayleighUpperOnMeanZero_of_operatorSpectralGapAtLeast
      (Ω := FixedMarginState M) avgL
      (gap := (1 : Rat) / 3) (bound := (2 : Rat) / 3)
      (by norm_num) hGapLinear F hMean
  have h23 : (((2 : Rat) / 3 : Rat) : ℝ) = (2 : ℝ) / 3 := by
    norm_num
  simpa [avgL, h23] using hRay

theorem fixedMarginRowSet_centered_average_rayleighRat_of_fiberwise_gap
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (hFiber :
      ∀ g : FixedMarginState M → Rat,
        fixedMarginRowSetHeatBathOperatorLinear M T g = 0 →
          ∀ b : Row → Col → Option Bool,
            ((1 : Rat) / 3) *
                (∑ X ∈
                  fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
                  g X * g X) ≤
              ∑ X ∈
                fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
                (g X * g X -
                  g X *
                    fixedMarginRowPairHeatBathAverageOnRowSet M T g X)) :
    ∀ g : FixedMarginState M → Rat,
      fixedMarginRowSetHeatBathOperatorLinear M T g = 0 →
        finiteInner g (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T g) ≤
          ((2 : Rat) / 3) * finiteInner g g := by
  intro g hg
  have hCond :
      finiteCondExp (fixedMarginRowSetOutsideKey (M := M) T) g = 0 := by
    ext X
    simpa [fixedMarginRowSetHeatBathOperatorLinear] using congrFun hg X
  have hGap :
      ((1 : Rat) / 3) * finiteInner g g ≤
        finiteOperatorDirichlet
          (fixedMarginRowPairHeatBathAverageOnRowSet M T) g :=
    finiteOperatorDirichlet_centered_gap_of_fiberwise
      (Ω := FixedMarginState M)
      (key := fixedMarginRowSetOutsideKey (M := M) T)
      (T := fixedMarginRowPairHeatBathAverageOnRowSet M T)
      (gamma := (1 : Rat) / 3)
      (by
        intro h hh b
        exact hFiber h (by
          ext X
          simpa [fixedMarginRowSetHeatBathOperatorLinear] using congrFun hh X) b)
      g hCond
  rw [fixedMarginRowPairHeatBathAverageOnRowSetLinear_apply]
  unfold finiteOperatorDirichlet at hGap
  linarith

theorem fixedMarginRowSet_centered_average_rayleigh_of_fiberwise_gap
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (hFiber :
      ∀ g : FixedMarginState M → Rat,
        fixedMarginRowSetHeatBathOperatorLinear M T g = 0 →
          ∀ b : Row → Col → Option Bool,
            ((1 : Rat) / 3) *
                (∑ X ∈
                  fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
                  g X * g X) ≤
              ∑ X ∈
                fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
                (g X * g X -
                  g X *
                    fixedMarginRowPairHeatBathAverageOnRowSet M T g X)) :
    ∀ F : EuclideanSpace ℝ (FixedMarginState M),
      ratLinearMapEuclideanExtension
          (Ω := FixedMarginState M)
          (fixedMarginRowSetHeatBathOperatorLinear M T) F = 0 →
        finiteInnerEuclidean F
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) F) ≤
          ((2 : ℝ) / 3) * finiteInnerEuclidean F F := by
  intro F hCenter
  let key : FixedMarginState M → Row → Col → Option Bool :=
    fixedMarginRowSetOutsideKey (M := M) T
  let rowL := fixedMarginRowSetHeatBathOperatorLinear M T
  let avgL := fixedMarginRowPairHeatBathAverageOnRowSetLinear M T
  let f : FixedMarginState M → ℝ := euclideanToFunction F
  have hCenterRealExt :
      ratLinearMapRealExtension rowL f = 0 := by
    calc
      ratLinearMapRealExtension rowL f =
          euclideanToFunction
            (ratLinearMapEuclideanExtension (Ω := FixedMarginState M) rowL F) := by
            simpa [f] using
              (euclideanToFunction_ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M) rowL F).symm
      _ = 0 := by
            rw [hCenter]
            ext X
            simp [euclideanToFunction]
  have hCenterReal :
      finiteCondExpReal key f = 0 := by
    have hCast :=
      congrArg
        (fun L : (FixedMarginState M → ℝ) →ₗ[ℝ]
            (FixedMarginState M → ℝ) => L f)
        (ratLinearMapRealExtension_finiteCondExpLinear
          (Ω := FixedMarginState M) key)
    change finiteCondExpRealLinear key f = 0
    rw [← hCast]
    simpa [rowL, key, fixedMarginRowSetHeatBathOperatorLinear] using hCenterRealExt
  have hSpan :
      f ∈ ratSubmoduleRealSpan
        (Ω := FixedMarginState M) (LinearMap.ker rowL) := by
    have h :=
      finiteCondExpReal_eq_zero_mem_ratSubmoduleRealSpan_ker
        (Ω := FixedMarginState M) key hCenterReal
    simpa [rowL, key, fixedMarginRowSetHeatBathOperatorLinear] using h
  have hRayReal :
      finiteInnerReal f (ratLinearMapRealExtension avgL f) ≤
        (((2 : Rat) / 3 : Rat) : ℝ) * finiteInnerReal f f :=
    ratLinearMapRealExtension_rayleighUpper_on_ratSubmoduleRealSpan
      (Ω := FixedMarginState M)
      avgL (LinearMap.ker rowL)
      (bound := (2 : Rat) / 3)
      (by
        intro g hg
        have hg0 : rowL g = 0 := (LinearMap.mem_ker).mp hg
        exact
          fixedMarginRowSet_centered_average_rayleighRat_of_fiberwise_gap
            (M := M) T hFiber g (by simpa [rowL] using hg0))
      hSpan
  have h23 : (((2 : Rat) / 3 : Rat) : ℝ) = (2 : ℝ) / 3 := by
    norm_num
  change
    finiteInnerReal f
        (euclideanToFunction
          (ratLinearMapEuclideanExtension
            (Ω := FixedMarginState M) avgL F)) ≤
      ((2 : ℝ) / 3) * finiteInnerReal f f
  rw [euclideanToFunction_ratLinearMapEuclideanExtension]
  simpa [f, avgL, h23] using hRayReal

/-- The finite fiber over an outside-row key for a fixed active row set. -/
abbrev FixedMarginRowSetFiber
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool) :=
  {X : FixedMarginState M // fixedMarginRowSetOutsideKey (M := M) T X = b}

theorem fixedMarginRowSetFiber_restrict_inner_eq_fiber_sum
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool) (g : FixedMarginState M → Rat) :
    finiteInner
        (fun X : FixedMarginRowSetFiber M T b => g X.1)
        (fun X : FixedMarginRowSetFiber M T b => g X.1) =
      ∑ X ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
        g X * g X := by
  classical
  let key : FixedMarginState M → Row → Col → Option Bool :=
    fixedMarginRowSetOutsideKey (M := M) T
  change
    (∑ X : {X : FixedMarginState M // key X = b}, g X.1 * g X.1) =
      ∑ X ∈ fiberFinset key b, g X * g X
  exact (sum_fiberFinset_eq_subtype key b (fun X => g X * g X)).symm

theorem fixedMarginRowSetFiber_restrict_meanZero_of_centered
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool) (g : FixedMarginState M → Rat)
    (hg : fixedMarginRowSetHeatBathOperatorLinear M T g = 0) :
    finiteMeanZero
      (fun X : FixedMarginRowSetFiber M T b => g X.1) := by
  classical
  let key : FixedMarginState M → Row → Col → Option Bool :=
    fixedMarginRowSetOutsideKey (M := M) T
  have hCond : finiteCondExp key g = 0 := by
    ext X
    simpa [key, fixedMarginRowSetHeatBathOperatorLinear] using congrFun hg X
  unfold finiteMeanZero
  change (∑ X : {X : FixedMarginState M // key X = b}, g X.1) = 0
  rw [← sum_fiberFinset_eq_subtype key b g]
  by_cases hb : (fiberFinset key b).Nonempty
  · rcases hb with ⟨X, hXmem⟩
    have hXkey : key X = b :=
      (mem_fiberFinset (key := key) (b := b) (x := X)).mp hXmem
    have hSum :=
      (finiteCondExp_eq_zero_iff_fiber_sum_eq_zero
        (Ω := FixedMarginState M) (key := key) g).mp hCond X
    simpa [hXkey] using hSum
  · have hEmpty : fiberFinset key b = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hb
    simp [hEmpty]

/-- A precise local-fiber certificate for the Section 4 three-row input.
The only model-specific field is the equality identifying the abstract local
operator's Dirichlet form with the concrete row-set heat-bath Dirichlet form on
this outside-row fiber. -/
structure FixedMarginRowSetFiberOperatorGapCertificate
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (b : Row → Col → Option Bool) where
  localOperator :
    (FixedMarginRowSetFiber M T b → Rat) →
      (FixedMarginRowSetFiber M T b → Rat)
  gap :
    OperatorSpectralGapAtLeast
      (Ω := FixedMarginRowSetFiber M T b) localOperator ((1 : Rat) / 3)
  dirichlet_eq :
    ∀ g : FixedMarginState M → Rat,
      finiteOperatorDirichlet localOperator
          (fun X : FixedMarginRowSetFiber M T b => g X.1) =
        ∑ X ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
          (g X * g X -
            g X * fixedMarginRowPairHeatBathAverageOnRowSet M T g X)

theorem FixedMarginRowSetFiberOperatorGapCertificate.fiber_gap
    {M : FixedMarginModel Row Col} {T : Finset Row}
    {b : Row → Col → Option Bool}
    (C : FixedMarginRowSetFiberOperatorGapCertificate M T b)
    (g : FixedMarginState M → Rat)
    (hg : fixedMarginRowSetHeatBathOperatorLinear M T g = 0) :
    ((1 : Rat) / 3) *
        (∑ X ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
          g X * g X) ≤
      ∑ X ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
        (g X * g X -
          g X * fixedMarginRowPairHeatBathAverageOnRowSet M T g X) := by
  classical
  let fF : FixedMarginRowSetFiber M T b → Rat := fun X => g X.1
  have hMean : finiteMeanZero fF :=
    fixedMarginRowSetFiber_restrict_meanZero_of_centered
      (M := M) T b g hg
  have hGap := C.gap fF hMean
  have hInner :
      finiteInner fF fF =
        ∑ X ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
          g X * g X :=
    fixedMarginRowSetFiber_restrict_inner_eq_fiber_sum
      (M := M) T b g
  calc
    ((1 : Rat) / 3) *
        (∑ X ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
          g X * g X) =
        ((1 : Rat) / 3) * finiteInner fF fF := by
          rw [hInner]
    _ ≤ finiteOperatorDirichlet C.localOperator fF := hGap
    _ =
        ∑ X ∈ fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
          (g X * g X -
            g X * fixedMarginRowPairHeatBathAverageOnRowSet M T g X) := by
          exact C.dirichlet_eq g

theorem fixedMarginRowSet_fiberwise_gap_of_fiberOperatorGapCertificates
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (hCert :
      ∀ b : Row → Col → Option Bool,
        FixedMarginRowSetFiberOperatorGapCertificate M T b) :
    ∀ g : FixedMarginState M → Rat,
      fixedMarginRowSetHeatBathOperatorLinear M T g = 0 →
        ∀ b : Row → Col → Option Bool,
          ((1 : Rat) / 3) *
              (∑ X ∈
                fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
                g X * g X) ≤
            ∑ X ∈
              fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
              (g X * g X -
                g X * fixedMarginRowPairHeatBathAverageOnRowSet M T g X) := by
  intro g hg b
  exact (hCert b).fiber_gap g hg

theorem fixedMarginRowSet_fiberwise_gap_of_nonempty_fiberOperatorGapCertificates
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (hCert :
      ∀ b : Row → Col → Option Bool,
        (fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b).Nonempty →
          FixedMarginRowSetFiberOperatorGapCertificate M T b) :
    ∀ g : FixedMarginState M → Rat,
      fixedMarginRowSetHeatBathOperatorLinear M T g = 0 →
        ∀ b : Row → Col → Option Bool,
          ((1 : Rat) / 3) *
              (∑ X ∈
                fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
                g X * g X) ≤
            ∑ X ∈
              fiberFinset (fixedMarginRowSetOutsideKey (M := M) T) b,
              (g X * g X -
                g X * fixedMarginRowPairHeatBathAverageOnRowSet M T g X) := by
  intro g hg b
  let key : FixedMarginState M → Row → Col → Option Bool :=
    fixedMarginRowSetOutsideKey (M := M) T
  by_cases hb : (fiberFinset key b).Nonempty
  · exact (hCert b hb).fiber_gap g hg
  · have hEmpty : fiberFinset key b = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hb
    simp [key, hEmpty]

theorem fixedMarginRowPairHeatBathResidualSumOnRowSet_eq_card_mul_sub_average
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (f : FixedMarginState M → Rat) :
    fixedMarginRowPairHeatBathResidualSumOnRowSet M T f =
      fun X =>
        (Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat) *
          (f X - fixedMarginRowPairHeatBathAverageOnRowSet M T f X) := by
  classical
  let S : Finset (OrderedDistinctPair Row) :=
    (Finset.univ : Finset (OrderedDistinctPair Row)).filter
      (fun p => orderedPairRowSet p ⊆ T)
  have hCardNat :
      Fintype.card (OrderedDistinctPairInRowSet Row T) = S.card := by
    simpa [S, OrderedDistinctPairInRowSet] using
      (Fintype.card_of_subtype S (by intro p; simp [S]))
  funext X
  have hSumSubtype :
      (∑ p : OrderedDistinctPairInRowSet Row T,
          fixedMarginRowPairHeatBathOperator (M := M) p.1 f X) =
        ∑ p ∈ S, fixedMarginRowPairHeatBathOperator (M := M) p f X := by
    symm
    simpa [S, OrderedDistinctPairInRowSet] using
      (Finset.sum_subtype
        (s := S)
        (h := by intro p; simp [S])
        (f := fun p : OrderedDistinctPair Row =>
          fixedMarginRowPairHeatBathOperator (M := M) p f X))
  unfold fixedMarginRowPairHeatBathResidualSumOnRowSet
    fixedMarginRowPairHeatBathResidual fixedMarginRowPairHeatBathAverageOnRowSet
    fixedMarginRowPairHeatBathOperator finiteCondExpResidual averageOperator
  dsimp [S] at hSumSubtype
  calc
    ((∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
        (fun p => orderedPairRowSet p ⊆ T)),
        (f - finiteCondExp (fixedMarginRowPairOutsideKey (M := M) p) f)) X) =
        ∑ p ∈ S, (f X - fixedMarginRowPairHeatBathOperator (M := M) p f X) := by
          simp [S, fixedMarginRowPairHeatBathOperator, Finset.sum_apply]
    _ =
        (S.card : Rat) * f X -
          ∑ p ∈ S, fixedMarginRowPairHeatBathOperator (M := M) p f X := by
          rw [Finset.sum_sub_distrib]
          rw [Finset.sum_const, nsmul_eq_mul]
    _ =
        (Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat) *
          (f X -
            (∑ p : OrderedDistinctPairInRowSet Row T,
                fixedMarginRowPairHeatBathOperator (M := M) p.1 f X) /
              (Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat)) := by
          rw [hSumSubtype]
          have hCardRat :
              (Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat) =
                (S.card : Rat) := by
            exact_mod_cast hCardNat
          by_cases hS : (S.card : Rat) = 0
          · have hCardZero :
                (Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat) = 0 := by
              rw [hCardRat, hS]
            have hEmpty : S = ∅ := by
              apply Finset.card_eq_zero.mp
              exact_mod_cast hS
            simp [hEmpty, hCardZero]
          · rw [hCardRat]
            field_simp [hS]
            ring

theorem fixedMarginRowPairHeatBathResidualSumOnRowSetLinear_eq_card_smul_id_sub_average
    (M : FixedMarginModel Row Col) (T : Finset Row) :
    fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T =
      (Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat) •
        (LinearMap.id -
          fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) := by
  apply LinearMap.ext
  intro f
  funext X
  have h :=
    congrFun
      (fixedMarginRowPairHeatBathResidualSumOnRowSet_eq_card_mul_sub_average
        (M := M) T f) X
  simpa [fixedMarginRowPairHeatBathResidualSumOnRowSetLinear_apply,
    fixedMarginRowPairHeatBathAverageOnRowSetLinear_apply,
    LinearMap.sub_apply, Pi.sub_apply, smul_eq_mul] using h

theorem fixedMarginRowPairHeatBathResidualSumOnRowSetLinear_selfAdjoint
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (f g : FixedMarginState M → Rat) :
    finiteInner f
        (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T g) =
      finiteInner
        (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T f) g := by
  classical
  unfold fixedMarginRowPairHeatBathResidualSumOnRowSetLinear
  simp only [LinearMap.sum_apply]
  rw [finiteInner_finset_sum_right, finiteInner_finset_sum_left]
  apply Finset.sum_congr rfl
  intro p _hp
  exact fixedMarginRowPairHeatBathResidualLinear_selfAdjoint (M := M) p f g

theorem fixedMarginRowPairHeatBathResidualSumOnRowSet_eigenvalue_eq_zero_or_ge_two_of_average_eigenvector_upper
    (M : FixedMarginModel Row Col) {T : Finset Row}
    (hT : T ∈ (Finset.univ : Finset Row).powersetCard 3)
    (hAvgEig :
      ∀ (ν : ℝ) (F : EuclideanSpace ℝ (FixedMarginState M)),
        F ≠ 0 →
          ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) F =
            ν • F →
          ν = 1 ∨ ν ≤ (2 : ℝ) / 3) :
    ∀ μ : ℝ,
      Module.End.HasEigenvalue
        (ratLinearMapEuclideanExtension
          (Ω := FixedMarginState M)
          (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)) μ →
        μ = 0 ∨ (2 : ℝ) ≤ μ := by
  intro μ hμ
  let A : EuclideanSpace ℝ (FixedMarginState M) →ₗ[ℝ]
      EuclideanSpace ℝ (FixedMarginState M) :=
    ratLinearMapEuclideanExtension
      (Ω := FixedMarginState M)
      (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T)
  let Q : EuclideanSpace ℝ (FixedMarginState M) →ₗ[ℝ]
      EuclideanSpace ℝ (FixedMarginState M) :=
    ratLinearMapEuclideanExtension
      (Ω := FixedMarginState M)
      (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)
  have hCardNat :
      Fintype.card (OrderedDistinctPairInRowSet Row T) = 6 :=
    orderedDistinctPairInRowSet_card_of_powersetCard_three Row hT
  have hCardReal :
      (((Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat) : ℝ)) =
        (6 : ℝ) := by
    exact_mod_cast hCardNat
  have hQrat :
      fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T =
        (Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat) •
          (LinearMap.id -
            fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) :=
    fixedMarginRowPairHeatBathResidualSumOnRowSetLinear_eq_card_smul_id_sub_average
      (M := M) (T := T)
  have hQcast :
      Q =
        (((Fintype.card (OrderedDistinctPairInRowSet Row T) : Rat) : ℝ)) •
          ((LinearMap.id :
              EuclideanSpace ℝ (FixedMarginState M) →ₗ[ℝ]
                EuclideanSpace ℝ (FixedMarginState M)) - A) := by
    dsimp [Q, A]
    have h :=
      congrArg
        (fun L : (FixedMarginState M → Rat) →ₗ[Rat]
            (FixedMarginState M → Rat) =>
          ratLinearMapEuclideanExtension
            (Ω := FixedMarginState M) L)
        hQrat
    rw [ratLinearMapEuclideanExtension_smul,
      ratLinearMapEuclideanExtension_sub,
      ratLinearMapEuclideanExtension_id] at h
    simpa using h
  have hQ :
      Q = (6 : ℝ) •
        ((LinearMap.id :
            EuclideanSpace ℝ (FixedMarginState M) →ₗ[ℝ]
              EuclideanSpace ℝ (FixedMarginState M)) - A) := by
    simpa [hCardReal] using hQcast
  exact
    eigenvalue_eq_zero_or_ge_two_of_six_smul_id_sub_eigenvector_upper
      A Q hQ
      (by
        intro ν F hFne hAF
        exact hAvgEig ν F hFne (by simpa [A] using hAF))
      (by simpa [Q] using hμ)

theorem fixedMarginRowPairHeatBathResidualSumOnRowSet_local_eigenvalue_eq_zero_or_ge_two_of_average_eigenvector_upper
    (M : FixedMarginModel Row Col)
    (hAvgEig :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        ∀ (ν : ℝ) (F : EuclideanSpace ℝ (FixedMarginState M)),
          F ≠ 0 →
            ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) F =
              ν • F →
            ν = 1 ∨ ν ≤ (2 : ℝ) / 3) :
    ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (ratLinearMapEuclideanExtension
            (Ω := FixedMarginState M)
            (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)) μ →
          μ = 0 ∨ (2 : ℝ) ≤ μ := by
  intro T hT
  exact
    fixedMarginRowPairHeatBathResidualSumOnRowSet_eigenvalue_eq_zero_or_ge_two_of_average_eigenvector_upper
      (M := M) hT (hAvgEig T hT)

theorem fixedMarginRowPairHeatBathResidualSumOnRowSet_local_eigenvalue_eq_zero_or_ge_two_of_centered_average_rayleigh
    (M : FixedMarginModel Row Col)
    (P :
      ∀ _ : Finset Row,
        EuclideanSpace ℝ (FixedMarginState M) →ₗ[ℝ]
          EuclideanSpace ℝ (FixedMarginState M))
    (hPreserveFiberAverage :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        ∀ F : EuclideanSpace ℝ (FixedMarginState M),
          P T
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) F) =
            P T F)
    (hCenteredRayleigh :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        ∀ F : EuclideanSpace ℝ (FixedMarginState M),
          P T F = 0 →
            finiteInnerEuclidean F
                (ratLinearMapEuclideanExtension
                  (Ω := FixedMarginState M)
                  (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) F) ≤
              ((2 : ℝ) / 3) * finiteInnerEuclidean F F) :
    ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (ratLinearMapEuclideanExtension
            (Ω := FixedMarginState M)
            (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)) μ →
          μ = 0 ∨ (2 : ℝ) ≤ μ := by
  refine
    fixedMarginRowPairHeatBathResidualSumOnRowSet_local_eigenvalue_eq_zero_or_ge_two_of_average_eigenvector_upper
      (M := M) ?_
  intro T hT ν F hFne hEig
  let A : EuclideanSpace ℝ (FixedMarginState M) →ₗ[ℝ]
      EuclideanSpace ℝ (FixedMarginState M) :=
    ratLinearMapEuclideanExtension
      (Ω := FixedMarginState M)
      (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T)
  exact
    eigenvector_eq_one_or_le_of_projection_fixed_rayleigh
      A (P T)
      (by
        intro G
        simpa [A] using hPreserveFiberAverage T hT G)
      (by
        intro G hG
        simpa [finiteInnerEuclidean_eq_inner, A] using
          hCenteredRayleigh T hT G hG)
      F hFne (by simpa [A] using hEig)

theorem fixedMarginRowPairHeatBathResidualSumOnRowSet_local_eigenvalue_eq_zero_or_ge_two_of_rowSet_centered_average_rayleigh
    (M : FixedMarginModel Row Col)
    (hCenteredRayleigh :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        ∀ F : EuclideanSpace ℝ (FixedMarginState M),
          ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowSetHeatBathOperatorLinear M T) F = 0 →
            finiteInnerEuclidean F
                (ratLinearMapEuclideanExtension
                  (Ω := FixedMarginState M)
                  (fixedMarginRowPairHeatBathAverageOnRowSetLinear M T) F) ≤
              ((2 : ℝ) / 3) * finiteInnerEuclidean F F) :
    ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (ratLinearMapEuclideanExtension
            (Ω := FixedMarginState M)
            (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)) μ →
          μ = 0 ∨ (2 : ℝ) ≤ μ :=
  fixedMarginRowPairHeatBathResidualSumOnRowSet_local_eigenvalue_eq_zero_or_ge_two_of_centered_average_rayleigh
    (M := M)
    (P := fun T =>
      ratLinearMapEuclideanExtension
        (Ω := FixedMarginState M)
        (fixedMarginRowSetHeatBathOperatorLinear M T))
    (by
      intro T hT F
      exact fixedMarginRowSetHeatBathOperator_euclidean_averageOnRowSet
        (M := M) hT F)
    hCenteredRayleigh

theorem fixedMarginRowPairHeatBathResidualSumOnRowSet_two_mul_inner_le_norm_of_canonicalReal_rayleigh_lower
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (hRay :
      ∀ F : EuclideanSpace ℝ (FixedMarginState M),
        (2 : ℝ) * finiteInnerEuclidean F F ≤
          finiteInnerEuclidean F
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T) F)) :
    ∀ f : FixedMarginState M → Rat,
      (2 : Rat) *
          finiteInner f
            (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f) ≤
        finiteInner
          (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f)
          (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f) := by
  intro f
  have h :=
    ratLinearMap_scaled_quadratic_le_of_canonicalEuclidean_rayleigh_lower
      (Ω := FixedMarginState M)
      (T := fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)
      (c := (2 : Rat))
      (by norm_num)
      (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear_selfAdjoint M T)
      hRay f
  simpa [fixedMarginRowPairHeatBathResidualSumOnRowSetLinear_apply] using h

theorem fixedMarginRowPairHeatBathResidualSumOnRowSet_two_mul_inner_le_norm_of_canonicalReal_eigenvalue_eq_zero_or_ge
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (hEig :
      ∀ μ : ℝ,
        Module.End.HasEigenvalue
          (ratLinearMapEuclideanExtension
            (Ω := FixedMarginState M)
            (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)) μ →
          μ = 0 ∨ (2 : ℝ) ≤ μ) :
    ∀ f : FixedMarginState M → Rat,
      (2 : Rat) *
          finiteInner f
            (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f) ≤
        finiteInner
          (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f)
          (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f) := by
  intro f
  have h :=
    ratLinearMap_scaled_quadratic_le_of_canonicalEuclidean_eigenvalue_eq_zero_or_ge
      (Ω := FixedMarginState M)
      (T := fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)
      (c := (2 : Rat))
      (by norm_num)
      (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear_selfAdjoint M T)
      hEig f
  simpa [fixedMarginRowPairHeatBathResidualSumOnRowSetLinear_apply] using h

theorem fixedMarginRowPairHeatBathResidualSumOnRowSet_inner_eq_diag
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (f : FixedMarginState M → Rat) :
    finiteInner f
        (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f) =
      ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
        (fun p => orderedPairRowSet p ⊆ T)),
        finiteInner
          (fixedMarginRowPairHeatBathResidual (M := M) p f)
          (fixedMarginRowPairHeatBathResidual (M := M) p f) := by
  classical
  unfold fixedMarginRowPairHeatBathResidualSumOnRowSet
  rw [finiteInner_finset_sum_right]
  apply Finset.sum_congr rfl
  intro p _hp
  calc
    finiteInner f
        (fixedMarginRowPairHeatBathResidual (M := M) p f) =
        finiteOperatorDirichlet
          (fixedMarginRowPairHeatBathOperator (M := M) p) f := by
          exact
            finiteInner_fixedMarginRowPairHeatBathResidual_right_eq_dirichlet
              (M := M) p f
    _ = finiteInner
          (fixedMarginRowPairHeatBathResidual (M := M) p f)
          (fixedMarginRowPairHeatBathResidual (M := M) p f) := by
          exact
            (finiteInner_fixedMarginRowPairHeatBathResidual_self_eq_dirichlet
              (M := M) p f).symm

theorem fixedMarginRowPairHeatBathResidualSumOnRowSet_norm_eq_double_cross
    (M : FixedMarginModel Row Col) (T : Finset Row)
    (f : FixedMarginState M → Rat) :
    finiteInner
        (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f)
        (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f) =
      ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
        (fun p => orderedPairRowSet p ⊆ T)),
        ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
          (fun q => orderedPairRowSet q ⊆ T)),
          finiteInner
            (fixedMarginRowPairHeatBathResidual (M := M) p f)
            (fixedMarginRowPairHeatBathResidual (M := M) q f) := by
  classical
  unfold fixedMarginRowPairHeatBathResidualSumOnRowSet
  rw [finiteInner_finset_sum_left]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [finiteInner_finset_sum_right]

theorem fixedMarginRowPairHeatBathResidualSum_norm_ge_inner_of_triple_local_residual_sum_norm_lower
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat)
    (hLocalNorm :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        (2 : Rat) *
            finiteInner f
              (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f) ≤
          finiteInner
            (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f)
            (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f)) :
    finiteInner
        (fixedMarginRowPairHeatBathResidualSum M f)
        (fixedMarginRowPairHeatBathResidualSum M f) ≥
      finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) := by
  classical
  refine
    fixedMarginRowPairHeatBathResidualSum_norm_ge_inner_of_triple_local_orderedPair_double_lower
      (M := M) f ?_
  intro T hT
  have h := hLocalNorm T hT
  simpa [fixedMarginRowPairHeatBathResidualSumOnRowSet_inner_eq_diag,
    fixedMarginRowPairHeatBathResidualSumOnRowSet_norm_eq_double_cross] using h

/-- Strong ordered-pair quadratic form from the proper-intersection residual
sum.  This keeps the ordered-pair normalization explicit: the diagonal term is
counted twice by the same-unordered bucket. -/
theorem fixedMarginRowPairHeatBathResidualSum_two_mul_inner_le_norm_of_properIntersecting_sum_nonneg
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat)
    (hProper :
      0 ≤ ∑ p : OrderedDistinctPair Row,
        ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
          (fun q => properIntersectingPairs p q)),
          finiteInner
            (fixedMarginRowPairHeatBathResidual (M := M) p f)
            (fixedMarginRowPairHeatBathResidual (M := M) q f)) :
    (2 : Rat) *
        finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) ≤
      finiteInner
        (fixedMarginRowPairHeatBathResidualSum M f)
        (fixedMarginRowPairHeatBathResidualSum M f) := by
  classical
  let C : OrderedDistinctPair Row → OrderedDistinctPair Row → Rat :=
    fun p q =>
      finiteInner
        (fixedMarginRowPairHeatBathResidual (M := M) p f)
        (fixedMarginRowPairHeatBathResidual (M := M) q f)
  have hCross :
      (2 : Rat) * (∑ p : OrderedDistinctPair Row, C p p) ≤
        ∑ p : OrderedDistinctPair Row,
          ∑ q : OrderedDistinctPair Row, C p q :=
    orderedPairDoubleCrossSum_ge_two_mul_diagonal_of_properIntersecting_sum_nonneg
      (α := Row) C
      (by
        intro p q hpq
        dsimp [C]
        rw [← fixedMarginRowPairHeatBathResidual_eq_of_orderedPairRowSet_eq
          (M := M) p q hpq f])
      (by
        intro p q hpqDisjoint
        dsimp [C]
        exact
          fixedMarginRowPairHeatBathResidual_cross_nonneg_of_disjoint_rowSet
            (M := M) p q hpqDisjoint f)
      (by
        simpa [C] using hProper)
  have hDiag :
      (∑ p : OrderedDistinctPair Row, C p p) =
        finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) := by
    calc
      (∑ p : OrderedDistinctPair Row, C p p) =
          ∑ p : OrderedDistinctPair Row,
            finiteOperatorDirichlet
              (fixedMarginRowPairHeatBathOperator (M := M) p) f := by
            apply Finset.sum_congr rfl
            intro p _hp
            dsimp [C]
            exact
              finiteInner_fixedMarginRowPairHeatBathResidual_self_eq_dirichlet
                (M := M) p f
      _ = finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) := by
            rw [fixedMarginRowPairHeatBathResidualSum_inner_eq_sum_dirichlet]
  calc
    (2 : Rat) *
        finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) =
        (2 : Rat) * (∑ p : OrderedDistinctPair Row, C p p) := by
          rw [hDiag]
    _ ≤ ∑ p : OrderedDistinctPair Row,
          ∑ q : OrderedDistinctPair Row, C p q := hCross
    _ = finiteInner
          (fixedMarginRowPairHeatBathResidualSum M f)
          (fixedMarginRowPairHeatBathResidualSum M f) := by
          rw [fixedMarginRowPairHeatBathResidualSum_norm_eq_double_cross]

/-- Strong global ordered-pair quadratic bound obtained from the local
three-row ordered-pair inequalities. -/
theorem fixedMarginRowPairHeatBathResidualSum_two_mul_inner_le_norm_of_triple_local_orderedPair_double_lower
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat)
    (hLocal :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        (2 : Rat) *
          (∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
            (fun p => orderedPairRowSet p ⊆ T)),
            finiteInner
              (fixedMarginRowPairHeatBathResidual (M := M) p f)
              (fixedMarginRowPairHeatBathResidual (M := M) p f)) ≤
          ∑ p ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
            (fun p => orderedPairRowSet p ⊆ T)),
            ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
              (fun q => orderedPairRowSet q ⊆ T)),
              finiteInner
                (fixedMarginRowPairHeatBathResidual (M := M) p f)
                (fixedMarginRowPairHeatBathResidual (M := M) q f)) :
    (2 : Rat) *
        finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) ≤
      finiteInner
        (fixedMarginRowPairHeatBathResidualSum M f)
        (fixedMarginRowPairHeatBathResidualSum M f) := by
  classical
  let C : OrderedDistinctPair Row → OrderedDistinctPair Row → Rat :=
    fun p q =>
      finiteInner
        (fixedMarginRowPairHeatBathResidual (M := M) p f)
        (fixedMarginRowPairHeatBathResidual (M := M) q f)
  have hProper :
      0 ≤ ∑ p : OrderedDistinctPair Row,
        ∑ q ∈ ((Finset.univ : Finset (OrderedDistinctPair Row)).filter
          (fun q => properIntersectingPairs p q)), C p q :=
    properIntersecting_sum_nonneg_of_triple_local_orderedPair_double_lower
      (α := Row) C
      (by
        intro p q hpq
        dsimp [C]
        rw [← fixedMarginRowPairHeatBathResidual_eq_of_orderedPairRowSet_eq
          (M := M) p q hpq f])
      (by
        intro T hT
        simpa [C] using hLocal T hT)
  exact
    fixedMarginRowPairHeatBathResidualSum_two_mul_inner_le_norm_of_properIntersecting_sum_nonneg
      (M := M) f (by simpa [C] using hProper)

/-- Strong local-operator form of the all-row three-row reduction.  This is the
ordered-pair version of the manuscript inequality
`||Q_T h||^2 >= <h,Q_T h>` for unordered pairs. -/
theorem fixedMarginRowPairHeatBathResidualSum_two_mul_inner_le_norm_of_triple_local_residual_sum_norm_lower
    (M : FixedMarginModel Row Col) (f : FixedMarginState M → Rat)
    (hLocalNorm :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        (2 : Rat) *
            finiteInner f
              (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f) ≤
          finiteInner
            (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f)
            (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f)) :
    (2 : Rat) *
        finiteInner f (fixedMarginRowPairHeatBathResidualSum M f) ≤
      finiteInner
        (fixedMarginRowPairHeatBathResidualSum M f)
        (fixedMarginRowPairHeatBathResidualSum M f) := by
  classical
  refine
    fixedMarginRowPairHeatBathResidualSum_two_mul_inner_le_norm_of_triple_local_orderedPair_double_lower
      (M := M) f ?_
  intro T hT
  have h := hLocalNorm T hT
  simpa [fixedMarginRowPairHeatBathResidualSumOnRowSet_inner_eq_diag,
    fixedMarginRowPairHeatBathResidualSumOnRowSet_norm_eq_double_cross] using h

theorem fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_two_mul_inner_le_norm_of_triple_local_residual_sum_norm_lower
    (M : FixedMarginModel Row Col)
    (hLocalNorm :
      ∀ f : FixedMarginState M → Rat,
        ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
          (2 : Rat) *
              finiteInner f
                (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f) ≤
            finiteInner
              (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f)
              (fixedMarginRowPairHeatBathResidualSumOnRowSet M T f)) :
    ∀ F : EuclideanSpace ℝ (FixedMarginState M),
      finiteMeanZeroEuclidean F →
        (2 : ℝ) *
            finiteInnerEuclidean F
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F) ≤
          finiteInnerEuclidean
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F)
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F) := by
  intro F _hF0
  refine
    ratLinearMapEuclideanExtension_scaled_quadratic_le_of_rat
      (Ω := FixedMarginState M)
      (fixedMarginRowPairHeatBathResidualSumLinear M)
      ?_ F
  intro f
  rw [fixedMarginRowPairHeatBathResidualSumLinear_apply]
  exact
    fixedMarginRowPairHeatBathResidualSum_two_mul_inner_le_norm_of_triple_local_residual_sum_norm_lower
      (M := M) f (hLocalNorm f)

theorem fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_two_mul_inner_le_norm_of_triple_local_rayleigh_lower
    (M : FixedMarginModel Row Col)
    (hLocalRayleigh :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        ∀ F : EuclideanSpace ℝ (FixedMarginState M),
          (2 : ℝ) * finiteInnerEuclidean F F ≤
            finiteInnerEuclidean F
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T) F)) :
    ∀ F : EuclideanSpace ℝ (FixedMarginState M),
      finiteMeanZeroEuclidean F →
        (2 : ℝ) *
            finiteInnerEuclidean F
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F) ≤
          finiteInnerEuclidean
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F)
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F) :=
  fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_two_mul_inner_le_norm_of_triple_local_residual_sum_norm_lower
    (M := M)
    (fun f T hT =>
      fixedMarginRowPairHeatBathResidualSumOnRowSet_two_mul_inner_le_norm_of_canonicalReal_rayleigh_lower
        (M := M) T (hLocalRayleigh T hT) f)

theorem fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_two_mul_inner_le_norm_of_triple_local_eigenvalue_eq_zero_or_ge
    (M : FixedMarginModel Row Col)
    (hLocalEig :
      ∀ T ∈ (Finset.univ : Finset Row).powersetCard 3,
        ∀ μ : ℝ,
          Module.End.HasEigenvalue
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumOnRowSetLinear M T)) μ →
            μ = 0 ∨ (2 : ℝ) ≤ μ) :
    ∀ F : EuclideanSpace ℝ (FixedMarginState M),
      finiteMeanZeroEuclidean F →
        (2 : ℝ) *
            finiteInnerEuclidean F
              (ratLinearMapEuclideanExtension
                (Ω := FixedMarginState M)
                (fixedMarginRowPairHeatBathResidualSumLinear M) F) ≤
          finiteInnerEuclidean
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F)
            (ratLinearMapEuclideanExtension
              (Ω := FixedMarginState M)
              (fixedMarginRowPairHeatBathResidualSumLinear M) F) :=
  fixedMarginRowPairHeatBathResidualSumLinear_canonicalReal_two_mul_inner_le_norm_of_triple_local_residual_sum_norm_lower
    (M := M)
    (fun f T hT =>
      fixedMarginRowPairHeatBathResidualSumOnRowSet_two_mul_inner_le_norm_of_canonicalReal_eigenvalue_eq_zero_or_ge
        (M := M) T (hLocalEig T hT) f)


end BinaryMatrixModel

end KTV.Johnson
