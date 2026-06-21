import KTV.Johnson.Basic.Dirichlet

open scoped BigOperators

namespace KTV.Johnson

variable {E : Type*} [Fintype E] [DecidableEq E]

section FiniteProbability

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

noncomputable def projectionGenerator {β : Type*} [DecidableEq β]
    (key : Ω → β) (f : Ω → Rat) (x : Ω) : Rat :=
  finiteCondExp key f x - f x

omit [DecidableEq Ω] in
theorem projectionGenerator_relation {β : Type*} [DecidableEq β]
    (key : Ω → β) :
    OperatorGeneratorRelation (finiteCondExp key) (projectionGenerator key) := by
  intro f x
  rfl

noncomputable def averageOperator {ι : Type*} [Fintype ι]
    (T : ι → (Ω → Rat) → (Ω → Rat)) (f : Ω → Rat) (x : Ω) : Rat :=
  (∑ i : ι, T i f x) / (Fintype.card ι : Rat)

noncomputable def averageProjectionOperator {ι β : Type*}
    [Fintype ι] [DecidableEq β]
    (key : ι → Ω → β) : (Ω → Rat) → (Ω → Rat) :=
  averageOperator fun i => finiteCondExp (key i)

noncomputable def averageProjectionGenerator {ι β : Type*}
    [Fintype ι] [DecidableEq β]
    (key : ι → Ω → β) : (Ω → Rat) → (Ω → Rat) :=
  averageOperator fun i => projectionGenerator (key i)

omit [DecidableEq Ω] in
theorem averageProjectionGenerator_relation {ι β : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq β]
    (key : ι → Ω → β) :
    OperatorGeneratorRelation
      (averageProjectionOperator key) (averageProjectionGenerator key) := by
  intro f x
  unfold averageProjectionOperator averageProjectionGenerator averageOperator
    projectionGenerator
  have hCardPosNat : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr inferInstance
  have hCardNe : (Fintype.card ι : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardPosNat
  rw [Finset.sum_sub_distrib]
  have hConst :
      (∑ _i : ι, f x) = (Fintype.card ι : Rat) * f x := by
    rw [Finset.sum_const, Finset.card_univ]
    simp [nsmul_eq_mul]
  rw [hConst]
  field_simp [hCardNe]

omit [DecidableEq Ω] in
theorem averageProjectionGenerator_eq_operatorDifferenceGenerator
    {ι β : Type*} [Fintype ι] [Nonempty ι] [DecidableEq β]
    (key : ι → Ω → β) :
    averageProjectionGenerator key =
      operatorDifferenceGenerator (averageProjectionOperator key) := by
  funext f x
  simpa [operatorDifferenceGenerator] using
    averageProjectionGenerator_relation (Ω := Ω) key f x

theorem deterministicProposalKernel_apply_eq_averageOperator
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (step : ι → Ω → Ω) (f : Ω → Rat) :
    (deterministicProposalKernel step).apply f =
      averageOperator (fun i (g : Ω → Rat) x => g (step i x)) f := by
  funext x
  let n : Rat := (Fintype.card ι : Rat)
  unfold FiniteMarkovKernel.apply deterministicProposalKernel averageOperator
  have hFiber :
      ∀ i : ι,
        (∑ y : Ω, (if step i x = y then (1 : Rat) else 0) * f y) =
          f (step i x) := by
    intro i
    rw [Finset.sum_eq_single (step i x)]
    · simp
    · intro y _ hy
      rw [if_neg (fun h : step i x = y => hy h.symm)]
      simp
    · intro hnot
      exact (hnot (Finset.mem_univ (step i x))).elim
  calc
    (∑ y : Ω,
      ((∑ i : ι, if step i x = y then (1 : Rat) else 0) /
        (Fintype.card ι : Rat)) * f y) =
        (∑ y : Ω,
          ((∑ i : ι, if step i x = y then (1 : Rat) else 0) * f y) / n) := by
        apply Finset.sum_congr rfl
        intro y _
        dsimp [n]
        ring
    _ =
        (∑ y : Ω,
          (∑ i : ι, if step i x = y then (1 : Rat) else 0) * f y) / n := by
        rw [Finset.sum_div]
    _ =
        (∑ y : Ω,
          ∑ i : ι, (if step i x = y then (1 : Rat) else 0) * f y) / n := by
        apply congrArg (fun z => z / n)
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_mul]
    _ =
        (∑ i : ι,
          ∑ y : Ω, (if step i x = y then (1 : Rat) else 0) * f y) / n := by
        rw [Finset.sum_comm]
    _ = (∑ i : ι, f (step i x)) / n := by
        apply congrArg (fun z => z / n)
        apply Finset.sum_congr rfl
        intro i _
        exact hFiber i

theorem deterministicProposalKernel_lazy_apply_eq_operatorConvexCombination_averageOperator
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (step : ι → Ω → Ω)
    (scale : Rat) (hScaleNonneg : 0 ≤ scale) (hScaleLeOne : scale ≤ 1)
    (f : Ω → Rat) :
    ((deterministicProposalKernel step).lazyFromActive
        scale hScaleNonneg hScaleLeOne).apply f =
      operatorConvexCombination
        (Ω := Ω) scale
        (averageOperator (fun i (g : Ω → Rat) x => g (step i x))) f := by
  funext x
  have hLazy :=
    congrFun
      (FiniteMarkovKernel.apply_lazyFromActive_eq_operatorConvexCombination
        (Ω := Ω) scale hScaleNonneg hScaleLeOne
        (deterministicProposalKernel step) f) x
  have hActive :=
    congrFun (deterministicProposalKernel_apply_eq_averageOperator step f) x
  unfold operatorConvexCombination at *
  rw [hActive] at hLazy
  exact hLazy

section ProposalTransport

variable {Ω' ι : Type*} [Fintype Ω'] [DecidableEq Ω'] [Fintype ι]

/-- Pointwise conjugacy of deterministic proposal maps across a state-space
equivalence. -/
def StepConjugates (e : Ω ≃ Ω')
    (step : ι → Ω → Ω) (step' : ι → Ω' → Ω') : Prop :=
  ∀ i x, step' i (e x) = e (step i x)

omit [Fintype Ω] [Fintype Ω'] [DecidableEq Ω] [DecidableEq Ω'] in
theorem transportOperator_averageOperator
    (e : Ω ≃ Ω') (T : ι → (Ω → Rat) → (Ω → Rat)) :
    transportOperator e (averageOperator T) =
      averageOperator (fun i => transportOperator e (T i)) := by
  funext f y
  rfl

omit [Fintype Ω] [Fintype Ω'] [DecidableEq Ω] [DecidableEq Ω'] in
theorem transportOperator_operatorConvexCombination
    (e : Ω ≃ Ω') (scale : Rat) (T : (Ω → Rat) → (Ω → Rat)) :
    transportOperator e (operatorConvexCombination (Ω := Ω) scale T) =
      operatorConvexCombination (Ω := Ω') scale (transportOperator e T) := by
  funext f y
  unfold transportOperator pushFunction pullFunction operatorConvexCombination
  simp

omit [Fintype Ω] [Fintype Ω'] [DecidableEq Ω] [DecidableEq Ω'] in
theorem transportOperator_stepAverage_of_conjugates
    (e : Ω ≃ Ω') {step : ι → Ω → Ω} {step' : ι → Ω' → Ω'}
    (hStep : StepConjugates e step step') :
    transportOperator e
        (averageOperator (fun i (g : Ω → Rat) x => g (step i x))) =
      averageOperator (fun i (g : Ω' → Rat) y => g (step' i y)) := by
  funext f y
  unfold transportOperator pushFunction pullFunction averageOperator
  apply congrArg (fun z => z / (Fintype.card ι : Rat))
  apply Finset.sum_congr rfl
  intro i _
  have h := hStep i (e.symm y)
  simpa using congrArg f h.symm

theorem transportOperator_deterministicProposalKernel_apply_of_conjugates
    [Nonempty ι]
    (e : Ω ≃ Ω') {step : ι → Ω → Ω} {step' : ι → Ω' → Ω'}
    (hStep : StepConjugates e step step') :
    transportOperator e (deterministicProposalKernel step).apply =
      (deterministicProposalKernel step').apply := by
  have hLeft :
      (deterministicProposalKernel step).apply =
        averageOperator (fun i (g : Ω → Rat) x => g (step i x)) := by
    funext f
    exact deterministicProposalKernel_apply_eq_averageOperator
      (Ω := Ω) step f
  have hRight :
      (deterministicProposalKernel step').apply =
        averageOperator (fun i (g : Ω' → Rat) y => g (step' i y)) := by
    funext f
    exact deterministicProposalKernel_apply_eq_averageOperator
      (Ω := Ω') step' f
  rw [hLeft, hRight]
  exact transportOperator_stepAverage_of_conjugates
    (Ω := Ω) e hStep

theorem transportOperator_lazyDeterministicProposalKernel_apply_of_conjugates
    [Nonempty ι]
    (e : Ω ≃ Ω') {step : ι → Ω → Ω} {step' : ι → Ω' → Ω'}
    (hStep : StepConjugates e step step')
    (scale : Rat) (hScaleNonneg : 0 ≤ scale) (hScaleLeOne : scale ≤ 1) :
    transportOperator e
        ((deterministicProposalKernel step).lazyFromActive
          scale hScaleNonneg hScaleLeOne).apply =
      ((deterministicProposalKernel step').lazyFromActive
          scale hScaleNonneg hScaleLeOne).apply := by
  have hLazyLeft :
      ((deterministicProposalKernel step).lazyFromActive
          scale hScaleNonneg hScaleLeOne).apply =
        operatorConvexCombination
          (Ω := Ω) scale (deterministicProposalKernel step).apply := by
    funext f
    exact
      FiniteMarkovKernel.apply_lazyFromActive_eq_operatorConvexCombination
        (Ω := Ω) scale hScaleNonneg hScaleLeOne
        (deterministicProposalKernel step) f
  have hLazyRight :
      ((deterministicProposalKernel step').lazyFromActive
          scale hScaleNonneg hScaleLeOne).apply =
        operatorConvexCombination
          (Ω := Ω') scale (deterministicProposalKernel step').apply := by
    funext f
    exact
      FiniteMarkovKernel.apply_lazyFromActive_eq_operatorConvexCombination
        (Ω := Ω') scale hScaleNonneg hScaleLeOne
        (deterministicProposalKernel step') f
  rw [hLazyLeft, hLazyRight]
  rw [transportOperator_operatorConvexCombination]
  rw [transportOperator_deterministicProposalKernel_apply_of_conjugates
    (Ω := Ω) e hStep]

end ProposalTransport

omit [Fintype Ω] [DecidableEq Ω] in
theorem averageOperator_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (T : (Ω → Rat) → (Ω → Rat)) :
    averageOperator (fun _i : ι => T) = T := by
  funext f x
  unfold averageOperator
  have hCardPosNat : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι)
  have hCardNe : (Fintype.card ι : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardPosNat
  rw [Finset.sum_const, Finset.card_univ]
  simp [nsmul_eq_mul]

omit [Fintype Ω] [DecidableEq Ω] in
theorem averageOperator_prod_left
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (T : ι → (Ω → Rat) → (Ω → Rat)) :
    averageOperator (fun p : ι × κ => T p.1) = averageOperator T := by
  funext f x
  unfold averageOperator
  have hCardIPosNat : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι)
  have hCardKPosNat : 0 < Fintype.card κ :=
    Fintype.card_pos_iff.mpr (inferInstance : Nonempty κ)
  have hCardINe : (Fintype.card ι : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardIPosNat
  have hCardKNe : (Fintype.card κ : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardKPosNat
  have hSum :
      (∑ p : ι × κ, T p.1 f x) =
        (Fintype.card κ : Rat) * ∑ i : ι, T i f x := by
    calc
      (∑ p : ι × κ, T p.1 f x) =
          ∑ i : ι, ∑ _k : κ, T i f x := by
        rw [Fintype.sum_prod_type]
      _ = ∑ i : ι, (Fintype.card κ : Rat) * T i f x := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_const, Finset.card_univ]
        simp [nsmul_eq_mul]
      _ = (Fintype.card κ : Rat) * ∑ i : ι, T i f x := by
        rw [Finset.mul_sum]
  rw [Fintype.card_prod, hSum]
  field_simp [hCardINe, hCardKNe]
  norm_num [Nat.cast_mul]
  ring

omit [Fintype Ω] [DecidableEq Ω] in
theorem averageOperator_prod_right
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (T : κ → (Ω → Rat) → (Ω → Rat)) :
    averageOperator (fun p : ι × κ => T p.2) = averageOperator T := by
  funext f x
  unfold averageOperator
  have hCardIPosNat : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι)
  have hCardKPosNat : 0 < Fintype.card κ :=
    Fintype.card_pos_iff.mpr (inferInstance : Nonempty κ)
  have hCardINe : (Fintype.card ι : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardIPosNat
  have hCardKNe : (Fintype.card κ : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardKPosNat
  have hSum :
      (∑ p : ι × κ, T p.2 f x) =
        (Fintype.card ι : Rat) * ∑ k : κ, T k f x := by
    calc
      (∑ p : ι × κ, T p.2 f x) =
          ∑ i : ι, ∑ k : κ, T k f x := by
        rw [Fintype.sum_prod_type]
      _ = ∑ k : κ, ∑ _i : ι, T k f x := by
        rw [Finset.sum_comm]
      _ = ∑ k : κ, (Fintype.card ι : Rat) * T k f x := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_const, Finset.card_univ]
        simp [nsmul_eq_mul]
      _ = (Fintype.card ι : Rat) * ∑ k : κ, T k f x := by
        rw [Finset.mul_sum]
  rw [Fintype.card_prod, hSum]
  field_simp [hCardINe, hCardKNe]
  norm_num [Nat.cast_mul]
  ring

omit [Fintype Ω] [DecidableEq Ω] in
theorem averageOperator_prod_nested
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (T : ι → κ → (Ω → Rat) → (Ω → Rat)) :
    averageOperator (fun p : ι × κ => T p.1 p.2) =
      averageOperator (fun i : ι => averageOperator (T i)) := by
  funext f x
  unfold averageOperator
  have hCardIPosNat : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι)
  have hCardKPosNat : 0 < Fintype.card κ :=
    Fintype.card_pos_iff.mpr (inferInstance : Nonempty κ)
  have hCardINe : (Fintype.card ι : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardIPosNat
  have hCardKNe : (Fintype.card κ : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardKPosNat
  have hSum :
      (∑ p : ι × κ, T p.1 p.2 f x) =
        ∑ i : ι, ∑ k : κ, T i k f x := by
    rw [Fintype.sum_prod_type]
  rw [hSum, Fintype.card_prod]
  calc
    (∑ i : ι, ∑ k : κ, T i k f x) /
        ((Fintype.card ι * Fintype.card κ : Nat) : Rat) =
        ((∑ i : ι, ∑ k : κ, T i k f x) / (Fintype.card κ : Rat)) /
          (Fintype.card ι : Rat) := by
      norm_num [Nat.cast_mul]
      field_simp [hCardINe, hCardKNe]
    _ = (∑ i : ι, (∑ k : κ, T i k f x) / (Fintype.card κ : Rat)) /
          (Fintype.card ι : Rat) := by
      rw [Finset.sum_div]

omit [DecidableEq Ω] in
theorem finiteInner_averageOperator_right {ι : Type*} [Fintype ι]
    (T : ι → (Ω → Rat) → (Ω → Rat)) (f g : Ω → Rat) :
    finiteInner f (averageOperator T g) =
      (∑ i : ι, finiteInner f (T i g)) / (Fintype.card ι : Rat) := by
  unfold finiteInner averageOperator
  calc
    (∑ x : Ω, f x * ((∑ i : ι, T i g x) / (Fintype.card ι : Rat))) =
        ∑ x : Ω, (∑ i : ι, f x * T i g x) /
          (Fintype.card ι : Rat) := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        f x * ((∑ i : ι, T i g x) / (Fintype.card ι : Rat)) =
            (f x * (∑ i : ι, T i g x)) / (Fintype.card ι : Rat) := by
          ring
        _ = (∑ i : ι, f x * T i g x) / (Fintype.card ι : Rat) := by
          rw [Finset.mul_sum]
    _ = (∑ x : Ω, (∑ i : ι, f x * T i g x)) /
          (Fintype.card ι : Rat) := by
      rw [Finset.sum_div]
    _ = (∑ i : ι, ∑ x : Ω, f x * T i g x) /
          (Fintype.card ι : Rat) := by
      apply congrArg (fun z => z / (Fintype.card ι : Rat))
      rw [Finset.sum_comm]

omit [DecidableEq Ω] in
theorem averageOperator_selfAdjoint {ι : Type*} [Fintype ι]
    (T : ι → (Ω → Rat) → (Ω → Rat))
    (hSelf :
      ∀ i : ι, ∀ f g : Ω → Rat,
        finiteInner f (T i g) = finiteInner (T i f) g)
    (f g : Ω → Rat) :
    finiteInner f (averageOperator T g) =
      finiteInner (averageOperator T f) g := by
  calc
    finiteInner f (averageOperator T g) =
        (∑ i : ι, finiteInner f (T i g)) /
          (Fintype.card ι : Rat) := by
      exact finiteInner_averageOperator_right (Ω := Ω) T f g
    _ = (∑ i : ι, finiteInner (T i f) g) /
          (Fintype.card ι : Rat) := by
      apply congrArg (fun z => z / (Fintype.card ι : Rat))
      apply Finset.sum_congr rfl
      intro i _
      exact hSelf i f g
    _ = (∑ i : ι, finiteInner g (T i f)) /
          (Fintype.card ι : Rat) := by
      apply congrArg (fun z => z / (Fintype.card ι : Rat))
      apply Finset.sum_congr rfl
      intro i _
      exact finiteInner_comm (Ω := Ω) (T i f) g
    _ = finiteInner g (averageOperator T f) := by
      rw [finiteInner_averageOperator_right (Ω := Ω) T g f]
    _ = finiteInner (averageOperator T f) g := by
      exact finiteInner_comm (Ω := Ω) g (averageOperator T f)

omit [DecidableEq Ω] in
theorem finiteOperatorDirichlet_averageOperator
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (T : ι → (Ω → Rat) → (Ω → Rat)) (f : Ω → Rat) :
    finiteOperatorDirichlet (averageOperator T) f =
      (∑ i : ι, finiteOperatorDirichlet (T i) f) /
        (Fintype.card ι : Rat) := by
  unfold finiteOperatorDirichlet
  rw [finiteInner_averageOperator_right]
  have hCardPosNat : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr inferInstance
  have hCardNe : (Fintype.card ι : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardPosNat
  calc
    finiteInner f f - (∑ i : ι, finiteInner f (T i f)) /
        (Fintype.card ι : Rat) =
        ((Fintype.card ι : Rat) * finiteInner f f -
          ∑ i : ι, finiteInner f (T i f)) /
            (Fintype.card ι : Rat) := by
      field_simp [hCardNe]
    _ = (∑ i : ι, (finiteInner f f - finiteInner f (T i f))) /
        (Fintype.card ι : Rat) := by
      congr 1
      rw [Finset.sum_sub_distrib]
      have hConst :
          (∑ _i : ι, finiteInner f f) =
            (Fintype.card ι : Rat) * finiteInner f f := by
        rw [Finset.sum_const, Finset.card_univ]
        simp [nsmul_eq_mul]
      rw [hConst]

omit [DecidableEq Ω] in
theorem finiteGeneratorDirichlet_averageOperator
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : ι → (Ω → Rat) → (Ω → Rat)) (f : Ω → Rat) :
    finiteGeneratorDirichlet (averageOperator L) f =
      (∑ i : ι, finiteGeneratorDirichlet (L i) f) /
        (Fintype.card ι : Rat) := by
  unfold finiteGeneratorDirichlet
  rw [finiteInner_averageOperator_right]
  have hCardPosNat : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr inferInstance
  have hCardNe : (Fintype.card ι : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hCardPosNat
  calc
    -((∑ i : ι, finiteInner f (L i f)) / (Fintype.card ι : Rat)) =
        (∑ i : ι, -finiteInner f (L i f)) /
          (Fintype.card ι : Rat) := by
      rw [Finset.sum_neg_distrib, neg_div]
    _ = (∑ i : ι, finiteGeneratorDirichlet (L i) f) /
        (Fintype.card ι : Rat) := by
      rfl

omit [DecidableEq Ω] in
theorem generatorSpectralGapAtLeast_averageOperator
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : ι → (Ω → Rat) → (Ω → Rat)) {gap : Rat}
    (hGap : ∀ i : ι, GeneratorSpectralGapAtLeast (Ω := Ω) (L i) gap) :
    GeneratorSpectralGapAtLeast (Ω := Ω) (averageOperator L) gap := by
  intro f hf0
  rw [finiteGeneratorDirichlet_averageOperator (Ω := Ω) L f]
  have hSum :
      (∑ _i : ι, gap * finiteInner f f) ≤
        ∑ i : ι, finiteGeneratorDirichlet (L i) f := by
    exact Finset.sum_le_sum fun i _hi => hGap i f hf0
  have hConst :
      (∑ _i : ι, gap * finiteInner f f) =
        (Fintype.card ι : Rat) * (gap * finiteInner f f) := by
    rw [Finset.sum_const, Finset.card_univ]
    simp [nsmul_eq_mul]
  have hCardPosNat : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr inferInstance
  have hCardPos : 0 < (Fintype.card ι : Rat) := by
    exact_mod_cast hCardPosNat
  have hCardNe : (Fintype.card ι : Rat) ≠ 0 :=
    ne_of_gt hCardPos
  have hDiv :
      ((Fintype.card ι : Rat) * (gap * finiteInner f f)) /
          (Fintype.card ι : Rat) ≤
        (∑ i : ι, finiteGeneratorDirichlet (L i) f) /
          (Fintype.card ι : Rat) := by
    have hSum' :
        (Fintype.card ι : Rat) * (gap * finiteInner f f) ≤
          ∑ i : ι, finiteGeneratorDirichlet (L i) f := by
      simpa [hConst] using hSum
    exact div_le_div_of_nonneg_right hSum' (le_of_lt hCardPos)
  calc
    gap * finiteInner f f =
        ((Fintype.card ι : Rat) * (gap * finiteInner f f)) /
          (Fintype.card ι : Rat) := by
      field_simp [hCardNe]
    _ ≤ (∑ i : ι, finiteGeneratorDirichlet (L i) f) /
        (Fintype.card ι : Rat) := hDiv

omit [DecidableEq Ω] in
theorem finiteGeneratorDirichlet_averageProjectionGenerator
    {ι β : Type*} [Fintype ι] [Nonempty ι] [DecidableEq β]
    (key : ι → Ω → β) (f : Ω → Rat) :
    finiteGeneratorDirichlet (averageProjectionGenerator key) f =
      (∑ i : ι, finiteOperatorDirichlet (finiteCondExp (key i)) f) /
        (Fintype.card ι : Rat) := by
  rw [finiteGeneratorDirichlet_eq_operatorDirichlet_of_relation
    (averageProjectionGenerator_relation (Ω := Ω) key) f]
  exact finiteOperatorDirichlet_averageOperator
    (Ω := Ω) (fun i : ι => finiteCondExp (key i)) f

omit [DecidableEq Ω] in
theorem generatorSpectralGapAtLeast_averageProjectionGenerator_of_scaled_sum_dirichlet_lower
    {ι β : Type*} [Fintype ι] [Nonempty ι] [DecidableEq β]
    (key : ι → Ω → β) {rowPairCount : Rat}
    (hCountPos : 0 < rowPairCount)
    (hLower :
      ∀ f : Ω → Rat, finiteMeanZero f →
        ((Fintype.card ι : Rat) / rowPairCount) * finiteInner f f ≤
          ∑ i : ι, finiteOperatorDirichlet (finiteCondExp (key i)) f) :
    GeneratorSpectralGapAtLeast
      (Ω := Ω) (averageProjectionGenerator key) ((1 : Rat) / rowPairCount) := by
  intro f hf0
  rw [finiteGeneratorDirichlet_averageProjectionGenerator (Ω := Ω) key f]
  have hCardPosNat : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.mpr inferInstance
  have hCardPos : 0 < (Fintype.card ι : Rat) := by
    exact_mod_cast hCardPosNat
  have hCardNe : (Fintype.card ι : Rat) ≠ 0 := ne_of_gt hCardPos
  have hCountNe : rowPairCount ≠ 0 := ne_of_gt hCountPos
  have hDiv :
      (((Fintype.card ι : Rat) / rowPairCount) * finiteInner f f) /
          (Fintype.card ι : Rat) ≤
        (∑ i : ι, finiteOperatorDirichlet (finiteCondExp (key i)) f) /
          (Fintype.card ι : Rat) :=
    div_le_div_of_nonneg_right (hLower f hf0) (le_of_lt hCardPos)
  calc
    ((1 : Rat) / rowPairCount) * finiteInner f f =
        (((Fintype.card ι : Rat) / rowPairCount) * finiteInner f f) /
          (Fintype.card ι : Rat) := by
      field_simp [hCardNe, hCountNe]
    _ ≤ (∑ i : ι, finiteOperatorDirichlet (finiteCondExp (key i)) f) /
        (Fintype.card ι : Rat) := hDiv

noncomputable def threeProjectionGenerator {β : Type*} [DecidableEq β]
    (key : Fin 3 → Ω → β) (f : Ω → Rat) (x : Ω) : Rat :=
  (∑ i : Fin 3, finiteCondExp (key i) f x) / 3 - f x

def LipschitzWith (dist : Ω → Ω → Rat) (L : Rat)
    (f : Ω → Rat) : Prop :=
  ∀ x y, |f x - f y| ≤ L * dist x y

def DistanceNonnegative (dist : Ω → Ω → Rat) : Prop :=
  ∀ x y, 0 ≤ dist x y

def DistanceSeparates (dist : Ω → Ω → Rat) : Prop :=
  ∀ x y, dist x y = 0 → x = y

def FunctionNonconstant (f : Ω → Rat) : Prop :=
  ∃ x y, f x ≠ f y

noncomputable def pairSlope (dist : Ω → Ω → Rat)
    (f : Ω → Rat) (p : Ω × Ω) : Rat :=
  if dist p.1 p.2 = 0 then 0 else |f p.1 - f p.2| / dist p.1 p.2

def OperatorLipschitzContraction
    (T : (Ω → Rat) → (Ω → Rat)) (dist : Ω → Ω → Rat)
    (c : Rat) : Prop :=
  ∀ f : Ω → Rat, ∀ L : Rat, 0 ≤ L →
    LipschitzWith dist L f → LipschitzWith dist (c * L) (T f)

structure ExactLipschitzWitness
    (dist : Ω → Ω → Rat) (f : Ω → Rat) (L : Rat) where
  L_pos : 0 < L
  lipschitz : LipschitzWith dist L f
  x : Ω
  y : Ω
  dist_pos : 0 < dist x y
  tight : |f x - f y| = L * dist x y

omit [Fintype Ω] [DecidableEq Ω] in
theorem abs_eigenvalue_le_of_lipschitz_contraction
    {T : (Ω → Rat) → (Ω → Rat)} {dist : Ω → Ω → Rat}
    {c μ L : Rat} {f : Ω → Rat}
    (hContract : OperatorLipschitzContraction T dist c)
    (hWitness : ExactLipschitzWitness dist f L)
    (hEig : T f = fun x => μ * f x) :
    |μ| ≤ c := by
  have hTLip := hContract f L (le_of_lt hWitness.L_pos) hWitness.lipschitz
  have hBound := hTLip hWitness.x hWitness.y
  have hLeft :
      |T f hWitness.x - T f hWitness.y| =
        |μ| * |f hWitness.x - f hWitness.y| := by
    have hx := congrFun hEig hWitness.x
    have hy := congrFun hEig hWitness.y
    rw [hx, hy]
    have hFactor :
        μ * f hWitness.x - μ * f hWitness.y =
          μ * (f hWitness.x - f hWitness.y) := by
      ring
    rw [hFactor, abs_mul]
  have hDenPos : 0 < L * dist hWitness.x hWitness.y :=
    mul_pos hWitness.L_pos hWitness.dist_pos
  have hBound' :
      |μ| * (L * dist hWitness.x hWitness.y) ≤
        c * (L * dist hWitness.x hWitness.y) := by
    calc
      |μ| * (L * dist hWitness.x hWitness.y)
          = |μ| * |f hWitness.x - f hWitness.y| := by
            rw [hWitness.tight]
      _ = |T f hWitness.x - T f hWitness.y| := hLeft.symm
      _ ≤ (c * L) * dist hWitness.x hWitness.y := hBound
      _ = c * (L * dist hWitness.x hWitness.y) := by ring
  exact (mul_le_mul_iff_of_pos_right hDenPos).mp hBound'

omit [Fintype Ω] [DecidableEq Ω] in
theorem eigenvalue_le_of_lipschitz_contraction
    {T : (Ω → Rat) → (Ω → Rat)} {dist : Ω → Ω → Rat}
    {c μ L : Rat} {f : Ω → Rat}
    (hContract : OperatorLipschitzContraction T dist c)
    (hWitness : ExactLipschitzWitness dist f L)
    (hEig : T f = fun x => μ * f x) :
    μ ≤ c :=
  le_trans (le_abs_self μ)
    (abs_eigenvalue_le_of_lipschitz_contraction hContract hWitness hEig)

def EigenfunctionExactLipschitzWitnesses
    (T : (Ω → Rat) → (Ω → Rat)) (dist : Ω → Ω → Rat) : Prop :=
  ∀ μ : Rat, ∀ f : Ω → Rat,
    finiteMeanZero f → f ≠ 0 → T f = (fun x => μ * f x) →
      ∃ L : Rat, Nonempty (ExactLipschitzWitness dist f L)

omit [DecidableEq Ω] in
theorem functionNonconstant_of_meanZero_ne_zero
    {f : Ω → Rat} (hf0 : finiteMeanZero f) (hfnz : f ≠ 0) :
    FunctionNonconstant f := by
  by_contra hConst
  have hConstEq : ∀ x y, f x = f y := by
    intro x y
    by_contra hxy
    exact hConst ⟨x, y, hxy⟩
  have hx : ∃ x, f x ≠ 0 := by
    by_contra hZero
    have hZero' : ∀ x, f x = 0 := by
      intro x
      by_contra hx
      exact hZero ⟨x, hx⟩
    exact hfnz (funext hZero')
  rcases hx with ⟨x0, hx0⟩
  have hSum : (∑ x : Ω, f x) = (Fintype.card Ω : Rat) * f x0 := by
    calc
      (∑ x : Ω, f x) = ∑ _x : Ω, f x0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact hConstEq x x0
      _ = (Fintype.card Ω : Rat) * f x0 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
  have hCardNe : (Fintype.card Ω : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨x0⟩))
  have hMul : (Fintype.card Ω : Rat) * f x0 = 0 := by
    have hf0' : (∑ x : Ω, f x) = 0 := by
      simpa [finiteMeanZero] using hf0
    rwa [hSum] at hf0'
  exact hx0 ((mul_eq_zero.mp hMul).resolve_left hCardNe)

omit [DecidableEq Ω] in
theorem exactLipschitzWitness_of_nonconstant
    {dist : Ω → Ω → Rat} {f : Ω → Rat}
    (hNonneg : DistanceNonnegative dist)
    (hSep : DistanceSeparates dist)
    (hf : FunctionNonconstant f) :
    ∃ L : Rat, Nonempty (ExactLipschitzWitness dist f L) := by
  rcases hf with ⟨x0, y0, hxy0⟩
  have hdist0_ne : dist x0 y0 ≠ 0 := by
    intro hdist
    exact hxy0 (by rw [hSep x0 y0 hdist])
  have hdist0_pos : 0 < dist x0 y0 :=
    lt_of_le_of_ne (hNonneg x0 y0) (Ne.symm hdist0_ne)
  let S : Finset (Ω × Ω) := Finset.univ
  have hS : S.Nonempty := ⟨(x0, y0), by simp [S]⟩
  rcases Finset.exists_max_image S (pairSlope dist f) hS with
    ⟨p, _hpS, hpMax⟩
  refine ⟨pairSlope dist f p, ⟨?_⟩⟩
  have hSlope0Pos : 0 < pairSlope dist f (x0, y0) := by
    unfold pairSlope
    simp [hdist0_ne]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hxy0)) hdist0_pos
  have hLpos : 0 < pairSlope dist f p := by
    exact hSlope0Pos.trans_le (hpMax (x0, y0) (by simp [S]))
  have hpdist_ne : dist p.1 p.2 ≠ 0 := by
    intro hpzero
    have hslope : pairSlope dist f p = 0 := by
      unfold pairSlope
      simp [hpzero]
    linarith
  have hpdist_pos : 0 < dist p.1 p.2 :=
    lt_of_le_of_ne (hNonneg p.1 p.2) (Ne.symm hpdist_ne)
  refine
    { L_pos := hLpos
      lipschitz := ?_
      x := p.1
      y := p.2
      dist_pos := hpdist_pos
      tight := ?_ }
  · intro x y
    by_cases hdist : dist x y = 0
    · have hxy := hSep x y hdist
      have hdiff : f x - f y = 0 := by
        rw [hxy]
        ring
      rw [hdiff, abs_zero, hdist, mul_zero]
    · have hdist_pos : 0 < dist x y :=
        lt_of_le_of_ne (hNonneg x y) (Ne.symm hdist)
      have hSlopeLe := hpMax (x, y) (by simp [S])
      unfold pairSlope at hSlopeLe
      simp [hdist] at hSlopeLe
      exact (div_le_iff₀ hdist_pos).mp hSlopeLe
  · unfold pairSlope
    simp [hpdist_ne]

def LipschitzWithReal (dist : Ω → Ω → Rat) (L : ℝ)
    (f : Ω → ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ L * (dist x y : ℝ)

def FunctionNonconstantReal (f : Ω → ℝ) : Prop :=
  ∃ x y, f x ≠ f y

def OperatorLipschitzContractionReal
    (T : (Ω → ℝ) → (Ω → ℝ)) (dist : Ω → Ω → Rat)
    (c : ℝ) : Prop :=
  ∀ f : Ω → ℝ, ∀ L : ℝ, 0 ≤ L →
    LipschitzWithReal dist L f → LipschitzWithReal dist (c * L) (T f)

noncomputable def pairSlopeReal (dist : Ω → Ω → Rat)
    (f : Ω → ℝ) (p : Ω × Ω) : ℝ :=
  if dist p.1 p.2 = 0 then 0 else |f p.1 - f p.2| / (dist p.1 p.2 : ℝ)

structure ExactLipschitzWitnessReal
    (dist : Ω → Ω → Rat) (f : Ω → ℝ) (L : ℝ) where
  L_pos : 0 < L
  lipschitz : LipschitzWithReal dist L f
  x : Ω
  y : Ω
  dist_pos : 0 < (dist x y : ℝ)
  tight : |f x - f y| = L * (dist x y : ℝ)

omit [Fintype Ω] [DecidableEq Ω] in
theorem real_abs_eigenvalue_le_of_lipschitz_contraction
    {T : (Ω → ℝ) → (Ω → ℝ)} {dist : Ω → Ω → Rat}
    {c μ L : ℝ} {f : Ω → ℝ}
    (hContract : OperatorLipschitzContractionReal T dist c)
    (hWitness : ExactLipschitzWitnessReal dist f L)
    (hEig : T f = fun x => μ * f x) :
    |μ| ≤ c := by
  have hTLip := hContract f L (le_of_lt hWitness.L_pos) hWitness.lipschitz
  have hBound := hTLip hWitness.x hWitness.y
  have hLeft :
      |T f hWitness.x - T f hWitness.y| =
        |μ| * |f hWitness.x - f hWitness.y| := by
    have hx := congrFun hEig hWitness.x
    have hy := congrFun hEig hWitness.y
    rw [hx, hy]
    have hFactor :
        μ * f hWitness.x - μ * f hWitness.y =
          μ * (f hWitness.x - f hWitness.y) := by
      ring
    rw [hFactor, abs_mul]
  have hDenPos : 0 < L * (dist hWitness.x hWitness.y : ℝ) :=
    mul_pos hWitness.L_pos hWitness.dist_pos
  have hBound' :
      |μ| * (L * (dist hWitness.x hWitness.y : ℝ)) ≤
        c * (L * (dist hWitness.x hWitness.y : ℝ)) := by
    calc
      |μ| * (L * (dist hWitness.x hWitness.y : ℝ))
          = |μ| * |f hWitness.x - f hWitness.y| := by
            rw [hWitness.tight]
      _ = |T f hWitness.x - T f hWitness.y| := hLeft.symm
      _ ≤ (c * L) * (dist hWitness.x hWitness.y : ℝ) := hBound
      _ = c * (L * (dist hWitness.x hWitness.y : ℝ)) := by ring
  exact (mul_le_mul_iff_of_pos_right hDenPos).mp hBound'

omit [Fintype Ω] [DecidableEq Ω] in
theorem real_eigenvalue_le_of_lipschitz_contraction
    {T : (Ω → ℝ) → (Ω → ℝ)} {dist : Ω → Ω → Rat}
    {c μ L : ℝ} {f : Ω → ℝ}
    (hContract : OperatorLipschitzContractionReal T dist c)
    (hWitness : ExactLipschitzWitnessReal dist f L)
    (hEig : T f = fun x => μ * f x) :
    μ ≤ c :=
  le_trans (le_abs_self μ)
    (real_abs_eigenvalue_le_of_lipschitz_contraction hContract hWitness hEig)

def RealEigenvalueUpperOnMeanZero
    (T : (Ω → ℝ) → (Ω → ℝ)) (bound : ℝ) : Prop :=
  ∀ μ : ℝ, ∀ f : Ω → ℝ,
    finiteMeanZeroReal f → f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound

def RealEigenfunctionExactLipschitzWitnesses
    (T : (Ω → ℝ) → (Ω → ℝ)) (dist : Ω → Ω → Rat) : Prop :=
  ∀ μ : ℝ, ∀ f : Ω → ℝ,
    finiteMeanZeroReal f → f ≠ 0 → T f = (fun x => μ * f x) →
      ∃ L : ℝ, Nonempty (ExactLipschitzWitnessReal dist f L)

omit [DecidableEq Ω] in
theorem functionNonconstantReal_of_meanZero_ne_zero
    {f : Ω → ℝ} (hf0 : finiteMeanZeroReal f) (hfnz : f ≠ 0) :
    FunctionNonconstantReal f := by
  by_contra hConst
  have hConstEq : ∀ x y, f x = f y := by
    intro x y
    by_contra hxy
    exact hConst ⟨x, y, hxy⟩
  have hx : ∃ x, f x ≠ 0 := by
    by_contra hZero
    have hZero' : ∀ x, f x = 0 := by
      intro x
      by_contra hx
      exact hZero ⟨x, hx⟩
    exact hfnz (funext hZero')
  rcases hx with ⟨x0, hx0⟩
  have hSum : (∑ x : Ω, f x) = (Fintype.card Ω : ℝ) * f x0 := by
    calc
      (∑ x : Ω, f x) = ∑ _x : Ω, f x0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact hConstEq x x0
      _ = (Fintype.card Ω : ℝ) * f x0 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
  have hCardNe : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨x0⟩))
  have hMul : (Fintype.card Ω : ℝ) * f x0 = 0 := by
    have hf0' : (∑ x : Ω, f x) = 0 := by
      simpa [finiteMeanZeroReal] using hf0
    rwa [hSum] at hf0'
  exact hx0 ((mul_eq_zero.mp hMul).resolve_left hCardNe)

omit [DecidableEq Ω] in
theorem exactLipschitzWitnessReal_of_nonconstant
    {dist : Ω → Ω → Rat} {f : Ω → ℝ}
    (hNonneg : DistanceNonnegative dist)
    (hSep : DistanceSeparates dist)
    (hf : FunctionNonconstantReal f) :
    ∃ L : ℝ, Nonempty (ExactLipschitzWitnessReal dist f L) := by
  rcases hf with ⟨x0, y0, hxy0⟩
  have hdist0_ne : dist x0 y0 ≠ 0 := by
    intro hdist
    exact hxy0 (by rw [hSep x0 y0 hdist])
  have hdist0_pos_rat : 0 < dist x0 y0 :=
    lt_of_le_of_ne (hNonneg x0 y0) (Ne.symm hdist0_ne)
  have hdist0_pos : 0 < (dist x0 y0 : ℝ) := by
    exact_mod_cast hdist0_pos_rat
  let S : Finset (Ω × Ω) := Finset.univ
  have hS : S.Nonempty := ⟨(x0, y0), by simp [S]⟩
  rcases Finset.exists_max_image S (pairSlopeReal dist f) hS with
    ⟨p, _hpS, hpMax⟩
  refine ⟨pairSlopeReal dist f p, ⟨?_⟩⟩
  have hSlope0Pos : 0 < pairSlopeReal dist f (x0, y0) := by
    unfold pairSlopeReal
    simp [hdist0_ne]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hxy0)) hdist0_pos
  have hLpos : 0 < pairSlopeReal dist f p := by
    exact hSlope0Pos.trans_le (hpMax (x0, y0) (by simp [S]))
  have hpdist_ne : dist p.1 p.2 ≠ 0 := by
    intro hpzero
    have hslope : pairSlopeReal dist f p = 0 := by
      unfold pairSlopeReal
      simp [hpzero]
    linarith
  have hpdist_pos_rat : 0 < dist p.1 p.2 :=
    lt_of_le_of_ne (hNonneg p.1 p.2) (Ne.symm hpdist_ne)
  have hpdist_pos : 0 < (dist p.1 p.2 : ℝ) := by
    exact_mod_cast hpdist_pos_rat
  refine
    { L_pos := hLpos
      lipschitz := ?_
      x := p.1
      y := p.2
      dist_pos := hpdist_pos
      tight := ?_ }
  · intro x y
    by_cases hdist : dist x y = 0
    · have hxy := hSep x y hdist
      have hdiff : f x - f y = 0 := by
        rw [hxy]
        ring
      rw [hdiff, abs_zero, hdist]
      norm_num
    · have hdist_pos_rat : 0 < dist x y :=
        lt_of_le_of_ne (hNonneg x y) (Ne.symm hdist)
      have hdist_pos : 0 < (dist x y : ℝ) := by
        exact_mod_cast hdist_pos_rat
      have hSlopeLe := hpMax (x, y) (by simp [S])
      unfold pairSlopeReal at hSlopeLe
      simp [hdist] at hSlopeLe
      exact (div_le_iff₀ hdist_pos).mp hSlopeLe
  · unfold pairSlopeReal
    simp [hpdist_ne]

omit [DecidableEq Ω] in
theorem realEigenvalueUpperOnMeanZero_of_lipschitz_contraction
    {T : (Ω → ℝ) → (Ω → ℝ)} {dist : Ω → Ω → Rat} {c : ℝ}
    (hContract : OperatorLipschitzContractionReal T dist c)
    (hWitnesses : RealEigenfunctionExactLipschitzWitnesses T dist) :
    RealEigenvalueUpperOnMeanZero T c := by
  intro μ f hf0 hfnz hEig
  rcases hWitnesses μ f hf0 hfnz hEig with ⟨L, ⟨hL⟩⟩
  exact real_eigenvalue_le_of_lipschitz_contraction hContract hL hEig

omit [DecidableEq Ω] in
theorem realEigenvalueUpperOnMeanZero_of_finite_lipschitz_contraction
    {T : (Ω → ℝ) → (Ω → ℝ)} {dist : Ω → Ω → Rat} {c : ℝ}
    (hContract : OperatorLipschitzContractionReal T dist c)
    (hNonneg : DistanceNonnegative dist)
    (hSep : DistanceSeparates dist) :
    RealEigenvalueUpperOnMeanZero T c := by
  apply realEigenvalueUpperOnMeanZero_of_lipschitz_contraction hContract
  intro _μ f hf0 hfnz _hEig
  exact exactLipschitzWitnessReal_of_nonconstant hNonneg hSep
    (functionNonconstantReal_of_meanZero_ne_zero hf0 hfnz)

/-- Pure arithmetic conversion used repeatedly: a top nonconstant eigenvalue
bound by `2/3` gives a gap bound by `1/3`. -/
theorem gapFromTwoThirdsEigenvalueBound
    {topNonconstantEigenvalue gap : Rat}
    (hGap : gap = 1 - topNonconstantEigenvalue)
    (hEig : topNonconstantEigenvalue ≤ (2 : Rat) / 3) :
    (1 : Rat) / 3 ≤ gap := by
  subst gap
  linarith

theorem swapGapAssembly
    {rowBound columnBound gapH gapSw : Rat}
    (hColumnNonneg : 0 ≤ columnBound)
    (hHeatBath : rowBound ≤ gapH)
    (hComparison : columnBound * gapH ≤ gapSw) :
    columnBound * rowBound ≤ gapSw :=
  le_trans (mul_le_mul_of_nonneg_left hHeatBath hColumnNonneg) hComparison

theorem triangleReductionConsequence
    {M lambda3 : Rat}
    (hPrefactor : 0 ≤ (1 : Rat) - 2 / M)
    (hThree : (1 : Rat) / 3 ≤ lambda3) :
    (1 : Rat) / M ≤ (3 * lambda3 - 1) * ((1 : Rat) - 2 / M) + 1 / M := by
  have hNonneg : 0 ≤ 3 * lambda3 - 1 := by linarith
  have hProduct : 0 ≤ (3 * lambda3 - 1) * ((1 : Rat) - 2 / M) :=
    mul_nonneg hNonneg hPrefactor
  linarith

theorem discretePairGap_from_generatorGap
    {M pairCount lambdaM gammaM : Rat}
    (hMpos : 0 < M) (hPairPos : 0 < pairCount)
    (hLambda : (1 : Rat) / M ≤ lambdaM)
    (hGamma : gammaM = (M / pairCount) * lambdaM) :
    (1 : Rat) / pairCount ≤ gammaM := by
  subst gammaM
  have hFactorNonneg : 0 ≤ M / pairCount :=
    div_nonneg (le_of_lt hMpos) (le_of_lt hPairPos)
  have hMul := mul_le_mul_of_nonneg_left hLambda hFactorNonneg
  have hCancel : (M / pairCount) * M⁻¹ = 1 / pairCount := by
    field_simp [ne_of_gt hMpos, ne_of_gt hPairPos]
  simpa [one_div, hCancel] using hMul

theorem heatBathDiscreteGap_from_triangleReduction
    {M pairCount lambda3 lambdaM gammaM : Rat}
    (hMpos : 0 < M) (hPairPos : 0 < pairCount)
    (hPrefactor : 0 ≤ (1 : Rat) - 2 / M)
    (hThree : (1 : Rat) / 3 ≤ lambda3)
    (hTriangle :
      (3 * lambda3 - 1) * ((1 : Rat) - 2 / M) + 1 / M ≤ lambdaM)
    (hGamma : gammaM = (M / pairCount) * lambdaM) :
    (1 : Rat) / pairCount ≤ gammaM :=
  discretePairGap_from_generatorGap hMpos hPairPos
    ((triangleReductionConsequence hPrefactor hThree).trans hTriangle)
    hGamma

theorem rat_choose_two_pos_of_two_le_nat {m : Nat} (hm : 2 ≤ m) :
    0 < (m.choose 2 : Rat) := by
  exact_mod_cast Nat.choose_pos hm

theorem triangleReduction_prefactor_nonneg_of_two_le_nat {m : Nat}
    (hm : 2 ≤ m) :
    0 ≤ (1 : Rat) - 2 / (m : Rat) := by
  have hmposNat : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have hmpos : 0 < (m : Rat) := by exact_mod_cast hmposNat
  have h2le : (2 : Rat) ≤ (m : Rat) := by exact_mod_cast hm
  have hdiv : (2 : Rat) / (m : Rat) ≤ 1 := (div_le_one hmpos).mpr h2le
  linarith

/-- Finite-operator form of the Section 3/4 triangle reduction.  The fields
keep the Dirichlet-form/generator hypotheses attached to the scalar
normalization constants used by the final arithmetic step. -/
structure FiniteTriangleReductionData
    (L3 LM : (Ω → Rat) → (Ω → Rat)) where
  M : Rat
  pairCount : Rat
  lambda3 : Rat
  lambdaM : Rat
  gammaM : Rat
  M_pos : 0 < M
  pairCount_pos : 0 < pairCount
  prefactor_nonneg : 0 ≤ (1 : Rat) - 2 / M
  three_dirichlet_gap : GeneratorSpectralGapAtLeast L3 lambda3
  three_gap_ge_one_third : (1 : Rat) / 3 ≤ lambda3
  triangle_compare :
    (3 * lambda3 - 1) * ((1 : Rat) - 2 / M) + 1 / M ≤ lambdaM
  gamma_eq : gammaM = (M / pairCount) * lambdaM

/-- Section 4 triangle-reduction comparison data with the three-row gap fixed
at `1/3`.  The actual three-row Poincare/generator gap is supplied separately
from the three-row spectral certificate. -/
structure FiniteTriangleReductionSkeleton
    (L3 LM : (Ω → Rat) → (Ω → Rat)) where
  M : Rat
  pairCount : Rat
  lambdaM : Rat
  gammaM : Rat
  M_pos : 0 < M
  pairCount_pos : 0 < pairCount
  prefactor_nonneg : 0 ≤ (1 : Rat) - 2 / M
  triangle_compare :
    (3 * ((1 : Rat) / 3) - 1) * ((1 : Rat) - 2 / M) + 1 / M ≤ lambdaM
  gamma_eq : gammaM = (M / pairCount) * lambdaM

/-- Operator-level Section 4 certificate: a three-row generator gap `1/3`
implies the two-row heat-bath generator gap with row-pair normalization.
Unlike `FiniteTriangleReductionSkeleton`, this records the actual Poincare
inequality for the heat-bath generator. -/
structure FiniteTriangleReductionOperatorData
    (L3 LH : (Ω → Rat) → (Ω → Rat)) where
  rowPairCount : Rat
  rowPairCount_pos : 0 < rowPairCount
  heatBath_generator_gap :
    GeneratorSpectralGapAtLeast L3 ((1 : Rat) / 3) →
      GeneratorSpectralGapAtLeast LH ((1 : Rat) / rowPairCount)

noncomputable def FiniteTriangleReductionOperatorData.congr
    {L3 L3' LH LH' : (Ω → Rat) → (Ω → Rat)}
    (R : FiniteTriangleReductionOperatorData (Ω := Ω) L3 LH)
    (hL3 : L3 = L3') (hLH : LH = LH') :
    FiniteTriangleReductionOperatorData (Ω := Ω) L3' LH' := by
  subst L3'
  subst LH'
  exact R

noncomputable def FiniteTriangleReductionOperatorData.transport
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']
    {L3 LH : (Ω → Rat) → (Ω → Rat)}
    (e : Ω ≃ Ω')
    (R : FiniteTriangleReductionOperatorData (Ω := Ω) L3 LH) :
    FiniteTriangleReductionOperatorData
      (Ω := Ω') (transportOperator e L3) (transportOperator e LH) where
  rowPairCount := R.rowPairCount
  rowPairCount_pos := R.rowPairCount_pos
  heatBath_generator_gap := by
    intro hThree
    exact
      generatorSpectralGapAtLeast_transport
        (Ω := Ω) e
        (R.heatBath_generator_gap
          (generatorSpectralGapAtLeast_untransport
            (Ω := Ω) e hThree))

noncomputable def FiniteTriangleReductionOperatorData.sameGenerator_three
    {L3 LH : (Ω → Rat) → (Ω → Rat)}
    (hLH : LH = L3) :
    FiniteTriangleReductionOperatorData (Ω := Ω) L3 LH where
  rowPairCount := 3
  rowPairCount_pos := by norm_num
  heatBath_generator_gap := by
    intro hThree
    subst LH
    simpa using hThree

noncomputable def FiniteTriangleReductionOperatorData.ofHeatBathGeneratorGap
    {L3 LH : (Ω → Rat) → (Ω → Rat)}
    {rowPairCount : Rat}
    (hCountPos : 0 < rowPairCount)
    (hGap :
      GeneratorSpectralGapAtLeast
        (Ω := Ω) LH ((1 : Rat) / rowPairCount)) :
    FiniteTriangleReductionOperatorData (Ω := Ω) L3 LH where
  rowPairCount := rowPairCount
  rowPairCount_pos := hCountPos
  heatBath_generator_gap := by
    intro _hThree
    exact hGap

/-- Pure arithmetic saturated triangle skeleton with `gammaM = 1 / choose(m,2)`.
This does **not** construct the Section 4 heat-bath operator comparison; it is
only a convenience for situations where the heat-bath gap has already been
identified with the lower-bound value. -/
noncomputable def FiniteTriangleReductionSkeleton.canonicalNat
    {L3 LM : (Ω → Rat) → (Ω → Rat)}
    (m : Nat) (hm : 2 ≤ m) :
    FiniteTriangleReductionSkeleton L3 LM where
  M := (m : Rat)
  pairCount := (m.choose 2 : Rat)
  lambdaM := (1 : Rat) / (m : Rat)
  gammaM := (1 : Rat) / (m.choose 2 : Rat)
  M_pos := by
    have hmposNat : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
    exact_mod_cast hmposNat
  pairCount_pos := rat_choose_two_pos_of_two_le_nat hm
  prefactor_nonneg := triangleReduction_prefactor_nonneg_of_two_le_nat hm
  triangle_compare := by
    norm_num
  gamma_eq := by
    have hmposNat : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
    have hmpos : (m : Rat) ≠ 0 := by exact_mod_cast (ne_of_gt hmposNat)
    have hpairpos : (m.choose 2 : Rat) ≠ 0 :=
      ne_of_gt (rat_choose_two_pos_of_two_le_nat hm)
    field_simp [hmpos, hpairpos]

noncomputable def FiniteTriangleReductionSkeleton.toData
    {L3 LM : (Ω → Rat) → (Ω → Rat)}
    (S : FiniteTriangleReductionSkeleton L3 LM)
    (hThreeGap : GeneratorSpectralGapAtLeast L3 ((1 : Rat) / 3)) :
    FiniteTriangleReductionData L3 LM where
  M := S.M
  pairCount := S.pairCount
  lambda3 := (1 : Rat) / 3
  lambdaM := S.lambdaM
  gammaM := S.gammaM
  M_pos := S.M_pos
  pairCount_pos := S.pairCount_pos
  prefactor_nonneg := S.prefactor_nonneg
  three_dirichlet_gap := hThreeGap
  three_gap_ge_one_third := le_rfl
  triangle_compare := S.triangle_compare
  gamma_eq := S.gamma_eq

omit [DecidableEq Ω] in
theorem FiniteTriangleReductionData.discretePairGap
    {L3 LM : (Ω → Rat) → (Ω → Rat)}
    (D : FiniteTriangleReductionData L3 LM) :
    (1 : Rat) / D.pairCount ≤ D.gammaM :=
  heatBathDiscreteGap_from_triangleReduction
    D.M_pos D.pairCount_pos D.prefactor_nonneg D.three_gap_ge_one_third
    D.triangle_compare D.gamma_eq

omit [DecidableEq Ω] in
theorem FiniteTriangleReductionSkeleton.discretePairGap
    {L3 LM : (Ω → Rat) → (Ω → Rat)}
    (S : FiniteTriangleReductionSkeleton L3 LM)
    (hThreeGap : GeneratorSpectralGapAtLeast L3 ((1 : Rat) / 3)) :
    (1 : Rat) / S.pairCount ≤ S.gammaM := by
  exact (S.toData hThreeGap).discretePairGap

omit [DecidableEq Ω] in
theorem mainSwapGapAssembly_from_triangleReductionData
    {L3 LM : (Ω → Rat) → (Ω → Rat)}
    (D : FiniteTriangleReductionData L3 LM)
    {colPairCount gammaSw : Rat}
    (hColNonneg : 0 ≤ (1 : Rat) / colPairCount)
    (hSwapComparison : ((1 : Rat) / colPairCount) * D.gammaM ≤ gammaSw) :
    ((1 : Rat) / colPairCount) * ((1 : Rat) / D.pairCount) ≤ gammaSw :=
  swapGapAssembly hColNonneg D.discretePairGap hSwapComparison

omit [DecidableEq Ω] in
theorem mainSwapGapAssembly_from_triangleReductionSkeleton
    {L3 LM : (Ω → Rat) → (Ω → Rat)}
    (S : FiniteTriangleReductionSkeleton L3 LM)
    (hThreeGap : GeneratorSpectralGapAtLeast L3 ((1 : Rat) / 3))
    {colPairCount gammaSw : Rat}
    (hColNonneg : 0 ≤ (1 : Rat) / colPairCount)
    (hSwapComparison : ((1 : Rat) / colPairCount) * S.gammaM ≤ gammaSw) :
    ((1 : Rat) / colPairCount) * ((1 : Rat) / S.pairCount) ≤ gammaSw :=
  swapGapAssembly hColNonneg (S.discretePairGap hThreeGap) hSwapComparison

theorem mainSwapGapAssembly
    {rowPairCount colPairCount gammaH gammaSw : Rat}
    (hColNonneg : 0 ≤ (1 : Rat) / colPairCount)
    (hHeatBath : (1 : Rat) / rowPairCount ≤ gammaH)
    (hSwapComparison : ((1 : Rat) / colPairCount) * gammaH ≤ gammaSw) :
    ((1 : Rat) / colPairCount) * ((1 : Rat) / rowPairCount) ≤ gammaSw :=
  swapGapAssembly hColNonneg hHeatBath hSwapComparison

/-- Section 3 comparison data: the global lazy swap gap dominates the
two-row heat-bath gap by the column-pair factor. -/
structure FiniteSwapComparisonData (gammaH : Rat) where
  colPairCount : Rat
  gammaSw : Rat
  colPairCount_pos : 0 < colPairCount
  comparison : ((1 : Rat) / colPairCount) * gammaH ≤ gammaSw

theorem FiniteSwapComparisonData.colFactor_nonneg {gammaH : Rat}
    (C : FiniteSwapComparisonData gammaH) :
    0 ≤ (1 : Rat) / C.colPairCount :=
  div_nonneg zero_le_one (le_of_lt C.colPairCount_pos)

/-- Operator-level Section 3 certificate: the swap-chain Dirichlet form
dominates the heat-bath Dirichlet form by the column-pair factor. -/
structure FiniteSwapDirichletComparisonData
    (TH Tsw : (Ω → Rat) → (Ω → Rat)) where
  colPairCount : Rat
  colPairCount_pos : 0 < colPairCount
  dirichlet_comparison :
    ∀ f : Ω → Rat,
      ((1 : Rat) / colPairCount) * finiteOperatorDirichlet TH f ≤
        finiteOperatorDirichlet Tsw f

/-- The Section 3 comparison only needs to hold on the mean-zero subspace for
the final Poincare/spectral-gap conclusion.  This is the form naturally
produced by a local Johnson graph gap. -/
structure FiniteSwapDirichletComparisonOnMeanZeroData
    (TH Tsw : (Ω → Rat) → (Ω → Rat)) where
  colPairCount : Rat
  colPairCount_pos : 0 < colPairCount
  dirichlet_comparison :
    ∀ f : Ω → Rat, finiteMeanZero f →
      ((1 : Rat) / colPairCount) * finiteOperatorDirichlet TH f ≤
        finiteOperatorDirichlet Tsw f

omit [DecidableEq Ω] in
theorem FiniteSwapDirichletComparisonData.colFactor_nonneg
    {TH Tsw : (Ω → Rat) → (Ω → Rat)}
    (C : FiniteSwapDirichletComparisonData (Ω := Ω) TH Tsw) :
    0 ≤ (1 : Rat) / C.colPairCount :=
  div_nonneg zero_le_one (le_of_lt C.colPairCount_pos)

omit [DecidableEq Ω] in
theorem FiniteSwapDirichletComparisonOnMeanZeroData.colFactor_nonneg
    {TH Tsw : (Ω → Rat) → (Ω → Rat)}
    (C : FiniteSwapDirichletComparisonOnMeanZeroData (Ω := Ω) TH Tsw) :
    0 ≤ (1 : Rat) / C.colPairCount :=
  div_nonneg zero_le_one (le_of_lt C.colPairCount_pos)

noncomputable def FiniteSwapDirichletComparisonData.congr
    {TH TH' Tsw Tsw' : (Ω → Rat) → (Ω → Rat)}
    (C : FiniteSwapDirichletComparisonData (Ω := Ω) TH Tsw)
    (hTH : TH = TH') (hTsw : Tsw = Tsw') :
    FiniteSwapDirichletComparisonData (Ω := Ω) TH' Tsw' := by
  subst TH'
  subst Tsw'
  exact C

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.congr
    {TH TH' Tsw Tsw' : (Ω → Rat) → (Ω → Rat)}
    (C : FiniteSwapDirichletComparisonOnMeanZeroData (Ω := Ω) TH Tsw)
    (hTH : TH = TH') (hTsw : Tsw = Tsw') :
    FiniteSwapDirichletComparisonOnMeanZeroData (Ω := Ω) TH' Tsw' := by
  subst TH'
  subst Tsw'
  exact C

omit [DecidableEq Ω] in
@[simp]
theorem FiniteSwapDirichletComparisonOnMeanZeroData.congr_colPairCount
    {TH TH' Tsw Tsw' : (Ω → Rat) → (Ω → Rat)}
    (C : FiniteSwapDirichletComparisonOnMeanZeroData (Ω := Ω) TH Tsw)
    (hTH : TH = TH') (hTsw : Tsw = Tsw') :
    (C.congr hTH hTsw).colPairCount = C.colPairCount := by
  subst TH'
  subst Tsw'
  rfl

noncomputable def FiniteSwapDirichletComparisonData.transport
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']
    {TH Tsw : (Ω → Rat) → (Ω → Rat)}
    (e : Ω ≃ Ω')
    (C : FiniteSwapDirichletComparisonData (Ω := Ω) TH Tsw) :
    FiniteSwapDirichletComparisonData
      (Ω := Ω') (transportOperator e TH) (transportOperator e Tsw) where
  colPairCount := C.colPairCount
  colPairCount_pos := C.colPairCount_pos
  dirichlet_comparison := by
    intro f
    have h := C.dirichlet_comparison (pullFunction e f)
    rw [finiteOperatorDirichlet_transportOperator,
      finiteOperatorDirichlet_transportOperator]
    exact h

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.transport
    {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω']
    {TH Tsw : (Ω → Rat) → (Ω → Rat)}
    (e : Ω ≃ Ω')
    (C : FiniteSwapDirichletComparisonOnMeanZeroData (Ω := Ω) TH Tsw) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω') (transportOperator e TH) (transportOperator e Tsw) where
  colPairCount := C.colPairCount
  colPairCount_pos := C.colPairCount_pos
  dirichlet_comparison := by
    intro f hf0
    have h :=
      C.dirichlet_comparison (pullFunction e f)
        (finiteMeanZero_pullFunction e hf0)
    rw [finiteOperatorDirichlet_transportOperator,
      finiteOperatorDirichlet_transportOperator]
    exact h

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofCenteredComparison
    {β : Type*} [DecidableEq β] (key : Ω → β)
    {Tsw : (Ω → Rat) → (Ω → Rat)}
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hCentered :
      ∀ f : Ω → Rat,
        ((1 : Rat) / colPairCount) *
            finiteInner (fun x => f x - finiteCondExp key f x)
              (fun x => f x - finiteCondExp key f x) ≤
          finiteOperatorDirichlet Tsw f) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω) (finiteCondExp key) Tsw where
  colPairCount := colPairCount
  colPairCount_pos := hCol
  dirichlet_comparison := by
    intro f _hf0
    rw [finiteOperatorDirichlet_finiteCondExp_eq_centered_norm]
    exact hCentered f

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofCenteredGap
    {β : Type*} [DecidableEq β] (key : Ω → β)
    {Tsw : (Ω → Rat) → (Ω → Rat)}
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDirCentered :
      ∀ f : Ω → Rat,
        finiteOperatorDirichlet Tsw f =
          finiteOperatorDirichlet Tsw (f - finiteCondExp key f))
    (hGap :
      ∀ g : Ω → Rat, finiteCondExp key g = 0 →
        ((1 : Rat) / colPairCount) * finiteInner g g ≤
          finiteOperatorDirichlet Tsw g) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω) (finiteCondExp key) Tsw :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofCenteredComparison
    (Ω := Ω) key hCol
    (by
      intro f
      have hZero : finiteCondExp key (f - finiteCondExp key f) = 0 :=
        finiteCondExp_centered_eq_zero (Ω := Ω) key f
      have h :=
        hGap (f - finiteCondExp key f) hZero
      rw [← hDirCentered f] at h
      change
        ((1 : Rat) / colPairCount) *
            finiteInner (f - finiteCondExp key f)
              (f - finiteCondExp key f) ≤
          finiteOperatorDirichlet Tsw f
      exact h)

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofCenteredSelfAdjointGap
    {β : Type*} [DecidableEq β] (key : Ω → β)
    {Tsw : (Ω → Rat) → (Ω → Rat)}
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hSelfAdj :
      ∀ f g : Ω → Rat, finiteInner f (Tsw g) = finiteInner (Tsw f) g)
    (hFixCond :
      ∀ f : Ω → Rat,
        Tsw (finiteCondExp key f) = finiteCondExp key f)
    (hApplyCentered :
      ∀ f : Ω → Rat,
        Tsw (f - finiteCondExp key f) =
          Tsw f - finiteCondExp key f)
    (hGap :
      ∀ g : Ω → Rat, finiteCondExp key g = 0 →
        ((1 : Rat) / colPairCount) * finiteInner g g ≤
          finiteOperatorDirichlet Tsw g) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω) (finiteCondExp key) Tsw :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofCenteredGap
    (Ω := Ω) key hCol
    (finiteOperatorDirichlet_eq_centered_of_selfAdjoint_fixedCondExp
      (Ω := Ω) key Tsw hSelfAdj hFixCond hApplyCentered)
    hGap

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofAverageLocal
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (TH Tsw : ι → (Ω → Rat) → (Ω → Rat))
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hLocal :
      ∀ i : ι, ∀ f : Ω → Rat, finiteMeanZero f →
        ((1 : Rat) / colPairCount) * finiteOperatorDirichlet (TH i) f ≤
          finiteOperatorDirichlet (Tsw i) f) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω) (averageOperator TH) (averageOperator Tsw) where
  colPairCount := colPairCount
  colPairCount_pos := hCol
  dirichlet_comparison := by
    intro f hf0
    rw [finiteOperatorDirichlet_averageOperator,
      finiteOperatorDirichlet_averageOperator]
    let factor : Rat := (1 : Rat) / colPairCount
    let n : Rat := (Fintype.card ι : Rat)
    have hn_pos : 0 < n := by
      dsimp [n]
      exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι))
    have hn_inv_nonneg : 0 ≤ n⁻¹ := inv_nonneg.mpr (le_of_lt hn_pos)
    have hSum :
        (∑ i : ι, factor * finiteOperatorDirichlet (TH i) f) ≤
          ∑ i : ι, finiteOperatorDirichlet (Tsw i) f :=
      Finset.sum_le_sum fun i _ => hLocal i f hf0
    have hScaled :=
      mul_le_mul_of_nonneg_right hSum hn_inv_nonneg
    change
      factor * ((∑ i : ι, finiteOperatorDirichlet (TH i) f) / n) ≤
        (∑ i : ι, finiteOperatorDirichlet (Tsw i) f) / n
    calc
      factor * ((∑ i : ι, finiteOperatorDirichlet (TH i) f) / n) =
          (factor * (∑ i : ι, finiteOperatorDirichlet (TH i) f)) / n := by
        ring
      _ = (∑ i : ι, factor * finiteOperatorDirichlet (TH i) f) / n := by
        rw [Finset.mul_sum]
      _ ≤ (∑ i : ι, finiteOperatorDirichlet (Tsw i) f) / n := by
        simpa [div_eq_mul_inv] using hScaled

omit [DecidableEq Ω] in
theorem operatorSwapGap_from_heatBathGap_and_swapDirichletComparison
    {TH Tsw : (Ω → Rat) → (Ω → Rat)}
    {gammaH : Rat}
    (C : FiniteSwapDirichletComparisonData (Ω := Ω) TH Tsw)
    (hHeatBath : OperatorSpectralGapAtLeast (Ω := Ω) TH gammaH) :
    OperatorSpectralGapAtLeast
      (Ω := Ω) Tsw (((1 : Rat) / C.colPairCount) * gammaH) :=
  operatorSpectralGapAtLeast_of_dirichlet_comparison
    (Ω := Ω) C.colFactor_nonneg hHeatBath C.dirichlet_comparison

omit [DecidableEq Ω] in
theorem operatorSwapGap_from_heatBathGap_and_swapDirichletComparisonOnMeanZero
    {TH Tsw : (Ω → Rat) → (Ω → Rat)}
    {gammaH : Rat}
    (C : FiniteSwapDirichletComparisonOnMeanZeroData (Ω := Ω) TH Tsw)
    (hHeatBath : OperatorSpectralGapAtLeast (Ω := Ω) TH gammaH) :
    OperatorSpectralGapAtLeast
      (Ω := Ω) Tsw (((1 : Rat) / C.colPairCount) * gammaH) :=
  operatorSpectralGapAtLeast_of_dirichlet_comparison_meanZero
    (Ω := Ω) C.colFactor_nonneg hHeatBath C.dirichlet_comparison

/-- Local Johnson comparison in the form used inside Lemma 3.1.  The heat-bath
operator kills mean-zero functions on a fixed local fiber; the local lazy swap
proposal has gap at least the inverse column-pair count.  Then the needed
mean-zero Dirichlet comparison follows. -/
structure LocalJohnsonHeatBathSwapData
    (TH Tsw : (Ω → Rat) → (Ω → Rat)) where
  colPairCount : Rat
  colPairCount_pos : 0 < colPairCount
  heatBath_kills_meanZero :
    ∀ f : Ω → Rat, finiteMeanZero f → TH f = 0
  local_swap_gap :
    OperatorSpectralGapAtLeast Tsw ((1 : Rat) / colPairCount)

def LocalJohnsonHeatBathSwapData.toMeanZeroComparison
    {TH Tsw : (Ω → Rat) → (Ω → Rat)}
    (D : LocalJohnsonHeatBathSwapData (Ω := Ω) TH Tsw) :
    FiniteSwapDirichletComparisonOnMeanZeroData (Ω := Ω) TH Tsw where
  colPairCount := D.colPairCount
  colPairCount_pos := D.colPairCount_pos
  dirichlet_comparison := by
    intro f hf0
    have hSwap := D.local_swap_gap f hf0
    have hHeat :
        finiteOperatorDirichlet TH f = finiteInner f f :=
      finiteOperatorDirichlet_eq_inner_of_map_zero
        (Ω := Ω) (D.heatBath_kills_meanZero f hf0)
    simpa [hHeat] using hSwap

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofAverageLocalJohnson
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (TH Tsw : ι → (Ω → Rat) → (Ω → Rat))
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (D : ∀ i : ι, LocalJohnsonHeatBathSwapData (Ω := Ω) (TH i) (Tsw i))
    (hColEq : ∀ i : ι, (D i).colPairCount = colPairCount) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω) (averageOperator TH) (averageOperator Tsw) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofAverageLocal
    (Ω := Ω) TH Tsw hCol
    (by
      intro i f hf0
      have hLocal :=
        (D i).toMeanZeroComparison.dirichlet_comparison f hf0
      change
        ((1 : Rat) / (D i).colPairCount) *
            finiteOperatorDirichlet (TH i) f ≤
          finiteOperatorDirichlet (Tsw i) f at hLocal
      simpa [hColEq i] using hLocal)

/-- Local lazy-proposal gap from an active Johnson walk gap and the exact
Dirichlet scaling between the lazy proposal and the active walk.  In the
two-row fiber of Lemma 3.1, `scale` is the active-event probability and
`activeGap` is the Johnson graph gap. -/
structure LocalJohnsonActiveWalkData
    (Tactive Tlazy : (Ω → Rat) → (Ω → Rat)) where
  scale : Rat
  activeGap : Rat
  targetGap : Rat
  scale_nonneg : 0 ≤ scale
  target_le_scaled_gap : targetGap ≤ scale * activeGap
  dirichlet_scaling :
    ∀ f : Ω → Rat,
      finiteOperatorDirichlet Tlazy f =
        scale * finiteOperatorDirichlet Tactive f
  active_gap : OperatorSpectralGapAtLeast Tactive activeGap

omit [DecidableEq Ω] in
theorem LocalJohnsonActiveWalkData.lazy_gap
    {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    (D : LocalJohnsonActiveWalkData (Ω := Ω) Tactive Tlazy) :
    OperatorSpectralGapAtLeast (Ω := Ω) Tlazy D.targetGap :=
  operatorSpectralGapAtLeast_of_scaled_dirichlet
    (Ω := Ω) D.scale_nonneg D.target_le_scaled_gap
    D.dirichlet_scaling D.active_gap

def LocalJohnsonHeatBathSwapData.ofActiveWalk
    {TH Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hHeatBathKills :
      ∀ f : Ω → Rat, finiteMeanZero f → TH f = 0)
    (D : LocalJohnsonActiveWalkData (Ω := Ω) Tactive Tlazy)
    (hTarget : D.targetGap = (1 : Rat) / colPairCount) :
    LocalJohnsonHeatBathSwapData (Ω := Ω) TH Tlazy where
  colPairCount := colPairCount
  colPairCount_pos := hCol
  heatBath_kills_meanZero := hHeatBathKills
  local_swap_gap := by
    simpa [hTarget] using D.lazy_gap

noncomputable def LocalJohnsonHeatBathSwapData.ofUniformHeatBath
    {Tsw : (Ω → Rat) → (Ω → Rat)}
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hSwap :
      OperatorSpectralGapAtLeast
        (Ω := Ω) Tsw ((1 : Rat) / colPairCount)) :
    LocalJohnsonHeatBathSwapData
      (Ω := Ω) (finiteUniformHeatBath (Ω := Ω)) Tsw where
  colPairCount := colPairCount
  colPairCount_pos := hCol
  heatBath_kills_meanZero := finiteUniformHeatBath_kills_meanZero (Ω := Ω)
  local_swap_gap := hSwap

noncomputable def LocalJohnsonHeatBathSwapData.ofUniformHeatBathActiveWalk
    {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    {colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (D : LocalJohnsonActiveWalkData (Ω := Ω) Tactive Tlazy)
    (hTarget : D.targetGap = (1 : Rat) / colPairCount) :
    LocalJohnsonHeatBathSwapData
      (Ω := Ω) (finiteUniformHeatBath (Ω := Ω)) Tlazy :=
  LocalJohnsonHeatBathSwapData.ofActiveWalk
    (Ω := Ω) hCol (finiteUniformHeatBath_kills_meanZero (Ω := Ω)) D hTarget

theorem johnson_active_scaled_gap_ge_colPair_inv
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (1 : Rat) ≤ t) :
    (1 : Rat) / colPairCount ≤
      (k * (t - k) / colPairCount) * (t / (k * (t - k))) := by
  have hRight :
      (k * (t - k) / colPairCount) * (t / (k * (t - k))) =
        t / colPairCount := by
    have hDen' : k * t - k ^ 2 ≠ 0 := by
      intro h
      apply hDen
      nlinarith
    field_simp [hDen, hDen', ne_of_gt hCol]
    exact div_self hDen
  have hInvNonneg : 0 ≤ (1 : Rat) / colPairCount :=
    div_nonneg zero_le_one (le_of_lt hCol)
  have hLe :
      (1 : Rat) * ((1 : Rat) / colPairCount) ≤
        t * ((1 : Rat) / colPairCount) :=
    mul_le_mul_of_nonneg_right ht hInvNonneg
  calc
    (1 : Rat) / colPairCount =
        (1 : Rat) * ((1 : Rat) / colPairCount) := by ring
    _ ≤ t * ((1 : Rat) / colPairCount) := hLe
    _ = t / colPairCount := by ring
    _ =
        (k * (t - k) / colPairCount) * (t / (k * (t - k))) :=
          hRight.symm

theorem johnson_active_scaled_gap_ge_two_colPair_inv
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (2 : Rat) ≤ t) :
    (2 : Rat) / colPairCount ≤
      (k * (t - k) / colPairCount) * (t / (k * (t - k))) := by
  have hRight :
      (k * (t - k) / colPairCount) * (t / (k * (t - k))) =
        t / colPairCount := by
    have hDen' : k * t - k ^ 2 ≠ 0 := by
      intro h
      apply hDen
      nlinarith
    field_simp [hDen, hDen', ne_of_gt hCol]
    exact div_self hDen
  have hInvNonneg : 0 ≤ (1 : Rat) / colPairCount :=
    div_nonneg zero_le_one (le_of_lt hCol)
  have hLe :
      (2 : Rat) * ((1 : Rat) / colPairCount) ≤
        t * ((1 : Rat) / colPairCount) :=
    mul_le_mul_of_nonneg_right ht hInvNonneg
  calc
    (2 : Rat) / colPairCount =
        (2 : Rat) * ((1 : Rat) / colPairCount) := by ring
    _ ≤ t * ((1 : Rat) / colPairCount) := hLe
    _ = t / colPairCount := by ring
    _ =
        (k * (t - k) / colPairCount) * (t / (k * (t - k))) :=
          hRight.symm

def LocalJohnsonActiveWalkData.ofJohnsonParameters
    {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (1 : Rat) ≤ t)
    (hScaleNonneg : 0 ≤ k * (t - k) / colPairCount)
    (hDir :
      ∀ f : Ω → Rat,
        finiteOperatorDirichlet Tlazy f =
          (k * (t - k) / colPairCount) *
            finiteOperatorDirichlet Tactive f)
    (hActive :
      OperatorSpectralGapAtLeast
        (Ω := Ω) Tactive (t / (k * (t - k)))) :
    LocalJohnsonActiveWalkData (Ω := Ω) Tactive Tlazy where
  scale := k * (t - k) / colPairCount
  activeGap := t / (k * (t - k))
  targetGap := (1 : Rat) / colPairCount
  scale_nonneg := hScaleNonneg
  target_le_scaled_gap :=
    johnson_active_scaled_gap_ge_colPair_inv hCol hDen ht
  dirichlet_scaling := hDir
  active_gap := hActive

def LocalJohnsonActiveWalkData.ofJohnsonParametersAndMixture
    {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (1 : Rat) ≤ t)
    (hScaleNonneg : 0 ≤ k * (t - k) / colPairCount)
    (hLazy :
      ∀ f : Ω → Rat,
        Tlazy f =
          operatorConvexCombination
            (Ω := Ω) (k * (t - k) / colPairCount) Tactive f)
    (hActive :
      OperatorSpectralGapAtLeast
        (Ω := Ω) Tactive (t / (k * (t - k)))) :
    LocalJohnsonActiveWalkData (Ω := Ω) Tactive Tlazy :=
  LocalJohnsonActiveWalkData.ofJohnsonParameters
    (Ω := Ω) hCol hDen ht hScaleNonneg
    (finiteOperatorDirichlet_eq_scaled_of_operator_eq_convexCombination
      (Ω := Ω) hLazy)
    hActive

def LocalJohnsonActiveWalkData.ofJohnsonParametersTwo
    {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (2 : Rat) ≤ t)
    (hScaleNonneg : 0 ≤ k * (t - k) / colPairCount)
    (hDir :
      ∀ f : Ω → Rat,
        finiteOperatorDirichlet Tlazy f =
          (k * (t - k) / colPairCount) *
            finiteOperatorDirichlet Tactive f)
    (hActive :
      OperatorSpectralGapAtLeast
        (Ω := Ω) Tactive (t / (k * (t - k)))) :
    LocalJohnsonActiveWalkData (Ω := Ω) Tactive Tlazy where
  scale := k * (t - k) / colPairCount
  activeGap := t / (k * (t - k))
  targetGap := (2 : Rat) / colPairCount
  scale_nonneg := hScaleNonneg
  target_le_scaled_gap :=
    johnson_active_scaled_gap_ge_two_colPair_inv hCol hDen ht
  dirichlet_scaling := hDir
  active_gap := hActive

def LocalJohnsonActiveWalkData.ofJohnsonParametersAndMixtureTwo
    {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (2 : Rat) ≤ t)
    (hScaleNonneg : 0 ≤ k * (t - k) / colPairCount)
    (hLazy :
      ∀ f : Ω → Rat,
        Tlazy f =
          operatorConvexCombination
            (Ω := Ω) (k * (t - k) / colPairCount) Tactive f)
    (hActive :
      OperatorSpectralGapAtLeast
        (Ω := Ω) Tactive (t / (k * (t - k)))) :
    LocalJohnsonActiveWalkData (Ω := Ω) Tactive Tlazy :=
  LocalJohnsonActiveWalkData.ofJohnsonParametersTwo
    (Ω := Ω) hCol hDen ht hScaleNonneg
    (finiteOperatorDirichlet_eq_scaled_of_operator_eq_convexCombination
      (Ω := Ω) hLazy)
    hActive

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofLocalJohnsonParameters
    {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (1 : Rat) ≤ t)
    (hScaleNonneg : 0 ≤ k * (t - k) / colPairCount)
    (hDir :
      ∀ f : Ω → Rat,
        finiteOperatorDirichlet Tlazy f =
          (k * (t - k) / colPairCount) *
            finiteOperatorDirichlet Tactive f)
    (hActive :
      OperatorSpectralGapAtLeast
        (Ω := Ω) Tactive (t / (k * (t - k)))) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω) (finiteUniformHeatBath (Ω := Ω)) Tlazy :=
  (LocalJohnsonHeatBathSwapData.ofUniformHeatBathActiveWalk
    (Ω := Ω) hCol
    (LocalJohnsonActiveWalkData.ofJohnsonParameters
      (Ω := Ω) hCol hDen ht hScaleNonneg hDir hActive)
    rfl).toMeanZeroComparison

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofLocalJohnsonMixtureParameters
    {Tactive Tlazy : (Ω → Rat) → (Ω → Rat)}
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (1 : Rat) ≤ t)
    (hScaleNonneg : 0 ≤ k * (t - k) / colPairCount)
    (hLazy :
      ∀ f : Ω → Rat,
        Tlazy f =
          operatorConvexCombination
            (Ω := Ω) (k * (t - k) / colPairCount) Tactive f)
    (hActive :
      OperatorSpectralGapAtLeast
        (Ω := Ω) Tactive (t / (k * (t - k)))) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω) (finiteUniformHeatBath (Ω := Ω)) Tlazy :=
  (LocalJohnsonHeatBathSwapData.ofUniformHeatBathActiveWalk
    (Ω := Ω) hCol
    (LocalJohnsonActiveWalkData.ofJohnsonParametersAndMixture
      (Ω := Ω) hCol hDen ht hScaleNonneg hLazy hActive)
    rfl).toMeanZeroComparison

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofLocalJohnsonLazyKernelParameters
    (Kactive : FiniteMarkovKernel Ω)
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (1 : Rat) ≤ t)
    (hScaleNonneg : 0 ≤ k * (t - k) / colPairCount)
    (hScaleLeOne : k * (t - k) / colPairCount ≤ 1)
    (hActive :
      OperatorSpectralGapAtLeast
        (Ω := Ω) Kactive.apply (t / (k * (t - k)))) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω) (finiteUniformHeatBath (Ω := Ω))
      ((Kactive.lazyFromActive
        (k * (t - k) / colPairCount) hScaleNonneg hScaleLeOne).apply) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofLocalJohnsonMixtureParameters
    (Ω := Ω) hCol hDen ht hScaleNonneg
    (fun f =>
      FiniteMarkovKernel.apply_lazyFromActive_eq_operatorConvexCombination
        (Ω := Ω) (k * (t - k) / colPairCount) hScaleNonneg hScaleLeOne
        Kactive f)
    hActive

noncomputable def FiniteSwapDirichletComparisonOnMeanZeroData.ofAverageLocalJohnsonLazyKernels
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (Kactive : ι → FiniteMarkovKernel Ω)
    {t k colPairCount : Rat}
    (hCol : 0 < colPairCount)
    (hDen : k * (t - k) ≠ 0)
    (ht : (1 : Rat) ≤ t)
    (hScaleNonneg : 0 ≤ k * (t - k) / colPairCount)
    (hScaleLeOne : k * (t - k) / colPairCount ≤ 1)
    (hActive :
      ∀ i : ι,
        OperatorSpectralGapAtLeast
          (Ω := Ω) (Kactive i).apply (t / (k * (t - k)))) :
    FiniteSwapDirichletComparisonOnMeanZeroData
      (Ω := Ω)
      (averageOperator (fun _i : ι => finiteUniformHeatBath (Ω := Ω)))
      (averageOperator
        (fun i : ι =>
          ((Kactive i).lazyFromActive
            (k * (t - k) / colPairCount)
            hScaleNonneg hScaleLeOne).apply)) :=
  FiniteSwapDirichletComparisonOnMeanZeroData.ofAverageLocal
    (Ω := Ω)
    (fun _i : ι => finiteUniformHeatBath (Ω := Ω))
    (fun i : ι =>
      ((Kactive i).lazyFromActive
        (k * (t - k) / colPairCount)
        hScaleNonneg hScaleLeOne).apply)
    hCol
    (by
      intro i f hf0
      exact
        (FiniteSwapDirichletComparisonOnMeanZeroData.ofLocalJohnsonLazyKernelParameters
          (Ω := Ω) (Kactive i) hCol hDen ht hScaleNonneg hScaleLeOne
          (hActive i)).dirichlet_comparison f hf0)

theorem mainSwapGapAssembly_from_swapComparisonData
    {rowPairCount gammaH : Rat}
    (C : FiniteSwapComparisonData gammaH)
    (hHeatBath : (1 : Rat) / rowPairCount ≤ gammaH) :
    ((1 : Rat) / C.colPairCount) * ((1 : Rat) / rowPairCount) ≤ C.gammaSw :=
  mainSwapGapAssembly C.colFactor_nonneg hHeatBath C.comparison

omit [DecidableEq Ω] in
theorem mainSwapGapAssembly_from_triangleReductionSkeleton_and_swapComparisonData
    {L3 LM : (Ω → Rat) → (Ω → Rat)}
    (S : FiniteTriangleReductionSkeleton L3 LM)
    (hThreeGap : GeneratorSpectralGapAtLeast L3 ((1 : Rat) / 3))
    (C : FiniteSwapComparisonData S.gammaM) :
    ((1 : Rat) / C.colPairCount) * ((1 : Rat) / S.pairCount) ≤ C.gammaSw :=
  mainSwapGapAssembly_from_swapComparisonData C (S.discretePairGap hThreeGap)

theorem allGeneratedSectorBounds
    {Sector : Type*} {isScalar : Sector → Prop} {sectorEigenUpper : Sector → Rat}
    (hScalar : ∀ s, isScalar s → sectorEigenUpper s ≤ (2 : Rat) / 3)
    (hNonScalar : ∀ s, ¬ isScalar s → sectorEigenUpper s ≤ (2 : Rat) / 3) :
    ∀ s, sectorEigenUpper s ≤ (2 : Rat) / 3 := by
  intro s
  by_cases h : isScalar s
  · exact hScalar s h
  · exact hNonScalar s h

def EigenvalueUpperOnMeanZero
    (T : (Ω → Rat) → (Ω → Rat)) (bound : Rat) : Prop :=
  ∀ μ : Rat, ∀ f : Ω → Rat,
    finiteMeanZero f → f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ bound

omit [DecidableEq Ω] in
theorem eigenvalueUpperOnMeanZero_of_lipschitz_contraction
    {T : (Ω → Rat) → (Ω → Rat)} {dist : Ω → Ω → Rat} {c : Rat}
    (hContract : OperatorLipschitzContraction T dist c)
    (hWitnesses : EigenfunctionExactLipschitzWitnesses T dist) :
    EigenvalueUpperOnMeanZero T c := by
  intro μ f hf0 hfnz hEig
  rcases hWitnesses μ f hf0 hfnz hEig with ⟨L, ⟨hL⟩⟩
  exact eigenvalue_le_of_lipschitz_contraction hContract hL hEig

omit [DecidableEq Ω] in
theorem eigenvalueUpperOnMeanZero_of_finite_lipschitz_contraction
    {T : (Ω → Rat) → (Ω → Rat)} {dist : Ω → Ω → Rat} {c : Rat}
    (hContract : OperatorLipschitzContraction T dist c)
    (hNonneg : DistanceNonnegative dist)
    (hSep : DistanceSeparates dist) :
    EigenvalueUpperOnMeanZero T c := by
  apply eigenvalueUpperOnMeanZero_of_lipschitz_contraction hContract
  intro _μ f hf0 hfnz _hEig
  exact exactLipschitzWitness_of_nonconstant hNonneg hSep
    (functionNonconstant_of_meanZero_ne_zero hf0 hfnz)

def SpectralGapCertificate
    (T : (Ω → Rat) → (Ω → Rat)) (gap : Rat) : Prop :=
  ∀ μ : Rat, ∀ f : Ω → Rat,
    finiteMeanZero f → f ≠ 0 → T f = (fun x => μ * f x) → μ ≤ 1 - gap

/-- A concrete finite-dimensional spectral bridge on the mean-zero subspace.
This avoids treating "spectral theorem turns eigenvalue bounds into a
Dirichlet/Poincare inequality" as an opaque function: the certificate records
the mean-zero eigenvectors and the two Parseval identities needed in the
Dirichlet-form calculation. -/
structure MeanZeroSpectralDecomposition
    (T : (Ω → Rat) → (Ω → Rat)) (ι : Type*) [Fintype ι] where
  vec : ι → Ω → Rat
  eigenvalue : ι → Rat
  coeff : (Ω → Rat) → ι → Rat
  vec_mean_zero : ∀ a : ι, finiteMeanZero (vec a)
  vec_ne_zero : ∀ a : ι, vec a ≠ 0
  eigen :
    ∀ a : ι, T (vec a) = fun x => eigenvalue a * vec a x
  norm_decomposition :
    ∀ f : Ω → Rat, finiteMeanZero f →
      finiteInner f f =
        ∑ a : ι, (coeff f a) ^ 2 * finiteInner (vec a) (vec a)
  operator_inner_decomposition :
    ∀ f : Ω → Rat, finiteMeanZero f →
      finiteInner f (T f) =
        ∑ a : ι,
          eigenvalue a * ((coeff f a) ^ 2 * finiteInner (vec a) (vec a))

omit [DecidableEq Ω] in
theorem rayleighUpperOnMeanZero_of_meanZeroSpectralDecomposition_eigenvalue_le
    {T : (Ω → Rat) → (Ω → Rat)} {bound : Rat}
    {ι : Type*} [Fintype ι]
    (E : MeanZeroSpectralDecomposition (Ω := Ω) T ι)
    (hEigLe : ∀ a : ι, E.eigenvalue a ≤ bound) :
    RayleighUpperOnMeanZero (Ω := Ω) T bound := by
  intro f hf0
  let w : ι → Rat :=
    fun a => (E.coeff f a) ^ 2 * finiteInner (E.vec a) (E.vec a)
  have hw_nonneg : ∀ a : ι, 0 ≤ w a := by
    intro a
    exact mul_nonneg (sq_nonneg (E.coeff f a))
      (finiteInner_self_nonneg (Ω := Ω) (E.vec a))
  have hTerm :
      ∀ a : ι, E.eigenvalue a * w a ≤ bound * w a := by
    intro a
    exact mul_le_mul_of_nonneg_right (hEigLe a) (hw_nonneg a)
  have hSum :
      (∑ a : ι, E.eigenvalue a * w a) ≤
        ∑ a : ι, bound * w a :=
    Finset.sum_le_sum fun a _ => hTerm a
  calc
    finiteInner f (T f) =
        ∑ a : ι, E.eigenvalue a * w a := by
          simpa [w] using E.operator_inner_decomposition f hf0
    _ ≤ ∑ a : ι, bound * w a := hSum
    _ = bound * (∑ a : ι, w a) := by
        rw [Finset.mul_sum]
    _ = bound * finiteInner f f := by
        rw [← E.norm_decomposition f hf0]

omit [DecidableEq Ω] in
theorem rayleighUpperOnMeanZero_of_meanZeroSpectralDecomposition
    {T : (Ω → Rat) → (Ω → Rat)} {bound : Rat}
    {ι : Type*} [Fintype ι]
    (E : MeanZeroSpectralDecomposition (Ω := Ω) T ι)
    (hEig : EigenvalueUpperOnMeanZero (Ω := Ω) T bound) :
    RayleighUpperOnMeanZero (Ω := Ω) T bound :=
  rayleighUpperOnMeanZero_of_meanZeroSpectralDecomposition_eigenvalue_le
    (Ω := Ω) E
    (fun a =>
      hEig (E.eigenvalue a) (E.vec a)
        (E.vec_mean_zero a) (E.vec_ne_zero a) (E.eigen a))

omit [DecidableEq Ω] in
theorem operatorSpectralGapAtLeast_of_meanZeroSpectralDecomposition
    {T : (Ω → Rat) → (Ω → Rat)} {gap : Rat}
    {ι : Type*} [Fintype ι]
    (E : MeanZeroSpectralDecomposition (Ω := Ω) T ι)
    (hCert : SpectralGapCertificate (Ω := Ω) T gap) :
    OperatorSpectralGapAtLeast (Ω := Ω) T gap := by
  intro f hf0
  let w : ι → Rat :=
    fun a => (E.coeff f a) ^ 2 * finiteInner (E.vec a) (E.vec a)
  have hw_nonneg : ∀ a : ι, 0 ≤ w a := by
    intro a
    exact mul_nonneg (sq_nonneg (E.coeff f a))
      (finiteInner_self_nonneg (Ω := Ω) (E.vec a))
  have hgap_le : ∀ a : ι, gap ≤ 1 - E.eigenvalue a := by
    intro a
    have h :=
      hCert (E.eigenvalue a) (E.vec a)
        (E.vec_mean_zero a) (E.vec_ne_zero a) (E.eigen a)
    linarith
  have hTerm :
      ∀ a : ι, gap * w a ≤ (1 - E.eigenvalue a) * w a := by
    intro a
    exact mul_le_mul_of_nonneg_right (hgap_le a) (hw_nonneg a)
  have hSum :
      (∑ a : ι, gap * w a) ≤
        ∑ a : ι, (1 - E.eigenvalue a) * w a :=
    Finset.sum_le_sum fun a _ => hTerm a
  unfold finiteOperatorDirichlet
  rw [E.norm_decomposition f hf0, E.operator_inner_decomposition f hf0]
  change
    gap * (∑ a : ι, w a) ≤
      (∑ a : ι, w a) - ∑ a : ι, E.eigenvalue a * w a
  calc
    gap * (∑ a : ι, w a) = ∑ a : ι, gap * w a := by
      rw [Finset.mul_sum]
    _ ≤ ∑ a : ι, (1 - E.eigenvalue a) * w a := hSum
    _ = (∑ a : ι, w a) - ∑ a : ι, E.eigenvalue a * w a := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring

omit [DecidableEq Ω] in
theorem spectralGapCertificate_to_operatorGap_of_meanZeroSpectralDecomposition
    {T : (Ω → Rat) → (Ω → Rat)} {gap : Rat}
    {ι : Type*} [Fintype ι]
    (E : MeanZeroSpectralDecomposition (Ω := Ω) T ι) :
    SpectralGapCertificate (Ω := Ω) T gap →
      OperatorSpectralGapAtLeast (Ω := Ω) T gap :=
  operatorSpectralGapAtLeast_of_meanZeroSpectralDecomposition
    (Ω := Ω) E

universe uSelfAdjointBridge

/-- Interface for the finite spectral bridge in the certificate route.
This is deliberately data, not a theorem proved from self-adjointness alone:
over the rational function space a self-adjoint matrix can have irrational
eigenvalues, while `SpectralGapCertificate` only quantifies rational eigenvalues.
An inhabitant of this structure provides the complete real/splitting
argument needed to turn the rational certificate into the Poincare/operator
spectral gap. -/
structure FiniteSelfAdjointSpectralBridgeData where
  certificate_to_operator_gap :
    ∀ {Ω : Type uSelfAdjointBridge} [Fintype Ω],
      ∀ (T : (Ω → Rat) → (Ω → Rat)),
        (∀ f g : Ω → Rat, finiteInner f (T g) = finiteInner (T f) g) →
          ∀ gap : Rat,
            SpectralGapCertificate (Ω := Ω) T gap →
              OperatorSpectralGapAtLeast (Ω := Ω) T gap

omit [DecidableEq Ω] in
theorem spectralGapCertificate_of_eigenvalueUpper
    {T : (Ω → Rat) → (Ω → Rat)} {bound gap : Rat}
    (hGap : gap = 1 - bound)
    (hEig : EigenvalueUpperOnMeanZero T bound) :
    SpectralGapCertificate T gap := by
  intro μ f hf0 hfnz hEigEq
  subst gap
  simpa using hEig μ f hf0 hfnz hEigEq

/-- Average of three finite conditional expectations.  This is the finite
version of `K_3 = (P_1 + P_2 + P_3)/3`. -/
noncomputable def threeProjectionAverage {β : Type*} [DecidableEq β]
    (key : Fin 3 → Ω → β) (f : Ω → Rat) (x : Ω) : Rat :=
  (∑ i : Fin 3, finiteCondExp (key i) f x) / 3

omit [DecidableEq Ω] in
theorem averageOperator_fin3_finiteCondExp_eq_threeProjectionAverage
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β) :
    averageOperator (fun i : Fin 3 => finiteCondExp (key i)) =
      threeProjectionAverage key := by
  funext f x
  simp [averageOperator, threeProjectionAverage, Fintype.card_fin]

omit [DecidableEq Ω] in
theorem threeProjectionGenerator_relation {β : Type*} [DecidableEq β]
    (key : Fin 3 → Ω → β) :
    OperatorGeneratorRelation (threeProjectionAverage key)
      (threeProjectionGenerator key) := by
  intro f x
  rfl

noncomputable def threeProjectionAverageLinear {β : Type*} [DecidableEq β]
    (key : Fin 3 → Ω → β) : (Ω → Rat) →ₗ[Rat] (Ω → Rat) where
  toFun f := threeProjectionAverage key f
  map_add' f g := by
    funext x
    unfold threeProjectionAverage
    calc
      (∑ i : Fin 3, finiteCondExp (key i) (f + g) x) / 3 =
          (∑ i : Fin 3,
            (finiteCondExp (key i) f x + finiteCondExp (key i) g x)) / 3 := by
        apply congrArg (fun z => z / 3)
        apply Finset.sum_congr rfl
        intro i _
        change
          (finiteCondExpLinear (key i) (f + g)) x =
            ((finiteCondExpLinear (key i) f +
              finiteCondExpLinear (key i) g) x)
        exact congrFun ((finiteCondExpLinear (key i)).map_add f g) x
      _ =
          (∑ i : Fin 3, finiteCondExp (key i) f x) / 3 +
            (∑ i : Fin 3, finiteCondExp (key i) g x) / 3 := by
        rw [Finset.sum_add_distrib]
        ring
  map_smul' c f := by
    funext x
    unfold threeProjectionAverage
    calc
      (∑ i : Fin 3, finiteCondExp (key i) (c • f) x) / 3 =
          (∑ i : Fin 3, c * finiteCondExp (key i) f x) / 3 := by
        apply congrArg (fun z => z / 3)
        apply Finset.sum_congr rfl
        intro i _
        change
          (finiteCondExpLinear (key i) (c • f)) x =
            (c • finiteCondExpLinear (key i) f) x
        exact congrFun ((finiteCondExpLinear (key i)).map_smul c f) x
      _ = c * ((∑ i : Fin 3, finiteCondExp (key i) f x) / 3) := by
        rw [← Finset.mul_sum]
        ring

noncomputable def threeProjectionRowRangeSubmodule
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β) (i : Fin 3) :
    Submodule Rat (Ω → Rat) :=
  finiteCondExpRangeSubmodule (key i)

noncomputable def threeProjectionRowSpaceSubmodule
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β) :
    Submodule Rat (Ω → Rat) :=
  ⨆ i : Fin 3, threeProjectionRowRangeSubmodule key i

omit [DecidableEq Ω] in
theorem finiteCondExp_mem_threeProjectionRowSpace
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β)
    (i : Fin 3) (f : Ω → Rat) :
    finiteCondExp (key i) f ∈ threeProjectionRowSpaceSubmodule key := by
  exact
    Submodule.mem_iSup_of_mem i
      (finiteCondExp_mem_range (Ω := Ω) (key i) f)

omit [DecidableEq Ω] in
theorem threeProjectionAverageLinear_mem_rowSpace
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β)
    (f : Ω → Rat) :
    threeProjectionAverageLinear key f ∈ threeProjectionRowSpaceSubmodule key := by
  let R := threeProjectionRowSpaceSubmodule (Ω := Ω) key
  have hSum :
      (∑ i : Fin 3, finiteCondExp (key i) f) ∈ R := by
    apply Submodule.sum_mem
    intro i _
    exact finiteCondExp_mem_threeProjectionRowSpace (Ω := Ω) key i f
  have hEq :
      threeProjectionAverageLinear key f =
        ((1 : Rat) / 3) • (∑ i : Fin 3, finiteCondExp (key i) f) := by
    funext x
    simp [threeProjectionAverageLinear, threeProjectionAverage]
    ring
  rw [hEq]
  exact R.smul_mem ((1 : Rat) / 3) hSum

def threeProjectionOrthogonalToRows
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β) (f : Ω → Rat) :
    Prop :=
  ∀ i : Fin 3,
    finiteOrthogonalToSubmodule
      (Ω := Ω) (threeProjectionRowRangeSubmodule key i) f

omit [DecidableEq Ω] in
theorem finiteCondExp_eq_zero_of_threeProjectionOrthogonalToRows
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β)
    {f : Ω → Rat} (hOrth : threeProjectionOrthogonalToRows key f)
    (i : Fin 3) :
    finiteCondExp (key i) f = 0 := by
  exact
    finiteCondExp_eq_zero_of_orthogonalToRange
      (Ω := Ω) (key i) f (hOrth i)

omit [DecidableEq Ω] in
theorem threeProjectionAverage_eq_zero_of_orthogonalToRows
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β)
    {f : Ω → Rat} (hOrth : threeProjectionOrthogonalToRows key f) :
    threeProjectionAverage key f = 0 := by
  funext x
  unfold threeProjectionAverage
  have hZero :
      ∀ i : Fin 3, finiteCondExp (key i) f = 0 :=
    finiteCondExp_eq_zero_of_threeProjectionOrthogonalToRows
      (Ω := Ω) key hOrth
  have hTerm :
      ∀ i : Fin 3, finiteCondExp (key i) f x = 0 := by
    intro i
    exact congrFun (hZero i) x
  have hSum :
      (∑ i : Fin 3, finiteCondExp (key i) f x) = 0 := by
    exact Finset.sum_eq_zero fun i _hi => hTerm i
  rw [hSum]
  norm_num

omit [DecidableEq Ω] in
theorem threeProjectionAverageLinear_eq_zero_of_orthogonalToRows
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β)
    {f : Ω → Rat} (hOrth : threeProjectionOrthogonalToRows key f) :
    threeProjectionAverageLinear key f = 0 := by
  exact
    threeProjectionAverage_eq_zero_of_orthogonalToRows
      (Ω := Ω) key hOrth

omit [DecidableEq Ω] in
theorem threeProjectionAverage_selfAdjoint {β : Type*} [DecidableEq β]
    (key : Fin 3 → Ω → β) (f g : Ω → Rat) :
    finiteInner f (threeProjectionAverage key g) =
      finiteInner (threeProjectionAverage key f) g := by
  rw [← averageOperator_fin3_finiteCondExp_eq_threeProjectionAverage
    (Ω := Ω) key]
  exact
    averageOperator_selfAdjoint (Ω := Ω)
      (T := fun i : Fin 3 => finiteCondExp (key i))
      (fun i f g =>
        finiteInner_finiteCondExp_eq_finiteCondExp_left
          (Ω := Ω) (key i) f g)
      f g

omit [DecidableEq Ω] in
theorem threeProjectionAverage_sum_eq {β : Type*} [DecidableEq β]
    (key : Fin 3 → Ω → β) (f : Ω → Rat) :
    (∑ x : Ω, threeProjectionAverage key f x) = ∑ x : Ω, f x := by
  unfold threeProjectionAverage
  calc
    (∑ x : Ω, (∑ i : Fin 3, finiteCondExp (key i) f x) / 3) =
        (∑ x : Ω, ∑ i : Fin 3, finiteCondExp (key i) f x) / 3 := by
          rw [Finset.sum_div]
    _ = (∑ i : Fin 3, ∑ x : Ω, finiteCondExp (key i) f x) / 3 := by
          rw [Finset.sum_comm]
    _ = (∑ i : Fin 3, ∑ x : Ω, f x) / 3 := by
          apply congrArg (fun z => z / 3)
          apply Finset.sum_congr rfl
          intro i _
          exact finiteCondExp_sum_eq (Ω := Ω) (key i) f
    _ = ∑ x : Ω, f x := by
          norm_num

omit [DecidableEq Ω] in
theorem threeProjectionAverage_preserves_finiteMeanZero
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β)
    {f : Ω → Rat} (hf : finiteMeanZero f) :
    finiteMeanZero (threeProjectionAverage key f) := by
  unfold finiteMeanZero at *
  rw [threeProjectionAverage_sum_eq (Ω := Ω) key f]
  exact hf

omit [DecidableEq Ω] in
theorem threeProjectionAverageLinear_sum_eq {β : Type*} [DecidableEq β]
    (key : Fin 3 → Ω → β) (f : Ω → Rat) :
    (∑ x : Ω, threeProjectionAverageLinear key f x) = ∑ x : Ω, f x :=
  threeProjectionAverage_sum_eq (Ω := Ω) key f

theorem threeProjectionAverageLinear_canonicalReal_preserves_finiteMeanZero
    {β : Type*} [DecidableEq β] (key : Fin 3 → Ω → β) :
    ∀ F : EuclideanSpace ℝ Ω,
      finiteMeanZeroEuclidean F →
        finiteMeanZeroEuclidean
          (ratLinearMapEuclideanExtension
            (Ω := Ω) (threeProjectionAverageLinear key) F) :=
  ratLinearMapEuclideanExtension_preserves_finiteMeanZeroEuclidean_of_sum_eq
    (Ω := Ω) (threeProjectionAverageLinear key)
    (threeProjectionAverageLinear_sum_eq (Ω := Ω) key)

omit [DecidableEq Ω] in
theorem threeProjectionGap_ge_one_third_of_eigenvalue_bound
    {β : Type*} [DecidableEq β] {key : Fin 3 → Ω → β}
    (hEig : EigenvalueUpperOnMeanZero (threeProjectionAverage key) ((2 : Rat) / 3)) :
    SpectralGapCertificate (threeProjectionAverage key) ((1 : Rat) / 3) := by
  apply spectralGapCertificate_of_eigenvalueUpper (bound := (2 : Rat) / 3)
  · norm_num
  · exact hEig

end FiniteProbability

end KTV.Johnson
