import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.RawBoundsAssembly
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.PlanTaylorOrder
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxRoomOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockSector
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCoverageAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExtractDomain
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.PacketCalculus.BandFormulaEvaluation
/-!
# Charts, rooms and request plans of a one-rate stable jet

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

The holomorphic chart data of a stable flag map restricted to a small complex
ordinary ball, the raw jet and packet core built from them, and the finite
request plans whose working rooms lie in the stable box and in the domains of
the terminal coefficients used.

Source: `07-regular.tex:433–641`; `03-separation.tex:93–112`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The stable raw jet with the chosen chart data. -/
abbrev stableJet (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    FlagRawJet A word (stableExtractedArray X C A word) (stableChartExtension A) :=
  stableRawJet X C hC A word (stableChartExtension A) (stableChartData A) (stablePrefixSmooth_chartData X C word A)

/-- The packet core of the stable jet. -/
abbrev stableCore (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    PacketCore (FlagLift F) F n b :=
  (stableJet X C hC A word).toCore (stableMap_nodes_pos A)

/-- The working ordinary room of a stable plan: inside the stable chart data's
domain, with the bounded arguments in the library box, inside the domains
of the terminal coefficients used, and in the fixed inner ball of the chart. -/
def stablePlanRoom (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (W : PacketRequest m n k b) :
    Set (ComplexSpace n) :=
  stableBoxRoom B (stableChartData A) ∩
    (leafComponentRoom (stableJet X C hC A word).toPacketAtlas W (stableBoxRoom B (stableChartData A)) ∩
      (stableChartExtension A).innerRoom)

theorem isOpen_stablePlanRoom (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b) : IsOpen (stablePlanRoom X C hC A word W) :=
  (isOpen_stableBoxRoom B _).inter
    ((leafComponentRoom_open_mem _ W (isOpen_stableBoxRoom B _) (germ_mem_stableBoxRoom B hC _)).1.inter
      (stableChartExtension A).innerRoom_open)

theorem germ_mem_stablePlanRoom (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b) : (fun j => (b j : ℂ)) ∈ stablePlanRoom X C hC A word W :=
  ⟨germ_mem_stableBoxRoom B hC _,
    (leafComponentRoom_open_mem _ W (isOpen_stableBoxRoom B _) (germ_mem_stableBoxRoom B hC _)).2,
    (stableChartExtension A).germ_mem_innerRoom⟩

/-- The side weight a stable plan reserves for its transitions: proportional to
the largest budget, the largest derivative order and the presentation
exponents, so that the later nodes on a fringe take only a small fraction of
the current scale against every requested depth and every Cauchy loss. -/
def stableBudgetSideWeight {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) (W : PacketRequest m n k b) : ℝ :=
  (2 + 2 * maxTransitionBudget W) * (1 + maxDerivativeLength W) * (1 + maxPrefixMass W) * (m + 3) *
    (stablePlanSideWeight A + stablePresentationSideWeight A +
      ∑ t : Fin (m + 3), ∑ l, |stableExponent A t l|)

theorem stableBudgetSideWeight_nonneg {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) (W : PacketRequest m n k b) :
    0 ≤ stableBudgetSideWeight A W := by
  unfold stableBudgetSideWeight
  have := maxTransitionBudget_nonneg W
  have := maxPrefixMass_nonneg W
  have := stablePlanSideWeight_nonneg A
  have := stablePresentationSideWeight_nonneg A
  have : 0 ≤ ∑ t : Fin (m + 3), ∑ l, |stableExponent A t l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

/-- The Cauchy count of the transition at band `t.band` of the stable presentation with cutoff `max 0 budget + 1`:
the exponent `matchDegree + transitionDegree + 1` of `FlagPresentation.extract_transition_bound`. -/
def stableTransitionCount (X : StableChargeDescription Φ) {C : StableCertificate K S} (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (t : TransitionRequest m) : ℝ :=
  ((stablePresentation X C word (stableChartData A) 0 0).matchDegree t.band.val t.band.isLt.le t.prefixValues : ℝ) +
    ((stablePresentation X C word (stableChartData A) 0 0).transitionDegree t.band.val t.band.isLt t.prefixValues
      (max 0 t.budget + 1) : ℝ) + 1

/-- The side weight a stable plan reserves for the Cauchy counts of its transitions: on the fringe of band `j` the
shifted arguments are at most `exp (θ Re Z_j)` with `θ` the exponent mass over the side weight, so four times the
largest count times the exponent mass makes the loss `(exp (θ Re Z_j))^{count}` at most `exp (Re Z_j / 4)`.
The source chooses the side weight after the request (`02-flags.tex:602–615`); `07-regular.tex:449–476`. -/
def stableTransitionSideWeight (X : StableChargeDescription Φ) {C : StableCertificate K S} (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (W : PacketRequest m n k b) : ℝ :=
  4 * (1 + W.transitions.foldr (fun t s => max (stableTransitionCount X word A t) s) 0) *
    (1 + ∑ t : Fin (m + 3), ∑ l, |stableExponent A t l|)

theorem stableTransitionSideWeight_nonneg (X : StableChargeDescription Φ) {C : StableCertificate K S} (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) (W : PacketRequest m n k b) :
    0 ≤ stableTransitionSideWeight X word A W := by
  unfold stableTransitionSideWeight
  have h1 : 0 ≤ W.transitions.foldr (fun t s => max (stableTransitionCount X word A t) s) 0 := by
    generalize W.transitions = l
    induction l with
    | nil => exact le_rfl
    | cons t l ih => exact ih.trans (le_max_right _ _)
  have h2 : 0 ≤ ∑ t : Fin (m + 3), ∑ l, |stableExponent A t l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

/-- The finite request plans of the stable jet: truncation depths, child
uses, Taylor degrees and comparison expressions are fixed once for each
request, before any controlled family, from the atlas alone; the working
ordinary room is bounded and lies in the stable's ordinary domains.
Source: `07-regular.tex:568–600`; `03-separation.tex:93–112`. -/
def stableRequestPlan (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ∀ R' : PacketRequest m n k b, PlannedPacketRequest (stableCore X C hC A word) R' :=
  fun R' =>
    let P := (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest
    raisePlanTaylorOrder
      (fitPlanRoom P (stablePlanRoom X C hC A word P.working)
        (isOpen_stablePlanRoom X C hC A word P.working) (germ_mem_stablePlanRoom X C hC A word P.working)
        (stablePlanSideWeight A + stablePresentationSideWeight A + stableBudgetSideWeight A P.working +
          stableTransitionSideWeight X word A P.working)) 1

/-- Fitting the selected stable plan and reserving Taylor order preserve the
items paid at every retained join. Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:141–158. -/
theorem stableRequestPlan_held (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    PreparationKeepsHeld (stableCore X C hC A word) (fun R => (stableRequestPlan X C hC A word R).working) := by
  intro L R zeros kept
  obtain ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩ :=
    buildInitialSourcePlan_keepsHeld (stableCore X C hC A word) zeros kept
  exact ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩

#print axioms stableRequestPlan_held

/-- The request plan reserves the first background Taylor comparison before
any controlled family is chosen. Source: `03-separation.tex:91–105`;
`04-calculus.tex:46–70`. -/
theorem stableRequestPlan_taylorOrder (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    1 ≤ (stableRequestPlan X C hC A word R').working.taylorOrder :=
  raisePlanTaylorOrder_taylorOrder _ 1

theorem stableRequestPlan_sideWeight (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    stablePlanSideWeight A + stablePresentationSideWeight A ≤
      (stableRequestPlan X C hC A word R').working.minimumSideWeight := by
  change _ ≤ max _ (stablePlanSideWeight A + stablePresentationSideWeight A +
    stableBudgetSideWeight A (buildInitialSourcePlan (stableCore X C hC A word) R').working +
    stableTransitionSideWeight X word A
      (buildInitialSourcePlan (stableCore X C hC A word) R').working)
  exact ((le_add_of_nonneg_right (stableBudgetSideWeight_nonneg A _)).trans
    (le_add_of_nonneg_right (stableTransitionSideWeight_nonneg X word A _))).trans
    (le_max_right _ _)

/-- The side weight of a stable plan dominates the budget side weight of the
plan's transitions. -/
theorem stableRequestPlan_budgetSideWeight (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    stableBudgetSideWeight A
        (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working ≤
      (stableRequestPlan X C hC A word R').working.minimumSideWeight := by
  change _ ≤ max _ (stablePlanSideWeight A + stablePresentationSideWeight A +
    stableBudgetSideWeight A (buildInitialSourcePlan (stableCore X C hC A word) R').working +
    stableTransitionSideWeight X word A
      (buildInitialSourcePlan (stableCore X C hC A word) R').working)
  exact ((le_add_of_nonneg_left (add_nonneg (stablePlanSideWeight_nonneg A)
    (stablePresentationSideWeight_nonneg A))).trans
    (le_add_of_nonneg_right (stableTransitionSideWeight_nonneg X word A _))).trans
    (le_max_right _ _)

/-- The side weight of a stable plan dominates the transition side weight of the plan's transitions. -/
theorem stableRequestPlan_transitionSideWeight (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    stableTransitionSideWeight X word A
        (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working ≤
      (stableRequestPlan X C hC A word R').working.minimumSideWeight := by
  change _ ≤ max _ (stablePlanSideWeight A + stablePresentationSideWeight A +
    stableBudgetSideWeight A (buildInitialSourcePlan (stableCore X C hC A word) R').working +
    stableTransitionSideWeight X word A
      (buildInitialSourcePlan (stableCore X C hC A word) R').working)
  exact (le_add_of_nonneg_left (add_nonneg (add_nonneg (stablePlanSideWeight_nonneg A)
    (stablePresentationSideWeight_nonneg A)) (stableBudgetSideWeight_nonneg A _))).trans (le_max_right _ _)

theorem stableRequestPlan_chart (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    (stableRequestPlan X C hC A word R').working.ordinary.larger ⊆ (stableChartExtension A).domain :=
  fun _ hz => (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
    (germ_mem_stablePlanRoom X C hC A word _) hz).1.1.1.1

/-- The closed ordinary room of each planned request lies in the chart domain.
Source: 04-calculus.tex:46–53. -/
theorem stableRequestPlan_closure (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    closure (stableRequestPlan X C hC A word R').working.ordinary.larger ⊆ (stableChartExtension A).domain :=
  (closure_mono fun _ hz => (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
    (germ_mem_stablePlanRoom X C hC A word _) hz).2.2).trans (stableChartExtension A).closure_innerRoom

/-- The larger ordinary room of each planned request lies in the analytic
ordinary domain of the atlas. Source: `07-regular.tex:572–580`. -/
theorem stableRequestPlan_ordinary_room (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (stableRequestPlan X C hC A word R').working.ordinary.larger) :
    t ∈ (stableCore X C hC A word).ordinaryDomain :=
  fitPlanRoom_source _ _ (isOpen_stablePlanRoom X C hC A word _)
    (germ_mem_stablePlanRoom X C hC A word _)
    (buildInitialSourcePlan (stableCore X C hC A word) R').ordinary_source t ht

/-- The jets of the chart backgrounds are bounded on the working ordinary
rooms of the stable plans. -/
theorem stableRequestPlan_background_bounded (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    ∃ M : ℝ, ∀ l, ∀ w ∈ (stableRequestPlan X C hC A word R').working.derivatives,
      ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (stableRequestPlan X C hC A word R').working.ordinary.larger →
        ‖complexIndependentJet w
          (fun y => (stableChartExtension A).background (complexOrdinaryPart y) l) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_background_jets_bound (stableBaseExtension D) (stableChartRadius_pos A)
    (fun z hz => (ball_stableChartRadius A (Metric.ball_subset_ball (by
      linarith [stableChartRadius_pos A]) hz)).1.1)
    (stableRequestPlan X C hC A word R').working.derivatives
  refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
  have h := (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
    (germ_mem_stablePlanRoom X C hC A word _) hx).1
  exact StableChartData.restrict_ordinaryDomain _ _ _ h.1 |>.2

/-- The normalization formulas of a band: the current exponential of the band
evaluated on its own room. -/
def chartNormalization_stable {Tag : Type} {C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C' T) (sign : Bool) (r : NormalizationRequest m) :
    FormulaEvaluation E (PacketFormula.normalization sign r.band r.exponent)
      (T.geometry.room sign r.band).domain := by
  simpa only [neg_neg] using
    Hilbert16.PacketCalculus.bandMonomialFormulaEvaluation E sign r.band (fun l => -r.exponent l)

/-- The restricted chart data have the passage points of the unrestricted ones. -/
theorem stableChartData_point {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D) :
    (stableChartData A).point = (stableBaseChartData A).point :=
  rfl

/-- Requested labels of a band at most the leading node whose raw function is
the actual holomorphic output: the root, and present labels of bands up to the
leading node. -/
def stableLabelCentral (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val = 0 ∨ (¬ labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩ ∧
    j.val ≤ (stableLeadNode A).val)

/-- Present labels after the leading node: their raw functions are weighted
first-index extractions of the stable presentation. -/
def stableLabelPrefix (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ ¬ labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩ ∧
    (stableLeadNode A).val < j.val

/-- Absent labels other than the root: their raw functions vanish. -/
def stableLabelAbsent (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩

theorem stableLabel_cover (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) :
    stableLabelCentral X C A word sign j α ∨ stableLabelPrefix X C A word sign j α ∨
      stableLabelAbsent X C A word sign j α := by
  unfold stableLabelCentral stableLabelPrefix stableLabelAbsent
  by_cases h0 : j.val = 0
  · exact Or.inl (Or.inl h0)
  by_cases ha : labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩
  · exact Or.inr (Or.inr ⟨h0, ha⟩)
  by_cases hl : j.val ≤ (stableLeadNode A).val
  · exact Or.inl (Or.inr ⟨ha, hl⟩)
  · exact Or.inr (Or.inl ⟨h0, ha, by omega⟩)

end Hilbert16.OneRateLayers
