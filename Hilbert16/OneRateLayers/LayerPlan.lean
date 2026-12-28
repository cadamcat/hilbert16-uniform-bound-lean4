import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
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
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.BackgroundJetsBounded
import Hilbert16.OneRateLayers.Pending.ChartDataRoomGerm
import Hilbert16.OneRateLayers.Pending.ChartDataRoomOpen
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomGerm
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerClockSector
import Hilbert16.OneRateLayers.Pending.LayerCoverageAssembly
import Hilbert16.OneRateLayers.Pending.LayerExtractDomain
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LiftCoherence
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Pending.ScaleLargeEventually
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.PlanTaylorOrder
import Hilbert16.PacketCalculus.BandFormulaEvaluation
/-!
# Charts, rooms and request plans of a one-rate layer jet

The holomorphic chart data of a layer flag map restricted to a small complex
ordinary ball, the raw jet and packet core built from them, and the finite
request plans whose working rooms lie in the layer box and in the domains of
the terminal coefficients used.

Source: `07-regular.tex:433–641`; `03-separation.tex:93–112`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The layer raw jet with the chosen chart data. -/
abbrev layerJet (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    FlagRawJet A word (layerExtractedArray X C A word) (layerChartExtension A) :=
  layerRawJet X C hC A word (layerChartExtension A) (layerChartData A) (layerPrefixSmooth_chartData X C word A)

/-- The packet core of the layer jet. -/
abbrev layerCore (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    PacketCore (FlagLift F) F n b :=
  (layerJet X C hC A word).toCore (layerMap_nodes_pos A)

/-- The working ordinary room of a layer plan: inside the layer chart data's
domain, with the bounded arguments in the library box, inside the domains
of the terminal coefficients used, and in the fixed inner ball of the chart. -/
def layerPlanRoom (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (W : PacketRequest m n k b) :
    Set (ComplexSpace n) :=
  layerBoxRoom B (layerChartData A) ∩
    (leafComponentRoom (layerJet X C hC A word).toPacketAtlas W (layerBoxRoom B (layerChartData A)) ∩
      (layerChartExtension A).innerRoom)

theorem isOpen_layerPlanRoom (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b) : IsOpen (layerPlanRoom X C hC A word W) :=
  (isOpen_layerBoxRoom B _).inter
    ((leafComponentRoom_open_mem _ W (isOpen_layerBoxRoom B _) (germ_mem_layerBoxRoom B hC _)).1.inter
      (layerChartExtension A).innerRoom_open)

theorem germ_mem_layerPlanRoom (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (W : PacketRequest m n k b) : (fun j => (b j : ℂ)) ∈ layerPlanRoom X C hC A word W :=
  ⟨germ_mem_layerBoxRoom B hC _,
    (leafComponentRoom_open_mem _ W (isOpen_layerBoxRoom B _) (germ_mem_layerBoxRoom B hC _)).2,
    (layerChartExtension A).germ_mem_innerRoom⟩

/-- The largest nonnegative transition budget of a request. -/
def maxTransitionBudget (W : PacketRequest m n k b) : ℝ :=
  W.transitions.foldr (fun t s => max (max 0 t.budget) s) 0

theorem maxTransitionBudget_nonneg (W : PacketRequest m n k b) : 0 ≤ maxTransitionBudget W := by
  unfold maxTransitionBudget
  generalize W.transitions = l
  induction l with
  | nil => exact le_rfl
  | cons t l ih => exact ih.trans (le_max_right _ _)

/-- The largest total size of the prefix of a transition of a request. -/
def maxPrefixMass (W : PacketRequest m n k b) : ℝ :=
  W.transitions.foldr (fun t s => max (∑ l, |t.prefixValues l|) s) 0

theorem maxPrefixMass_nonneg (W : PacketRequest m n k b) : 0 ≤ maxPrefixMass W := by
  unfold maxPrefixMass
  generalize W.transitions = l
  induction l with
  | nil => exact le_rfl
  | cons t l ih => exact ih.trans (le_max_right _ _)

/-- The largest length of a requested independent derivative. -/
def maxDerivativeLength (W : PacketRequest m n k b) : ℕ :=
  W.derivatives.sup List.length

/-- The side weight a layer plan reserves for its transitions: proportional to
the largest budget, the largest derivative order and the presentation
exponents, so that the later nodes on a fringe take only a small fraction of
the current scale against every requested depth and every Cauchy loss. -/
def layerBudgetSideWeight {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) (W : PacketRequest m n k b) : ℝ :=
  (2 + 2 * maxTransitionBudget W) * (1 + maxDerivativeLength W) * (1 + maxPrefixMass W) * (m + 3) *
    (layerPlanSideWeight A + layerPresentationSideWeight A +
      ∑ t : Fin (m + 3), ∑ l, |layerExponent A t l|)

theorem layerBudgetSideWeight_nonneg {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) (W : PacketRequest m n k b) :
    0 ≤ layerBudgetSideWeight A W := by
  unfold layerBudgetSideWeight
  have := maxTransitionBudget_nonneg W
  have := maxPrefixMass_nonneg W
  have := layerPlanSideWeight_nonneg A
  have := layerPresentationSideWeight_nonneg A
  have : 0 ≤ ∑ t : Fin (m + 3), ∑ l, |layerExponent A t l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

/-- The Cauchy count of the transition at band `t.band` of the layer presentation with cutoff `max 0 budget + 1`:
the exponent `matchDegree + transitionDegree + 1` of `FlagPresentation.extract_transition_bound`. -/
def layerTransitionCount (X : LayerChargeDescription Φ) {C : LayerCertificate K S} (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) (t : TransitionRequest m) : ℝ :=
  ((layerPresentation X C word (layerChartData A) 0 0).matchDegree t.band.val t.band.isLt.le t.prefixValues : ℝ) +
    ((layerPresentation X C word (layerChartData A) 0 0).transitionDegree t.band.val t.band.isLt t.prefixValues
      (max 0 t.budget + 1) : ℝ) + 1

/-- The side weight a layer plan reserves for the Cauchy counts of its transitions: on the fringe of band `j` the
shifted arguments are at most `exp (θ Re Z_j)` with `θ` the exponent mass over the side weight, so four times the
largest count times the exponent mass makes the loss `(exp (θ Re Z_j))^{count}` at most `exp (Re Z_j / 4)`.
The source chooses the side weight after the request (`02-flags.tex:602–615`); `07-regular.tex:449–476`. -/
def layerTransitionSideWeight (X : LayerChargeDescription Φ) {C : LayerCertificate K S} (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) (W : PacketRequest m n k b) : ℝ :=
  4 * (1 + W.transitions.foldr (fun t s => max (layerTransitionCount X word A t) s) 0) *
    (1 + ∑ t : Fin (m + 3), ∑ l, |layerExponent A t l|)

theorem layerTransitionSideWeight_nonneg (X : LayerChargeDescription Φ) {C : LayerCertificate K S} (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) (W : PacketRequest m n k b) :
    0 ≤ layerTransitionSideWeight X word A W := by
  unfold layerTransitionSideWeight
  have h1 : 0 ≤ W.transitions.foldr (fun t s => max (layerTransitionCount X word A t) s) 0 := by
    generalize W.transitions = l
    induction l with
    | nil => exact le_rfl
    | cons t l ih => exact ih.trans (le_max_right _ _)
  have h2 : 0 ≤ ∑ t : Fin (m + 3), ∑ l, |layerExponent A t l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

/-- The finite request plans of the layer jet: truncation depths, child
uses, Taylor degrees and comparison expressions are fixed once for each
request, before any controlled family, from the atlas alone; the working
ordinary room is bounded and lies in the layer's ordinary domains.
Source: `07-regular.tex:568–600`; `03-separation.tex:93–112`. -/
def layerRequestPlan (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∀ R' : PacketRequest m n k b, PlannedPacketRequest (layerCore X C hC A word) R' :=
  fun R' =>
    let P := (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest
    raisePlanTaylorOrder
      (fitPlanRoom P (layerPlanRoom X C hC A word P.working)
        (isOpen_layerPlanRoom X C hC A word P.working) (germ_mem_layerPlanRoom X C hC A word P.working)
        (layerPlanSideWeight A + layerPresentationSideWeight A + layerBudgetSideWeight A P.working +
          layerTransitionSideWeight X word A P.working)) 1

/-- Fitting the selected layer plan and reserving Taylor order preserve the
items paid at every retained join. Source: 03-separation.tex:132–147,191–205;
04-calculus.tex:141–158. -/
theorem layerRequestPlan_held (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    PreparationKeepsHeld (layerCore X C hC A word) (fun R => (layerRequestPlan X C hC A word R).working) := by
  intro L R zeros kept
  obtain ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩ :=
    buildInitialSourcePlan_keepsHeld (layerCore X C hC A word) zeros kept
  exact ⟨⟨labels, uses, normalizations, transitions, earlierTransitions⟩, entries⟩

#print axioms layerRequestPlan_held

/-- The request plan reserves the first background Taylor comparison before
any controlled family is chosen. Source: `03-separation.tex:91–105`;
`04-calculus.tex:46–70`. -/
theorem layerRequestPlan_taylorOrder (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    1 ≤ (layerRequestPlan X C hC A word R').working.taylorOrder :=
  raisePlanTaylorOrder_taylorOrder _ 1

theorem layerRequestPlan_sideWeight (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    layerPlanSideWeight A + layerPresentationSideWeight A ≤
      (layerRequestPlan X C hC A word R').working.minimumSideWeight := by
  change _ ≤ max _ (layerPlanSideWeight A + layerPresentationSideWeight A +
    layerBudgetSideWeight A (buildInitialSourcePlan (layerCore X C hC A word) R').working +
    layerTransitionSideWeight X word A
      (buildInitialSourcePlan (layerCore X C hC A word) R').working)
  exact ((le_add_of_nonneg_right (layerBudgetSideWeight_nonneg A _)).trans
    (le_add_of_nonneg_right (layerTransitionSideWeight_nonneg X word A _))).trans
    (le_max_right _ _)

/-- The side weight of a layer plan dominates the budget side weight of the
plan's transitions. -/
theorem layerRequestPlan_budgetSideWeight (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    layerBudgetSideWeight A
        (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working ≤
      (layerRequestPlan X C hC A word R').working.minimumSideWeight := by
  change _ ≤ max _ (layerPlanSideWeight A + layerPresentationSideWeight A +
    layerBudgetSideWeight A (buildInitialSourcePlan (layerCore X C hC A word) R').working +
    layerTransitionSideWeight X word A
      (buildInitialSourcePlan (layerCore X C hC A word) R').working)
  exact ((le_add_of_nonneg_left (add_nonneg (layerPlanSideWeight_nonneg A)
    (layerPresentationSideWeight_nonneg A))).trans
    (le_add_of_nonneg_right (layerTransitionSideWeight_nonneg X word A _))).trans
    (le_max_right _ _)

/-- The side weight of a layer plan dominates the transition side weight of the plan's transitions. -/
theorem layerRequestPlan_transitionSideWeight (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    layerTransitionSideWeight X word A
        (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working ≤
      (layerRequestPlan X C hC A word R').working.minimumSideWeight := by
  change _ ≤ max _ (layerPlanSideWeight A + layerPresentationSideWeight A +
    layerBudgetSideWeight A (buildInitialSourcePlan (layerCore X C hC A word) R').working +
    layerTransitionSideWeight X word A
      (buildInitialSourcePlan (layerCore X C hC A word) R').working)
  exact (le_add_of_nonneg_left (add_nonneg (add_nonneg (layerPlanSideWeight_nonneg A)
    (layerPresentationSideWeight_nonneg A)) (layerBudgetSideWeight_nonneg A _))).trans (le_max_right _ _)

theorem layerRequestPlan_chart (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    (layerRequestPlan X C hC A word R').working.ordinary.larger ⊆ (layerChartExtension A).domain :=
  fun _ hz => (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
    (germ_mem_layerPlanRoom X C hC A word _) hz).1.1.1.1

/-- The closed ordinary room of each planned request lies in the chart domain.
Source: 04-calculus.tex:46–53. -/
theorem layerRequestPlan_closure (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    closure (layerRequestPlan X C hC A word R').working.ordinary.larger ⊆ (layerChartExtension A).domain :=
  (closure_mono fun _ hz => (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
    (germ_mem_layerPlanRoom X C hC A word _) hz).2.2).trans (layerChartExtension A).closure_innerRoom

/-- The larger ordinary room of each planned request lies in the analytic
ordinary domain of the atlas. Source: `07-regular.tex:572–580`. -/
theorem layerRequestPlan_ordinary_room (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (layerRequestPlan X C hC A word R').working.ordinary.larger) :
    t ∈ (layerCore X C hC A word).ordinaryDomain :=
  fitPlanRoom_source _ _ (isOpen_layerPlanRoom X C hC A word _)
    (germ_mem_layerPlanRoom X C hC A word _)
    (buildInitialSourcePlan (layerCore X C hC A word) R').ordinary_source t ht

/-- The jets of the chart backgrounds are bounded on the working ordinary
rooms of the layer plans. -/
theorem layerRequestPlan_background_bounded (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    ∃ M : ℝ, ∀ l, ∀ w ∈ (layerRequestPlan X C hC A word R').working.derivatives,
      ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ (layerRequestPlan X C hC A word R').working.ordinary.larger →
        ‖complexIndependentJet w
          (fun y => (layerChartExtension A).background (complexOrdinaryPart y) l) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_background_jets_bound (layerBaseExtension D) (layerChartRadius_pos A)
    (fun z hz => (ball_layerChartRadius A (Metric.ball_subset_ball (by
      linarith [layerChartRadius_pos A]) hz)).1.1)
    (layerRequestPlan X C hC A word R').working.derivatives
  refine ⟨M, fun l w hw x hx => hM l w hw x ?_⟩
  have h := (fitPlanRoom_inside _ _ (isOpen_layerPlanRoom X C hC A word _)
    (germ_mem_layerPlanRoom X C hC A word _) hx).1
  exact LayerChartData.restrict_ordinaryDomain _ _ _ h.1 |>.2

/-- The normalization formulas of a band: the current exponential of the band
evaluated on its own room. -/
def chartNormalization {Tag : Type} {C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C' T) (sign : Bool) (r : NormalizationRequest m) :
    FormulaEvaluation E (PacketFormula.normalization sign r.band r.exponent)
      (T.geometry.room sign r.band).domain := by
  simpa only [neg_neg] using
    Hilbert16.PacketCalculus.bandMonomialFormulaEvaluation E sign r.band (fun l => -r.exponent l)

/-- The restricted chart data have the passage points of the unrestricted ones. -/
theorem layerChartData_point {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    (layerChartData A).point = (layerBaseChartData A).point :=
  rfl

/-- Requested labels of a band at most the leading node whose raw function is
the actual holomorphic output: the root, and present labels of bands up to the
leading node. -/
def layerLabelCentral (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val = 0 ∨ (¬ labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩ ∧
    j.val ≤ (layerLeadNode A).val)

/-- Present labels after the leading node: their raw functions are weighted
first-index extractions of the layer presentation. -/
def layerLabelPrefix (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ ¬ labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩ ∧
    (layerLeadNode A).val < j.val

/-- Absent labels other than the root: their raw functions vanish. -/
def layerLabelAbsent (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Prop :=
  j.val ≠ 0 ∧ labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩

theorem layerLabel_cover (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) :
    layerLabelCentral X C A word sign j α ∨ layerLabelPrefix X C A word sign j α ∨
      layerLabelAbsent X C A word sign j α := by
  unfold layerLabelCentral layerLabelPrefix layerLabelAbsent
  by_cases h0 : j.val = 0
  · exact Or.inl (Or.inl h0)
  by_cases ha : labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩
  · exact Or.inr (Or.inr ⟨h0, ha⟩)
  by_cases hl : j.val ≤ (layerLeadNode A).val
  · exact Or.inl (Or.inr ⟨ha, hl⟩)
  · exact Or.inr (Or.inl ⟨h0, ha, by omega⟩)

end Hilbert16.OneRateLayers
