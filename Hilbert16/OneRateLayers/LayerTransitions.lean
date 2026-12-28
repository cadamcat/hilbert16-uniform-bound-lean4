import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.DerivedRemainder
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyForallList
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LaterTransitionJets
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerTransitionEvaluation
import Hilbert16.OneRateLayers.Pending.LeadChildIdentity
import Hilbert16.OneRateLayers.Pending.LeadFringeClock
import Hilbert16.OneRateLayers.Pending.LeadSoftBound
import Hilbert16.OneRateLayers.Pending.LeadTransitionJets
import Hilbert16.OneRateLayers.Pending.LeadTransitionValue
import Hilbert16.OneRateLayers.Pending.SoftChargeSum
import Hilbert16.OneRateLayers.Pending.TransitionAbsent
import Hilbert16.OneRateLayers.Pending.TransitionBeforeLead
import Hilbert16.OneRateLayers.Pending.TransitionOfJets
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
/-!
# Differentiated transitions of a one-rate layer jet

Write the primary clock as `q = q₀ (1 + Θ)`, `q₀ = A₀ Z_i` for its leading node
`i`, and `h₀ = q₀⁻¹`, a strict-small shift monomial with first index `σ(i) > i`.
Before band `i` every raw function is the actual output and the only child is
zero, so the transitions vanish. At the `i` fringe the actual output is compared
with the charge description to a large fixed charge: the charge remainder and
the optimal error pay every fixed depth there. After `i` each band
Taylor-extracts the small arguments of first index `j`; the remainders of the
current-first monomials pay any depth on their owning fringe, the truncation
weights are unchanged before `σ(i)` and retired at `σ(i)` by the small optimal
proportion. Independent derivatives follow by Cauchy estimates on small complex
balls, absorbed by deeper budgets.

Source: `07-regular.tex:449–509,535–557`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

section Transitions

variable (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
  (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (R' : PacketRequest m n k b)
  {ι : Type} (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
  (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))

/-- A transition of a re-evaluated layer jet whose remainder jets decay at the
budget on the fringe from one constant and threshold on is uniform, with the
plan's truncation.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem layer_transition_of_jets
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (layerRequestPlan X C hC A word R').working.transitions)
    (hjet : EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (layerRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (layerTransitionFun X C A word t ((layerRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K,
        U.truncation = (layerRequestPlan X C hC A word R').truncation t ht := by
  obtain ⟨K₀, H₀, expr, both⟩ := eventuallyInThreshold_and T hjet window.event
  refine ⟨K₀, H₀, expr, fun K H hK hH => ?_⟩
  obtain ⟨estimate, cover⟩ := both K H hK hH
  choose ev hev using layer_transitionEvaluation X C hC A word R' T seed E' hE t ht H cover
  refine ⟨{ truncation := (layerRequestPlan X C hC A word R').truncation t ht
            truncation_terms := (layerRequestPlan X C hC A word R').truncation_terms t ht
            evaluation := ev
            estimate := ?_ }, rfl⟩
  intro i w hw z hz
  rw [hev i w z hz]
  exact estimate i w hw z hz.1 hz.2.2

/-- Differentiated transitions of a re-evaluated layer jet at one constant and
threshold of the family, with the plan's truncations: absent labels and bands
before the leading node have vanishing transitions, the leading band and the
later bands are estimated separately. Source: `07-regular.tex:449–509,535–557`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem layer_eventualTransitions_of_cases
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ (layerRequestPlan X C hC A word R').working.transitions),
        ∃ U : UniformTransition T E' t H K,
          U.truncation = (layerRequestPlan X C hC A word R').truncation t ht := by
  refine eventuallyInThreshold_forall_mem T _
    (fun t ht K H => ∃ U : UniformTransition T E' t H K,
      U.truncation = (layerRequestPlan X C hC A word R').truncation t ht) fun t ht => ?_
  by_cases habs : labelAbsent (layerTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩
  · exact layer_transition_absent X C hC A word R' T seed E' hE window t ht habs
  rcases lt_trichotomy t.band (layerLeadNode A) with h | h | h
  · exact layer_transition_beforeLead X C hC A word R' T seed E' hE window t ht habs h
  · exact layer_transition_of_jets X C hC A word R' T seed E' hE window t ht
      (layer_leadTransition_jets X C hC A word R' T seed E' hT hE t ht habs h)
  · exact layer_transition_of_jets X C hC A word R' T seed E' hE window t ht
      (layer_laterTransition_jets X C hC A word R' T seed E' hT hE t ht habs h)

end Transitions

end Hilbert16.OneRateLayers
