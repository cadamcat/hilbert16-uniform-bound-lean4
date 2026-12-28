import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerTransitions
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyForallList
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.TransitionOfJets
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.DerivedRemainder
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadChildIdentity
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadFringeClock
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadSoftBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadTransitionJets
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LeadTransitionValue
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.SoftChargeSum
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTransitionEvaluation
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.TransitionAbsent
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.TransitionBeforeLead
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Differentiated transitions of a one-rate stable jet

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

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
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

section Transitions

variable (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
  (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (R' : PacketRequest m n k b)
  {ι : Type} (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
  (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))

/-- A transition of a re-evaluated stable jet whose remainder jets decay at the
budget on the fringe from one constant and threshold on is uniform, with the
plan's truncation.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem stable_transition_of_jets
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions)
    (hjet : EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (stableRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (stableTransitionFun X C A word t ((stableRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K,
        U.truncation = (stableRequestPlan X C hC A word R').truncation t ht := by
  obtain ⟨K₀, H₀, expr, both⟩ := eventuallyInThreshold_and T hjet window.event
  refine ⟨K₀, H₀, expr, fun K H hK hH => ?_⟩
  obtain ⟨estimate, cover⟩ := both K H hK hH
  choose ev hev using stable_transitionEvaluation X C hC A word R' T seed E' hE t ht H cover
  refine ⟨{ truncation := (stableRequestPlan X C hC A word R').truncation t ht
            truncation_terms := (stableRequestPlan X C hC A word R').truncation_terms t ht
            evaluation := ev
            estimate := ?_ }, rfl⟩
  intro i w hw z hz
  rw [hev i w z hz]
  exact estimate i w hw z hz.1 hz.2.2

/-- Differentiated transitions of a re-evaluated stable jet at one constant and
threshold of the family, with the plan's truncations: absent labels and bands
before the leading node have vanishing transitions, the leading band and the
later bands are estimated separately. Source: `07-regular.tex:449–509,535–557`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem stable_eventualTransitions_of_cases
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ (stableRequestPlan X C hC A word R').working.transitions),
        ∃ U : UniformTransition T E' t H K,
          U.truncation = (stableRequestPlan X C hC A word R').truncation t ht := by
  refine eventuallyInThreshold_forall_mem T _
    (fun t ht K H => ∃ U : UniformTransition T E' t H K,
      U.truncation = (stableRequestPlan X C hC A word R').truncation t ht) fun t ht => ?_
  by_cases habs : labelAbsent (stableTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩
  · exact stable_transition_absent X C hC A word R' T seed E' hE window t ht habs
  rcases lt_trichotomy t.band (stableLeadNode A) with h | h | h
  · exact stable_transition_beforeLead X C hC A word R' T seed E' hE window t ht habs h
  · exact stable_transition_of_jets X C hC A word R' T seed E' hE window t ht
      (stable_leadTransition_jets X C hC A word R' T seed E' hT hE t ht habs h)
  · exact stable_transition_of_jets X C hC A word R' T seed E' hE window t ht
      (stable_laterTransition_jets X C hC A word R' T seed E' hT hE t ht habs h)

end Transitions

end Hilbert16.OneRateLayers
