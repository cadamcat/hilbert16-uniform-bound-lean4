import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LaterTransition
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Pending.TransitionEvaluation
import Hilbert16.MixedLayers.Charge.Pending.TransitionSimpleTransitionAbsent
import Hilbert16.MixedLayers.Charge.Pending.TransitionSimpleTransitionBeforeLead
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyForallList
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.TransitionOfJets
/-!
# Differentiated transitions of a charge chart

Before the leading node every raw function is the passage jet and the only child is zero, so the
transitions vanish. At the leading fringe the passage is compared with its charge expansion up to the
cutoff; after it each band Taylor-extracts the arguments of first index `j` of the label's charge
presentation.

Source: `08-mixed.tex:345–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


section Transitions

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
  (R' : PacketRequest m n k b) {ι : Type}
  (T : ControlledPacketTests F b (X.plan array R').working ι)
  (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))

/-- A transition of a re-evaluated charge chart whose remainder jets decay at
the budget on the fringe from one constant and threshold on is uniform, with the
plan's truncation.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedChargeChart.transition_of_jets
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hjet :EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K, U.truncation = (X.plan array R').truncation t ht := by
  obtain ⟨K₀, H₀, expr, both⟩ := eventuallyInThreshold_and T hjet window.event
  refine ⟨K₀, H₀, expr, fun K H hK hH => ?_⟩
  obtain ⟨estimate, cover⟩ := both K H hK hH
  choose ev hev using X.transitionEvaluation array R' T seed E' hE t ht H cover
  refine ⟨{ truncation := (X.plan array R').truncation t ht
            truncation_terms := (X.plan array R').truncation_terms t ht
            evaluation := ev
            estimate := ?_ }, rfl⟩
  intro i w hw z hz
  rw [hev i w z hz]
  exact estimate i w hw z hz.1 hz.2.2

/-- Differentiated transitions of a re-evaluated charge chart at one constant
and threshold of the family, with the plan's truncations: absent labels and bands
before the leading node have vanishing transitions, the leading band and the later
bands are estimated separately. Source: `08-mixed.tex:345–517,1138–1225`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedChargeChart.eventualTransitions_of_cases
    (harray : array = X.array)
    (hT : T.Covers (X.plan array R').comparisons)
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      ∀ t (ht : t ∈ (X.plan array R').working.transitions),
        ∃ U : UniformTransition T E' t H K, U.truncation = (X.plan array R').truncation t ht := by
  refine eventuallyInThreshold_forall_mem T _
    (fun t ht K H => ∃ U : UniformTransition T E' t H K,
      U.truncation = (X.plan array R').truncation t ht) fun t ht => ?_
  by_cases habs : labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩
  · exact X.transition_absent array R' T seed E' hE window t ht habs
  rcases lt_trichotomy t.band (mixedLeadNode A) with h | h | h
  · exact X.transition_beforeLead array R' T seed E' hE window t ht harray habs h
  · exact X.transition_of_jets array R' T seed E' hE window t ht
      (X.leadTransition_jets array R' T seed E' hE t ht harray hT habs h)
  · exact X.transition_of_jets array R' T seed E' hE window t ht
      (X.laterTransition_jets array R' T seed E' hE t ht harray hT habs h)

end Transitions

end Hilbert16.MixedLayers
