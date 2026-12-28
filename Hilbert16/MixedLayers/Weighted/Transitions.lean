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
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition
import Hilbert16.MixedLayers.Weighted.Pending.LeadTransition
import Hilbert16.MixedLayers.Weighted.Pending.TransitionAbsent
import Hilbert16.MixedLayers.Weighted.Pending.TransitionBeforeLead
import Hilbert16.MixedLayers.Weighted.Pending.TransitionEvaluation
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyForallList
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.TransitionOfJets
/-!
# Differentiated transitions of a weighted charge chart

Before the leading node every raw function is the passage jet and the only child is zero, so the
transitions vanish. At the leading fringe the passage is compared, bin by bin, with its charge expansion
up to the cutoff; on the bands with bins each bin Taylor-extracts the arguments of first index `j` (with the
stage change at the ratio's node and the passage to the final bins), and on the bands without bins the
label's bin does.

Source: `08-mixed.tex:345–517,677–770,1001–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


section Transitions

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)
  (R' : PacketRequest m n k b) {ι : Type}
  (T : ControlledPacketTests F b (X.plan array R').working ι)
  (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))

/-- A transition of a re-evaluated weighted charge chart whose remainder jets decay at
the budget on the fringe from one constant and threshold on is uniform, with the
plan's truncation.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedWeightedChart.transition_of_jets
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hjet :EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z →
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
  exact estimate i w hw z hz.1 hz.2.2 (cover i z hz.2)

/-- Differentiated transitions of a re-evaluated weighted charge chart at one constant
and threshold of the family, with the plan's truncations: absent labels and bands
before the leading node have vanishing transitions, the leading band and the later
bands with and without bins are estimated separately. Source: `08-mixed.tex:345–517,1138–1225`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedWeightedChart.eventualTransitions_of_cases
    (harray : array = X.array)
    (hT : T.Covers (X.plan array R').comparisons)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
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
  rcases lt_trichotomy t.band X.lead with h | h | h
  · exact X.transition_beforeLead array R' T seed E' hE window t ht harray habs h
  · exact X.transition_of_jets array R' T seed E' hE window t ht
      (X.leadTransition_jets array R' T seed E' hE t ht harray hT hrooms habs h)
  · by_cases hb : t.band.val < X.binLimit
    · exact X.transition_of_jets array R' T seed E' hE window t ht
        (eventuallyInThreshold_mono (X.laterTransition_jets array R' T seed E' hE t ht harray hT hrooms habs h hb)
          (fun _ _ est i w hw z hz hr _ => est i w hw z hz hr))
    · exact X.transition_of_jets array R' T seed E' hE window t ht
        (eventuallyInThreshold_mono (X.finalTransition_jets array R' T seed E' hE t ht harray hT habs h (not_lt.mp hb))
          (fun _ _ est i w hw z hz hr _ => est i w hw z hz hr))

end Transitions

end Hilbert16.MixedLayers
