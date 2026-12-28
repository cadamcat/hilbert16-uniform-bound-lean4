import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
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
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.TransitionWindow
/-!
# Uniform transitions of the additive jet from jet bounds
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A transition of a re-evaluated additive jet whose remainder jets decay at the budget on the
fringe from one constant and threshold on is uniform, with the plan's truncation.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem additive_transition_of_jets (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed)
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hev : ∀ (H : RateThreshold m)
    (cover : ∀ i (z : ℂ), (T.test i).InWindow H z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z), ∀ i, ∃ ev : FormulaEvaluation (E' i) (PacketFormula.transition t.sign t.band t.prefixValues
          ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms.toList)
          ((T.test i).admittedRegion H t.sign t.band .fringe),
        ∀ word' z, z ∈ ((T.test i).admittedRegion H t.sign t.band .fringe) →
          ev.jet word' z = complexIndependentJet word'
            (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
            ((T.test i).input z))
    (hjet :
      EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    EventuallyInThreshold T fun K H =>
      ∃ U : UniformTransition T E' t H K,
        U.truncation =
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht := by
  obtain ⟨K₀, H₀, expr, both⟩ := eventuallyInThreshold_and T hjet window.event
  refine ⟨K₀, H₀, expr, fun K H hK hH => ?_⟩
  obtain ⟨bound, covered⟩ := both K H hK hH
  choose ev hev' using hev H covered
  refine ⟨{ truncation := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
            truncation_terms := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation_terms t ht
            evaluation := ev
            estimate := ?_ }, rfl⟩
  intro i word' hw z hz
  rw [hev' i word' z hz]
  exact bound i word' hw z hz.1 hz.2.2

end Hilbert16.AdditiveA
