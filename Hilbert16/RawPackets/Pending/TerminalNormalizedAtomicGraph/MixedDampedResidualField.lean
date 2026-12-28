import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedBroadRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowHolomorphic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualIdentity
import Hilbert16.TerminalModels.RealFactorCharts
/-! # Broad mixed forcing on a shifted residual interval -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem MixedDampedSlowField.broad_realValue {S : MixedSpec}
    {center : Space (mixedDampedParameterCount S)} (b : MixedDampedSlowField S center)
    (x : Space (2 + mixedDampedParameterCount S)) :
    b.field.realValue x = (mixedDampedSlowForcing S (complexify x)).re :=
  congrArg Complex.re (congrFun b.value (complexify x))

def mixedDampedResidualODEDomain (S : MixedSpec) (ξ : Space (mixedDampedParameterCount S))
    (δ : ℝ) : Set (ℝ × ℝ) :=
  {w | complexify (stableResidualODEArgument ξ δ w) ∈ mixedDampedSlowDomain S}

def mixedDampedResidualODEField (S : MixedSpec) (ξ : Space (mixedDampedParameterCount S))
    (δ q : ℝ) (w : ℝ × ℝ) : ℝ :=
  -q * w.2 + (1 - δ) *
    (mixedDampedSlowForcing S (complexify (stableResidualODEArgument ξ δ w))).re

theorem mixedDampedResidualODEField_analytic (S : MixedSpec)
    (ξ : Space (mixedDampedParameterCount S)) (δ q : ℝ) :
    AnalyticOnNhd ℝ (mixedDampedResidualODEField S ξ δ q) (mixedDampedResidualODEDomain S ξ δ) := by
  intro w hw
  have hg : AnalyticAt ℝ (mixedDampedSlowForcing S)
      (complexify (stableResidualODEArgument ξ δ w)) :=
    (mixedDampedSlowForcing_analytic S _ hw).restrictScalars (𝕜 := ℝ)
  have ha := ((complexifyLinear _).analyticAt _).comp (stableResidualODEArgument_analytic ξ δ w)
  have hc := hg.comp (f := fun u : ℝ × ℝ => complexify (stableResidualODEArgument ξ δ u)) ha
  exact (analyticAt_const.mul analyticAt_snd).add
    (analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp hc))

end Hilbert16.RawPackets
