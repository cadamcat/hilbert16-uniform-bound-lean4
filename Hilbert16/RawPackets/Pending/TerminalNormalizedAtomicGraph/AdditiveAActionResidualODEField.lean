import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionInitialSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrderedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableRealField
/-! # The residual action ODE on the full original source domain -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def additiveAActionResidualODEDomain (S : AdditiveASpec)
    (ξ : Space (S.ordinaryDimension + S.slow.count + 2)) (θ : ℝ) : Set (ℝ × ℝ) :=
  {w | complexify (stableResidualODEArgument ξ θ w) ∈
    slowComplexActionDomain (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveAActionOrderedField S)}

def additiveAActionResidualODEField (S : AdditiveASpec)
    (ξ : Space (S.ordinaryDimension + S.slow.count + 2)) (θ clock : ℝ) (w : ℝ × ℝ) : ℝ :=
  -clock * w.2 + (1 - θ) * (slowComplexActionForcing (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S)
      (complexify (stableResidualODEArgument ξ θ w))).re

theorem additiveAActionResidualODEField_analytic (S : AdditiveASpec)
    (ξ : Space (S.ordinaryDimension + S.slow.count + 2)) (θ clock : ℝ) :
    AnalyticOnNhd ℝ (additiveAActionResidualODEField S ξ θ clock)
      (additiveAActionResidualODEDomain S ξ θ) := by
  intro w hw
  have hg : AnalyticAt ℝ (slowComplexActionForcing (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S))
      (complexify (stableResidualODEArgument ξ θ w)) :=
    (analyticOnNhd_slowComplexActionForcing _ _ _ _ hw).restrictScalars (𝕜 := ℝ)
  have ha : AnalyticAt ℝ (fun u => complexify (stableResidualODEArgument ξ θ u)) w :=
    ((complexifyLinear _).analyticAt _).comp (stableResidualODEArgument_analytic ξ θ w)
  have hcomp := hg.comp (f := fun u : ℝ × ℝ => complexify (stableResidualODEArgument ξ θ u)) ha
  have hr := (Complex.reCLM.analyticAt _).comp hcomp
  exact (analyticAt_const.mul analyticAt_snd).add (analyticAt_const.mul hr)

theorem additiveAActionResidualODEField_real (S : AdditiveASpec)
    (ξ : Space (S.ordinaryDimension + S.slow.count + 2)) (θ clock : ℝ) (w : ℝ × ℝ)
    (hw : w ∈ additiveAActionResidualODEDomain S ξ θ) :
    additiveAActionResidualODEField S ξ θ clock w = -clock * w.2 + (1 - θ) *
      slowRealActionForcing (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
        (additiveAActionOrderedField S) (stableResidualODEArgument ξ θ w) := by
  unfold additiveAActionResidualODEField
  rw [slowComplexActionForcing_real _ _ _ _ hw, Complex.ofReal_re]

/-- Admission to the new field implies admission to the SAME full original
forcing source, without any condition on the original small state room.
Source: 10-terminal.tex:333–347,890–945,973–1029. -/
theorem additiveAActionResidualODEDomain_of_source {S : AdditiveASpec}
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center) (B : StableResidualField b.spec center)
    (ξ : Space (S.ordinaryDimension + S.slow.count + 2)) (θ t v : ℝ)
    (hx : complexify (stableSlowArgument (stableResidualParameter ξ θ) t v) ∈ B.field.domain) :
    (t, v) ∈ additiveAActionResidualODEDomain S ξ θ := by
  have hsource := B.source_domain hx
  change stableResidualArgument (complexify (stableSlowArgument (stableResidualParameter ξ θ) t v)) ∈
    b.field.domain at hsource
  rw [stableResidualArgument_complexify, stableResidualArgument_real_slow] at hsource
  exact b.source_domain hsource

end Hilbert16.RawPackets
