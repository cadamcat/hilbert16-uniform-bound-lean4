import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWHolomorphic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOriginalField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedField
/-! # Broad analytic middle equations for integer mixed gauges -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- The old independent middle arguments are analytic in time and state.
Source: 10-terminal.tex:846–945. -/
theorem mixedIntegerMiddleArguments_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A : ℝ) (x : Space a) (w : ℝ × ℝ) :
    AnalyticAt ℝ (fun u : ℝ × ℝ => mixedIntegerMiddleArguments C N A x u.1 u.2) w := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [mixedIntegerMiddleArguments,mixedIntegerPack,Fin.append_left] using
            (analyticAt_fst : AnalyticAt ℝ (fun u : ℝ × ℝ => u.1) w)
        · simp only [mixedIntegerMiddleArguments,mixedIntegerPack,Fin.append_left,Fin.append_right,layerProfiles]
          exact layerProfiles_coord_analytic N.left j analyticAt_const analyticAt_fst analyticAt_const
      · simp only [mixedIntegerMiddleArguments,mixedIntegerPack,Fin.append_left,Fin.append_right,layerProfiles]
        exact layerProfiles_coord_analytic N.right j analyticAt_const
          (analyticAt_const.sub analyticAt_fst) analyticAt_const
    · simpa only [mixedIntegerMiddleArguments,mixedIntegerPack,Fin.append_left,Fin.append_right] using
        (analyticAt_snd : AnalyticAt ℝ (fun u : ℝ × ℝ => u.2) w)
  · simp only [mixedIntegerMiddleArguments,mixedIntegerPack,Fin.append_right]
    exact analyticAt_const

def mixedIntegerMiddleODEDomain {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A v : ℝ) (x : Space a) : Set (ℝ × ℝ) :=
  {w | complexify (mixedIntegerMiddleArguments C N A x w.1 w.2) ∈
    mixedIntegerToGauge S ⁻¹' mixedBoundedWDomain S v}

def mixedIntegerMiddleODEField {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A v : ℝ) (x : Space a) (w : ℝ × ℝ) : ℝ :=
  (N.clock (C.layout x).1-2*A)*(N.scale : ℝ)*
    (mixedBoundedWValue S v (mixedIntegerToGauge S
      (complexify (mixedIntegerMiddleArguments C N A x w.1 w.2)))).re

/-- Uniqueness is used on the BROAD original gauge domain. The old
trajectory is not required to enter a new small numerical state room.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem mixedIntegerMiddleODEField_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A v : ℝ) (x : Space a) :
    AnalyticOnNhd ℝ (mixedIntegerMiddleODEField C N A v x) (mixedIntegerMiddleODEDomain C N A v x) := by
  intro w hw
  have ha := ((complexifyLinear _).analyticAt _).comp (mixedIntegerMiddleArguments_analytic C N A x w)
  have hg : AnalyticAt ℝ (fun u : ℝ × ℝ => mixedIntegerToGauge S
      (complexify (mixedIntegerMiddleArguments C N A x u.1 u.2))) w :=
    ((mixedIntegerToGauge_analytic S _).restrictScalars (𝕜 := ℝ)).comp ha
  have hf : AnalyticAt ℝ (fun u : ℝ × ℝ => mixedBoundedWValue S v (mixedIntegerToGauge S
      (complexify (mixedIntegerMiddleArguments C N A x u.1 u.2)))) w :=
    ((mixedBoundedWValue_analytic S v _ hw).restrictScalars (𝕜 := ℝ)).comp
      (f := fun u : ℝ × ℝ => mixedIntegerToGauge S
        (complexify (mixedIntegerMiddleArguments C N A x u.1 u.2))) hg
  exact analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp hf)

theorem MixedBoundedWFieldRoom.middle_broad_field {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
    (R : MixedBoundedWFieldRoom S v ξ) (N : MixedChargeNormalization S) (A : ℝ) (x : Space a) (s y : ℝ) :
    (N.clock (C.layout x).1-2*A)*(R.integerSpec N).field.realValue
      (mixedIntegerMiddleArguments C N A x s y) = mixedIntegerMiddleODEField C N A v x (s,y) := by
  change (N.clock (C.layout x).1-2*A)*(R.integerField N).realValue _ = _
  rw [R.integerField_realValue]
  change (N.clock (C.layout x).1-2*A)*((N.scale : ℝ)*
    (R.field.value (complexify (mixedIntegerToGauge S _))).re) = _
  rw [R.value,← mixedIntegerToGauge_real]
  simp only [mixedIntegerMiddleODEField,mul_assoc]

/-- The selected source uses exactly the old independent middle
profiles and ordinary tuple for every time and state.
Source: 10-terminal.tex:890–945. -/
theorem mixedIntegerArguments_layerArgs {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
    (R : MixedBoundedWFieldRoom S v ξ) (N : MixedChargeNormalization S) (A : ℝ) (x : Space a) (s y : ℝ) :
    layerArgs (R.integerSpec N) (mixedIntegerArguments C R N A x) s y =
      mixedIntegerMiddleArguments C N A x s y := by
  have h := (layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S)).apply_symm_apply
    (N.clock (C.layout x).1-2*A,
      layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1),
      layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1),
      mixedIntegerGaugeTrajectory C v x (A/N.clock (C.layout x).1),
      mixedIntegerParameter (A/N.clock (C.layout x).1) (mixedBoundedWParameters C x))
  have hq := congrArg Prod.fst h
  have he := congrArg (fun u => u.2.1) h
  have hh := congrArg (fun u => u.2.2.1) h
  have hp := congrArg (fun u => u.2.2.2.2) h
  change layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S)
    (mixedIntegerArguments C R N A x) = _ at hq
  change layerLeft N.left.count N.right.count (mixedIntegerOrdinaryCount S)
    (mixedIntegerArguments C R N A x) = _ at he
  change layerRight N.left.count N.right.count (mixedIntegerOrdinaryCount S)
    (mixedIntegerArguments C R N A x) = _ at hh
  change layerParam N.left.count N.right.count (mixedIntegerOrdinaryCount S)
    (mixedIntegerArguments C R N A x) = _ at hp
  change mixedIntegerPack S s
    (layerProfiles N.left (layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerArguments C R N A x)) s
      (layerLeft N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerArguments C R N A x)))
    (layerProfiles N.right (layerRate N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerArguments C R N A x)) (1-s)
      (layerRight N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerArguments C R N A x))) y
    (layerParam N.left.count N.right.count (mixedIntegerOrdinaryCount S) (mixedIntegerArguments C R N A x)) = _
  rw [hq,he,hh,hp]
  rfl

end Hilbert16.RawPackets
