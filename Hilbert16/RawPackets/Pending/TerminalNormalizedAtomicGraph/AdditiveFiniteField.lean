import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveFiniteEndpoint
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveFiniteProfiles
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableRealField
/-! # Independent additive fields near finite physical clock corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def additiveFinitePhysical (x : Space a) (t : ℝ) : ℝ :=
  (C.layout x).1 + t * (additiveFiniteEndpoint C x - (C.layout x).1)

def additiveFinitePreDomain : Set (Space a × ℝ × ℝ) :=
  {w | w.1 ∈ additiveFiniteControl C ∧ 0 < additiveFinitePhysical C w.1 w.2.1}

def additiveFiniteArgument (w : Space a × ℝ × ℝ) :=
  let (q, Q, δ, χ, e, d, _, η) := C.layout w.1
  let u := additiveFinitePhysical C w.1 w.2.1
  Fin.append (Fin.append (Fin.append (Fin.append (slowProfiles S.slow q Q u χ)
    (additiveLeftProfiles S.left S.leftPower q δ u e))
    (additiveRightProfiles S.right S.rightPower q Q δ u d))
    (fun _ : Fin 1 => w.2.2 + S.stateCenter)) η

def additiveFiniteDomain : Set (Space a × ℝ × ℝ) :=
  {w | w ∈ additiveFinitePreDomain C ∧ complexify (additiveFiniteArgument C w) ∈ S.field.domain}

def additiveFiniteField (w : Space a × ℝ × ℝ) : ℝ :=
  (additiveFiniteEndpoint C w.1 - (C.layout w.1).1) *
    S.field.realValue (additiveFiniteArgument C w)

theorem additiveFinitePhysical_analytic (w : Space a × ℝ × ℝ)
    (hw : w.1 ∈ additiveFiniteControl C) :
    AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => additiveFinitePhysical C v.1 v.2.1) w := by
  have hq := (analyticAt_fst.comp (C.layout.toContinuousLinearMap.analyticAt w.1)).comp
    (analyticAt_fst : AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => v.1) w)
  exact hq.add ((analyticAt_fst.comp analyticAt_snd).mul
    (((additiveFiniteEndpoint_analytic C w.1 hw).comp analyticAt_fst).sub hq))

theorem additiveFinitePreDomain_open : IsOpen (additiveFinitePreDomain C) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  exact (continuous_fst.continuousAt.eventually ((additiveFiniteControl_open C).mem_nhds hw.1)).and
    ((additiveFinitePhysical_analytic C w hw.1).continuousAt.eventually (Ioi_mem_nhds hw.2))

theorem additiveFiniteArgument_analytic (w : Space a × ℝ × ℝ)
    (hw : w ∈ additiveFinitePreDomain C) : AnalyticAt ℝ (additiveFiniteArgument C) w := by
  have hl := (C.layout.toContinuousLinearMap.analyticAt w.1).comp
    (analyticAt_fst : AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => v.1) w)
  have hq := analyticAt_fst.comp hl
  have htail := analyticAt_snd.comp hl
  have hQ := analyticAt_fst.comp htail
  have htδ := analyticAt_snd.comp htail
  have hδ := analyticAt_fst.comp htδ
  have htχ := analyticAt_snd.comp htδ
  have hχ := analyticAt_fst.comp htχ
  have hte := analyticAt_snd.comp htχ
  have he := analyticAt_fst.comp hte
  have htd := analyticAt_snd.comp hte
  have hd := analyticAt_fst.comp htd
  have hη := analyticAt_snd.comp (analyticAt_snd.comp htd)
  exact additive_physical_profiles_analytic S _ _ _ _ _ _ _ _ _ w hq hQ hδ
    (additiveFinitePhysical_analytic C w hw.1) hχ he hd
    ((analyticAt_snd.comp analyticAt_snd).add analyticAt_const) hη hw.1.1 hw.1.2.1 hw.2

theorem additiveFiniteDomain_open : IsOpen (additiveFiniteDomain C) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have ha := ((complexifyLinear _).analyticAt _).comp (additiveFiniteArgument_analytic C w hw.1)
  filter_upwards [(additiveFinitePreDomain_open C).mem_nhds hw.1,
    ha.continuousAt.eventually (S.field.domain_open.mem_nhds hw.2)] with v hv hv2
  exact ⟨hv, hv2⟩

theorem additiveFiniteField_analytic :
    AnalyticOnNhd ℝ (additiveFiniteField C) (additiveFiniteDomain C) := by
  intro w hw
  have hq := (analyticAt_fst.comp (C.layout.toContinuousLinearMap.analyticAt w.1)).comp
    (analyticAt_fst : AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => v.1) w)
  exact (((additiveFiniteEndpoint_analytic C w.1 hw.1.1).comp analyticAt_fst).sub hq).mul
    ((bounded_field_real_analytic S.field _ hw.2).comp (additiveFiniteArgument_analytic C w hw.1))

theorem additiveFiniteField_original_derivative (x : Space a) (hx : x ∈ K.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => K.solution x s - S.stateCenter)
      (additiveFiniteField C (x, t, K.solution x t - S.stateCenter)) t := by
  have hfield := C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  have heq : K.field (x, t, K.solution x t) =
      additiveFiniteField C (x, t, K.solution x t - S.stateCenter) := by
    simpa only [additiveFiniteField, additiveFiniteArgument, additiveFinitePhysical,
      additiveFiniteEndpoint_original C x hx, sub_add_cancel] using hfield
  exact heq ▸ (K.solution_derivative x hx t ht).sub_const S.stateCenter

end Hilbert16.RawPackets
