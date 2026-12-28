import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.AnalyticDependence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteEndpoint
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableRealField
/-! # Original damped additive fields at finite physical clock corners -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAFinitePhysical (x : Space a) (t : ℝ) : ℝ :=
  if S.sign = -1 then (C.layout x).1 + t * (additiveAFiniteEndpoint C x - (C.layout x).1)
  else additiveAFiniteEndpoint C x - t * (additiveAFiniteEndpoint C x - (C.layout x).1)

def additiveAFinitePreDomain : Set (Space a × ℝ × ℝ) :=
  {w | w.1 ∈ additiveAFiniteControl C ∧ 0 < additiveAFinitePhysical C w.1 w.2.1}

def additiveAFiniteArgument (w : Space a × ℝ × ℝ) :=
  let (q, Q, _, χ, _, η) := C.layout w.1
  Fin.append (Fin.append (slowProfiles S.slow q Q (additiveAFinitePhysical C w.1 w.2.1) χ)
    (fun _ : Fin 1 => w.2.2)) η

def additiveAFiniteDomain : Set (Space a × ℝ × ℝ) :=
  {w | w ∈ additiveAFinitePreDomain C ∧ complexify (additiveAFiniteArgument C w) ∈ S.field.domain}

def additiveAFiniteField (w : Space a × ℝ × ℝ) : ℝ :=
  (-S.sign) * (additiveAFiniteEndpoint C w.1 - (C.layout w.1).1) *
    (S.sign * (1 + (C.layout w.1).2.2.1 * (C.layout w.1).1 /
      additiveAFinitePhysical C w.1 w.2.1) * w.2.2 +
      S.field.realValue (additiveAFiniteArgument C w) / additiveAFinitePhysical C w.1 w.2.1)

theorem additiveAFinitePhysical_analytic (w : Space a × ℝ × ℝ)
    (hw : w.1 ∈ additiveAFiniteControl C) :
    AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => additiveAFinitePhysical C v.1 v.2.1) w := by
  have hq := (analyticAt_fst.comp (C.layout.toContinuousLinearMap.analyticAt w.1)).comp
    (analyticAt_fst : AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => v.1) w)
  have hp := (additiveAFiniteEndpoint_analytic C w.1 hw).comp
    (analyticAt_fst : AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => v.1) w)
  have ht : AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => v.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  unfold additiveAFinitePhysical
  split_ifs
  · exact hq.add (ht.mul (hp.sub hq))
  · exact hp.sub (ht.mul (hp.sub hq))

theorem additiveAFinitePreDomain_open : IsOpen (additiveAFinitePreDomain C) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  exact (continuous_fst.continuousAt.eventually ((additiveAFiniteControl_open C).mem_nhds hw.1)).and
    ((additiveAFinitePhysical_analytic C w hw.1).continuousAt.eventually (Ioi_mem_nhds hw.2))

theorem additiveAFiniteArgument_analytic (w : Space a × ℝ × ℝ)
    (hw : w ∈ additiveAFinitePreDomain C) : AnalyticAt ℝ (additiveAFiniteArgument C) w := by
  have hl := (C.layout.toContinuousLinearMap.analyticAt w.1).comp
    (analyticAt_fst : AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => v.1) w)
  have hq := analyticAt_fst.comp hl
  have htail := analyticAt_snd.comp hl
  have hQ := analyticAt_fst.comp htail
  have htχ := analyticAt_snd.comp (analyticAt_snd.comp htail)
  have hχ := analyticAt_fst.comp htχ
  have hη := analyticAt_snd.comp (analyticAt_snd.comp htχ)
  have hu := additiveAFinitePhysical_analytic C w hw.1
  have hrq := hu.div hq hw.1.1.ne'
  have hrQ := hu.div hQ hw.1.2.1.ne'
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [additiveAFiniteArgument, Fin.append_left, slowProfiles]
      have hc := ((ContinuousLinearMap.proj j : Space S.slow.count →L[ℝ] ℝ).analyticAt _).comp hχ
      split_ifs
      · exact hc.mul (analyticAt_positive_rpow _ w _ hrq (div_pos hw.2 hw.1.1))
      · exact hc.mul (analyticAt_positive_rpow _ w _ hrQ (div_pos hw.2 hw.1.2.1))
    · simp only [additiveAFiniteArgument, Fin.append_left, Fin.append_right]
      exact analyticAt_snd.comp analyticAt_snd
  · simp only [additiveAFiniteArgument, Fin.append_right]
    exact ((ContinuousLinearMap.proj j : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hη

theorem additiveAFiniteDomain_open : IsOpen (additiveAFiniteDomain C) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have ha := ((complexifyLinear _).analyticAt _).comp (additiveAFiniteArgument_analytic C w hw.1)
  filter_upwards [(additiveAFinitePreDomain_open C).mem_nhds hw.1,
    ha.continuousAt.eventually (S.field.domain_open.mem_nhds hw.2)] with v hv hv2
  exact ⟨hv, hv2⟩

theorem additiveAFiniteField_analytic :
    AnalyticOnNhd ℝ (additiveAFiniteField C) (additiveAFiniteDomain C) := by
  intro w hw
  have hl := (C.layout.toContinuousLinearMap.analyticAt w.1).comp
    (analyticAt_fst : AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => v.1) w)
  have hq := analyticAt_fst.comp hl
  have hδ := analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hl))
  have hp := (additiveAFiniteEndpoint_analytic C w.1 hw.1.1).comp
    (analyticAt_fst : AnalyticAt ℝ (fun v : Space a × ℝ × ℝ => v.1) w)
  have hu := additiveAFinitePhysical_analytic C w hw.1.1
  have hg := (bounded_field_real_analytic S.field _ hw.2).comp
    (additiveAFiniteArgument_analytic C w hw.1)
  exact (analyticAt_const.mul (hp.sub hq)).mul
    (((analyticAt_const.mul (analyticAt_const.add ((hδ.mul hq).div hu hw.1.2.ne'))).mul
      (analyticAt_snd.comp analyticAt_snd)).add (hg.div hu hw.1.2.ne'))

theorem additiveAFiniteField_original_derivative (x : Space a) (hx : x ∈ K.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (K.solution x) (additiveAFiniteField C (x, t, K.solution x t)) t := by
  have hfield := C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  have heq : K.field (x, t, K.solution x t) = additiveAFiniteField C (x, t, K.solution x t) := by
    simpa only [additiveAFiniteField, additiveAFiniteArgument, additiveAFinitePhysical,
      additiveAFiniteEndpoint_original C x hx] using hfield
  exact heq ▸ K.solution_derivative x hx t ht

end Hilbert16.RawPackets
