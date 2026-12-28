import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionPhysicalTies
/-! # The damped additive endpoint at finite clock limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAFiniteControl : Set (Space a) :=
  {x | 0 < (C.layout x).1 ∧ 0 < (C.layout x).2.1 ∧
    ((C.layout x).2.2.1, (C.layout x).2.1 / (C.layout x).1) ∈ boundedActionDomain}

def additiveAFiniteEndpoint (x : Space a) : ℝ :=
  (C.layout x).1 * boundedActionCoordinate
    ((C.layout x).2.2.1, (C.layout x).2.1 / (C.layout x).1)

theorem additiveAFiniteControl_open : IsOpen (additiveAFiniteControl C) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq : AnalyticAt ℝ (fun x => (C.layout x).1) x := analyticAt_fst.comp hl
  have hQ : AnalyticAt ℝ (fun x => (C.layout x).2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp hl)
  have hd : AnalyticAt ℝ (fun x => (C.layout x).2.2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hl))
  have hc := hd.prod (hQ.div hq hx.1.ne')
  exact ((hq.continuousAt.eventually (Ioi_mem_nhds hx.1)).and
    ((hQ.continuousAt.eventually (Ioi_mem_nhds hx.2.1)).and
      (hc.continuousAt.eventually (boundedActionDomain_open.mem_nhds hx.2.2))))

theorem additiveAFiniteEndpoint_analytic (x : Space a) (hx : x ∈ additiveAFiniteControl C) :
    AnalyticAt ℝ (additiveAFiniteEndpoint C) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq : AnalyticAt ℝ (fun x => (C.layout x).1) x := analyticAt_fst.comp hl
  have hQ : AnalyticAt ℝ (fun x => (C.layout x).2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp hl)
  have hd : AnalyticAt ℝ (fun x => (C.layout x).2.2.1) x :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp hl))
  exact hq.mul ((analyticOnNhd_boundedActionCoordinate _ hx.2.2).comp
    (f := fun y : Space a => ((C.layout y).2.2.1, (C.layout y).2.1 / (C.layout y).1))
    (hd.prod (hQ.div hq hx.1.ne')))

theorem additiveAFiniteControl_admitted (x : Space a) (hx : x ∈ K.domain) :
    x ∈ additiveAFiniteControl C := by
  have h := (C.admitted x).mp hx
  have hq0 : C.threshold < (C.layout x).1 := h.1
  have hQ0 : 4 * (C.layout x).1 < (C.layout x).2.1 := h.2.1
  have hq : 0 < (C.layout x).1 := by linarith [C.threshold_large]
  refine ⟨hq, by linarith, ?_, ?_⟩
  · exact h.2.2.1.trans ((C.amplitude_small.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
  · change 3 / 4 < (C.layout x).2.1 / (C.layout x).1
    apply (lt_div_iff₀ hq).mpr
    linarith

/-- The positive analytic inverse recovers the actual physical endpoint
on the full original independent domain. Source: 10-terminal.tex:333–347. -/
theorem additiveAFiniteEndpoint_original (x : Space a) (hx : x ∈ K.domain) :
    additiveAFiniteEndpoint C x = C.outerEndpoint x := by
  have hc := additiveAFiniteControl_admitted C x hx
  have he := C.endpoint x hx
  have hy : (1 / 2 : ℝ) < C.outerEndpoint x / (C.layout x).1 := by
    have hh : (1 : ℝ) < C.outerEndpoint x / (C.layout x).1 :=
      (lt_div_iff₀ hc.1).mpr (by simpa using he.1)
    linarith
  have hid : C.outerEndpoint x / (C.layout x).1 + (C.layout x).2.2.1 *
      Real.log (C.outerEndpoint x / (C.layout x).1) = (C.layout x).2.1 / (C.layout x).1 := by
    apply (eq_div_iff hc.1.ne').mpr
    have hh : action (C.layout x).1 (C.layout x).2.2.1 (C.outerEndpoint x) =
        (C.layout x).2.1 := he.2
    unfold action at hh
    field_simp [hc.1.ne']
    nlinarith only [hh]
  unfold additiveAFiniteEndpoint
  rw [boundedActionCoordinate_recovers _ _ hc.2.2 hy hid, mul_div_cancel₀ _ hc.1.ne']

theorem additiveAFiniteEndpoint_ge_inner (x : Space a) (hx : x ∈ additiveAFiniteControl C)
    (hQ : (C.layout x).1 ≤ (C.layout x).2.1) :
    (C.layout x).1 ≤ additiveAFiniteEndpoint C x := by
  have hh := boundedActionCoordinate_ge_one _ _ hx.2.2.1
    ((le_div_iff₀ hx.1).mpr (by simpa using hQ))
  simpa only [additiveAFiniteEndpoint, mul_one] using mul_le_mul_of_nonneg_left hh hx.1.le

end Hilbert16.RawPackets
