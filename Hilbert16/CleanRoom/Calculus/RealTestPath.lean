import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealGraphMarks
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The real reference path of the original controlled test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- On the forward real ray, the actual real reference path is the real
part of the holomorphic independent input of the test.
Source: `04-calculus.tex:695–712,795–819`. -/
theorem realTestPath_analyticAt {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {O : PacketRequest m n k b} (T : PacketTest F n b O) {a u : ℝ}
    (anchor : T.workingAnchor ≤ a) (after : a < u) : AnalyticAt ℝ (packetRealSourcePath T) u := by
  have domain : MapsTo (fun u : ℝ => (u : ℂ)) (Ioi a) (T.ordinary.domain ∩ T.path.domain) := by
    intro v hv
    have ordinary : T.ordinary.start < v := (T.backstep_room.trans
      ((sub_le_self _ O.backstep_nonnegative).trans anchor)).trans_lt hv
    have path : T.path.start < v := (T.path_backstep.trans
      ((sub_le_self _ O.backstep_nonnegative).trans anchor)).trans_lt hv
    exact ⟨T.ordinary.forward_domain _ (by simpa only [Complex.ofReal_re] using ordinary)
      (by simpa only [Complex.ofReal_im, abs_zero] using T.ordinary.halfWidth_positive), T.path.ray v path⟩
  have complex := Hilbert16.PacketCalculus.PacketTest.input_analyticAt T (domain after).1 (domain after).2
  have input : AnalyticAt ℝ (fun v : ℝ => T.input (v : ℂ)) u :=
    complex.restrictScalars.comp (Complex.ofRealCLM.analyticAt _)
  have projected : AnalyticAt ℝ (fun v : ℝ => fun j => (T.input (v : ℂ) j).re) u :=
    analyticAt_pi_iff.mpr fun j => (Complex.reCLM.analyticAt _).comp (analyticAt_pi_iff.mp input j)
  apply projected.congr
  filter_upwards [Ioi_mem_nhds after] with v hv
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · have read := congrFun (T.ordinary.real_agreement v (domain hv).1) l
    simp only [packetRealSourcePath, PacketTest.input, Fin.append_left, read, Complex.ofReal_re]
  · simp only [packetRealSourcePath, PacketTest.input, Fin.append_right]

/-- The selected real reference path is continuous throughout the forward ray. -/
theorem realTestPath_continuousOn {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {O : PacketRequest m n k b} (T : PacketTest F n b O) {a : ℝ} (anchor : T.workingAnchor ≤ a) :
    ContinuousOn (packetRealSourcePath T) (Ioi a) := by
  intro u hu
  exact ((realTestPath_analyticAt T anchor hu).continuousAt).continuousWithinAt

#print axioms realTestPath_analyticAt
#print axioms realTestPath_continuousOn

end Hilbert16.CleanRoom
