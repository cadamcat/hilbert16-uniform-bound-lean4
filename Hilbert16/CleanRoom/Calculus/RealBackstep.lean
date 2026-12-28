import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealTestPath
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # The real path at the prescribed backstep -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The actual real reference path is analytic wherever the real input
meets both original complex domains. Source: `04-calculus.tex:695–712,795–819`. -/
theorem realTestPath_analyticAt_of_domains {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) {v : ℝ}
    (ordinary : (v : ℂ) ∈ T.ordinary.domain) (free : (v : ℂ) ∈ T.path.domain) :
    AnalyticAt ℝ (packetRealSourcePath T) v := by
  have complex := Hilbert16.PacketCalculus.PacketTest.input_analyticAt T ordinary free
  have input : AnalyticAt ℝ (fun t : ℝ => T.input (t : ℂ)) v :=
    complex.restrictScalars.comp (Complex.ofRealCLM.analyticAt _)
  have realPart : AnalyticAt ℝ (fun t : ℝ => fun j => (T.input (t : ℂ) j).re) v :=
    analyticAt_pi_iff.mpr fun j => (Complex.reCLM.analyticAt _).comp (analyticAt_pi_iff.mp input j)
  apply realPart.congr
  have nearby := Complex.ofRealCLM.continuous.continuousAt.eventually
    (T.ordinary.domain_open.mem_nhds ordinary)
  filter_upwards [nearby] with t ht
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · have read := congrFun (T.ordinary.real_agreement t ht) l
    simp only [packetRealSourcePath, PacketTest.input, Fin.append_left, read, Complex.ofReal_re]
  · simp only [packetRealSourcePath, PacketTest.input, Fin.append_right]

/-- Past the prescribed cut the first band contains the real slice
in both the ordinary and free domains.
Source: `04-calculus.tex:40–77,795–819`. -/
theorem realTestPath_analyticAt_backstep {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (band : Fin m) (first : band.val = 0) {v : ℝ}
    (start : T.workingAnchor - R.backstep < v) : AnalyticAt ℝ (packetRealSourcePath T) v := by
  have bandStart := (T.geometry.common_start true band).trans_lt (T.geometry_backstep.trans_lt start)
  have room := T.geometry.root_ray band first true v bandStart
  have ordinary := (T.room_ordinary_range room).1
  have common : T.geometry.commonStart < v := (T.geometry.common_start true band) ▸ bandStart
  exact realTestPath_analyticAt_of_domains T ordinary (T.path.ray v (T.geometry.path_start.trans_lt common))

#print axioms realTestPath_analyticAt_of_domains
#print axioms realTestPath_analyticAt_backstep

end Hilbert16.CleanRoom
