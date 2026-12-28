import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealTestPath
/-! # The initial complex input of the real reference test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- The selected complex input agrees with the real reference on the
actual admitted real slice. Source: `04-calculus.tex:695–712,795–819,856–869`. -/
theorem realPathInput_eq_of_domains {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {O : PacketRequest m n k b} (T : PacketTest F n b O) {u : ℝ}
    (admitted : (u : ℂ) ∈ T.ordinary.domain) (path : T.path.start < u) :
    T.input (u : ℂ) = fun j => (packetRealSourcePath T u j : ℂ) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · have known := congrFun (T.ordinary.real_agreement u admitted) l
    simpa only [packetRealSourcePath, PacketTest.input, Fin.append_left] using known
  · simp only [packetRealSourcePath, PacketTest.input, Fin.append_right]
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      rw [Complex.exp_im, T.path.freeLog_real u path l]
      simp

/-- The forward real ray is in the admitted real slice.
Source: `04-calculus.tex:695–712,795–819,856–869`. -/
theorem realPathInput_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {O : PacketRequest m n k b} (T : PacketTest F n b O) {u : ℝ} (after : T.workingAnchor < u) :
    T.input (u : ℂ) = fun j => (packetRealSourcePath T u j : ℂ) := by
  have ordinary : T.ordinary.start < u := (T.backstep_room.trans
    (sub_le_self _ O.backstep_nonnegative)).trans_lt after
  have path : T.path.start < u := (T.path_backstep.trans
    (sub_le_self _ O.backstep_nonnegative)).trans_lt after
  exact realPathInput_eq_of_domains T (T.ordinary.forward_domain _
    (by simpa only [Complex.ofReal_re] using ordinary)
    (by simpa only [Complex.ofReal_im, abs_zero] using T.ordinary.halfWidth_positive)) path

#print axioms realPathInput_eq_of_domains
#print axioms realPathInput_eq

end Hilbert16.CleanRoom
