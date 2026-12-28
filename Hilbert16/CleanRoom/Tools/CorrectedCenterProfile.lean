import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.HitWidthProfileTransfer
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.ThicknessReferenceCalibration
import Hilbert16.CleanRoom.WidthScale
/-! # The common center controls at the corrected logarithmic width

The lower family first fixes its powers at the prescribed realized
width. A bounded logarithmic error at the actual corrected hits
allows two times those powers at the width read by the lift. The
same profile then serves all lower members and higher accuracies.
Source: `05-elimination.tex:636–685,891–909,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

/-- A bounded additive logarithmic error between positive vanishing
widths suffices for the fixed power comparison. -/
theorem square_le_of_log_error {ρ η : ℕ → ℝ}
    (positive : ∀ᶠ i in atTop, 0 < ρ i ∧ 0 < η i) (lim : Tendsto η atTop (𝓝 0))
    (error : ∀ᶠ i in atTop, |Real.log (η i) - Real.log (ρ i)| ≤ 1) :
    ∀ᶠ i in atTop, η i ^ 2 ≤ ρ i := by
  filter_upwards [positive,error,lim.eventually (gt_mem_nhds (Real.exp_pos (-1)))] with i pos err small
  have logSmall : Real.log (η i) < -1 := (Real.log_lt_iff_lt_exp pos.2).mpr small
  have logCmp : 2 * Real.log (η i) ≤ Real.log (ρ i) := by linarith [(abs_le.mp err).2]
  have expCmp := Real.exp_le_exp.mpr logCmp
  have logEq : Real.log (η i ^ 2) = 2*Real.log (η i) := by norm_num [Real.log_pow]
  rw [← logEq,Real.exp_log (pow_pos pos.2 _),Real.exp_log pos.1] at expCmp
  exact expCmp

/-- The selected corrected hit width is comparable to the fixed
lower width after the requested reference accuracy. Use the same
weakened profile for every member, on the lift's actual index set. -/
theorem controlled_at_corrected_width (R : LiftRequest X I L)
    (calculus : Packages.FormulaPacketClosure source) (u : StageWidth J) (reg : u.Regular J)
    {profile : PrefixData J} {order : ℕ}
    (controlled : L.Controlled profile (u.current J ∘ J.anchors.point) order none)
    (error : ∀ᶠ i in atTop, |Real.log (R.referenceWidth i) -
      Real.log (C.hitScale (u.current J ∘ J.anchors.point) i)| ≤ 1) :
    L.Controlled (profile.weakenWidth 2) R.centerClockWidth order none := by
  let ρ := C.hitScale (u.current J ∘ J.anchors.point)
  have pos := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually reg.vanishes.1
  have lim : Tendsto ρ atTop (𝓝 0) := reg.vanishes.2.comp (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  obtain ⟨refPos,refLim⟩ := R.selected_width_limits calculus
  have cmp := square_le_of_log_error (pos.and refPos) refLim error
  apply controlled.weakenWidth_at_hits
  filter_upwards [pos,refPos,lim.eventually (gt_mem_nhds zero_lt_one),
    refLim.eventually (gt_mem_nhds zero_lt_one),cmp] with i hp hq hs ht bound
  have same : C.hitScale R.centerClockWidth i = R.referenceWidth i := R.centerClockWidth_at i
  rw [same]
  exact ⟨hq,ht.le,hp,hs.le,bound⟩

#print axioms square_le_of_log_error
#print axioms controlled_at_corrected_width

end Hilbert16.CleanRoom.LiftRequest
