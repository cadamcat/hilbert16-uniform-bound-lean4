import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Tools.CorrectedCenterProfile
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
import Hilbert16.CleanRoom.WidthScale
/-! # Inverse record precision at the corrected lower width

The fixed enlargement of the lower inverse powers also preserves
arbitrary inverse-record accuracy. Request twice the desired
precision at the original realized width and use the bounded
logarithmic comparison at the actual corrected reference. Source:
`05-elimination.tex:636–685,891–909,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {w : StageWidth J} {order precision : ℕ} {profile : Powers}

/-- The measured precision on the original lower image ball is
available on the corrected-width image ball with fixed doubled
conditioning powers. -/
theorem lower_inverse_accuracy_at_width (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular J)
    (error : ∀ᶠ i in atTop, |Real.log (R.referenceWidth i) -
      Real.log (C.hitScale (w.current J ∘ J.anchors.point) i)| ≤ 1)
    (bounds : L.Bounds (C.hitScale (w.current J ∘ J.anchors.point)) order profile (some (2*precision))) :
    L.Bounds R.referenceWidth order (profile.weakenWidth 2) (some precision) := by
  let ρ := C.hitScale (w.current J ∘ J.anchors.point)
  have pos := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually reg.vanishes.1
  have lim := reg.vanishes.2.comp (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  obtain ⟨refPos,refLim⟩ := R.selected_width_limits calculus
  have left := square_le_of_log_error (pos.and refPos) refLim error
  have right := square_le_of_log_error (refPos.and pos) lim (error.mono fun _ h => by rwa [abs_sub_comm])
  refine bounds.weakenWidthWithAccuracy (N := 2) ?_ ?_
  · filter_upwards [refPos,refLim.eventually (gt_mem_nhds zero_lt_one),pos,left] with a hp hu hρ hc
    exact ⟨hp,hu.le,hρ,hc⟩
  · filter_upwards [right,refPos] with a hr hp q hq
    have eq := Option.some.inj hq
    subst q
    refine ⟨2*precision,rfl,?_⟩
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hr _

#print axioms lower_inverse_accuracy_at_width

end Hilbert16.CleanRoom.LiftRequest
