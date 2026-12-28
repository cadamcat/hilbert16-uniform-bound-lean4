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
import Hilbert16.CleanRoom.Tools.CorrectedThicknessRecords
import Hilbert16.CleanRoom.Tools.MeasuredCenterWidth
import Hilbert16.CleanRoom.WidthScale
/-! # Record accuracy at the common corrected width

The lower family pays the selected precision with its fixed width.
The logarithmic comparison with the actual zero-section reading
allows a fixed factor of two in the requested power, preserving the
record accuracy required by the ambient lift.
Source: `05-elimination.tex:891–909,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {u : StageWidth J}

/-- The selected lower record accuracy can pay any prescribed
precision at the corrected zero-section width. -/
theorem lower_record_error_at_reference (calculus : Packages.FormulaPacketClosure source)
    (reg : u.Regular J) (precision : ℕ)
    (error : ∀ᶠ i in atTop, |Real.log (R.referenceWidth i) -
      Real.log (C.hitScale (u.current J ∘ J.anchors.point) i)| ≤ 1)
    (lower : L.RecordError (C.hitScale (u.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt D C.earlier a) (L.records j)) (2*precision)) :
    L.RecordError R.referenceWidth
      (fun a j => J.anchors.point (J.indexAt D C.earlier a) (L.records j)) precision := by
  let ρ := C.hitScale (u.current J ∘ J.anchors.point)
  have pos := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually reg.vanishes.1
  have lim : Tendsto ρ atTop (𝓝 0) := reg.vanishes.2.comp (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  obtain ⟨refPos,_⟩ := R.selected_width_limits calculus
  have compare := square_le_of_log_error (refPos.and pos) lim (error.mono fun _ h => by rwa [abs_sub_comm])
  obtain ⟨K,hK,bound⟩ := lower
  refine ⟨K,hK,?_⟩
  filter_upwards [compare,bound] with a hc hb
  change ‖L.record (D.anchors.point a) - _‖ ≤ K * ρ a ^ (2*precision) at hb
  rw [pow_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hc _) hK.le)

#print axioms lower_record_error_at_reference

end Hilbert16.CleanRoom.LiftRequest
