import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Angular controls of anchor-relative rooms -/

noncomputable section

namespace Hilbert16.Blueprint

/-- The path anchor and room common start use the same prescribed anchor.
Choose startFloor floor; rewrite the two supplied equalities and common_start.
The remaining power field is the given family bound.
Source: 02-flags.tex:793–805,824–834; 04-calculus.tex:46–70. -/
theorem angularControls_anchorStarts {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (tests : ι → PacketTest F n b R)
    (anchor : ι → ℝ) (floor : ℝ)
    (path_anchor : ∀ i, (tests i).path.anchor = anchor i)
    (common_start : ∀ i, (tests i).geometry.commonStart = anchor i - floor)
    (power : ℕ) (power_bound : ∀ i, (tests i).geometry.polylogPower ≤ power)
    (buffer : ℕ) (buffer_bound : ∀ i, (tests i).geometry.bufferPower ≤ buffer) :
    Nonempty (PacketFamilyAngularControls tests) := by
  refine ⟨{
    startFloor := floor
    start_floor := ?_
    polylogBound := power
    polylog_bound := power_bound
    bufferBound := buffer
    buffer_bound := buffer_bound }⟩
  intro i sign j hj
  rw [(tests i).geometry.common_start sign j, common_start i, path_anchor i]

end Hilbert16.Blueprint
