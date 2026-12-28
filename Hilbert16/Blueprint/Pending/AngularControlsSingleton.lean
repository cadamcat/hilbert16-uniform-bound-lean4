import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Common angular controls of a singleton test -/

noncomputable section

namespace Hilbert16.Blueprint

/-- The floor is the fixed anchor minus the fixed common start; the common
power is the fixed geometry's actual power. Rewrite common_start in each band.
Source: 02-flags.tex:793–805,824–834; 04-calculus.tex:46–70. -/
theorem angularControls_singleton {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (test : PacketTest F n b R) :
    Nonempty (PacketFamilyAngularControls (fun _ : Unit => test)) := by
  refine ⟨{ startFloor := test.path.anchor - test.geometry.commonStart
            start_floor := ?_
            polylogBound := test.geometry.polylogPower
            polylog_bound := ?_
            bufferBound := test.geometry.bufferPower
            buffer_bound := ?_ }⟩
  · intro i sign j hj
    rw [test.geometry.common_start sign j]
    linarith
  · intro i
    exact le_rfl
  · intro i
    exact le_rfl

end Hilbert16.Blueprint
