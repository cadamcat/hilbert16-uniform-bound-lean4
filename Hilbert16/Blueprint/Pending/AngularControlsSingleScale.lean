import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Common angular controls under family transport -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {n n' : ℕ} {b : Space n} {b' : Space n'}
  {R : PacketRequest m n k b} {R' : PacketRequest m n' k b'} {ι : Type}

/-- One-scale families need only their explicit common exponent bound.
Every j : Fin 1 has j.val = 0, so the positive-entering-band floor is vacuous.
Choose startFloor zero and retain the supplied common power.
Source: 02-flags.tex:793–805,824–834; 04-calculus.tex:46–70. -/
theorem angularControls_singleScale {n : ℕ} {b : Space n}
    {R : PacketRequest 1 n 1 b} {ι : Type}
    (tests : ι → PacketTest singleFreeSignature n b R)
    (power : ℕ) (power_bound : ∀ i, (tests i).geometry.polylogPower ≤ power)
    (buffer : ℕ) (buffer_bound : ∀ i, (tests i).geometry.bufferPower ≤ buffer) :
    Nonempty (PacketFamilyAngularControls tests) := by
  refine ⟨{ startFloor := 0
            start_floor := ?_
            polylogBound := power
            polylog_bound := power_bound
            bufferBound := buffer
            buffer_bound := buffer_bound }⟩
  intro i sign j hj
  have hlt := j.isLt
  omega

end Hilbert16.Blueprint
