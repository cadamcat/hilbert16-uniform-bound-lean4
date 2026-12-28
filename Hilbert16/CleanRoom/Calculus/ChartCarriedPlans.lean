import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
/-! # Admission at a datum’s working plans -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The datum admits the families carried by the chart at its own working
requests. The chart may extend beyond the datum's real room.
Source: `02-flags.tex:597–617,659–697`; `04-calculus.tex:36–57,223–241`. -/
def CarriedOnPlans {K : PacketCore Tag F n b} (D : PacketData K)
    (chart : PacketCore Tag' F n b) (power : ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b (D.plan R).working ι),
    ChartCarries chart power A → D.carrier.Carries A

/-- Whole-room agreement supplies admission at every working plan. -/
theorem CarriedOn.onPlans {K : PacketCore Tag F n b} {D : PacketData K}
    {chart : PacketCore Tag' F n b} {power : ℝ} (h : CarriedOn D chart power) : CarriedOnPlans D chart power :=
  fun _ _ _ carried => h.carries carried

end Hilbert16.CleanRoom
