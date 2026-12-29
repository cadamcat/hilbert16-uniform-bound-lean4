import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
/-! # The families which a chart carries

The planned responses of packet data are asked on the families which the chart of the data carries: tuned free
paths, side powers at most a bound, the real backgrounds of the chart along the worked rays inside its real room,
and the Taylor controls of the request. Data over a chart have the real room and the real backgrounds of the chart and
the side power as their bound; they carry every family which the chart carries, and the servings of the chart at that
power are carried.
Source: `02-flags.tex:305–336,597–617,659–697`; `04-calculus.tex:36–77,223–241,663–694`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The families which a chart carries at a side power: tuned free paths, side powers at most the power, the real
backgrounds of the chart along the worked rays inside its real room, and the Taylor controls of the request.
Source: `02-flags.tex:305–336,659–697`; `04-calculus.tex:46–77,663–694,795–811`. -/
abbrev ChartCarries (chart : PacketCore Tag' F n b) (power : ℝ) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) : Prop :=
  CarriedFamily chart.realDomain chart.realBackgroundFunction power A

/-- Packet data whose chart has the real room and the real backgrounds of a given chart, with a given bound of the
side powers. Source: `02-flags.tex:597–617,659–697`; `04-calculus.tex:36–57,223–241`. -/
def CarriedOn {K : PacketCore Tag F n b} (D : PacketData K) (chart : PacketCore Tag' F n b) (power : ℝ) : Prop :=
  D.carrier.room = chart.realDomain ∧ D.carrier.background = chart.realBackgroundFunction ∧
    D.carrier.sidePower = power

/-- Data over a chart carry every family which the chart carries at their power. -/
theorem CarriedOn.carries {K : PacketCore Tag F n b} {D : PacketData K} {chart : PacketCore Tag' F n b} {power : ℝ}
    (h : CarriedOn D chart power) {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    (carried : ChartCarries chart power A) : D.carrier.Carries A := by
  obtain ⟨room, background, side⟩ := h
  show CarriedFamily D.carrier.room D.carrier.background D.carrier.sidePower A
  rw [room, background, side]
  exact carried

end Hilbert16.CleanRoom
