import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # The families which a chart carries

The planned responses of packet data are asked on the families which the chart of the data carries: tuned free
paths, side powers at most a bound, the real backgrounds of the chart along the worked rays inside its real room,
and the Taylor controls of the request. Data over a chart have the real room and the real backgrounds of the chart and
the side power as their bound; they carry every family which the chart carries, and the servings of the chart at that
power are carried.
Source: `02-flags.tex:305–336,597–617,659–697`; `04-calculus.tex:36–77,223–241,663–694`.
-/

set_option autoImplicit false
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

/-- A served member of a family over paths which follow the explicit rules down to their cut is carried by the chart
at the power of the service.
Source: `04-calculus.tex:46–77,663–694,795–855`. -/
theorem FrameServing.chartCarries {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A}
    (S : FrameServing C mark power W X)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R₁.backstep))
    (rising : ∀ i l, MonotoneOn ((A.test i).path.referenceLog (F.freeNode l)) (Set.Ioi (A.test i).path.start)) :
    ChartCarries C power S.actual :=
  ⟨fun i => S.explicitRules i (explicit i) (rising i), fun i => (S.side_power i).le, S.references, S.taylor⟩

#print axioms CarriedOn.carries
#print axioms FrameServing.chartCarries

end Hilbert16.CleanRoom
