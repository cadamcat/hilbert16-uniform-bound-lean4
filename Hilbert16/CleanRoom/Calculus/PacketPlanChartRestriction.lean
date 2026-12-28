import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
/-! # Admission of a scalar on the ordinary part of a frame -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out chart : PacketCore Tag F n b} {power : ℝ} {D : PacketData Out}

/-- The selected datum on a frame admits each chart family at its working
plan when that plan's ordinary room lies inside the context. The datum's
carrier can restrict the ordinary room of the original chart.
Source: `02-flags.tex:597–617,659–697`; `04-calculus.tex:42–77,223–241,795–869`. -/
theorem CarriedOnPlans.of_frame (carrier : FamilyCarrier C) (frame : JointGrowth.SameFrame C Out)
    (selected : D.carrier = carrier.onFrame frame)
    (room : carrier.room = chart.realDomain)
    (background : carrier.background = chart.realBackgroundFunction)
    (power_le : power ≤ carrier.sidePower)
    (box : ∀ R (x : Space n), (fun j => (x j : ℂ)) ∈ (D.plan R).working.ordinary.larger →
      x ∈ C.ordinaryDomain) : CarriedOnPlans D chart power := by
  intro R ι A carried
  have over : carrier.Carries A := by
    show CarriedFamily carrier.room carrier.background carrier.sidePower A
    rw [room, background]
    exact ⟨carried.tuned, fun i => (carried.side_power i).trans power_le, carried.references, carried.taylor⟩
  rw [selected]
  exact (carrier.onFrame_carries frame A (box R)).2 over

#print axioms CarriedOnPlans.of_frame

end Hilbert16.CleanRoom
