import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.PacketPlanChartRestriction
import Hilbert16.CleanRoom.Tools.JointLawCarriedReplies
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
/-! # Chart carriage at a prepared member's earlier room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out chart : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  (order : ℕ) (coherence : PacketCoherence Out order S.plan) {power : ℝ}

/-- The selected native ordinary room pays the member admission at its
working request, with the original context backgrounds and the chosen power.
Source: `02-flags.tex:597–617,659–697`; `04-calculus.tex:42–77,223–241,795–869`. -/
theorem carriedOnPlans_of_context
    (room : Ctx.carrier.room = chart.realDomain)
    (background : Ctx.carrier.background = chart.realBackgroundFunction)
    (below : power ≤ Ctx.carrier.sidePower) :
    CarriedOnPlans (S.datum regime prepare order coherence) chart power :=
  CarriedOnPlans.of_frame Ctx.carrier S.same rfl room background below
    (fun R x hx => Ctx.ordinary_room (S.native R) x hx)

/-- The longer admission has the same fitted ordinary room, and each
of its carried paths is available to the actual selected member.
Source: `04-calculus.tex:42–77,663–694,795–869`. -/
theorem carries_admission_of_context
    (room : Ctx.carrier.room = chart.realDomain)
    (background : Ctx.carrier.background = chart.realBackgroundFunction)
    (below : power ≤ Ctx.carrier.sidePower)
    (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b ((S.plan R).working.familyAdmission (S.reserve R) (S.reserve_nonnegative R)) ι)
    (held : ChartCarries chart power A) : (S.datum regime prepare order coherence).carrier.Carries A := by
  have over : Ctx.carrier.Carries A := by
    show CarriedFamily Ctx.carrier.room Ctx.carrier.background Ctx.carrier.sidePower A
    rw [room, background]
    exact ⟨held.tuned, fun i => (held.side_power i).trans below, held.references, held.taylor⟩
  change (Ctx.carrier.onFrame S.same).Carries A
  exact (Ctx.carrier.onFrame_carries S.same A (fun x hx => Ctx.ordinary_room (S.native R) x hx)).2 over

#print axioms carriedOnPlans_of_context
#print axioms carries_admission_of_context

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup
