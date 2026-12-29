import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.RecordedCalculation
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedStore
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeChart
/-! # Reading a real derivative on the extended chart -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination Hilbert16.PacketCalculus Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.Route
open private derivative_of_member from Hilbert16.CleanRoom.Calculus.RecordedCalculation

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ} {S : ScheduledPreparedState Y B}

/-- The real differential is read at the independent derivative slot
of the chosen member. The earlier product and its sources are retained.
Source: `04-calculus.tex:95–109,191–241,356–402,623–652`. -/
theorem Sourced.derivative (sources : S.Sourced V order)
    (common : ∃ U, Hilbert16.CleanRoom.JointGrowth.CommonFrameRooms V U)
    (close : UsesPaidContinuations (S.fields 0).core) (operands : DerivativeRule.PreparedOperands (S.fields 0).core)
    (v : Space (n + k) → ℝ) (i : Fin (S.count + 1)) (j : Fin (n + k))
    (reads : EqOn (S.fields i).value v (S.fields 0).core.realDomain) :
    S.SourcedRead V order (fun x => fderiv ℝ v x (Pi.single j 1)) := by
  obtain ⟨input, ⟨H⟩⟩ := sources
  let Q := S.fields i
  let law := S.ready.1.complex i
  let x := input.index i
  have same : (input.members x).core = Q.core := input.member_eq i
  let datum : ComplexDatumLaw (input.members x).core := same ▸ law
  let out := derivativeAtom (input.members x) datum (j, false)
  have core : out.core = Calculation.derivative Q.core law j := by
    change (Calculation.derivativeConstruction (input.members x).core datum (j, false)).core = _
    exact derivative_of_member same datum law j
  have cut := packetRestriction_comp (S.ready.2.2.1 i)
    (Calculation.selectedDerivative Q.core law j).restriction
  have value : EqOn Q.value v Q.core.realDomain := fun _ hx => reads ((S.ready.2.2.2 i).subset hx)
  obtain ⟨formed⟩ := H.derivative close operands x datum (j, false)
  exact readAtSameProduct input common out formed (core.symm ▸ cut)
    (core.symm ▸ Calculation.derivative_real_identity law j value)

end Hilbert16.CleanRoom.PacketFormula.ScheduledPreparedState
