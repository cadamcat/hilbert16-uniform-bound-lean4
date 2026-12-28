import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontComparison
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OrdinaryTuple
import Hilbert16.CleanRoom.PairedEquationGerms
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampledReadings
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrialBlock
/-! # Limiting equations from the assigned stores

The comparison budget before solving a block includes positive
accuracy even when only a bounded estimate was requested.
Use that comparison for the limiting equation on the full
ordinary neighborhood.
Source: `05-elimination.tex:319–328,474–493,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw B budget q accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {time : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {ι : Fin (U.d + 1) → Fin (E.d + 1)}

theorem pairedEquation.of_paired (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (clock : StrictMono time)
    (test : R.testInputs h dim p pw)
    (slots : ∀ i, R.pairedValues h dim p pw B budget (U.slots i).value (E.slots (ι i)).value)
    (idx : Fin q → Fin (U.d + 1)) (enough : accuracy + 1 ≤ budget) (two : 2 ≤ budget) :
    R.pairedEquation U E accuracy idx (ι ∘ idx) := by
  refine ⟨ordinaryEquation.of_paired calculus equation test slots idx enough, ?_⟩
  intro thick
  have cmp : R.OrdinaryComparison p 1 (U.equations idx rfl) (E.equations (ι ∘ idx) rfl) :=
    bothEstimates.tuple (order := 0) (B := B) (loss := fun _ => 0) calculus equation test
      (fun i => slots (idx i) 0 (1 + 1) (by omega))
  exact ⟨rfl, rfl, cmp.equations_front calculus test le_rfl equation thick clock.tendsto_atTop⟩

#print axioms pairedEquation.of_paired

end Hilbert16.CleanRoom.LiftRequest
