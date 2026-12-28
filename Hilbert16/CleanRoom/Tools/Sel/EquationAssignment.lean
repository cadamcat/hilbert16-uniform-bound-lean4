import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationAssignment
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.PairedEquationGerms
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.FrontComparison
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.OrdinaryTuple
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SampledReadings
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrialBlock
/-! # Limiting equations from the assigned stores, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:319–328,474–493,660–668`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem pairedEquation.of_paired_sel (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (clock : StrictMono time)
    (test : R.testInputsSel fr h dim p pw)
    (slots : ∀ i, R.pairedValuesSel fr h dim p pw B budget (U.slots i).value (E.slots (ι i)).value)
    (idx : Fin q → Fin (U.d + 1)) (enough : accuracy + 1 ≤ budget) (two : 2 ≤ budget) :
    R.pairedEquation U E accuracy idx (ι ∘ idx) := by
  refine ⟨ordinaryEquation.of_paired_sel calculus equation test slots idx enough, ?_⟩
  intro thick
  have cmp : R.OrdinaryComparison p 1 (U.equations idx rfl) (E.equations (ι ∘ idx) rfl) :=
    bothEstimatesSel.tuple (order := 0) (B := B) (loss := fun _ => 0) calculus equation test
      (fun i => slots (idx i) 0 (1 + 1) (by omega))
  exact ⟨rfl, rfl, cmp.equations_front_sel calculus test le_rfl equation thick clock.tendsto_atTop⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.pairedEquation.of_paired_sel
