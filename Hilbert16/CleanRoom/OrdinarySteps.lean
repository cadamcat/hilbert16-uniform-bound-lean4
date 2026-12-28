import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorFree
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The common ordinary arguments after exact changes

Selections, stored expressions and paired ordinary changes preserve
the old free values and commute with the retained projection. The
ordinary comparison therefore passes to the next position without
changing its accuracy.
Source: `05-elimination.tex:254–269,319–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W Z U W' U' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier W} {old : J.Earlier U} {p : CommonInputs U W R.mode.fresh} {proj : CommonInputs J I 1}

theorem Endpoint.Earlier.fixedFree.of_plain (step : W.Earlier W')
    (plain : ∀ i ∈ W'.instructions.drop W.instructions.length, i ≠ Instruction.adjust) :
    step.fixedFree := by
  obtain ⟨hk, ho⟩ := Endpoint.anchor_free_of step plain
  obtain ⟨_, flow⟩ := Endpoint.inputAt_free step
  intro i
  funext j
  have eq := (flow (W'.anchors.point i) (Fin.cast hk j)).trans (ho i (Fin.cast hk j)).symm
  simpa only [RealPacketField.freeInput, Fin.cast_cast, Fin.cast_eq_self] using eq

theorem Endpoint.Earlier.fixedFree.trans {step : W.Earlier W'} {tail : W'.Earlier Z}
    (prior : step.fixedFree) (next : tail.fixedFree) : (step.trans tail).fixedFree := by
  obtain ⟨hk, flow⟩ := Endpoint.inputAt_free step
  intro i
  rw [Endpoint.inputAt_trans step tail, Endpoint.indexAt_trans step tail,
    Function.comp_apply, Function.comp_apply, ← prior]
  funext j
  change W.inputAt W' step _ (Fin.natAdd W.n j) = W.inputAt W' step _ (Fin.natAdd W.n j)
  rw [step.read_free hk, step.read_free hk]
  exact congrFun (next i) _

namespace LiftRequest

theorem ordinaryInputs.extend (prior : R.ordinaryInputs h old p proj accuracy)
    (step : W.Earlier W') (other : U.Earlier U')
    (p' : CommonInputs U' W' R.mode.fresh) (fixed : step.fixedFree)
    (commute : ∀ x ∈ W'.field.core.realDomain,
      p.project (W.inputAt W' step x) = U.inputAt U' other (p'.project x)) :
    R.ordinaryInputs (h.trans step) (old.trans other) p' proj accuracy := by
  intro Z tail kept
  have bound := prior Z (step.trans tail) (fixed.trans kept)
  filter_upwards [bound] with i hi
  rw [Endpoint.inputAt_trans step tail, Function.comp_apply, commute _
    (tail.inside _ (Z.anchors.admissible i))] at hi
  rw [Endpoint.inputAt_trans old other, Function.comp_apply]
  exact hi

#print axioms ordinaryInputs.extend

end LiftRequest

#print axioms Endpoint.Earlier.fixedFree.of_plain
#print axioms Endpoint.Earlier.fixedFree.trans

end Hilbert16.CleanRoom
