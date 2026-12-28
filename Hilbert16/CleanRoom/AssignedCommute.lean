import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EqualNew
import Hilbert16.CleanRoom.EstimateEquality
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PairedCommute
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredReverse
/-! # The assigned values through a commuting change

A change with no new center slot preserves the assignment.
The retained readings are exact on the smaller rooms of
the new positions, even for the ordinary variations.
Source: `05-elimination.tex:264–281,319–332,425–435,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r budget pw B depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U W U' W' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time time' slot : ℕ → ℕ} {h : I.Earlier W} {old : J.Earlier U} {after : U'.Earlier D}
  {dim : I.k = W.k} {dim' : I.k = W'.k}
  {p : CommonInputs U W R.mode.fresh} {q : CommonInputs U' W' R.mode.fresh}
  {proj : CommonInputs J I 1}

set_option maxHeartbeats 1600000 in
theorem assignedAt.commute (calculus : Packages.FormulaPacketClosure source)
    (hU : U.Earlier U') (hW : W.Earlier W')
    (prev : R.assignedAt h dim old (hU.trans after) p proj time slot pw B budget depth)
    (size : U'.d = U.d) (same : W'.d = W.d) (fixed : hW.fixedFree) (kept : W.AnchorsKept W' hW)
    (commute : ∀ z, p.project (W.inputAt W' hW z) = U.inputAt U' hU (q.project z))
    (equation : R.openingEquation (h.trans hW) time')
    (row : R.comparedAt (h.trans hW) dim' (old.trans hU) after q proj time'
      R.ambientReferenceTransverse pw budget (Fin.elim0 : Fin 0 → Space U'.m)) :
    R.assignedAt (h.trans hW) dim' (old.trans hU) after q proj time' slot pw B budget depth := by
  have test := row.test_inputs prev.power
  refine ⟨prev.power, prev.reserve, prev.mono, row, prev.inside.extend kept row,
    equation, prev.stored.extend hW, prev.inverse.extend hW, prev.ordinary.commute calculus prev.equation fixed commute test,
    prev.generated.no_store h hW same, prev.assigned.1, ?_⟩
  intro i later
  let l := Fin.cast (congrArg Nat.succ size) i
  obtain ⟨j, assign, pair⟩ := prev.assigned.2 l later
  let j' := Fin.castLE (Nat.succ_le_succ hW.d_le) j
  refine ⟨j', assign, ?_⟩
  intro o a fit
  have cmp := pair.commute calculus prev.equation fixed kept commute test o a fit
  have oldEq : EqOn ((U.slots l).value ∘ U.inputAt U' hU) (U'.slots i).value
      U'.field.core.realDomain := fun z hz => (hU.slot l i rfl z hz).symm
  have newEq : EqOn ((W.slots j).value ∘ W.inputAt W' hW) (W'.slots j').value
      W'.field.core.realDomain := fun z hz => (hW.slot j j' rfl z hz).symm
  exact (cmp.congr_old calculus equation test oldEq).congr_new calculus equation test newEq

#print axioms assignedAt.commute

end Hilbert16.CleanRoom.LiftRequest
