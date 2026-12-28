import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterSum
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteStoredSlots
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
/-! # The named even sum and derivative slots at a prepared center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {ready : PreparedRawReady LaterWords Y}

/-- Storing the even sum and then the regular derivative leaves both
at their literal visible slots. Their real identities refer to the
normalized field on that same final product.
Source: `04-calculus.tex:197–241,623–652`; `05-elimination.tex:737–748`. -/
theorem stored_center_slots
    (i : Fin (d + 1)) (z : Fin n) (p l : ℕ)
    (center : (PreparedState.initial (A := B) ready).Reading
      (PacketFormula.value Y ((PacketFormula.base i).centerSum z p l (p - 1))))
    {middleReady : PreparedRawReady LaterWords center.stored}
    (derivative : (PreparedState.initial (A := center.storedMap.anchors) middleReady).Reading
      (PacketFormula.value center.stored ((PacketFormula.deriv z)^[p - 1] (.base i.castSucc)))) :
    let normalized := i.castSucc.castSucc
    let sumSlot := (Fin.last (d + 1)).castSucc
    let equation := Fin.last (d + 1 + 1)
    (∀ x ∈ (derivative.stored 0).core.realDomain,
      (derivative.stored sumSlot).value x =
        PacketFormula.value derivative.stored ((PacketFormula.base normalized).centerSum z p l (p - 1)) x) ∧
    ∀ x ∈ (derivative.stored 0).core.realDomain,
      (derivative.stored equation).value x =
        ambientJet (List.replicate (p - 1) (Fin.castAdd k z)) (derivative.stored normalized).value x := by
  intro normalized sumSlot equation
  constructor
  · intro x hx
    have old := derivative.storedMap.admissible x hx
    change x ∈ (center.stored 0).core.realDomain at old
    have sum := derivative.stored_old_value (Fin.last (d + 1)) hx
    have next := derivative.stored_old_even_sum i.castSucc z p l (p - 1) hx
    have previous := center.stored_old_even_sum i z p l (p - 1) old
    exact sum.trans ((center.stored_result_value old).trans (next.trans previous).symm)
  · intro x hx
    have result := derivative.stored_result_value hx
    have asJet :
        PacketFormula.value center.stored ((PacketFormula.deriv z)^[p - 1] (.base i.castSucc)) x =
          ambientJet (List.replicate (p - 1) (Fin.castAdd k z)) (center.stored i.castSucc).value x :=
      congrFun (eval_iterate_deriv (.base i.castSucc) z
        (fun e => (center.stored e).value) (center.stored 0).scale (p - 1)) x
    exact result.trans (asJet.trans (derivative.stored_old_jet i.castSucc _ hx).symm)

#print axioms stored_center_slots

end Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading
