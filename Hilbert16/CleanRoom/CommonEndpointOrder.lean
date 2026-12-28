import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
/-! # The common endpoint orders of a thickness family

All center records and exogenous inputs retain their indices,
with one ordinary coordinate inserted before the free block.
The old profile fixes the two lists at the last stage, and the
ambient retention fixes them at the start.
Source: `05-elimination.tex:84–98,233–249,403–418,649–673,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {B : Segment Y J Z} {N : Layout B e r}
  {V : Segment X I E} {M : Layout V e r}

def endpointOrders (R : LiftRequest X I L) (fixed : PrefixData J) (lifted : PrefixData I) :
    PrefixData I :=
  { lifted with
    recordOrder := fun a =>
      if a = 0 then [] else (fixed.recordOrder fixed.shape.length).map R.ambientSlot
    exogenousOrder := fun a =>
      if a = 0 then List.ofFn R.retention.extra
      else (fixed.exogenousOrder fixed.shape.length).map R.ambientSlot }

theorem liftSlots_list (R : LiftRequest X I L) (S : LiftRequest X I N)
    {t : ℕ} (slots : Fin t ↪ Fin (J.n + J.k)) :
    List.ofFn (S.liftSlots slots) = (List.ofFn slots).map R.ambientSlot := by
  rw [List.map_ofFn]
  rfl

theorem common_endpoint_orders (R : LiftRequest X I L) (S : LiftRequest X I N)
    {fixed : PrefixData J} {lifted : PrefixData I}
    {ρ : ℕ → ℝ} {order : ℕ} {accuracy : Option ℕ}
    (center : N.Controlled fixed ρ order accuracy)
    (placement : V.retention = R.retention) (pos : 0 < lifted.shape.length)
    (recs : M.records = S.liftSlots N.records) (extra : M.exogenous = S.liftSlots N.exogenous) :
    let profile := R.endpointOrders fixed lifted
    (profile.recordOrder 0 = [] ∧ profile.exogenousOrder 0 = List.ofFn V.retention.extra) ∧
      List.ofFn M.records = profile.recordOrder profile.shape.length ∧
      List.ofFn M.exogenous = profile.exogenousOrder profile.shape.length := by
  obtain ⟨_, _, records, exogenous, _⟩ := center
  dsimp only [endpointOrders]
  rw [recs, extra, R.liftSlots_list S, R.liftSlots_list S, records, exogenous, placement]
  simp [pos.ne']

#print axioms liftSlots_list
#print axioms common_endpoint_orders

end Hilbert16.CleanRoom.LiftRequest
