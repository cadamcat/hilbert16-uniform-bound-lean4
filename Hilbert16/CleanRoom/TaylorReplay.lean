import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllChanges
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FixedUnitPower
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedEstimates
import Hilbert16.CleanRoom.LiftedProfile
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # Taylor replay at current backgrounds

The center family is used one member at a time. At each replacement
compare the equations on independent inputs, including the trials of
a regular solve. The transverse threshold and the powers of the final
inverse are chosen before the requested accuracy.
Source: `05-elimination.tex:233–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

open LiftRequest in
theorem Packages.FormulaPacketClosure.elimination_lift (origin : RootCertificate P A)
    (calculus : Packages.FormulaPacketClosure origin.prepared) :
    Packages.EliminationLift origin := by
  unfold Packages.EliminationLift
  dsimp only
  intro order powers
  refine ⟨promotionThreshold powers order, ?_⟩
  intro X I Y J e r D C L R _ _ moderate a accuracy
  obtain ⟨B, done⟩ := assignedPrefix.complete calculus (moderate a) accuracy
    (liftBudget powers order accuracy)
  refine ⟨fun _ => liftRadius powers, fun _ => liftRadius powers,
    assignedPrefix.lifted calculus (moderate a) ?_ done le_rfl⟩
  intro δ member neg
  have paid := (R a).unit_moderate δ member neg
  have bound := ((R a).center_charge_of_start calculus paid).neg
  rwa [neg_neg] at bound

#print axioms Packages.FormulaPacketClosure.elimination_lift

end Hilbert16.CleanRoom
