import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SharedPowers
import Hilbert16.CleanRoom.SharedSelection
import Hilbert16.CleanRoom.StructuralList
/-! # Common power domains for the Taylor construction

The power exponents for the independent source balls and
trial tubes are chosen before the family member and its
requested precision. Each lifted history realizes the same
ordinary germs and carries the comparisons of its own
finite calculation through the final correction.
Source: `05-elimination.tex:403–435,437–493,495–588`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

open LiftRequest in
theorem Packages.FormulaPacketClosure.elimination_common_domain (origin : RootCertificate P A)
    (calculus : Packages.FormulaPacketClosure origin.prepared) :
    Packages.EliminationCommonDomain origin := by
  unfold Packages.EliminationCommonDomain
  dsimp only
  intro X I Y J e r order D C L R fixed thick mode width place old
  obtain ⟨profile, each⟩ := shared_selection (R := R) (order := order) (fixed := fixed)
    calculus thick mode width (fun a => (place a).1) old
  exact ⟨profile, fun _ => (R 0).commonRadius fixed, fun _ => (R 0).commonRadius fixed, 0, each⟩

#print axioms Packages.FormulaPacketClosure.elimination_common_domain

end Hilbert16.CleanRoom
