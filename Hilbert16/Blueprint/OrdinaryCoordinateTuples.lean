import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.OrdinaryInputSources.OrdinaryCoordinateSourceConstruction
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftAnchorCopies
import Hilbert16.Blueprint.RealLiftDifferentiatedCopies
import Hilbert16.Blueprint.RealLiftFields
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.Blueprint.RealLiftFormulaCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSupportedSources
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Common tuples containing actual ordinary coordinate packets -/

noncomputable section

namespace Hilbert16.Blueprint

open Elimination

theorem samePacketFlag_identity {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) : SamePacketFlag P P :=
  ⟨Set.Subset.rfl, rfl, Set.Subset.rfl, rfl, rfl, rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Global lift equality is an explicit input; a flag identity only on
the real domain is not extended to unrelated points. -/
def packetTupleOfRealFields {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (Q : Fin s → RealPacketField Tag F n b)
    (flag : ∀ i, SamePacketFlag P (Q i))
    (lift : ∀ i, (Q i).core.realLift = P.core.realLift) : PacketTuple P.core s where
  core := fun i => (Q i).core
  data := fun i => (Q i).data
  path_supply := fun i => (Q i).path_supply
  backgroundAtlas := fun i => (flag i).background_atlas
  background := fun i => (flag i).background
  logarithm := fun i => (flag i).logarithm
  lift := lift
  free_domain := fun i => (flag i).free_eq

/-- The tuple constructor is inhabited at positive arity over an actual
packet, retaining its full original source data. -/
theorem packet_tuple_real_fields_nonvacuity {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) :
    ∃ T : PacketTuple P.core 2, ∀ i, T.core i = P.core :=
  ⟨packetTupleOfRealFields P (fun _ => P) (fun _ => samePacketFlag_identity P)
    (fun _ => rfl), fun _ => rfl⟩

#print axioms packetTupleOfRealFields
#print axioms packet_tuple_real_fields_nonvacuity
end Hilbert16.Blueprint
