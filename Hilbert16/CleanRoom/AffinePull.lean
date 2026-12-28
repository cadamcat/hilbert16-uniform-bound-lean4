import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePullGeometry
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawAffineOpen
import Hilbert16.CleanRoom.Transport
import Hilbert16.OrdinaryPacketPackages.Affine.Core
/-! # A common ordinary affine change on the full raw list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  (c : Space n) (L : Space n ≃L[ℝ] Space n)

variable {T : Type} {M K l : ℕ} {G : FlagSignature M K} {y : Space l}
  {P : RealPacketField T G l y} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (H : RawStack source Y B)

include H in
theorem RawStack.affine_of_joint (affine : JointGrowth.AffineJointLaw) (record : JointGrowth.AffineListedLaw) :
    (Move.affine b c L).RawPull Y := by
  have domain (i) : (affineCore b c L (Y i).core).realDomain =
      (affineCore b c L (Y 0).core).realDomain :=
    congrArg (fun D => affinePacketInput k b c L ⁻¹' D) (H.ready.2.2.2 i)
  refine ⟨fun i => affineCore b c L (Y i).core,?_,domain,
    (affineTree_positive_iff (c := c) (L := L) _).mp H.ready.2.1,
    JointGrowth.affineRecorded_of_joint affine record L H.ready.1, fun i => Move.affine_pull c L (Y i)⟩
  intro i
  have compat := H.ready.2.2.1 i
  refine ⟨?_,?_,?_,?_,(domain i).subset,
    fun R => ⟨R,R.refines_refl,fun X => Eventually.of_forall fun j => ?_⟩⟩
  · exact congrArg (fun g => fun j => affineAtlas b c L (g j)) compat.backgroundAtlas
  · exact congrArg (fun g => fun s j l => affinePull b c L (g s j l)) compat.background
  · exact congrArg (fun g => fun s j l => affinePull b c L (g s j l)) compat.logarithm
  · exact congrArg (fun g => g ∘ affinePacketInput k b c L) compat.lift
  · exact (domain i).symm ▸ X.point_admissible j

#print axioms RawStack.affine_of_joint

end Hilbert16.CleanRoom
