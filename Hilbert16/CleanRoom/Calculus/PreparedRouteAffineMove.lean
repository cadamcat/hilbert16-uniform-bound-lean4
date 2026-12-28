import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePullGeometry
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Transport
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Core
/-! # The prepared move on selected affine cores -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Move

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryPacketPackages Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b c : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {later : PacketRequest m n k c → PacketRequest m n k c → Prop}

private theorem affine_compatible (L : Space n ≃L[ℝ] Space n)
    (compatible : Compatible (Y 0).core (fun i => (Y i).core))
    (domains : ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain) :
    Compatible (affineCore b c L (Y 0).core) (fun i => affineCore b c L (Y i).core) := by
  intro i
  have dom : (affineCore b c L (Y i).core).realDomain = (affineCore b c L (Y 0).core).realDomain :=
    congrArg (fun U : Set (Space (n + k)) => affinePacketInput k b c L ⁻¹' U) (domains i)
  refine ⟨?_, ?_, ?_, ?_, dom.subset, fun R => ⟨R, R.refines_refl, ?_⟩⟩
  · funext l
    exact congrArg (affineAtlas b c L) (congrFun (compatible i).backgroundAtlas l)
  · funext sign j l
    exact congrArg (affinePull b c L) (congrFun (congrFun (congrFun (compatible i).background sign) j) l)
  · funext sign j l
    exact congrArg (affinePull b c L) (congrFun (congrFun (congrFun (compatible i).logarithm sign) j) l)
  · exact congrArg (fun lift => lift ∘ affinePacketInput k b c L) (compatible i).lift
  · intro targets
    exact Eventually.of_forall fun a => dom.symm.subset (targets.point_admissible a)

/-- The selected affine cores and their reserved record give the move
on the original anchors carried by the inverse affine map.
Source: `04-calculus.tex:95–127,223–241,1121–1133`; `05-elimination.tex:710–722`. -/
def PreparedMove.affine_of_record (L : Space n ≃L[ℝ] Space n)
    (compatible : Compatible (Y 0).core (fun i => (Y i).core))
    (domains : ∀ i, (Y i).core.realDomain = (Y 0).core.realDomain)
    (record : PreparedRecorded later (affineCore b c L (Y 0).core)
      (fun i => affineCore b c L (Y i).core)) :
    PreparedMove later (.affine b c L) Y B where
  cores := fun i => affineCore b c L (Y i).core
  prepared := record
  compatible := affine_compatible L compatible domains
  domains i := congrArg (fun U : Set (Space (n + k)) => affinePacketInput k b c L ⁻¹' U) (domains i)
  pulled i := Move.affine_pull c L (Y i)
  clock := id
  strict := strictMono_id
  along := ⟨pushRegime b c L B, rfl⟩

#print axioms PreparedMove.affine_of_record

end Hilbert16.CleanRoom.Move
