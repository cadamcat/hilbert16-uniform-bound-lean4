import Hilbert16.CleanRoom.AffinePullGeometry
import Hilbert16.CleanRoom.Calculus.PreparedRouteMove
/-! # The prepared move on selected affine cores -/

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

end Hilbert16.CleanRoom.Move
