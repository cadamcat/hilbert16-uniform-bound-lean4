import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.Transport
import Hilbert16.OrdinaryPacketPackages.Affine.Core
/-! # A common ordinary affine change on a real packet -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  (c : Space n) (L : Space n ≃L[ℝ] Space n)

/-- Take the inverse images of all representative domains, keeping
the old lift at every input and the actual affine change of germs.
Source: `04-calculus.tex:95–109,185–241`, `05-elimination.tex:710–722`. -/
theorem Move.affine_pull (X : RealPacketField Tag F n b) :
    Stage.Pull (Move.affine b c L).ordinary ((Move.affine b c L).input k)
      ((Move.affine b c L).complexInput k) X (affineCore b c L X.core) := by
  have localEq := fun g : LiftedFunction Tag (n+k) =>
    Stage.localPullback_smooth (n := n) (l := n) (k := k) (complexAffinePacketInput k b c L)
      (complexAffinePacketInput_smooth b c L) g
  refine ⟨rfl,fun _ => Iff.rfl,fun x hx => Stage.scalar_scale X (affinePacketInput k b c L x) hx,
    rfl,localEq _,fun _ _ => localEq _,fun _ _ _ => localEq _,fun _ => localEq _,
    fun _ _ _ => localEq _,?_,?_,rfl,fun _ => HEq.rfl⟩
  · exact Stage.ordinaryGerms_pullback _ (affineOrdinaryMap_analytic b c L c)
      (affineOrdinaryMap_base b c L) (affineTree_coeff (c := c) (L := L) X.core.tree)
  · intro i
    exact Stage.ordinaryGerms_pullback _ (affineOrdinaryMap_analytic b c L c)
      (affineOrdinaryMap_base b c L)
      (affineTree_coeff (c := c) (L := L) (X.core.backgroundAtlas i).tree)

#print axioms Move.affine_pull

end Hilbert16.CleanRoom
