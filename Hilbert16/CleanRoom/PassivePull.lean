import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.OrdinaryPull
/-! # Adjoining passive ordinary inputs to a retained raw list -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k d q : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  (r : Space q) (u : ℕ → Space q) (conv : Tendsto u atTop (𝓝 r))

/-- The extension is passive on the entire old list. Every
independent derivative of the old entries uses the original
projection before the next operation.
Source: `04-calculus.tex:95–109,1068–1105,1121–1133`. -/
theorem Move.passive_pull (X : RealPacketField Tag F n b) (law : ComplexDatumLaw X.core) :
    Stage.Pull (Move.passive b r u conv).ordinary ((Move.passive b r u conv).input k)
      ((Move.passive b r u conv).complexInput k) X (passiveCore (prepare X law) q r) := by
  have localEq := fun g : LiftedFunction Tag (n+k) =>
    Stage.localPullback_linear (n := n) (l := n+q) (k := k) (passiveInputProjection n q k) g
  refine ⟨rfl,fun _ => Iff.rfl,
    fun x hx => Stage.scalar_scale X (passiveInputProjection n q k x) hx,
    rfl,localEq _,fun _ _ => localEq _,fun _ _ _ => localEq _,fun _ => localEq _,
    fun _ _ _ => localEq _,?_,?_,rfl,fun _ => HEq.rfl⟩
  · exact Stage.ordinaryGerms_pullback _ ((passiveOrdinaryProjection (𝕜 := ℝ) n q).analyticAt _)
      (passiveOrdinaryProjection_point b r) (passiveTree_coeff r X.core.tree)
  · intro i
    exact Stage.ordinaryGerms_pullback _ ((passiveOrdinaryProjection (𝕜 := ℝ) n q).analyticAt _)
      (passiveOrdinaryProjection_point b r) (passiveTree_coeff r (X.core.backgroundAtlas i).tree)

variable {T : Type} {M K l : ℕ} {G : FlagSignature M K} {y : Space l}
  {P : RealPacketField T G l y} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (H : RawStack source Y B)

end Hilbert16.CleanRoom
