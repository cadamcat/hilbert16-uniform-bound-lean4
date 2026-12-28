import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OrdinaryPacketPackages.Passive.Core
/-! # Adjoining passive ordinary inputs to a retained raw list -/

set_option autoImplicit false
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

/-- The passive pullback claim from separate laws on the returned cores. -/
def RawStack.PassiveOfLaws : Prop :=
  (∀ i, ComplexDatumLaw (passiveCore (prepare (Y i) (H.ready.1.complex i)) q r)) →
    (Move.passive b r u conv).RawPull Y

theorem RawStack.passive_of_listed
    (joint : JointGrowth.Recorded (passiveCore (prepare (Y 0) (H.ready.1.complex 0)) q r)
      (fun i => passiveCore (prepare (Y i) (H.ready.1.complex i)) q r)) :
    (Move.passive b r u conv).RawPull Y := by
  let Z := fun i => passiveCore (prepare (Y i) (H.ready.1.complex i)) q r
  have domain (i) : (Z i).realDomain = (Z 0).realDomain :=
    congrArg (fun D => passiveInputProjection (𝕜 := ℝ) n q k ⁻¹' D) (H.ready.2.2.2 i)
  refine ⟨Z,?_,domain,(passiveTree_positive_iff r _).mp H.ready.2.1,
    joint, fun i => Move.passive_pull r u conv (Y i) (H.ready.1.complex i)⟩
  intro i
  have compat := H.ready.2.2.1 i
  refine ⟨?_,?_,?_,?_,(domain i).subset,
    fun R => ⟨R,R.refines_refl,fun X => Eventually.of_forall fun j => ?_⟩⟩
  · exact congrArg (fun g => fun j => passiveAtlas r (g j)) compat.backgroundAtlas
  · exact congrArg (fun g => fun s j l => passivePull n q k (g s j l)) compat.background
  · exact congrArg (fun g => fun s j l => passivePull n q k (g s j l)) compat.logarithm
  · exact congrArg (fun g => g ∘ passiveInputProjection (𝕜 := ℝ) n q k) compat.lift
  · exact (domain i).symm ▸ X.point_admissible j

#print axioms Move.passive_pull
#print axioms RawStack.passive_of_listed

end Hilbert16.CleanRoom
