import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Families
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
/-!
# Lift data of tests and families of the passive extension

`PassiveLift r U R` bundles an extended ordinary test over an old test `U` of an
old request `W` (projecting to the old ordinary value), the moved working
anchor and the range and start conditions for the working request of `R` over
`W`. `PassiveFamilyLift r B R` bundles such lifts for every member of an old
controlled family together with the enlarged common bound and small-jet
modulus. Statements about the bounds, growth and responses of the passive
extension are made for these bundles.
Source: 04-calculus.tex:46–77,1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}

/-- An extended ordinary test over an old test, with its working anchor. -/
structure PassiveLift {b : Space n} (r : Space q) {W : PacketRequest m n k b}
    (U : PacketTest F n b W) (R : PacketRequest m (n + q) k (Fin.append b r)) where
  ordinary : OrdinaryTest (n + q) (Fin.append b r) W.jetOrder
  anchor : ℝ
  anchor_eq : U.workingAnchor = anchor
  range : ∀ sign j z, z ∈ (U.geometry.room sign j).domain →
    z ∈ ordinary.domain ∧ ordinary.value z ∈ (passiveWorkingRequest r R W).ordinary.larger
  start_le : ordinary.start ≤ anchor - W.backstep
  value_eq : ∀ z, passiveOrdinaryProjection (𝕜 := ℂ) n q (ordinary.value z) = U.ordinary.value z

namespace PassiveLift

variable {b : Space n} {r : Space q} {W : PacketRequest m n k b} {U : PacketTest F n b W}
  {R : PacketRequest m (n + q) k (Fin.append b r)}

/-- The extended test. -/
def test (L : PassiveLift r U R) :
    PacketTest F (n + q) (Fin.append b r) (passiveWorkingRequest r R W) :=
  passiveExtendTest U R L.ordinary L.anchor L.anchor_eq L.range L.start_le

/-- The lifted evaluation along the extended test. -/
def evaluation (L : PassiveLift r U R) {P : RealPacketField Tag F n b}
    (E : PacketEvaluation P.core U) : PacketEvaluation (passiveCore P q r) L.test :=
  passiveLiftEvaluation L.value_eq E

end PassiveLift

/-- Lifts of every member of an old controlled family, with the enlarged
common bound and small-jet modulus. -/
structure PassiveFamilyLift {b : Space n} (r : Space q) {W : PacketRequest m n k b} {ι : Type}
    (B : ControlledPacketTests F b W ι) (R : PacketRequest m (n + q) k (Fin.append b r)) where
  lift : ∀ i, PassiveLift r (B.test i) R
  bound : ℝ
  bound_ge : B.commonBound ≤ bound
  modulus : ℝ → VanishingModulus
  modulus_ge : ∀ L u, (B.smallJets L).value u ≤ (modulus L).value u
  jet_bound : ∀ i j a, a ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (lift i).ordinary.domain →
    (B.test i).workingAnchor - W.backstep ≤ u →
    ‖realJet a (fun v => ((lift i).ordinary.real_reference v j : ℂ)) u‖ ≤ bound
  jet_small : ∀ (L : ℝ) i j a, 0 < a → a ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (lift i).ordinary.domain →
    (B.test i).workingAnchor - W.backstep ≤ u → |u - (B.test i).path.anchor| ≤ L →
    ‖realJet a (fun v => ((lift i).ordinary.real_reference v j : ℂ)) u‖ ≤ (modulus L).value u
  returns : ∀ U : Set (Space (n + q)), IsOpen U → Fin.append b r ∈ U →
    ∀ i, ∃ start : ℝ, ∀ u, start ≤ u → (lift i).ordinary.real_reference u ∈ U
  /-- The passive-free words of `R` are old words of `W` (from
  `(passivePushRequest r R).Refines W`), so every requested lifted word has old
  bounds. -/
  words_le : ∀ v, passiveLiftWord n q k v ∈ R.derivatives → v ∈ W.derivatives
  /-- Each extended ordinary domain contains the strip from the unchanged
  angular start. Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,745–786. -/
  forward_strip : ∀ i (z : ℂ), (B.test i).geometry.commonStart < z.re →
    |z.im| < (lift i).ordinary.halfWidth → z ∈ (lift i).ordinary.domain
  /-- The unchanged rooms fit within each extended ordinary width.
  Source: 04-calculus.tex:46–77,745–786. -/
  room_width : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
    |z.im| < (lift i).ordinary.halfWidth
  /-- Raw growth of the extended ordinary derivatives on the unchanged rooms,
  past the unchanged threshold. Source: 04-calculus.tex:46–62. -/
  growth : OrdinaryRoomGrowth (fun i => (lift i).test) B.threshold
  /-- Vertical drift of the extended ordinary values on the unchanged rooms.
  Source: 04-calculus.tex:49–52. -/
  drift : OrdinaryRoomDrift (fun i => (lift i).test)
  /-- Differentiated Taylor comparisons for the actual extended ordinary
  tests on the retained rooms. Source: 04-calculus.tex:46–57,1107–1144. -/
  ordinaryTaylor : OrdinaryDerivativeTaylor (fun i => (lift i).ordinary)
    (fun i sign j => ((B.test i).geometry.room sign j).domain) W.taylorOrder

namespace PassiveFamilyLift

variable {b : Space n} {r : Space q} {W : PacketRequest m n k b} {ι : Type}
  {B : ControlledPacketTests F b W ι} {R : PacketRequest m (n + q) k (Fin.append b r)}

/-- The extended family, using the comparison for its selected ordinary tests. -/
def family (L : PassiveFamilyLift r B R) :
    ControlledPacketTests F (Fin.append b r) (passiveWorkingRequest r R W) ι :=
  passiveExtendControlled B R (fun i => (L.lift i).ordinary) (fun i => (L.lift i).anchor)
    (fun i => (L.lift i).anchor_eq) (fun i => (L.lift i).range) (fun i => (L.lift i).start_le)
    L.forward_strip L.room_width L.bound L.bound_ge L.modulus L.modulus_ge L.jet_bound L.jet_small L.returns
    L.growth L.drift L.ordinaryTaylor

/-- The lifted evaluations of the extended family. -/
def evaluation (L : PassiveFamilyLift r B R) {P : RealPacketField Tag F n b}
    (E : ∀ i, PacketEvaluation P.core (B.test i)) :
    ∀ i, PacketEvaluation (passiveCore P q r) (L.family.test i) :=
  fun i => (L.lift i).evaluation (E i)

end PassiveFamilyLift

#print axioms passiveExtendControlled
#print axioms PassiveFamilyLift.family

end Hilbert16.OrdinaryPacketPackages
