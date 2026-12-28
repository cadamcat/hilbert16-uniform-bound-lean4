import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.FiniteCapControl
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.CoupledFamily
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Evaluation
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Family
/-!
# Moving a coupling to a later working anchor

The independent input, angular geometry and lifted values remain fixed.
Source: 03-separation.tex:106–112,799–817,1243–1256.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.Backstep

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The same test at a later working anchor and a larger backstep, with the
same window start. -/
def movedTest {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (B : ℝ) (hle : R.backstep ≤ B) (a : ℝ)
    (ha : T.workingAnchor ≤ a) (hord : T.ordinary.start ≤ a - B)
    (hpath : T.path.start ≤ a - B)
    (hgeo : T.workingAnchor - R.backstep = a - B) :
    PacketTest F n b (R.withBackstep B hle) where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := a
  working_anchor_after_tuning := T.working_anchor_after_tuning.trans ha
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := fun sign j z hz hf =>
    T.full_ordinary_range sign j z hz (by rw [hgeo]; exact hf)
  backstep_room := hord
  path_backstep := hpath
  geometry_backstep := T.geometry_backstep.trans hgeo


section Move

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R Unit}
  (B : ℝ) (hle : R.backstep ≤ B) (a : ℝ)
  (ha : ∀ i, (A.test i).workingAnchor ≤ a)
  (hord : ∀ i, (A.test i).ordinary.start ≤ a - B)
  (hpath : ∀ i, (A.test i).path.start ≤ a - B)
  (hgeo : ∀ i, (A.test i).workingAnchor - R.backstep = a - B)

abbrev movedTests : Unit → PacketTest F n b (R.withBackstep B hle) :=
  fun i => movedTest (A.test i) B hle a (ha i) (hord i) (hpath i) (hgeo i)

abbrev movedFamily : ControlledPacketTests F b (R.withBackstep B hle) Unit :=
  transportControlledPacketTests A (movedTests B hle a ha hord hpath hgeo)
    (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl)
    (FamilyCapControl.of_finite _ (fun i => A.free_rules i))

abbrev movedEvaluation (E : ∀ i, PacketEvaluation C (A.test i)) :
    ∀ i, PacketEvaluation C ((movedFamily B hle a ha hord hpath hgeo).test i) :=
  fun i => transportPacketEvaluation rfl rfl HEq.rfl (E i)

noncomputable def movedCoupled {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell) :
    CoupledFamily (movedFamily B hle a ha hord hpath hgeo)
      (movedEvaluation B hle a ha hord hpath hgeo E) p ell :=
  copyCoupledFamily G (movedTests B hle a ha hord hpath hgeo)
    (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl)
    (FamilyCapControl.of_finite _ (fun i => A.free_rules i))
    (fun i => (hgeo i).le)

end Move

end Hilbert16.PackageProofs.FirstLeafIsolation.Backstep
