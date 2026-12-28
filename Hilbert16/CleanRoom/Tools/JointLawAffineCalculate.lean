import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePull
import Hilbert16.CleanRoom.AffineStarts
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawAffineAdmission
import Hilbert16.CleanRoom.Tools.JointLawAffineForward
import Hilbert16.CleanRoom.Tools.JointLawAffineOpen
import Hilbert16.CleanRoom.Transport
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.AffineRebase
/-! # Affine calculation of a jointly estimated packet list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates

namespace JointGrowth

/-- The selected datum, including its continuation and histories, is pulled to the new frame. -/
theorem affineDatumReceipts : AffineDatumReceipts := by
  intro Tag m n k F b c C L D old
  let X : AffineDatumSource Tag F n b := ⟨C, D⟩
  refine ⟨⟨pullDatum b c L X, ?_, rfl, ?_, fun _ => rfl⟩⟩
  · obtain ⟨⟨path⟩, cuts, rebase, growth, full⟩ := old
    exact ⟨affine_datum_complexSupply c L X path,
      Calculation.Affine.datum_starts c L X cuts,
      pull_datum_rebase_with_domains b c L X rebase,
      Calculation.Affine.datum_growth c L X growth,
      fullForwardDatum_affine L X full⟩
  · intro R Q exactRequest ι A B same rooms
    subst Q
    have heq : A = B := eq_of_heq same
    exact heq ▸ rooms

/-- One ordinary affine change transports the full joint law. -/
theorem affineJointLaw : AffineJointLaw := affineJointLaw_of_datum affineDatumReceipts

theorem affineCalculate (record : AffineListedLaw) : AffineCalculate :=
  affineCalculate_of_joint affineJointLaw record

end JointGrowth

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  (c : Space n) (L : Space n ≃L[ℝ] Space n)

/-- The calculated affine pullbacks form a simultaneous stage on the transported common list.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:48–58,723–748`. -/
theorem Move.affine_calculate_isSome (record : JointGrowth.AffineListedLaw)
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (ready : Stage.Ready Y) :
    ((Move.affine b c L).calculate Y).isSome :=
  JointGrowth.affineCalculate record L Y ready

variable {T : Type} {M K l : ℕ} {G : FlagSignature M K} {y : Space l}
  {P : RealPacketField T G l y} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The common affine change acts on all raw slots on their shared frame. -/
theorem RawStack.affine (record : JointGrowth.AffineListedLaw) (H : RawStack source Y B) (c : Space n)
    (L : Space n ≃L[ℝ] Space n) :
    (Move.affine b c L).RawPull Y := H.affine_of_joint (c := c) (L := L) JointGrowth.affineJointLaw record

theorem RawStack.affine_of_laws (record : JointGrowth.AffineListedLaw) (H : RawStack source Y B) (c : Space n)
    (L : Space n ≃L[ℝ] Space n)
    (_ : ∀ i, ComplexDatumLaw (affineCore b c L (Y i).core)) : (Move.affine b c L).RawPull Y :=
  H.affine record c L

#print axioms JointGrowth.affineDatumReceipts
#print axioms JointGrowth.affineJointLaw
#print axioms Move.affine_calculate_isSome
#print axioms RawStack.affine

end Hilbert16.CleanRoom
