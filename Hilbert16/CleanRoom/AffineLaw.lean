import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineStarts
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.JointLawAffineCalculate
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Pending.AffineRebase
/-! # Complex continuation and growth under an ordinary affine change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The affine pullback carries its calculated datum, including
the prescribed starts and the later requests of the same paths.
Source: `04-calculus.tex:95–109,185–241`, `05-elimination.tex:710–722`. -/
theorem Calculation.Affine.core_law (X : RealPacketField Tag F n b) (law : ComplexDatumLaw X.core)
    (c : Space n) (L : Space n ≃L[ℝ] Space n) :
    ComplexDatumLaw (affineCore b c L X.core) :=
  ⟨datum X law c L,affine_complexSupply c L (prepare X law) law.choose_spec.1.some,
    starts X law c L,pull_rebase_with_domains b c L (prepare X law) law.choose_spec.2.2.1,
    growth X law c L⟩

variable {T : Type} {M K l : ℕ} {G : FlagSignature M K} {y : Space l}
  {P : RealPacketField T G l y} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (H : RawStack source Y B)

/-- The affine pullback of a complete raw stack on its independent input room.
Source: `04-calculus.tex:95–109,185–241,1121–1133`. -/
def RawStack.Affine (_ : RawStack source Y B) (c : Space n) (L : Space n ≃L[ℝ] Space n) : Prop :=
  (Move.affine b c L).RawPull Y

#print axioms Calculation.Affine.core_law

end Hilbert16.CleanRoom
