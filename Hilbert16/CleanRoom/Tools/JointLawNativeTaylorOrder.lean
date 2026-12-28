import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # The finite source Taylor order on the continued test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {ι : Type}

/-- The selected native test supplies the value comparison at the fitted
output order when the native request pays the real jets through that
order. The Taylor data are read on the later cut of the same test.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:46–57,746–784. -/
theorem ordinaryTaylorOnFittedCut (A : ControlledPacketTests F b W ι)
    (fit : R.Refines W) (order : R.taylorOrder ≤ W.jetOrder) :
    Nonempty (OrdinaryTaylorControl (fullRoomWeakenFamily A fit A.commonBound le_rfl) R.taylorOrder) := by
  obtain ⟨H⟩ := ordinaryTaylorAt_of_derivativeTaylor A order fit.2.2.2.2.2.2.2.2.2.1
  have cut (i : ι) : (A.test i).workingAnchor - W.backstep ≤ (A.test i).workingAnchor - R.backstep :=
    sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _
  exact ⟨{
    constant := H.constant
    constant_positive := H.constant_positive
    smallJets := H.smallJets
    real_jet_bound := fun i j a ha u hu forward =>
      H.real_jet_bound i j a ha u hu ((cut i).trans forward)
    positive_jet_small := fun L i j a positive ha u hu forward near =>
      H.positive_jet_small L i j a positive ha u hu ((cut i).trans forward) near
    comparison := fun i sign band j u v here forward =>
      H.comparison i sign band j u v ((A.test i).weaken_domain_subset fit here) ((cut i).trans forward) }⟩

#print axioms ordinaryTaylorOnFittedCut
end Hilbert16.CleanRoom.JointGrowth
