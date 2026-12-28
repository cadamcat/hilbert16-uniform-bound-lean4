import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
/-! # Taylor comparisons already prepared at the required order -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {ι : Type}

/-- Weakening the request keeps an already supplied Taylor comparison at
its own order. The ordinary functions are retained and only the backward
window and the angular domains become smaller.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:46–77,110–127. -/
def ordinaryTaylor_on_fullRoomWeaken_at_cap (A : ControlledPacketTests F b W ι)
    (fit : R.Refines W) (cap : ℝ) (bounded : A.commonBound ≤ cap)
    {M : ℕ} (H : OrdinaryTaylorControl A M) :
    OrdinaryTaylorControl (fullRoomWeakenFamily A fit cap bounded) M where
  constant := H.constant
  constant_positive := H.constant_positive
  smallJets := H.smallJets
  real_jet_bound i j a order u hz past := H.real_jet_bound i j a order u hz
    ((sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _).trans past)
  positive_jet_small L i j a pos order u hz past near := H.positive_jet_small L i j a pos order u hz
    ((sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _).trans past) near
  comparison i sign band j u v hz past :=
    H.comparison i sign band j u v ((A.test i).weaken_domain_subset fit hz)
      ((sub_le_sub_left fit.2.2.2.2.2.2.2.2.2.2.1 _).trans past)

/-- At the original family bound, keep the already prepared value
Taylor comparison at its own order. -/
def ordinaryTaylor_on_fullRoomWeaken_same_order (A : ControlledPacketTests F b W ι)
    (fit : R.Refines W) {M : ℕ} (H : OrdinaryTaylorControl A M) :
    OrdinaryTaylorControl (fullRoomWeakenFamily A fit A.commonBound le_rfl) M :=
  ordinaryTaylor_on_fullRoomWeaken_at_cap A fit A.commonBound le_rfl H

#print axioms ordinaryTaylor_on_fullRoomWeaken_at_cap
#print axioms ordinaryTaylor_on_fullRoomWeaken_same_order

end Hilbert16.CleanRoom.JointGrowth
