import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.FrameMaps.Pending.MapJoint
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
/-! # Appending the displayed monomial to a joint frame -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Hilbert16.FrameMaps

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R O : PacketRequest m n k b} {ι : Type}

/-- The current monomial has the frame of the member that defines its scales. -/
def monomialAtom (X : FrameAtom C) (γ : Space m) : FrameAtom C where
  core := Calculation.currentCore X.core γ
  backgroundAtlas_frame := X.backgroundAtlas_frame
  background_frame := X.background_frame
  logarithm_frame := X.logarithm_frame
  realLift_frame := X.realLift_frame
  freeDomain_frame := X.freeDomain_frame

/-- The displayed evaluation map with its actual coefficient representatives. -/
def monomialMap (X : FrameAtom C) (γ : Space m) :
    PreparedPacketEvaluationMap X.core (monomialAtom X γ).core :=
  displayedPreparedEvaluationMap F X.core γ
    (fun sign _ i => Calculation.scaleGerm X.core sign i.val)
    (fun sign _ i => Calculation.scaleRepresentative X.core sign i.val)

end Hilbert16.CleanRoom.JointGrowth
