import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineListed
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.OrdinaryPacketPackages.Affine.Core
/-! # The law of a list and of its recuts under an affine change

The law of a list passes to the list of the affine changes over the affine change of the frame (`listedLaw_affine`),
and the law of a list gives the laws of all its recuts (`JointGrowth.ListedLaw.recutsListed`). So the law of a list
and of its recuts passes to the affine changes: the part of the record which the joint law does not give.
Source: `04-calculus.tex:95–109,223–241,623–652,1121–1133`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AffineListed

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.CleanRoom.JointGrowth

/-- The law of a list and the laws of its recuts pass to the list of the affine changes over the affine change of the
frame. Source: `04-calculus.tex:95–109,223–241,623–652,1121–1133`. -/
theorem listedLaw_recuts_affine : ∀ {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b c : Space n}
    {C : PacketCore Tag F n b} (Y : Fin t → FrameAtom C) (L : Space n ≃L[ℝ] Space n),
    ListedLaw C Y → RecutsListed C Y →
      ListedLaw (affineCore b c L C) (fun e => affineFrameAtom L (Y e)) ∧
        RecutsListed (affineCore b c L C) (fun e => affineFrameAtom L (Y e)) := by
  intro Tag m n k t F b c C Y L h _
  have law := listedLaw_affine (c := c) L h
  exact ⟨law, law.recutsListed⟩

#print axioms listedLaw_recuts_affine

end Hilbert16.CleanRoom.AffineListed
