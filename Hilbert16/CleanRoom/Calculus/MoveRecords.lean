import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineRecuts
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PassiveListed
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.SectionListed
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawAffineOpen
import Hilbert16.CleanRoom.Tools.OrphanMoves
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryProducers.SectionPullback
/-! # The records of the ordinary moves

The law of a list gives the joint law of the list (`JointGrowth.ListedLaw.jointLaw`), and with the laws of its recuts
a selection from a list with the law of a list is recorded (`JointGrowth.ListedBy.recorded`). A passive extension of a
list of fields cuts the hidden list of its record to the frame and the named members and keeps the law of a list
(`PassiveLaw.listed_passive`); the zero section restricts the hidden list member by member and keeps the law of a
list (`SectionLaw.listedLaw_section`). So the pulled lists of a raw stack are recorded under the passive extension
(`passiveListedLaw`) and the zero section (`sectionListedLaw`), and the law of a list and of its recuts passes to the
affine changes (`affineListedLaw`).
Source: `04-calculus.tex:95–122,185–241,623–652,1068–1105,1121–1133`; `05-elimination.tex:723–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StackCases

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

/-- The law of a list gives the joint law of the list. -/
theorem listedJoint : ListedJoint := fun _ h => h.jointLaw

/-- A passive extension keeps the record of a list with a positive context: the hidden list of the record, cut to
the frame and the named members, keeps the law of a list over the passive extension of the frame.
Source: `04-calculus.tex:95–109,185–241,1068–1105,1121–1133`. -/
theorem passiveListedLaw : PassiveListedLaw := by
  intro Tag m n k d q F b Y ready r
  obtain ⟨t, Z, index, same, room, law, -⟩ := ready.1
  exact ListedBy.recorded listedJoint
    (PassiveLaw.listed_passive (C := prepare (Y 0) (ready.1.complex 0))
      (X := fun i => prepare (Y i) (ready.1.complex i)) ⟨t, Z, index, same, room, law⟩ q r)

/-- The ordinary zero section keeps the record of a list with a positive context: the hidden list of the record,
restricted member by member, keeps the law of a list over the section of the frame.
Source: `04-calculus.tex:95–122,223–241,1089–1105`; `05-elimination.tex:723–748`. -/
theorem sectionListedLaw : SectionListedLaw := by
  intro Tag m n k d F Y ready
  obtain ⟨t, Z, index, same, room, law, -⟩ := ready.1
  exact ListedBy.recorded listedJoint ⟨t, fun e => sectionFrameAtom (Z e), index,
    fun e => congrArg sectionCore (same e), fun e => preimage_mono (room e), SectionLaw.listedLaw_section law⟩

/-- The law of a list and the laws of its recuts pass to the list of the affine changes over the affine change of the
frame. Source: `04-calculus.tex:95–109,223–241,623–652,1121–1133`. -/
theorem affineListedLaw : AffineListedLaw := fun Y L law recuts =>
  AffineListed.listedLaw_recuts_affine Y L law recuts

#print axioms listedJoint
#print axioms passiveListedLaw
#print axioms sectionListedLaw
#print axioms affineListedLaw

end Hilbert16.CleanRoom.StackCases
