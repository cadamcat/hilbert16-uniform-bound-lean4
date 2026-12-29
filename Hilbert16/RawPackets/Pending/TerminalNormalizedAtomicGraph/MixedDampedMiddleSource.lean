import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.BoxKernels.DampedMixed.Domain
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.RawPackets.CanonicalLibraryConcretePlanSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
/-! # Actual damped mixed source rooms from the proved canonical factories -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.BoxKernels Hilbert16.TerminalAnnuli

/-- The actual numerical passage has strict independent working bounds,
proved from profile contraction and its quarter-gap state estimate.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029. -/
theorem mixed_damped_numerical_working_room {S : MixedSpec} (M : DampedRoom S)
    (hdamp : S.damped = true) :
    (PrimitiveCertificate.mixed S (M.certificate hdamp)).WorkingRoom := by
  refine ⟨S.profileRadius/2,(S.stateRadius+M.inRad)/2,
    half_pos S.profileRadius_positive,half_lt_self S.profileRadius_positive,
    by linarith [S.stateRadius_positive,M.inRad_pos],by linarith [M.inRad_small],?_⟩
  intro x hx t ht
  change ‖mixedProfiles S.left (mixedLength _ _ _ x) (mixedSlope _ _ _ x) t (mixedLeft _ _ _ x)‖ ≤
      S.profileRadius/2 ∧
    ‖mixedProfiles S.right (mixedLength _ _ _ x) (mixedSlope _ _ _ x) (1-t) (mixedRight _ _ _ x)‖ ≤
      S.profileRadius/2 ∧ |M.solution x t-S.stateCenter| ≤ (S.stateRadius+M.inRad)/2
  obtain ⟨hL,hl,hr,_,_,he,hh,_,_⟩ := dampedMixedDomain_facts S M.amp M.inRad M.pSlack x hx
  refine ⟨?_,?_,?_⟩
  · exact (mixedProfiles_norm_le S.left _ _ _ t ht.1 hL hl).trans (he.le.trans M.amp_small.le)
  · exact (mixedProfiles_norm_le S.right _ _ _ (1-t) (by linarith [ht.2]) hL hr).trans
      (hh.le.trans M.amp_small.le)
  · linarith [M.solution_center x hx t ht,M.inRad_small]

/-- One numerical kernel and the concrete sources of its same library.
The entire independent room is fixed before the endpoint cut. -/
structure MixedDampedMiddleSource (S : MixedSpec) where
  damped : S.damped = true
  room : DampedRoom S
  library : RetestablePrimitiveLibrary (.mixed S (room.certificate damped))
  sources : PrimitiveLibraryChartCohortSources library

def MixedDampedMiddleSource.primitive {S : MixedSpec} (Q : MixedDampedMiddleSource S) :
    AdmittedPrimitive (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))) :=
  { kernel := Q.room.kernel
    model := .mixed S (Q.room.certificate Q.damped)
    library := Q.library
    state_room := Q.room.stateRoom
    working_room := mixed_damped_numerical_working_room Q.room Q.damped }

end Hilbert16.RawPackets
