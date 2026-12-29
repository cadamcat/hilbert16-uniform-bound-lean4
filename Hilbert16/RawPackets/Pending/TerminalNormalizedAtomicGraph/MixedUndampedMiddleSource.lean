import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.RawPackets.CanonicalLibraryConcretePlanSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
/-! # Actual undamped numerical sources with their same canonical libraries -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli

/-- Profile contraction and the actual numerical quarter-gap state bound
give independent working room directly.
Source: 08-mixed.tex:24–39; 10-terminal.tex:973–1029. -/
theorem mixed_undamped_numerical_working_room {S : MixedSpec} (M : MixedRoom S)
    (hdamp : S.damped = false) :
    (PrimitiveCertificate.mixed S (M.certificate hdamp)).WorkingRoom := by
  refine ⟨S.profileRadius/2,(S.stateRadius+M.inRad)/2,
    half_pos S.profileRadius_positive,half_lt_self S.profileRadius_positive,
    by linarith [S.stateRadius_positive,M.inRad_pos],by linarith [M.inRad_small],?_⟩
  intro x hx t ht
  change ‖mixedProfiles S.left (mixedLength _ _ _ x) (mixedSlope _ _ _ x) t (mixedLeft _ _ _ x)‖ ≤
      S.profileRadius/2 ∧
    ‖mixedProfiles S.right (mixedLength _ _ _ x) (mixedSlope _ _ _ x) (1-t) (mixedRight _ _ _ x)‖ ≤
      S.profileRadius/2 ∧ |M.solution x t-S.stateCenter| ≤ (S.stateRadius+M.inRad)/2
  obtain ⟨hL,hl,hr,_,_,he,hh,_,_⟩ :=
    undampedMixedDomain_facts S M.amp M.inRad M.pSlack M.maxSlope x hx
  refine ⟨?_,?_,?_⟩
  · exact (mixedProfiles_norm_le S.left _ _ _ t ht.1 hL hl).trans (he.le.trans M.amp_small.le)
  · exact (mixedProfiles_norm_le S.right _ _ _ (1-t) (by linarith [ht.2]) hL hr).trans
      (hh.le.trans M.amp_small.le)
  · linarith [M.solution_center x hx t ht,M.inRad_small]

structure MixedUndampedMiddleSource (S : MixedSpec) where
  undamped : S.damped = false
  room : MixedRoom S
  library : RetestablePrimitiveLibrary (.mixed S (room.certificate undamped))
  sources : PrimitiveLibraryChartCohortSources library

def MixedUndampedMiddleSource.primitive {S : MixedSpec} (Q : MixedUndampedMiddleSource S) :
    AdmittedPrimitive (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))) :=
  { kernel := Q.room.kernel
    model := .mixed S (Q.room.certificate Q.undamped)
    library := Q.library
    state_room := Q.room.stateRoom
    working_room := mixed_undamped_numerical_working_room Q.room Q.undamped }

end Hilbert16.RawPackets
