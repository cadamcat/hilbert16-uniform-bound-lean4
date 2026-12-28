import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Domain
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.CanonicalLibraryConcretePlanSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedField
/-! # Actual damped mixed source rooms from the proved canonical factories -/

set_option autoImplicit false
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

/-- The proved mixed tree, convolution and fast-chart factories construct
one damped kernel with sources on its actual canonical library. No source
or library is supplied as an input.
Source: 08-mixed.tex:54–65,209–1423; 10-terminal.tex:973–1029. -/
theorem mixed_damped_middle_source_exists (S : MixedSpec) (hdamp : S.damped = true) :
    Nonempty (MixedDampedMiddleSource S) := by
  obtain ⟨B,hB⟩ := mixed_library_family_with_concretePlanSources S
  obtain ⟨M,ha,hi,hp⟩ := DampedRoom.exists_le (S.damped_center hdamp) B.amplitude
    (min B.inputRadius (S.stateRadius/2)) (min B.parameterRadius (S.parameterRadius/2))
    B.amplitude_positive (lt_min B.input_positive (half_pos S.stateRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self S.stateRadius_positive))
    (lt_min B.parameter_positive (half_pos S.parameterRadius_positive))
    ((min_le_right _ _).trans_lt (half_lt_self S.parameterRadius_positive))
  obtain ⟨L,hL⟩ := hB _ M.kernel (M.certificate hdamp)
    ⟨ha,by change M.inRad ≤ B.inputRadius; rw [hi]; exact min_le_left _ _,
      by change M.pSlack ≤ B.parameterRadius; rw [hp]; exact min_le_left _ _⟩
  exact ⟨⟨hdamp,M,L,hL.cohortSources⟩⟩

theorem MixedDampedMiddleSource.primitive_sources {S : MixedSpec} (Q : MixedDampedMiddleSource S) :
    PrimitiveLibraryChartCohortSources Q.primitive.library := Q.sources

end Hilbert16.RawPackets
