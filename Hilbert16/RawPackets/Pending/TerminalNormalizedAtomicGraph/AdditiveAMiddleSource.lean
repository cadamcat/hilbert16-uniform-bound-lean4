import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Kernel
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.RawPackets.AdditiveLowRoomAdmissionSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleLibrary
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.TerminalModels.Pending.OuterDomains.AdditiveInnerRoom
import Hilbert16.TerminalModels.Pending.OuterDomains.AdditiveRooms
/-! # Source-backed additive rooms with proved independent working bounds -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.BoxKernels Hilbert16.TerminalAnnuli
open Hilbert16.TerminalModels.OuterDomains
open scoped Topology

/-- The numerical room has strict profile and state margins throughout
its independent admitted domain. This follows from the actual damped
passage and the full-profile bounds of the larger room.
Source: 06-additive.tex:129–170; 10-terminal.tex:973–1029. -/
theorem additiveA_numerical_working_room {S : AdditiveASpec} (M : AddRoom S) :
    (PrimitiveCertificate.additiveA S M.certificate).WorkingRoom := by
  obtain ⟨I, _, _, _, hthr, hamp, hpar⟩ := exists_additive_innerRoom M
  have hb := (additiveRooms_outer_extension I M hthr hamp hpar).2.2.2.2.2
  refine ⟨S.profileRadius / 2, S.stateRadius / 2,
    div_pos S.profileRadius_positive (by norm_num), by linarith [S.profileRadius_positive],
    div_pos S.stateRadius_positive (by norm_num), by linarith [S.stateRadius_positive], ?_⟩
  intro x hx t ht
  let u : ℝ := if S.sign = -1 then t else 1 - t
  have hu : u ∈ Icc (0 : ℝ) 1 := by
    dsimp only [u]
    split_ifs
    · exact ht
    · constructor <;> linarith [ht.1, ht.2]
  have hw : addW S x u = addInner x + t * (addEnd S x - addInner x) := by
    dsimp only [addW, u]
    split_ifs <;> ring
  constructor
  · have hp := (hb x hx u hu).2.1.le
    rw [hw] at hp
    exact hp
  · have hs := (hb x hx t ht).1
    change |M.solution x t| ≤ S.stateRadius / 2
    linarith [S.stateRadius_positive]

/-- A numerical room retains its own canonical library and its concrete
chart sources before any cut length or physical input is chosen. -/
structure AdditiveAMiddleSource (S : AdditiveASpec) where
  room : AddRoom S
  library : RetestablePrimitiveLibrary (.additiveA S room.certificate)
  sources : PrimitiveLibraryChartCohortSources library

/-- The primitive uses the independently proved working bounds of its
same numerical room and its same selected source-bearing library. -/
def AdditiveAMiddleSource.primitive {S : AdditiveASpec} (Q : AdditiveAMiddleSource S) :
    AdmittedPrimitive (addDim S.slow.count S.ordinaryDimension) where
  kernel := Q.room.kernel
  model := .additiveA S Q.room.certificate
  library := Q.library
  state_room := Q.room.stateRoom
  working_room := additiveA_numerical_working_room Q.room

/-- The original explicit additive library factory supplies one actual
source-bearing kernel on a full independent numerical room.
Source: 06-additive.tex:11–15,129–170,410–430; 10-terminal.tex:316–330,973–1029. -/
theorem additiveA_middle_source_exists (S : AdditiveASpec) :
    Nonempty (AdditiveAMiddleSource S) := by
  obtain ⟨κ, hκ, hlib⟩ := additiveA_middle_explicit_library_sources
  obtain ⟨θ, hθ, hsource⟩ := add_low_library_with_chartCohortSources κ hκ hlib S
  obtain ⟨L, hL⟩ := hsource θ hθ le_rfl
  exact ⟨⟨AddRoom.ofLow S κ hκ θ hθ, L, hL⟩⟩

/-- Independent admission reads the six original numerical bounds on
the same source kernel's literal layout tuple. -/
theorem AdditiveAMiddleSource.admitted_layout {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (q p δ : ℝ) (χ : Space S.slow.count) (v : ℝ) (η : Space S.ordinaryDimension) :
    Q.room.certificate.layout.symm (q, p, δ, χ, v, η) ∈ Q.room.kernel.domain ↔
      Q.room.thr < q ∧ 4 * q < p ∧ |δ| < Q.room.amp ∧ ‖χ‖ < Q.room.amp ∧
        |v| < Q.room.amp ∧ ‖η - S.parameterCenter‖ < Q.room.pSlack := by
  simpa [AddRoom.certificate] using
    Q.room.certificate.admitted (Q.room.certificate.layout.symm (q, p, δ, χ, v, η))

end Hilbert16.RawPackets
