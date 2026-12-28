import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.LinearReduction
import Hilbert16.FlagSequences.SaturationProgress
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AffineRealChart
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ArgumentRoomReaders
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CallInputs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CallSourceReaders
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CommonArgumentRoom
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.FrameAssembly
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearPrimaryInputs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearRealChart
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearRootConversion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LocalRecovery
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NormalizedChambers
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryAtomRooms
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.OrdinaryLimits
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.RealChartRestriction
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.RawPackets.TerminalGraphAnchors
import Hilbert16.RawPackets.TerminalMixedRatioRegimes
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # A simultaneous saturated chart for normalized atomic graphs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.FlagSequences Hilbert16.LocalElimination

/-- The frame's free room supports the forward law for a core with that
signature, ordinary point and free room. -/
def AtomicFrameChart.ForwardRoom
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence}
    {A : Hilbert16.RawPacketCovers.TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) : Prop :=
  ∀ {Tag : Type} (K : PacketCore Tag H.signature H.ordinaryCount H.point),
    K.freeDomain = H.roomFree → RootForwardFreeRoom K

/- Apply joint linear reduction to the enlarged tuple and the finitely many
clock chamber inequalities. Convert the initial basis scales to dependent
logarithmic nodes, insert the additional primitive logarithms, and saturate.
Use convergence of every nonclock argument and the strict chamber margins
for a common ordinary ball and an open free set. Keep the actual inputs and
instantiate the retained source libraries on their exact arrays. The inverse
coordinate changes and graph uniqueness give recovery near each anchor;
intersect the relevant open neighborhoods separately at each anchor. -/
/-- The normalized independent call rooms permit one simultaneous saturated
affine/log chart of a zero sequence with actual primitive inputs, canonical
sources, anchor hits, and local recovery. The original zero condition retains
admission of the enlarged anchors through the exact graph germs.
Source: 02-flags.tex:92–188; 11-counting.tex:838–871,911–923;
04-calculus.tex:95–122. -/
theorem normalized_atomic_graph_frame_chart_with_forwardFreeSet
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (hzero : ∀ q, sequence q ∈ G.zeros) :
    ∃ H : AtomicFrameChart N.presentation,
      H.roomFree = H.coordinates.freeDomain ∧
        ForwardFreeSet H.signature H.point H.roomFree := by
  obtain ⟨D, E, B, hB, hfaithful, C, hbackground, hflag, hordinary,
    hfree, hdependent, hlogs, hinjective, hcontinuous, haffine, hhit, hordinaryDomain, hfreeDomain⟩ :=
    faithful_affine_real_chart (terminalGraphSequence N.graph) N.graph.coordinate N.graph.diverges
  obtain ⟨retained⟩ := hfree
  obtain ⟨σ, hσ, C', hdomain, hscale, hbg, hnewFlag, href, hhit', hcallargs, hatomargs,
    hchambers, forward⟩ :=
    normalized_graph_common_argument_room_with_forwardFreeSet N D E C hdependent hlogs hfreeDomain hhit
  let map := retainedAffineMap D E C'
  have hmap : map = retainedAffineMap D E C := by
    funext x
    simp only [map, retainedAffineMap, hscale]
  have hinjective' : Set.InjOn map C'.domain := by
    rw [hmap]
    exact hinjective.mono hdomain
  let φ := fun q => D.subsequence (E.subsequence (σ q))
  have hφ : StrictMono φ := D.strictMono.comp (E.strictMono.comp hσ)
  have hordinarySubset : C'.ordinaryDomain ⊆ Metric.ball E.flag.ordinaryLimit 1 := by
    rw [← hordinaryDomain]
    exact realFlagCoordinates_ordinary_subset_of_domain_subset hdomain
  obtain ⟨M, hM, hbound⟩ := ordinary_norm_bound_of_ball_subset E.flag.ordinaryLimit
    1 zero_lt_one hordinarySubset
  have hinputs := fun j => normalized_call_flag_input_of_original_regime
    D E C' hdependent hlogs M hM hbound φ hφ hhit' (N.graph.call j) (N.calls j)
      (hcallargs j) (fun x hx i => hchambers x hx j i)
  exact retained_atomic_frame_chart_with_room_law N hzero D E C' hdependent
    φ hφ hhit' hinjective' retained hatomargs hinputs
    (RoomLaw := fun {_s} {_o} {_f} F b U => ForwardFreeSet F b U)
    forward

/-- Read the selected forward free-set law on each core of the chart room. -/
theorem normalized_atomic_graph_frame_chart_with_forward
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (hzero : ∀ q, sequence q ∈ G.zeros) :
    ∃ H : AtomicFrameChart N.presentation,
      H.roomFree = H.coordinates.freeDomain ∧ H.ForwardRoom := by
  obtain ⟨H, room, forward⟩ := normalized_atomic_graph_frame_chart_with_forwardFreeSet N hzero
  refine ⟨H, room, ?_⟩
  intro Tag K identification
  change ForwardFreeSet _ _ K.freeDomain
  rwa [identification]

#print axioms normalized_atomic_graph_frame_chart_with_forwardFreeSet

/-- Select an atomic frame chart of the normalized terminal graph. -/
theorem normalized_atomic_graph_frame_chart
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence)
    (hzero : ∀ q, sequence q ∈ G.zeros) :
    Nonempty (AtomicFrameChart N.presentation) := by
  obtain ⟨H, _, _⟩ := normalized_atomic_graph_frame_chart_with_forward N hzero
  exact ⟨H⟩

end Hilbert16.RawPackets
