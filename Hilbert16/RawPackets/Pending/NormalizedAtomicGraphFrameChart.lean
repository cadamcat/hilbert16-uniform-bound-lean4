import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.FlagSequences.SaturationProgress
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CallInputs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AffineRealChart
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.FrameAssembly
/-! # A simultaneous saturated chart for normalized atomic graphs -/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.FlagSequences Hilbert16.LocalElimination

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

end Hilbert16.RawPackets
