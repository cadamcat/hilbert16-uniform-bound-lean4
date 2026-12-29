import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ArgumentRoomReaders
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CallSourceReaders
/-! # Assembly of the actual atomic chart with per-anchor recovery -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Assemble the same retained chart and actual call inputs, keeping their
canonical source arrays, the ordinary atom arguments, exact anchor hits and
the separate graph recovery at every anchor.
Source: 11-counting.tex:670–702,838–871,911–923. -/
theorem retained_atomic_frame_chart_with_room_law
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (N : NormalizedTerminalAtomicGraph G sequence) (hzero : ∀ q, sequence q ∈ G.zeros)
    (D : LinearFlagReduction (terminalGraphSequence N.graph)) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hhit : ∀ q, retainedAffineMap D E C (C.reference q) = terminalGraphSequence N.graph (φ q))
    (hinjective : InjOn (retainedAffineMap D E C) C.domain) (retained : Fin E.freeCount)
    (hatoms : ∀ i, AtomOrdinaryArguments D E C (N.presentation.atom i) C.ordinaryDomain)
    (hinputs : ∀ j, Nonempty (TerminalCallFlagInput (N.graph.call j) C (retainedAffineMap D E C)))
    {RoomLaw : ∀ {m n k : ℕ}, FlagSignature m k → Space n → Set (Space k) → Prop}
    (law : RoomLaw E.signature E.flag.ordinaryLimit C.freeDomain) :
    ∃ H : AtomicFrameChart N.presentation,
      H.roomFree = H.coordinates.freeDomain ∧ RoomLaw H.signature H.point H.roomFree := by
  classical
  let map := retainedAffineMap D E C
  let input := fun j => Classical.choice (hinputs j)
  have hcontinuous : ContinuousOn map C.domain := retainedAffineMap_continuous D E C
  have hselected := terminalGraph_selected_neighborhoods C map hcontinuous φ hhit hzero
  obtain ⟨recover, hrecovery⟩ := terminalGraph_recovery_of_local_injective N.presentation C map
    hcontinuous φ hhit retained (fun q => ⟨C.domain,
      (realFlagCoordinates_domain_open C).mem_nhds ⟨C.reference_ordinary q, C.reference_free q⟩,
      hinjective⟩)
  refine ⟨{
    scaleCount := E.scaleCount
    freeCount := E.freeCount
    ordinaryCount := E.ordinaryCount
    signature := E.signature
    point := E.flag.ordinaryLimit
    coordinates := C
    roomOrdinary := C.ordinaryDomain
    roomOrdinary_open := C.ordinary_open
    roomOrdinary_contains := C.ordinary_contains
    roomOrdinary_subset := subset_rfl
    roomFree := C.freeDomain
    roomFree_open := C.free_open
    roomFree_subset := subset_rfl
    map := map
    map_continuous := hcontinuous
    elementary := fun j => flagAffine_elementary (retainedAffineMap_affine D E C hdependent j)
    affine := retainedAffineMap_affine D E C hdependent
    input := input
    chart_sources := ?_
    ordinary_arguments := ?_
    subsequence := φ
    strictMono := hφ
    hit := hhit
    covered := Eventually.of_forall (fun q => ⟨C.reference_ordinary q, C.reference_free q⟩)
    selected := C.domain ∩ map ⁻¹' N.graph.domain
    selected_open := hselected.1
    reference_selected := hselected.2
    target_room := fun _ _ _ hx => hx.2
    retainedFree := retained
    recover := recover
    free_recovery := ?_
  }, rfl, law⟩
  · intro j
    have h := callInputChartSources_of_library (N.sources j) (input j)
    cases hI : input j <;> simpa only [CallInputChartSources, hI] using h
  · intro i
    cases hA : N.presentation.atom i <;>
      simpa only [hA] using atomOrdinaryArguments_analytic (N.presentation.atom i) (hatoms i)
  · intro q
    filter_upwards [hrecovery q] with x hx hord hfree hsel hzero
    exact hx ⟨hord, hfree⟩ hsel.2 hzero

end Hilbert16.RawPackets
