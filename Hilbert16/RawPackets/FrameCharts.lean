import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.BaseFrameLibrary
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibrary
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AffineExponentialAtomFrame
import Hilbert16.RawPackets.Pending.AtomicFrameContext
import Hilbert16.RawPackets.Pending.AtomicMapPackets
import Hilbert16.RawPackets.Pending.BoundedCallAtomFrame
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame
import Hilbert16.RawPackets.Pending.LargeCallAtomFrame
import Hilbert16.RawPackets.Pending.OrdinaryAnalyticAtomFrame
import Hilbert16.RawPackets.Pending.TerminalRegimeChartSources
import Hilbert16.RawPackets.PrimitiveChartSource
/-!
# Atomic frame charts of divergent enlarged terminal tuples

After the finite terminal reductions, the enlarged divergent tuple is
written on one saturated real flag chart (`AtomicFrameChart`,
FrameChartDefs.lean), and the atomic packets are built on one chart frame
of it: chart-frame base packets of a frame library for the context and the
large-clock calls, full maps from the context for the other atoms.
Source: 11-counting.tex:704–778,838–871; 02-flags.tex:92–188;
10-terminal.tex:9–47,846–946.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers

/-- Joint regime selection on the constructed independent domains. Every
primitive in the supplied system retains its strict profile and state
working room on the same admitted kernel domain (`AdmittedPrimitive.working_room`).
Choose one subsequence for the finitely many
terminal kernel reductions, append their normalized ratios, internal
states and inverse margins by regular graph ties, clear declared
denominators and positive rational roots into graph coordinates, and
apply the affine flag construction with logarithm insertion and saturation
to the signed large coordinates, retaining the affine normal form of every
enlarged coordinate before any later ordinary promotion. Each kernel is then a
bounded-clock ordinary transfer or an admitted large-clock flag input.
Source: 11-counting.tex:704–778,838–862; 10-terminal.tex:9–47,846–1134;
02-flags.tex:92–188. -/
theorem terminal_regime_frame_chart {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ T : DivergentTerminalGraph G sequence, ∃ A : TerminalAtomicPresentation T,
      Nonempty (AtomicFrameChart A) :=
  terminal_regime_frame_chart_with_chartSources E G sequence hzero hcorner

/-- Assemble the actual context and atom fields while retaining the chart
counts, signature, base point, coordinates and tag used by the construction.
The frame library is built from those same atoms and context states.
Both source laws, when supplied on that context, hold on its literal final datum.
Source: 11-counting.tex:838–871; 04-calculus.tex:90–158,245–354,623–652. -/
theorem atomicFramePacketsOfAtoms_with_metadata_and_sourceRetention_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicFrameContext H)
    (Y : ∀ i : Fin A.count, AtomicFrameAtom X (A.atom i)) :
    ∃ D : TerminalFrameAtomicPacketData A,
      D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
      D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
      HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
      D.Tag = OneRateLayers.FlagLift H.signature ∧
      HEq D.context X.field ∧ (∀ i : Fin A.count, HEq (D.atomic i) (Y i).field) ∧
      (OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
        OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors →
        OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions D.context.data.uniform_forward_anchors ∧
          OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains D.context.data.uniform_forward_anchors) := by
  classical
  -- the frame packet of an atom
  let atomFrame : Fin A.count → FrameAtom X.packet.core := fun i =>
    { core := (Y i).field.core
      backgroundAtlas_frame := (Y i).backgroundAtlas
      background_frame := (Y i).background
      logarithm_frame := (Y i).logarithm
      realLift_frame := (Y i).lift
      freeDomain_frame := (Y i).free_domain }
  -- the chart atoms are base packets of one library
  let β := {i : Fin A.count // ∃ c, (Y i).source = Sum.inl c}
  let chartOf : ∀ x : β, AtomicFrameChartSource X (Y x.1).field.core := fun x =>
    (Classical.choose x.2).down
  obtain ⟨prepare, refines, L, -⟩ := exists_chartFrameLibrary X.packet X.comparisons X.states
    (fun x : β => atomFrame x.1) (fun x => (chartOf x).1) (fun h x => (chartOf x).2.1 h)
    X.plannedResponse (fun x => (chartOf x).2.2)
  let Src : Option β → SeededFrameAtom X.packet.core := fun o =>
    chartFrameSource X.extension X.packet.regular
      (Option.elim o (FrameAtom.context X.packet.core) (fun x : β => atomFrame x.1))
  -- the source of each atom
  have hsrc : ∀ i, {c : Option β // ((Src c).toFrameAtom).core = (Y i).field.core} ⊕
      ScaledEvaluationMap X.field.core (Y i).field.core := by
    intro i
    by_cases hc : ∃ c, (Y i).source = Sum.inl c
    · exact Sum.inl ⟨some ⟨i, hc⟩, rfl⟩
    · cases hy : (Y i).source with
      | inl c => exact absurd ⟨c, hy⟩ hc
      | inr M => exact Sum.inr M
  exact ⟨{
    scaleCount := H.scaleCount
    freeCount := H.freeCount
    ordinaryCount := H.ordinaryCount
    signature := H.signature
    point := H.point
    coordinates := H.coordinates
    Tag := OneRateLayers.FlagLift H.signature
    context := X.field
    context_flag := X.flag
    atomic := fun i => (Y i).field
    atomic_flag := fun i => (Y i).flag
    atomic_cutoff_values := fun i => (Y i).cutoff_values
    input_room := fun i => (Y i).input_room
    backgroundAtlas := fun i => (Y i).backgroundAtlas
    background := fun i => (Y i).background
    logarithm := fun i => (Y i).logarithm
    lift := fun i => (Y i).lift
    free_domain := fun i => (Y i).free_domain
    hstates := fun h => (X.states h).2.2
    baseIndex := Option β
    base := Src
    prepare := prepare
    refines := refines
    libraryIndex := Option β
    libraryPacket := fun o => (Src o).toFrameAtom
    library := L
    atomic_source := hsrc
    map := H.map
    map_continuous := H.map_continuous
    input := H.input
    atomic_identity := fun i x hx hsel => (Y i).value x hx hsel
    ordinary_arguments := H.ordinary_arguments
    selected := H.selected
    selected_open := H.selected_open
    reference_selected := H.reference_selected
    target_room := fun x hx hsel => H.target_room x (X.room x hx).1 (X.room x hx).2 hsel
    subsequence := H.subsequence
    strictMono := H.strictMono
    hit := H.hit
    retainedFree := H.retainedFree
    recover := H.recover
    free_recovery := fun q => (H.free_recovery q).mono <| by
      intro x hH hx hsel hzero
      refine hH (X.room x hx).1 (X.room x hx).2 hsel ?_
      intro j
      have hval : (fun i => (A.atom i).eval (H.map x)) = fun i => (Y i).field.value x := by
        funext i
        exact ((Y i).value x hx hsel).symm
      rw [hval]
      exact hzero j
  }, rfl, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, HEq.rfl, (fun _ => HEq.rfl), fun h => h⟩

/-- Assemble the actual fields with the original chart metadata.
Source: 11-counting.tex:838–871; 04-calculus.tex:90–158,245–354,623–652. -/
theorem atomicFramePacketsOfAtoms_with_metadata_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicFrameContext H)
    (Y : ∀ i : Fin A.count, AtomicFrameAtom X (A.atom i)) :
    ∃ D : TerminalFrameAtomicPacketData A,
      D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
      D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
      HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
      D.Tag = OneRateLayers.FlagLift H.signature ∧
      HEq D.context X.field ∧ ∀ i : Fin A.count, HEq (D.atomic i) (Y i).field := by
  obtain ⟨D, hs, hk, hn, hF, hb, hC, hTag, hcontext, hatomic, _⟩ :=
    atomicFramePacketsOfAtoms_with_metadata_and_sourceRetention_exists H X Y
  exact ⟨D, hs, hk, hn, hF, hb, hC, hTag, hcontext, hatomic⟩

/-- Assemble the frame packet data from the supplied context and actual
atom array, retaining the whole context and atom fields. The original frame
library is built from these same atoms and the context's states.
Source: 11-counting.tex:838–871; 04-calculus.tex:90–158,245–354,623–652. -/
theorem atomicFramePacketsOfAtoms_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (X : AtomicFrameContext H)
    (Y : ∀ i : Fin A.count, AtomicFrameAtom X (A.atom i)) :
    ∃ D : TerminalFrameAtomicPacketData A,
      HEq D.context X.field ∧ ∀ i : Fin A.count, HEq (D.atomic i) (Y i).field := by
  obtain ⟨D, _, _, _, _, _, _, _, hcontext, hatomic⟩ :=
    atomicFramePacketsOfAtoms_with_metadata_exists H X Y
  exact ⟨D, hcontext, hatomic⟩

/-- Select a primitive context before assembling all atoms, retaining its
source laws on the final context datum and its complete chart metadata.
The primitive construction and both laws are produced from the original
chart; the chosen atom fields are the ones installed in the final library.
Source: 04-calculus.tex:46–77,90–158; 11-counting.tex:838–871. -/
theorem atomicFramePackets_with_context_sourceRetention_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∃ Y : ∀ i : Fin A.count, AtomicFrameAtom X (A.atom i),
        ∃ D : TerminalFrameAtomicPacketData A,
          OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions D.context.data.uniform_forward_anchors ∧
          OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains D.context.data.uniform_forward_anchors ∧
          D.scaleCount = H.scaleCount ∧ D.freeCount = H.freeCount ∧
          D.ordinaryCount = H.ordinaryCount ∧ HEq D.signature H.signature ∧
          HEq D.point H.point ∧ HEq D.coordinates H.coordinates ∧
          D.Tag = OneRateLayers.FlagLift H.signature ∧
          HEq D.context X.field ∧ ∀ i : Fin A.count, HEq (D.atomic i) (Y i).field := by
  classical
  obtain ⟨X, hcut, hrebase, hsource, hXsource⟩ :=
    atomicFrameBase_with_sources_and_sourceRetention_exists H hlarge
  have hX : ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
      Nonempty (AtomicFrameAtom X (A.atom i)) := by
    intro i j word hi hj
    obtain ⟨Z, _⟩ := hXsource i j word hi hj
    exact ⟨Z⟩
  -- every atom on the frame
  have hatom : ∀ i, Nonempty (AtomicFrameAtom X (A.atom i)) := by
    intro i
    cases hi : A.atom i with
    | coordinate j => exact coordinateAtom_frame H X j
    | primitive j word =>
        by_cases hj : (H.input j).IsOrdinary
        · exact boundedCallAtom_frame H X i j word hi hj
        · exact largeCallAtom_frame H X hX i j word hi hj
    | affineExponential c v => exact affineExponentialAtom_frame H X c v
    | ordinaryAnalytic ar op slot =>
        have hargs := H.ordinary_arguments i
        rw [hi] at hargs
        exact ordinaryAnalyticAtom_frame H X ar op slot hargs
  let Y : ∀ i, AtomicFrameAtom X (A.atom i) := fun i => Classical.choice (hatom i)
  obtain ⟨D, hs, hk, hn, hF, hb, hC, hTag, hcontext, hatomic, hretain⟩ :=
    atomicFramePacketsOfAtoms_with_metadata_and_sourceRetention_exists H X Y
  obtain ⟨hDcut, hDrebase⟩ := hretain ⟨hcut, hrebase⟩
  exact ⟨X, hcut, hrebase, hsource, Y, D, hDcut, hDrebase,
    hs, hk, hn, hF, hb, hC, hTag, hcontext, hatomic⟩

/-- Actual atomic packets on one common frame of the selected chart.
Coordinate atoms are packets of their elementary flag forms, bounded-clock
calls and ordinary analytic atoms are ordinary analytic packets, large-clock
calls use their canonical primitive library, and affine exponentials are
current exponential monomials. All share one tag, background atlas,
lifted logarithms, real lift and free domain inside the common room. When an
atom is a jet of a large-clock call, the context and those atoms are chart-frame
packets of one chart frame, base packets of a frame library, and the other atoms
have full maps from the context with the factor-transport sidecar (the chart
route); otherwise every atom has a full map from the context.
Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–313,623–652;
10-terminal.tex:846–946. -/
theorem atomic_frame_packets_with_context_sourceRetention {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) :
    Nonempty (TerminalAtomicPacketData A) ∨
      ∃ D : TerminalFrameAtomicPacketData A,
        OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions D.context.data.uniform_forward_anchors ∧
        OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains D.context.data.uniform_forward_anchors := by
  classical
  by_cases hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary
  swap
  · refine Or.inl (atomicMapPackets_exists H ?_)
    intro i j word hi
    by_contra hj
    exact hlarge ⟨i, j, word, hi, hj⟩
  right
  obtain ⟨_, _, _, _, _, D, hcut, hrebase, _⟩ :=
    atomicFramePackets_with_context_sourceRetention_exists H hlarge
  exact ⟨D, hcut, hrebase⟩

/-- Actual atomic packets on one common frame of the selected chart.
Source: 11-counting.tex:838–871; 04-calculus.tex:95–158,245–313,623–652. -/
theorem atomic_frame_packets {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) :
    Nonempty (TerminalAtomicPacketData A) ∨ Nonempty (TerminalFrameAtomicPacketData A) := by
  rcases atomic_frame_packets_with_context_sourceRetention H with hmap | ⟨D, _, _⟩
  · exact Or.inl hmap
  · exact Or.inr ⟨D⟩

end Hilbert16.RawPackets
