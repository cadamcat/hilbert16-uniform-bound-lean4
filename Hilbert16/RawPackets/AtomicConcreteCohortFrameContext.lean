import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OrdinaryPacketPackages.Pending.CommonChartExtensionComplex
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartFixedRoomExists
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.FrameCohortResponseInstallation
import Hilbert16.RawPackets.JointCohortFramePacket
import Hilbert16.RawPackets.JointFrameAdmission
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.CommonChartExtension
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
/-! # Concrete original plans in the atomic chart context

Source: 11-counting.tex:838–871; 04-calculus.tex:90–158; 02-flags.tex:842–880; 10-terminal.tex:846–946.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers

/-- The primitive flag map of a large-clock call input, with its identity on the chart domain. -/
private theorem exists_largeClockInput {D m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : PrimitiveCall D} {C : RealFlagCoordinates F n b} {map : Space (n + k) → Space D}
    (I : TerminalCallFlagInput P C map) (h : ¬ I.IsOrdinary) :
    ∃ input : PrimitiveFlagMap P.primitive.model C,
      ∀ x ∈ C.domain, input.arguments x = P.arguments (map x) := by
  cases I with
  | ordinary => exact (h trivial).elim
  | primitive input identity => exact ⟨input, identity⟩

section ChartFramePackets

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    {a₀ : ℕ} {K₀ : ScalarKernel a₀} {model₀ : PrimitiveCertificate K₀}
    {A₀ : PrimitiveFlagMap model₀ C} {word₀ : List (Fin a₀)}
    {E : Hilbert16.OneRateLayers.FlagChartExtension C} {V : Set (Space k)}

/-- The real function of a chart-frame packet is real: it is the actual real kernel jet. -/
private theorem chartFramePacket_real (Q : ChartFramePacket A₀ word₀ E V) :
    ∀ x ∈ Q.core.realDomain, (Q.core.realFunction x).im = 0 := by
  intro x hx
  rw [← Q.core.realFunction_identity x hx, Q.actual_jet x hx]
  exact Complex.ofReal_im _

/-- The value of a chart-frame packet as a real field is the actual kernel jet. -/
private theorem chartFramePacket_value (Q : ChartFramePacket A₀ word₀ E V)
    {x : Space (n + k)} (hx : x ∈ Q.core.realDomain) :
    (Elimination.RealPacketField.ofCore Q.core Q.data (chartFramePacket_real Q)).value x =
      independentJet word₀ K₀.transfer (A₀.arguments x) := by
  show (Q.core.realFunction x).re = _
  rw [← Q.core.realFunction_identity x hx, Q.actual_jet x hx]
  exact Complex.ofReal_re _

/-- The real domain of a chart-frame packet is the ordinary ball of the extension times the free
domain. -/
private theorem chartFramePacket_mem_realDomain (Q : ChartFramePacket A₀ word₀ E V)
    (x : Space (n + k)) :
    x ∈ Q.core.realDomain ↔ (fun j => x (Fin.castAdd k j)) ∈ Metric.ball b E.radius ∧
      (fun j => x (Fin.natAdd n j)) ∈ V := by
  rw [Q.core.real_domain_product, Q.ordinaryDomain_frame, Q.freeDomain_frame]

/-- A chart-frame packet as a real field has the chart's flag. -/
private theorem chartFramePacket_flag (Q : ChartFramePacket A₀ word₀ E V) :
    FieldFlagIdentity
      (Elimination.RealPacketField.ofCore Q.core Q.data (chartFramePacket_real Q)) C where
  domain := Q.chart_domain
  scales := fun x hx => funext fun i =>
    (Elimination.RealPacketField.scale_eq_realScale _ hx i).trans
      ((Q.core.realScale_identity x hx i).trans (Q.scale_identity x hx i))
  backgrounds := Q.background_identity
  covered := Q.reference_covered

/-- Two packets in one chart frame have literally equal frame data. -/
private def chartFramePacket_frameAtom {a₁ : ℕ} {K₁ : ScalarKernel a₁}
    {model₁ : PrimitiveCertificate K₁} {A₁ : PrimitiveFlagMap model₁ C} {word₁ : List (Fin a₁)}
    (Q : ChartFramePacket A₀ word₀ E V) (Q₁ : ChartFramePacket A₁ word₁ E V) :
    FrameAtom Q₁.core where
  core := Q.core
  backgroundAtlas_frame := Q.backgroundAtlas_frame.trans Q₁.backgroundAtlas_frame.symm
  background_frame := by
    funext sign j l
    rw [Q.core.background_raw_identity, Q₁.core.background_raw_identity,
      Q.backgroundAtlas_frame.trans Q₁.backgroundAtlas_frame.symm]
  logarithm_frame := Q.logarithm_frame.trans Q₁.logarithm_frame.symm
  realLift_frame := Q.realLift_frame.trans Q₁.realLift_frame.symm
  freeDomain_frame := Q.freeDomain_frame.trans Q₁.freeDomain_frame.symm

end ChartFramePackets

/-- The large-clock atoms of a selected flag chart. -/
private abbrev LargeClockAtom {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) : Type :=
  {i : Fin A.count // ∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary}

/-- Select the original concrete dispersals and their fixed plan rooms before
the common chart and free room, then retain the same restricted packets through the joint
context, its cohort and the whole real fields of the large-clock atoms.
The sources belong to the libraries of the actual calls.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem atomicFrameBase_of_concretePlanSources_with_jointRooms {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, ∃ P : AtomicFrameCohort X,
      ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        (letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  classical
  have hβ : ∀ ib : LargeClockAtom H, ∃ j word,
      A.atom ib.1 = .primitive j word ∧ ¬ (H.input j).IsOrdinary := fun ib => ib.2
  choose jOf wordOf hOf using hβ
  have hin : ∀ ib : LargeClockAtom H,
      ∃ input : PrimitiveFlagMap (T.call (jOf ib)).primitive.model H.coordinates,
        ∀ x ∈ H.coordinates.domain, input.arguments x = (T.call (jOf ib)).arguments (H.map x) :=
    fun ib => exists_largeClockInput (H.input (jOf ib)) (hOf ib).2
  choose inputOf hinputOf using hin
  have hfr := fun ib : LargeClockAtom H =>
    sourceLibraries (jOf ib) (hOf ib).2 _ _ _ _ _ H.coordinates (inputOf ib) (wordOf ib)
  dsimp only [ChartFramedWithConcretePlanSource] at hfr
  choose E₀ X₀ hOrigin hpack using hfr
  choose O hOfixed hOopen hOgerm using
    fun ib => (hOrigin ib).exists_fixedRoom
  let V₀ := fun ib => (X₀ ib).freeDomain
  have hV₀ := fun ib => (X₀ ib).freeDomain_open
  have hV₀tail := fun ib => (X₀ ib).reference_free
  obtain ⟨i₀, j₀, w₀, h₀, hn₀⟩ := hlarge
  let ib₀ : LargeClockAtom H := ⟨i₀, j₀, w₀, h₀, hn₀⟩
  have : Nonempty (LargeClockAtom H) := ⟨ib₀⟩
  obtain ⟨E, hEin, hEball, hEfixed⟩ :=
    flagChartExtension_inside_finite_complex E₀ O hOopen hOgerm
      H.roomOrdinary_open H.roomOrdinary_contains
  obtain ⟨V, hVopen, hVtail, hVsub, hVroom⟩ : ∃ V : Set (Space H.freeCount), IsOpen V ∧
      (∀ᶠ q in atTop, (fun j => H.coordinates.reference q (Fin.natAdd H.ordinaryCount j)) ∈ V) ∧
      (∀ ib, V ⊆ V₀ ib) ∧ V ⊆ H.roomFree :=
    ⟨H.roomFree ∩ ⋂ ib, V₀ ib, H.roomFree_open.inter (isOpen_iInter_of_finite hV₀),
      (H.covered.and (Filter.eventually_all.2 hV₀tail)).mono fun _ hq =>
        ⟨hq.1.2, Set.mem_iInter.2 hq.2⟩,
      fun ib => Set.inter_subset_right.trans (Set.iInter_subset _ ib), Set.inter_subset_left⟩
  choose Q hQarr hQtrans hQlabels hQuses hQtrace using
    fun ib => hpack ib E (hEin ib) V hVopen (hVsub ib) hVtail
  let trace := fun ib => Classical.choice (hQtrace ib)
  let hQsource := fun ib => (trace ib).source
  let Y : LargeClockAtom H → FrameAtom (Q ib₀).core := fun ib =>
    chartFramePacket_frameAtom (Q ib) (Q ib₀)
  have hY : ∀ ib, ChartFrameRealized E V (Y ib).core := fun ib =>
    ⟨_, _, _, inputOf ib, wordOf ib, Q ib, rfl, (Q ib).comparisons, hQtrans ib, hQlabels ib, hQuses ib⟩
  obtain ⟨Q', hcore, hQ'comp, hQ'states, hQ'eval, hplan, hjoint,
      members, hmembers, _, hresponse⟩ :=
    jointChartFramePacket_of_cohortSource_with_roomProvenance (Q ib₀) (hQsource ib₀)
      (Q ib₀).comparisons (Q ib₀).states Y hY (fun ib => (hQsource ib).rawSource)
  let X : AtomicFrameContext H := {
      extension := E
      freeRoom := V
      arity := (T.call (jOf ib₀)).argumentCount
      kernel := (T.call (jOf ib₀)).primitive.kernel
      model := (T.call (jOf ib₀)).primitive.model
      flagMap := inputOf ib₀
      word := wordOf ib₀
      packet := Q'
      comparisons := hQ'comp
      states := hQ'states
      plannedAdmission := jointFrame_admits_chartRooms (Q ib₀) (hQsource ib₀)
        (fun ib => (Y ib).core) Q' hcore hplan
      plannedResponse := hresponse.context
      real := chartFramePacket_real Q'
      flag := chartFramePacket_flag Q'
      room := by
        intro x hx
        have hx' := (chartFramePacket_mem_realDomain Q' x).1 hx
        exact ⟨hEball (Metric.ball_subset_closedBall hx'.1), hVroom hx'.2⟩ }
  let P : AtomicFrameCohort X := {
    Index := LargeClockAtom H
    finite := inferInstance
    base := Q ib₀
    baseArray := (T.call (jOf ib₀)).primitive.library.packet _ _ _ _ _
      H.coordinates (inputOf ib₀) (wordOf ib₀) |>.core.tree.array
    base_array := hQarr ib₀
    baseSource := hQsource ib₀
    original := fun ib => (Y ib).core
    originalArray := fun ib => (T.call (jOf ib)).primitive.library.packet _ _ _ _ _
      H.coordinates (inputOf ib) (wordOf ib) |>.core.tree.array
    original_array := hQarr
    rawSource := fun ib => (hQsource ib).rawSource
    member := members
    member_core := hmembers
    joint_core := hcore
    plan_provenance := hplan
    realized := fun ib => by rw [hmembers ib]; exact hY ib
    history := fun h ib => by rw [hmembers ib]; exact hQ'eval h ib
    response := hresponse }
  let sources : AtomicFrameCohortConcretePlanSources P := {
    original := fun ib => {
      call := jOf ib
      input := inputOf ib
      input_identity := hinputOf ib
      word := wordOf ib
      originalExtension := E₀ ib
      dispersal := X₀ ib
      origin := hOrigin ib
      packet := Q ib
      trace := trace ib
      real := chartFramePacket_real (Q ib) }
    original_core := fun _ => rfl
    original_array := fun _ => rfl
    base_index := ib₀
    base_packet := HEq.rfl
    base_core_data := rfl
    base_array := rfl }
  let rooms : AtomicFrameCohortConcretePlanFixedRooms sources := {
    room := O
    fixed := hOfixed
    chart_inside := hEfixed }
  refine ⟨X, P, sources, ⟨rooms⟩, hjoint, ?_⟩
  intro i j word hi hni
  let ib : LargeClockAtom H := ⟨i, j, word, hi, hni⟩
  have hib : A.atom i = .primitive (jOf ib) (wordOf ib) := (hOf ib).1
  rw [hib]
  have hdom : ∀ x ∈ Q'.core.realDomain, x ∈ (Q ib).core.realDomain := fun x hx =>
    (chartFramePacket_mem_realDomain (Q ib) x).2 ((chartFramePacket_mem_realDomain Q' x).1 hx)
  exact ⟨{
    toAtomicFrameAtom := {
      field :=
        Elimination.RealPacketField.ofCore (Q ib).core (Q ib).data (chartFramePacket_real (Q ib))
      flag := chartFramePacket_flag (Q ib)
      cutoff_values := (Q ib).cutoff_values
      backgroundAtlas := (chartFramePacket_frameAtom (Q ib) Q').backgroundAtlas_frame
      background := (chartFramePacket_frameAtom (Q ib) Q').background_frame
      logarithm := (chartFramePacket_frameAtom (Q ib) Q').logarithm_frame
      lift := (chartFramePacket_frameAtom (Q ib) Q').realLift_frame
      free_domain := (chartFramePacket_frameAtom (Q ib) Q').freeDomain_frame
      input_room := hdom
      value := by
        intro x hx _
        refine (chartFramePacket_value (Q ib) (hdom x hx)).trans ?_
        exact congrArg (independentJet (wordOf ib) (T.call (jOf ib)).primitive.kernel.transfer)
          (hinputOf ib x ((Q ib).chart_domain (hdom x hx)))
      source := Sum.inl (PLift.up ⟨hY ib, (fun h => hQ'eval h ib), by
        change ChartFramePlannedResponse Q'.regular Q'.data (fun _ : Unit => (Q ib).core)
        have hmember := hresponse.reindex (fun _ : Unit => ib)
        simpa only [hmembers ib, Y, chartFramePacket_frameAtom] using hmember⟩) }
    chart_member := by
      intro _ _
      exact ⟨ib, hmembers ib⟩ }, ib, rfl, rfl⟩


/-- Select the original concrete dispersals and their fixed plan rooms before
the common chart and free room, then retain the same restricted packets through the joint
context, its cohort and the whole real fields of the large-clock atoms.
The sources belong to the libraries of the actual calls.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem atomicFrameBase_of_concretePlanSources_with_fixedRooms {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, ∃ P : AtomicFrameCohort X,
      ∃ sources : AtomicFrameCohortConcretePlanSources P,
        Nonempty (AtomicFrameCohortConcretePlanFixedRooms sources) ∧
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, P, sources, hrooms, _, h⟩ :=
    atomicFrameBase_of_concretePlanSources_with_jointRooms H sourceLibraries hlarge
  exact ⟨X, P, sources, hrooms, h⟩

/-- Select the original concrete dispersals before the common chart and
free room, then retain the same restricted packets through the joint
context, its cohort and the whole real fields of the large-clock atoms.
The sources belong to the libraries of the actual calls.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem atomicFrameBase_of_concretePlanSources {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (sourceLibraries : ∀ j, ¬ (H.input j).IsOrdinary →
      PrimitiveLibraryConcretePlanSources (T.call j).primitive.library)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, ∃ P : AtomicFrameCohort X,
      ∃ sources : AtomicFrameCohortConcretePlanSources P,
        ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
          ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
            A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
              Y.field = (sources.original ib).field := by
  obtain ⟨X, P, sources, _, h⟩ :=
    atomicFrameBase_of_concretePlanSources_with_fixedRooms H sourceLibraries hlarge
  exact ⟨X, P, sources, h⟩

end Hilbert16.RawPackets
