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
import Hilbert16.LocalElimination.Source.ForwardCohortRoom
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.CommonChartExtension
import Hilbert16.RawPackets.Pending.JointChartFramePlannedResponse
import Hilbert16.RawPackets.PrimitiveChartSource
/-! # The chart frame of the atomic packets: context and large-clock calls

Source: 11-counting.tex:838–871; 04-calculus.tex:90–158; 02-flags.tex:842–880; 10-terminal.tex:846–946.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.RawPacketCovers Hilbert16.LocalElimination

/-- Keep the room property on the same selected chart as its cohort packets. -/
private def ChartFramedWithRoomLaw
    {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    (roomLaw : Set (Space k) → Prop) (A : PrimitiveFlagMap model C)
    (word : List (Fin a)) (array : PairedArray m n b) : Prop :=
  ∃ (E₀ : OneRateLayers.FlagChartExtension C) (V₀ : Set (Space k)), IsOpen V₀ ∧
    (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V₀) ∧
    roomLaw V₀ ∧
    ∀ E : OneRateLayers.FlagChartExtension C, E.Inside E₀ →
    ∀ V : Set (Space k), IsOpen V → V ⊆ V₀ →
      (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) →
      ∃ Q : ChartFramePacket A word E V,
        Q.core.tree.array = array ∧
        (∀ t, Q.core.transitionDomains t = []) ∧
        (∀ x, Q.core.labelDomains x = []) ∧
        (∀ u, Q.core.useDomains u = []) ∧ ChartFrameCohortSource Q array

/-- The primitive flag map of a large-clock call input, with its identity on the chart domain. -/
private theorem exists_largeClockInput {D m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : PrimitiveCall D} {C : RealFlagCoordinates F n b} {map : Space (n + k) → Space D}
    (roomLaw : Set (Space k) → Prop) (I : TerminalCallFlagInput P C map)
    (sources : match I with
      | .ordinary .. => True
      | .primitive input _ => ∀ word, ChartFramedWithRoomLaw roomLaw input word
          (P.primitive.library.packet m n k F b C input word).core.tree.array)
    (h : ¬ I.IsOrdinary) :
    ∃ input : PrimitiveFlagMap P.primitive.model C,
      (∀ x ∈ C.domain, input.arguments x = P.arguments (map x)) ∧
      ∀ word, ChartFramedWithRoomLaw roomLaw input word
        (P.primitive.library.packet m n k F b C input word).core.tree.array := by
  cases I with
  | ordinary => exact (h trivial).elim
  | primitive input identity => exact ⟨input, identity, sources⟩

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

/-- Retain the actual primitive library sources of the joint context and
of every large-clock atom, together with certified start restrictions and
same-index rebase domains on the selected context field's own packet datum.
The joint context keeps the original canonical array. Each finite request
and controlled family has its own choices of starts and working rooms.
Source: 04-calculus.tex:46–77,90–158; 11-counting.tex:838–871. -/
private theorem atomicFrameBase_with_roomLaw
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (roomLaw : Set (Space H.freeCount) → Prop)
    (common : ∀ V : LargeClockAtom H → Set (Space H.freeCount),
      (∀ i, roomLaw (V i)) → roomLaw (H.roomFree ∩ ⋂ i, V i))
    (sources : ∀ j, match H.input j with
      | .ordinary .. => True
      | .primitive input _ => ∀ word, ChartFramedWithRoomLaw roomLaw input word
          ((T.call j).primitive.library.packet H.scaleCount H.ordinaryCount H.freeCount
            H.signature H.point H.coordinates input word).core.tree.array)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, roomLaw X.freeRoom ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
        ∃ Y : AtomicFrameAtom X (A.atom i),
          Nonempty (PrimitiveChartFieldConstruction H.coordinates Y.field) := by
  classical
  have hβ : ∀ ib : LargeClockAtom H, ∃ j word,
      A.atom ib.1 = .primitive j word ∧ ¬ (H.input j).IsOrdinary := fun ib => ib.2
  choose jOf wordOf hOf using hβ
  have hin : ∀ ib : LargeClockAtom H,
      ∃ input : PrimitiveFlagMap (T.call (jOf ib)).primitive.model H.coordinates,
        (∀ x ∈ H.coordinates.domain, input.arguments x = (T.call (jOf ib)).arguments (H.map x)) ∧
        ∀ word, ChartFramedWithRoomLaw roomLaw input word
          ((T.call (jOf ib)).primitive.library.packet H.scaleCount H.ordinaryCount H.freeCount
            H.signature H.point H.coordinates input word).core.tree.array :=
    fun ib => exists_largeClockInput roomLaw (H.input (jOf ib)) (by
      cases hI : H.input (jOf ib) <;> simpa only [hI] using sources (jOf ib)) (hOf ib).2
  choose inputOf hinputOf hsourceOf using hin
  have hfr := fun ib : LargeClockAtom H =>
    hsourceOf ib (wordOf ib)
  dsimp only [ChartFramedWithRoomLaw] at hfr
  choose E₀ V₀ hV₀ hV₀tail hV₀law hpack using hfr
  obtain ⟨i₀, j₀, w₀, h₀, hn₀⟩ := hlarge
  let ib₀ : LargeClockAtom H := ⟨i₀, j₀, w₀, h₀, hn₀⟩
  have : Nonempty (LargeClockAtom H) := ⟨ib₀⟩
  obtain ⟨E, hEin, hEball⟩ :=
    flagChartExtension_inside_finite E₀ H.roomOrdinary_open H.roomOrdinary_contains
  obtain ⟨V, hVopen, hVtail, hVsub, hVroom, hVlaw⟩ : ∃ V : Set (Space H.freeCount), IsOpen V ∧
      (∀ᶠ q in atTop, (fun j => H.coordinates.reference q (Fin.natAdd H.ordinaryCount j)) ∈ V) ∧
      (∀ ib, V ⊆ V₀ ib) ∧ V ⊆ H.roomFree ∧ roomLaw V :=
    ⟨H.roomFree ∩ ⋂ ib, V₀ ib, H.roomFree_open.inter (isOpen_iInter_of_finite hV₀),
      (H.covered.and (Filter.eventually_all.2 hV₀tail)).mono fun _ hq =>
        ⟨hq.1.2, Set.mem_iInter.2 hq.2⟩,
      fun ib => Set.inter_subset_right.trans (Set.iInter_subset _ ib), Set.inter_subset_left,
      common V₀ hV₀law⟩
  choose Q hQarr hQtrans hQlabels hQuses hQsource using
    fun ib => hpack ib E (hEin ib) V hVopen (hVsub ib) hVtail
  let Y : LargeClockAtom H → FrameAtom (Q ib₀).core := fun ib =>
    chartFramePacket_frameAtom (Q ib) (Q ib₀)
  have hY : ∀ ib, ChartFrameRealized E V (Y ib).core := fun ib =>
    ⟨_, _, _, inputOf ib, wordOf ib, Q ib, rfl, (Q ib).comparisons,
      hQtrans ib, hQlabels ib, hQuses ib⟩
  obtain ⟨Q', hcut, hrebase, hQ'core, hQ'comp, hQ'states, hQ'eval, hresponse, hadmission⟩ :=
    jointChartFramePacket_with_plannedResponse_and_sourceRetention_exists
      (Q ib₀) (Q ib₀).comparisons (Q ib₀).states Y hY
      (hQsource ib₀) (fun ib => (hQsource ib).rawSource)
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
      plannedAdmission := hadmission
      plannedResponse := hresponse.context
      real := chartFramePacket_real Q'
      flag := chartFramePacket_flag Q'
      room := by
        intro x hx
        have hx' := (chartFramePacket_mem_realDomain Q' x).1 hx
        exact ⟨hEball (Metric.ball_subset_closedBall hx'.1), hVroom hx'.2⟩ }
  refine ⟨X, hVlaw, hcut, hrebase, ?_, ?_⟩
  · refine ⟨?_⟩
    apply PrimitiveChartFieldConstruction.ofPacket
      (T.call (jOf ib₀)).primitive.library (inputOf ib₀) (wordOf ib₀) E V Q'
      (chartFramePacket_real Q')
    exact (congrArg (fun core => core.tree.array) hQ'core).trans (hQarr ib₀)
  · intro i j word hi hni
    let ib : LargeClockAtom H := ⟨i, j, word, hi, hni⟩
    have hib : A.atom i = .primitive (jOf ib) (wordOf ib) := (hOf ib).1
    rw [hib]
    have hdom : ∀ x ∈ Q'.core.realDomain, x ∈ (Q ib).core.realDomain := fun x hx =>
      (chartFramePacket_mem_realDomain (Q ib) x).2 ((chartFramePacket_mem_realDomain Q' x).1 hx)
    refine ⟨{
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
      source := Sum.inl (PLift.up ⟨hY ib, (fun h => hQ'eval h ib), hresponse.reindex (fun _ : Unit => ib)⟩) }, ?_⟩
    exact ⟨PrimitiveChartFieldConstruction.ofPacket
      (T.call (jOf ib)).primitive.library (inputOf ib) (wordOf ib) E V (Q ib)
      (chartFramePacket_real (Q ib)) (hQarr ib)⟩

/-- Retain the actual primitive library sources of the joint context and
of every large-clock atom, together with certified start restrictions and
same-index rebase domains on the selected context field's own packet datum.
The joint context keeps the original canonical array. Each finite request
and controlled family has its own choices of starts and working rooms.
Source: 04-calculus.tex:46–77,90–158; 11-counting.tex:838–871. -/
theorem atomicFrameBase_with_sources_and_sourceRetention_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
        ∃ Y : AtomicFrameAtom X (A.atom i),
          Nonempty (PrimitiveChartFieldConstruction H.coordinates Y.field) := by
  have roomSources (j) : match H.input j with
    | .ordinary .. => True
    | .primitive input _ => ∀ word, ChartFramedWithRoomLaw (fun _ => True) input word
        ((T.call j).primitive.library.packet H.scaleCount H.ordinaryCount H.freeCount
          H.signature H.point H.coordinates input word).core.tree.array := by
    have h := H.chart_sources j
    cases hI : H.input j with
    | ordinary => trivial
    | primitive input identity =>
      intro word
      rw [hI] at h
      obtain ⟨E, V, openV, reference, supply⟩ := h word
      exact ⟨E, V, openV, reference, trivial, supply⟩
  obtain ⟨X, _, rest⟩ := atomicFrameBase_with_roomLaw H (fun _ => True)
    (fun _ _ => trivial) roomSources hlarge
  exact ⟨X, rest⟩

/-- Keep the forward free-room law of the actual joint context. The same
cohort witnesses supply that room and every large-clock packet in it.
Source: 03-separation.tex:78–112; 04-calculus.tex:90–158; 11-counting.tex:838–871. -/
theorem atomicFrameBase_with_forward_sources_and_sourceRetention_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (sources : ∀ j, match H.input j with
      | .ordinary .. => True
      | .primitive input _ => ∀ word, ForwardFreeRoomCohort input word
          ((T.call j).primitive.library.packet H.scaleCount H.ordinaryCount H.freeCount
            H.signature H.point H.coordinates input word).core.tree.array)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, RootForwardFreeRoom X.field.core ∧
      OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions X.field.data.uniform_forward_anchors ∧
      OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
        ∃ Y : AtomicFrameAtom X (A.atom i),
          Nonempty (PrimitiveChartFieldConstruction H.coordinates Y.field) := by
  classical
  letI : Fintype (LargeClockAtom H) := Fintype.ofFinite _
  have originalForward : ForwardFreeSet H.signature H.point H.coordinates.freeDomain :=
    parentRoom ▸ parentForward
  have roomSources (j) : match H.input j with
    | .ordinary .. => True
    | .primitive input _ => ∀ word,
        ChartFramedWithRoomLaw (ForwardFreeSet H.signature H.point) input word
          ((T.call j).primitive.library.packet H.scaleCount H.ordinaryCount H.freeCount
            H.signature H.point H.coordinates input word).core.tree.array := by
    have h := sources j
    cases hI : H.input j with
    | ordinary => trivial
    | primitive input identity =>
      intro word
      rw [hI] at h
      obtain ⟨E, V, openV, reference, forward, supply⟩ := h word
      exact ⟨E, V, openV, reference, forward originalForward, supply⟩
  obtain ⟨X, covered, rest⟩ := atomicFrameBase_with_roomLaw H
    (ForwardFreeSet H.signature H.point)
    (fun _ laws => parentForward.inter_iInter laws) roomSources hlarge
  have room : X.field.core.freeDomain = X.freeRoom := X.packet.freeDomain_frame
  have forward : RootForwardFreeRoom X.field.core := by
    change ForwardFreeSet H.signature H.point X.field.core.freeDomain
    rwa [room]
  exact ⟨X, forward, rest⟩

#print axioms atomicFrameBase_with_forward_sources_and_sourceRetention_exists

/-- Retain the actual primitive library sources of the joint context and
of every large-clock atom before forgetting their whole chart-frame fields.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871. -/
theorem atomicFrameBase_with_sources_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H,
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
        ∃ Y : AtomicFrameAtom X (A.atom i),
          Nonempty (PrimitiveChartFieldConstruction H.coordinates Y.field) := by
  obtain ⟨X, _, _, hX⟩ := atomicFrameBase_with_sources_and_sourceRetention_exists H hlarge
  exact ⟨X, hX⟩


/-- **The chart frame of a selected flag chart with a large-clock call.** If an atom is a jet of a
large-clock call, there is a chart-frame context of the chart in the common room such that every
atom that is a jet of a large-clock call is a chart-frame base packet on its frame (a packet of the
call's canonical primitive library, seeded at the context's states).
Source: 11-counting.tex:838–871; 04-calculus.tex:90–158; 02-flags.tex:842–880; 10-terminal.tex:846–946. -/
theorem atomicFrameBase_exists {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hlarge : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, ∀ i j word, A.atom i = .primitive j word →
      ¬ (H.input j).IsOrdinary → Nonempty (AtomicFrameAtom X (A.atom i)) := by
  obtain ⟨X, _, hX⟩ := atomicFrameBase_with_sources_exists H hlarge
  refine ⟨X, ?_⟩
  intro i j word hi hj
  obtain ⟨Y, _⟩ := hX i j word hi hj
  exact ⟨Y⟩

end Hilbert16.RawPackets
