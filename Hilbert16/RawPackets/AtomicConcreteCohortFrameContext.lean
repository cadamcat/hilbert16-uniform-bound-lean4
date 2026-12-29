import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartFixedRoomExists
import Hilbert16.RawPackets.JointCohortFramePacket
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.OrdinaryPacketPackages.Pending.CommonChartExtensionComplex
import Hilbert16.RawPackets.JointFrameAdmission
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

end Hilbert16.RawPackets
