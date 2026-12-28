import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.InitialChartTraceList
import Hilbert16.CleanRoom.Calculus.RootWideFrame
import Hilbert16.CleanRoom.Calculus.TraceChartCopies
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
/-! # The initial chart and its swept primitive members

Each selected trace appends its own packet to the initial chart. The
marks are inherited from the frame, and the reply preserves the native
safe windows on the common room.
Source: `04-calculus.tex:95–127,223–241,1121–1133`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData

variable {a m n k v : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {G : PrimitiveFlagMap model D} {word : List (Fin a)} {E : FlagChartExtension D} {V : Set (Space k)}
  (hm : 0 < m) (opened : IsOpen V) (free : V ⊆ D.freeDomain)

local notation "L" => initialChartCore D hm E V opened free

/-- The constant chart can start a list on its native safe windows. -/
theorem sweptListed_initialChart (frame : RootFrame D L) (anchors : PacketRegimeWitness L) :
    SweptListedLaw L (fun _ : Fin 1 => FrameAtom.context L) := by
  obtain ⟨chart, near, service, one, reads⟩ := frame.roomService_oneCeiling anchors
  have finite := initialChart_finiteListLaw service
    (reads (fun _ _ _ t _ r => ⟨⟨t, r.contains, rfl⟩, EventuallyEq.rfl⟩) chart.carrier) 1
  exact SweptListedLaw.of_empty finite one anchors 0 rfl (fun _ _ _ alike => requestGrowthBound_sameShape E alike)
    (constantAnswers chart 1) (fun _ => rfl)

/-- An actual chart member whose plans supply swept replies appends to
that same list, with its marks, room and raw packet unchanged. -/
theorem sweptListed_initialChart_append {T : Fin v → FrameAtom L} (law : SweptListedLaw L T)
    (U : ChartFramePacket G word E V)
    (plans : ∀ chart : ServedChart L, ∃ g : PacketRequest m n k b → ℝ,
      (∀ P Q, P.SameGrowthShape Q → g P = g Q) ∧
      Nonempty (SweptOwnPlans chart (initialChartAtom hm opened free U) g))
    (copies : ∀ sign α, let g := U.core.raw sign α
      ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    (injective : Function.Injective U.core.primitiveLift) (pruned : ZeroPrefixPruned U.core) :
    SweptListedLaw L (Fin.snoc (α := fun _ => FrameAtom L) T (initialChartAtom hm opened free U)) := by
  let Z := initialChartAtom hm opened free U
  refine law.appendSwept Z (fun sign ν r t => copies sign (PacketLabel.leaf m ν) t r) ?_
    (fun order => coherence_of_injective_lift Z.core injective (order := order)) plans
    (initialChartAtom_realDomain hm opened free U).le pruned
  intro chart read
  refine ReadsAtMarks.of_rawCopies (V := chart) read Z fun sign α _ t' y r => ?_
  obtain ⟨s, tag, domain, value⟩ := copies sign α t' r.representative
  exact ⟨⟨s, domain.symm ▸ r.contains, tag⟩, EventuallyEq.of_eq value.symm⟩

#print axioms sweptListed_initialChart
#print axioms sweptListed_initialChart_append

end Hilbert16.CleanRoom.JointGrowth
