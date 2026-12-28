import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedInitialReserveClass
import Hilbert16.CleanRoom.Calculus.PreparedRouteCanonicalRecord
import Hilbert16.CleanRoom.Calculus.PreparedRouteListedOn
import Hilbert16.CleanRoom.Calculus.RootWideFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
/-! # The selected answers and windows of a prepared list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {order : ℕ} {members : Fin v → FrameAtom C}

/-- The list and the chart's window service share a chart and coherence order.
The reserve class is paid by the same answers as the short-window replies.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241,795–823`. -/
structure SelectedPreparedList (V : ServedChart C) (near : ℕ → Set (ComplexSpace n))
    (order : ℕ) (members : Fin v → FrameAtom C) where
  law : PreparedFiniteListLaw (fun _ _ => True) V near order members
  windows : ChartWindowService V
  growth : Fin v → PacketRequest m n k b → ℝ
  growth_shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R
  answers : PreparedListAnswers V members growth (fun _ _ => True)
  short : answers.ShortWindows
  reserve_bound : answers.toCanonical.InitialClassesWithReserveBound

/-- An original list starts with reserve zero on its selected chart.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241`. -/
def SelectedPreparedList.ofUnreserved {room : Set (ComplexSpace n)}
    (law : FiniteListLaw V room order members) (windows : ChartWindowService V)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (answers : ListAnswers V members growth) (short : answers.ShortWindows) :
    SelectedPreparedList V (fun _ => room) order members := by
  let prepared := ListAnswers.withPreparedReply (fun _ _ => True) answers
  have short' : prepared.ShortWindows :=
    LaterWordsDraft.ListAnswers.ShortWindows.withPreparedReply (LaterWords := fun _ _ => True) short
  exact ⟨⟨PreparedRoomServices.of_fixed law.service, law.background_marks, law.marks, law.reads,
      law.coherent, ⟨growth, shape, prepared, short'⟩, law.inside, law.zero_pruned⟩,
    windows, growth, shape, prepared, short', prepared.toCanonical.initialClassesWith_of_fixed 0 (fun _ => le_rfl)⟩

/-- Read visible occurrences of the selected list using its stored answers. -/
theorem SelectedPreparedList.listed (S : SelectedPreparedList V near order members)
    {s : ℕ} {X : Fin s → PacketCore Tag F n b} (index : Fin s → Fin v)
    (core : ∀ e, (members (index e)).core = X e) (covers : ∀ e, C.realDomain ⊆ (members e).core.realDomain) :
    PreparedListedOn (fun _ _ => True) V near order X :=
  ⟨v, members, index, core, covers, { S.law with answered := ⟨S.growth, S.growth_shape, S.answers, S.short⟩ }⟩

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside

/-- The constant context of a primitive chart has a selected list, a frame
datum at its marks and a bounded window service on the same chart.
Source: `04-calculus.tex:34–77,141–158,223–241,662–673`. -/
theorem selectedPreparedList_initialChart (frame : RootFrame D K)
    (anchors : PacketRegimeWitness K) :
    ∃ (V : ServedChart K) (near : Set (ComplexSpace n)),
      ∃ (_selected : SelectedPreparedList V (fun _ => near) 0 (fun _ : Fin 1 => FrameAtom.context K))
        (datum : PacketData K), FrameDatum V datum ∧ datum.coherenceOrder = 0 := by
  obtain ⟨chart, near, service, one, root, marks, coherence, power, read⟩ := frame.roomService_frame anchors
  have windows := root.chartWindowService (eq_of_heq marks) coherence power.le anchors
  have reads : ReadsAtMarks chart.carrier chart.mark K :=
    read (fun _ _ _ t _ r => ⟨⟨t, r.contains, rfl⟩, EventuallyEq.rfl⟩) chart.carrier
  let answers := constantAnswers chart 1
  have finite := initialChart_finiteListLaw service reads 1
  have shape (_e : Fin 1) (Q R : PacketRequest m n k b) (same : Q.SameGrowthShape R) :
      requestGrowthBound E Q = requestGrowthBound E R :=
    requestGrowthBound_sameShape E same
  obtain ⟨datum, atFrame, datumOrder, _⟩ :=
    answers.frameDatum_exists_one shape 0 rfl anchors 0 (finite.coherent 0)
      service one (roomServicePaths_of_marks reads (finite.marks 0) finite.background_marks)
  exact ⟨chart, near, SelectedPreparedList.ofUnreserved finite windows shape answers
    (answers.shortWindows_of_empty (fun _ => rfl)), datum, atFrame, datumOrder⟩

#print axioms SelectedPreparedList.ofUnreserved
#print axioms SelectedPreparedList.listed
#print axioms selectedPreparedList_initialChart

end Hilbert16.CleanRoom.JointGrowth
