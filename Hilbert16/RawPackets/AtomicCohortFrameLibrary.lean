import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.BaseFrameLibrary
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.NumericalColumn.ChartFrameLibraryFromPlannedSeeds
import Hilbert16.Blueprint.NumericalColumn.ChartFramePlannedSeedsOfCommonCohort
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Chart-frame libraries selected from a retained atomic cohort

Exact member-core identities reindex one installed context response into the
selected chart sources. Repeated selections use that same response.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`;
`11-counting.tex:838–871`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H}

/-- Selections by exact core identity retain the context's single installed
response, its rooms and background evaluations, and each selected member's
actual response lifts. Source: `03-separation.tex:78–112`;
`04-calculus.tex:46–77,90–158`. -/
theorem AtomicFrameCohort.selected_plannedSeeds (P : AtomicFrameCohort X)
    {β : Type} (Y : β → FrameAtom X.packet.core) (select : β → P.Index)
    (hcore : ∀ x, (Y x).core = (P.member (select x)).core) :
    FramePlannedSeeds X.packet.data
      (fun o : Option β => chartFrameSource X.extension X.packet.regular
        (Option.elim o (FrameAtom.context X.packet.core) Y)) := by
  apply chartFrameLibrary_plannedSeeds_of_commonCohort X.packet Y
    (fun i => (P.member i).core) select hcore
  intro R κ family hcov hrooms seed
  obtain ⟨window, hrooms', hbg, hmember⟩ := P.response R κ family hcov hrooms seed
  exact ⟨X.packet.data.planned_response R κ family hcov hrooms seed,
    window, hbg, hrooms', hmember⟩

/-- The finite selected members assemble their library from the retained
common response and history seeds of this same context.
Source: `02-flags.tex:842–880`; `03-separation.tex:78–112,149–204`;
`04-calculus.tex:90–158,280–313`. -/
theorem AtomicFrameCohort.exists_selected_library (P : AtomicFrameCohort X)
    {β : Type} [Finite β] (Y : β → FrameAtom X.packet.core)
    (select : β → P.Index)
    (hcore : ∀ x, (Y x).core = (P.member (select x)).core) :
    ∃ (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
        PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
      (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        R.Refines (prepare R)),
      BaseFrameLibrary X.packet.data
        (fun o : Option β => chartFrameSource X.extension X.packet.regular
          (Option.elim o (FrameAtom.context X.packet.core) Y)) prepare refines := by
  apply exists_chartFrameLibrary_of_plannedSeeds X.packet X.comparisons X.states Y
  · intro x
    rw [hcore x]
    exact P.realized (select x)
  · intro h x
    rw [hcore x]
    exact P.history h (select x)
  · exact P.selected_plannedSeeds Y select hcore

/-- Chart alternatives of selected atomic packets identify members of the
same retained cohort. Source: `04-calculus.tex:90–158`;
`11-counting.tex:838–871`. -/
theorem AtomicFrameCohortAtom.selected_member (P : AtomicFrameCohort X)
    (Y : ∀ i, AtomicFrameCohortAtom P (A.atom i))
    (x : {i : Fin A.count // ∃ c, (Y i).toAtomicFrameAtom.source = Sum.inl c}) :
    P.Contains (Y x.1).toAtomicFrameAtom.field.core := by
  obtain ⟨c, hc⟩ := x.2
  exact (Y x.1).chart_member c hc

end Hilbert16.RawPackets
