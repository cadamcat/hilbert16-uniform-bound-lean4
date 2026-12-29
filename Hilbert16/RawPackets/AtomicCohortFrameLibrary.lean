import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.Blueprint.Pending.ChartFrameLibraryJoin
import Hilbert16.Blueprint.FlagCalculus.FramePackage.BaseFrameLibrary
import Hilbert16.Blueprint.Pending.ChartFrameLibrarySeeds
import Hilbert16.Blueprint.NumericalColumn.ChartFramePlannedSeedsOfCommonCohort
/-! # Chart-frame libraries selected from a retained atomic cohort

Exact member-core identities reindex one installed context response into the
selected chart sources. Repeated selections use that same response.
Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,90–158`;
`11-counting.tex:838–871`.
-/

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

end Hilbert16.RawPackets
