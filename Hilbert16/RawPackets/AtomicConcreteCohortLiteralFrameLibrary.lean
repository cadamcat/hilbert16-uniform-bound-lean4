import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.NumericalColumn.ChartFrameLibraryJoinLiteral
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.Pending.ChartFrameLibraryJoin
import Hilbert16.Blueprint.Pending.ChartFrameLibrarySeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicCohortFrameLibrary
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # Libraries retaining the literal preparation of their original members

Source: `03-separation.tex:78–112,149–204`;
`04-calculus.tex:90–158,280–313`; `11-counting.tex:838–871`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.RawPacketCovers

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

/-- Assemble the full retained cohort with the actual context data and each
original packet's whole data. The same members determine one covering list and its literal joining
preparation before the library is assembled. The context's installed response
and history supply their planned and state seeds.
Source: `03-separation.tex:78–112,149–204`;
`04-calculus.tex:90–158,280–313`; `11-counting.tex:838–871`. -/
theorem AtomicFrameCohortConcretePlanSources.exists_library_with_literalPreparation
    (sources : AtomicFrameCohortConcretePlanSources P) :
    ∃ M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
        (Option.elim o (FrameAtom.context X.packet.core) P.member).core,
      HEq (M none).data X.packet.data ∧
      (∀ i : P.Index, HEq (M (some i)).data (sources.original i).packet.data) ∧
      ∃ (l : List (Option P.Index))
        (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
          PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
        (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
          R.Refines (prepare R))
        (L : FrameLibraryData X.packet.data
          (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
            (Option.elim o (FrameAtom.context X.packet.core) P.member)) prepare refines
          (fun o : Option P.Index => Option.elim o (FrameAtom.context X.packet.core) P.member)),
        (∀ o : Option P.Index, o ∈ l) ∧
        (∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
          prepare R = l.foldr
            (fun o acc => Hilbert16.OwningSymbols.unionReq
              ((M o).data.plan R).working acc) R) ∧
        (∀ o R, ((M o).data.plan R).working.Refines (prepare R)) ∧
        (∀ o, L.recipe o = SeedRecipe.base
          (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
            (Option.elim o (FrameAtom.context X.packet.core) P.member)) prepare refines o) ∧
        L.contextSource = none ∧
        (∀ o, L.growthBound o = (M o).growthBound) ∧
        L.contextGrowthBound = (M none).growthBound := by
  classical
  letI := P.finite
  let hcore : ∀ i : P.Index,
      (sources.original i).packet.core = (P.member i).core := fun i =>
    (sources.original_core i).trans (P.member_core i).symm
  let member : ∀ i : P.Index,
      ChartFrameMember X.extension X.packet.regular (P.member i).core := fun i =>
    hcore i ▸ (sources.original i).packet.toMember
      (sources.original i).packet.comparisons X.packet.regular
  have hdata : ∀ i : P.Index,
      HEq (member i).data (sources.original i).packet.data := by
    intro i
    have hc := hcore i
    change HEq (hc ▸ (sources.original i).packet.toMember
      (sources.original i).packet.comparisons X.packet.regular).data _
    generalize (P.member i).core = C at hc ⊢
    subst C
    exact HEq.rfl
  let M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
      (Option.elim o (FrameAtom.context X.packet.core) P.member).core := fun o =>
    match o with
    | none => X.packet.toMember X.comparisons X.packet.regular
    | some i => member i
  obtain ⟨l, prepare, refines, hcover, hliteral, hprepare, hjoins⟩ :=
    exists_chartFrameLibrary_join_literal M
  obtain ⟨hseeds, hcontext⟩ := chartFrameLibrary_seeds X.packet X.states P.member
    P.history prepare refines
  let L : FrameLibraryData X.packet.data
      (fun o : Option P.Index => chartFrameSource X.extension X.packet.regular
        (Option.elim o (FrameAtom.context X.packet.core) P.member)) prepare refines
      (fun o : Option P.Index => Option.elim o (FrameAtom.context X.packet.core) P.member) :=
    { recipe := fun o => SeedRecipe.base _ prepare refines o
      context_cutoff_values := X.packet.cutoff_values
      cutoff_values := fun o => (M o).cutoff_values
      growthBound := fun o => (M o).growthBound
      seeds := hseeds
      contextSource := none
      contextSource_core := rfl
      contextGrowthBound := (M none).growthBound
      growthBound_sameShape := fun o => (M o).growthBound_sameShape
      contextGrowthBound_sameShape := (M none).growthBound_sameShape
      contextSeeds := hcontext
      plannedSeeds := P.selected_plannedSeeds P.member id (fun _ => rfl)
      prepare_joinControls := hjoins
      prepare_held := chartFrameLibrary_join_held X.packet.core M l hliteral
      estimates := chartFrameLibrary_estimates X.packet P.member M prepare refines hprepare }
  exact ⟨M, HEq.rfl, hdata, l, prepare, refines, L, hcover, hliteral, hprepare, fun _ => rfl,
    rfl, fun _ => rfl, rfl⟩

end Hilbert16.RawPackets
