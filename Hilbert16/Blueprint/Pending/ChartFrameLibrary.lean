import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.BaseFrameLibrary
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.Pending.ChartFrameLibraryJoin
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.Pending.ChartFrameLibrarySeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The frame library of finitely many chart-frame packets -/

noncomputable section

namespace Hilbert16.Blueprint

/- Assembly (F2 joint round). Members: the context `none` (`ChartFramePacket.toMember`, its plans have no
comparisons by `hcomparisons`) and each `Y x` (`ChartFrameRealized.nonempty_member` of `hY x`); a
member carries packet data, plans without comparisons, chart bounds, numerical column certificates
(`NumericalChartFrameColumnStructure`) and growth from a jet order its plans carry.
- (i) Preparation: `exists_chartFrameLibrary_join` (Pending/ChartFrameLibraryJoin.lean), the finite
  join over the index `Option β` of the members' planned working requests, which keeps the retained
  joins. Every member's planned working request at `R` refines `prepare R`, so `prepare R` has at least
  each member's planned jet order, which is at least its growth jet order: the finite-maximum jet order
  is part of the join.
- (ii) Seeds: `chartFrameLibrary_seeds` (Pending/ChartFrameLibrarySeeds.lean) at the states,
  `chartFrameLibrary_plannedSeeds` (Pending/ChartFrameLibraryPlannedSeeds.lean) on the planned families.
- Growth constants: `growthBound o := (M o).growthBound`, `contextGrowthBound := (M none).growthBound`;
  their shape invariance from the members (`ChartFrameMember.growthBound_sameShape`).
- (iii)–(v) Joint estimates: `chartFrameLibrary_estimates` (Pending/ChartFrameLibraryEstimates.lean;
  held until the frame-overlay ports of the frame layer); its common safe columns concatenate the
  members' numerical column certificates (`exists_common_columns_of_numerical_certificates`,
  NumericalColumn/CommonColumns.lean).
Source: 02-flags.tex:784–880; 03-separation.tex:78–112,149–204; 04-calculus.tex:90–158,280–313,407–429. -/
/-- **The frame library of finitely many chart-frame packets.** Over a context packet in the chart
frame of `E` and `V` whose plans have no comparisons and whose availability states are chart-frame
background evaluations on tests with the chart rooms at planned requests, finitely many packets on
its frame, each the core of a chart-frame packet whose plans have no comparisons and each evaluated
on the test of every context state with the state's lifts as a chart-frame background evaluation,
form with the context a base frame library, at some preparation, with the chart seed condition on
every base packet. The context and members retain evaluations on the literal
installed response for each controlled planned family.
Source: 02-flags.tex:842–880; 03-separation.tex:78–112,149–204; 04-calculus.tex:90–158,280–313,407–429. -/
theorem exists_chartFrameLibrary {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cr : RealFlagCoordinates F n b} {a₀ : ℕ} {K₀ : ScalarKernel a₀}
    {model₀ : PrimitiveCertificate K₀} {A₀ : PrimitiveFlagMap model₀ Cr} {word₀ : List (Fin a₀)}
    {E : OneRateLayers.FlagChartExtension Cr} {V : Set (Space k)} (Q₀ : ChartFramePacket A₀ word₀ E V)
    (hcomparisons : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).comparisons = [])
    (hstates : ∀ h : Q₀.data.availability.History,
      ChartFrameBackgroundEvaluation E Q₀.regular
          ((Q₀.data.availability.state h).evaluation ()) ∧
        OneRateLayers.ChartTestRooms E ((Q₀.data.availability.state h).family.test ()) ∧
        ∃ R₀, (Q₀.data.availability.state h).request = (Q₀.data.plan R₀).working)
    {β : Type} [Finite β] (Y : β → FrameAtom Q₀.core)
    (hY : ∀ x, ChartFrameRealized E V (Y x).core)
    (hseed : ∀ h : Q₀.data.availability.History, ∀ x : β,
      ∃ Ev : PacketEvaluation (Y x).core
          ((Q₀.data.availability.state h).family.test ()),
        Ev.lift = ((Q₀.data.availability.state h).evaluation ()).lift ∧
          ChartFrameBackgroundEvaluation E Q₀.regular Ev)
    (hcontext : ChartFramePlannedResponse Q₀.regular Q₀.data (fun _ : Empty => Q₀.core))
    (hresponse : ∀ x, ChartFramePlannedResponse Q₀.regular Q₀.data
      (fun _ : Unit => (Y x).core)) :
    ∃ (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)),
      BaseFrameLibrary Q₀.data
        (fun o : Option β => chartFrameSource E Q₀.regular
          (Option.elim o (FrameAtom.context Q₀.core) Y))
        prepare refines := by
  classical
  have hmem : ∀ o : Option β, Nonempty (ChartFrameMember E Q₀.regular
      (Option.elim o (FrameAtom.context Q₀.core) Y).core) := by
    intro o
    cases o with
    | none => exact ⟨Q₀.toMember hcomparisons Q₀.regular⟩
    | some x => exact (hY x).nonempty_member Q₀.regular
  let M : ∀ o : Option β, ChartFrameMember E Q₀.regular
      (Option.elim o (FrameAtom.context Q₀.core) Y).core := fun o => Classical.choice (hmem o)
  obtain ⟨prepare, refines, hprepare, hjoins, hheld⟩ := exists_chartFrameLibrary_join_held Q₀.core M
  obtain ⟨hseeds, hcontextSeeds⟩ := chartFrameLibrary_seeds Q₀ hstates Y hseed prepare refines
  exact ⟨prepare, refines,
    { recipe := fun o => SeedRecipe.base _ prepare refines o
      context_cutoff_values := Q₀.cutoff_values
      cutoff_values := fun o => (M o).cutoff_values
      growthBound := fun o => (M o).growthBound
      seeds := hseeds
      contextSource := none
      contextSource_core := rfl
      contextGrowthBound := (M none).growthBound
      growthBound_sameShape := fun o => (M o).growthBound_sameShape
      contextGrowthBound_sameShape := (M none).growthBound_sameShape
      contextSeeds := hcontextSeeds
      plannedSeeds := chartFrameLibrary_plannedSeeds Q₀ hcomparisons Y hY hcontext hresponse
      prepare_joinControls := hjoins
      prepare_held := hheld
      estimates := chartFrameLibrary_estimates Q₀ Y M prepare refines hprepare },
    fun _ => rfl⟩

end Hilbert16.Blueprint
