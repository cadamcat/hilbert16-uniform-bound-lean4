import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Base
import Hilbert16.Blueprint.FlagCalculus.FramePackage.BaseFrameLibrary
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameSource
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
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
import Hilbert16.Blueprint.Pending.ChartFrameLibrarySeeds
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # A chart-frame library from common planned seeds -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. Use the context and each realized member to choose the same
finite family of ChartFrameMembers as in exists_chartFrameLibrary.
Use exists_chartFrameLibrary_join for the preparation and retained joins,
chartFrameLibrary_seeds for the state seeds, and chartFrameLibrary_estimates
for estimates. Install hplanned in the plannedSeeds field of the result. -/
/-- Common planned seeds and the state seeds assemble a chart-frame library.
Source: 02-flags.tex:842–880; 03-separation.tex:78–112,149–204;
04-calculus.tex:90–158,280–313,407–429. -/
theorem exists_chartFrameLibrary_of_plannedSeeds {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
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
    (hplanned : FramePlannedSeeds Q₀.data
      (fun o : Option β => chartFrameSource E Q₀.regular
        (Option.elim o (FrameAtom.context Q₀.core) Y))) :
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
  obtain ⟨hseeds, hcontext⟩ := chartFrameLibrary_seeds Q₀ hstates Y hseed prepare refines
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
      contextSeeds := hcontext
      plannedSeeds := hplanned
      prepare_joinControls := hjoins
      prepare_held := hheld
      estimates := chartFrameLibrary_estimates Q₀ Y M prepare refines hprepare },
    fun _ => rfl⟩

end Hilbert16.Blueprint
