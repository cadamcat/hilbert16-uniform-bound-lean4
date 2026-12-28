import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems

/-!
# `FrameLibraryData`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A frame library over the context `D` and the base packets `Src` at the preparation `prepare`:
a source-seed recipe for every library packet, label growth constants depending only on the
request, seeds at the context's states; the context itself, with its base packet among `Src`
(the source of its seed condition), its growth constants and its seeds; and joint estimates of
every finite tuple of library packets and the context (`none`), repetitions allowed, at the
overlays of the planned requests with `prepare`.
Source: 03-separation.tex:93–103,149–172,174–204; 04-calculus.tex:95–127,280–313. -/
structure FrameLibraryData {C : PacketCore Tag F n b} (D : PacketData C) {β : Type}
    (Src : β → SeededFrameAtom C) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) where
  recipe : ∀ i, SeedRecipe Src prepare refines (W i)
  /-- The context's cutoff values do not depend on their representative.
  Source: `03-separation.tex:174–204`; `04-calculus.tex:90–127`. -/
  context_cutoff_values : ∀ c r s, (C.cutoff c).value r = (C.cutoff c).value s
  /-- The library members have single-valued cutoff functions.
  Source: `03-separation.tex:174–204`; `04-calculus.tex:90–127`. -/
  cutoff_values : ∀ i c r s, ((W i).core.cutoff c).value r = ((W i).core.cutoff c).value s
  growthBound : ι → PacketRequest m n k b → ℝ
  seeds : ∀ i, FrameStateSeeds D Src prepare refines (recipe i)
  contextSource : β
  contextSource_core : (Src contextSource).core = C
  contextGrowthBound : PacketRequest m n k b → ℝ
  /-- The growth constants read only the shape of a request (labels, uses, transitions, words),
  not its numerical controls. Source: 03-separation.tex:93–103,149–172; 04-calculus.tex:245–313. -/
  growthBound_sameShape : ∀ (i : ι) (R R' : PacketRequest m n k b), R.SameGrowthShape R' →
    growthBound i R = growthBound i R'
  contextGrowthBound_sameShape : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' →
    contextGrowthBound R = contextGrowthBound R'
  contextSeeds : FrameStateSeeds D Src prepare refines
    (SeedRecipe.context Src prepare refines contextSource)
  /-- Seeds of every base packet at the context's planned families, on one response of the context.
  Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,95–127. -/
  plannedSeeds : FramePlannedSeeds D Src
  /-- The preparation keeps the retained joins and their epsilons and adds only normalizations vanishing
  up to every retained join. It preserves the originating band of each transition.
  Source: `03-separation.tex:106–112,132–147,1107–1115,1211–1287`,
  `04-calculus.tex:34–42,291–313`. -/
  prepare_joinControls : PreparationKeepsJoins prepare
  /-- The preparation keeps the held items and their entering prefixes.
  Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–304. -/
  prepare_held : PreparationKeepsHeld C prepare
  estimates : ∀ (s : ℕ) (index : Fin s → Option ι),
    RecipeOverlayFrameEstimates D Src prepare refines s
      (fun e => Option.elim (index e) (FrameAtom.context C) W)
      (fun e => SeedRecipe.withContext (SeedRecipe.context Src prepare refines contextSource)
        recipe (index e))
      (fun e => Option.elim (index e) contextGrowthBound growthBound)
      (fun e => index e = none)
