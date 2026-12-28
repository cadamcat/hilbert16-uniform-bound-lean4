import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # A frame library reindexed along an equivalence of its index types

Source: 03-separation.tex:149–204; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Joint estimates depend only on their four functional arguments: the tuples of packets, of
recipes (transported along an equality of the packet tuples), of growth constants and of the members
that keep their cutoff branches. -/
private lemma recipeOverlayFrameEstimates_congr {C : PacketCore Tag F n b} {D : PacketData C}
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} {s : ℕ}
    {Y Y' : Fin s → FrameAtom C} (hY : Y' = Y)
    {ρ : ∀ e, SeedRecipe Src prepare refines (Y e)}
    {ρ' : ∀ e, SeedRecipe Src prepare refines (Y' e)} (hρ : ∀ e, HEq (ρ' e) (ρ e))
    {g g' : Fin s → PacketRequest m n k b → ℝ} (hg : g' = g)
    {keeps keeps' : Fin s → Prop} (hk : keeps' = keeps)
    (H : RecipeOverlayFrameEstimates D Src prepare refines s Y ρ g keeps) :
    RecipeOverlayFrameEstimates D Src prepare refines s Y' ρ' g' keeps' := by
  subst hY
  have hρ' : ρ' = ρ := funext fun e => eq_of_heq (hρ e)
  subst hρ'
  subst hg
  subst hk
  exact H

/- Proof sketch. Copy every field along `e`: `recipe i' := L.recipe (e i')`, `growthBound i' :=
L.growthBound (e i')`, `seeds i' := L.seeds (e i')`, the context fields (`contextSource`,
`contextSource_core`, `contextGrowthBound`, `contextGrowthBound_sameShape`, `contextSeeds`) unchanged,
`growthBound_sameShape i' := L.growthBound_sameShape (e i')`. For `estimates s index'`, use
`L.estimates s (fun x => Option.map e (index' x))`: the members
`Option.elim (Option.map e o) (FrameAtom.context C) W = Option.elim o (FrameAtom.context C) (W ∘ e)`,
the recipes `SeedRecipe.withContext _ L.recipe (Option.map e o) = SeedRecipe.withContext _ (L.recipe ∘ e) o`
and the growth constants agree by `cases o` (both `rfl` after `cases`), so the estimates are the same
proposition (rewrite with `funext` of the three families before `exact`).
Source: 03-separation.tex:149–204; 04-calculus.tex:245–313. -/
/-- **Reindexing a frame library.** The packets of a frame library, read along an equivalence of index
types, form a frame library over the same base packets at the same preparation.
Source: 03-separation.tex:149–204; 04-calculus.tex:245–313. -/
theorem frameLibraryData_reindex {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C} {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι ι' : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
    (e : ι' ≃ ι) :
    Nonempty (FrameLibraryData D Src prepare refines (fun i' => W (e i'))) := by
  refine ⟨{ recipe := fun i' => L.recipe (e i')
            context_cutoff_values := L.context_cutoff_values
            cutoff_values := fun i' => L.cutoff_values (e i')
            growthBound := fun i' => L.growthBound (e i')
            seeds := fun i' => L.seeds (e i')
            contextSource := L.contextSource
            contextSource_core := L.contextSource_core
            contextGrowthBound := L.contextGrowthBound
            growthBound_sameShape := ?_
            contextGrowthBound_sameShape := L.contextGrowthBound_sameShape
            contextSeeds := L.contextSeeds
            plannedSeeds := L.plannedSeeds
            prepare_joinControls := L.prepare_joinControls
            prepare_held := L.prepare_held
            estimates := ?_ }⟩
  · intro i' R R' hRR'
    exact L.growthBound_sameShape (e i') R R' hRR'
  · intro s index
    refine recipeOverlayFrameEstimates_congr ?_ ?_ ?_ ?_
      (L.estimates s (fun x => Option.map e (index x)))
    · funext x
      cases hx : index x <;> rfl
    · intro x
      cases hx : index x <;> rfl
    · funext x
      cases hx : index x <;> rfl
    · funext x
      cases index x <;> simp

end Hilbert16.FrameMaps
