import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.ExtensionKeepsHeld
import Hilbert16.FrameMaps.Pending.KeepsJoins
import Hilbert16.FrameMaps.Pending.MapEstimates
import Hilbert16.FrameMaps.Pending.MapRecipe
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.Recipes
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
/-! # Map extensions at their literal library preparation

Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FrameMaps
open Hilbert16.Blueprint Hilbert16.FramePolynomial
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The three requests used by a map extension: the old preparation,
the raised map preparation, and the old preparation of that source request. -/
def frameMapLibraryPreparation {P Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap P Q) (G : PacketRequest m n k b → ℝ)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  let R₁ := M.prepare (M.raised G R)
  OwningSymbols.unionReq (OwningSymbols.unionReq (prepare R) R₁) (prepare R₁)

/-- Each of the three requests preserves word inclusion. -/
theorem frameMapLibraryPreparation_readsWords {C D : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C D) (G : PacketRequest m n k b → ℝ)
    {prepare : PacketRequest m n k b → PacketRequest m n k b} (words : PreparationReadsWords prepare) :
    PreparationReadsWords (frameMapLibraryPreparation M G prepare) := by
  intro R U subset
  let source := fun V => M.prepare (M.raised G V)
  have exactWords (V : PacketRequest m n k b) : (source V).derivatives = V.derivatives :=
    (M.controlsSame (M.raised G V)).derivatives
  have sourceSubset : (source R).derivatives ⊆ (source U).derivatives := by
    rw [exactWords, exactWords]
    exact subset
  change ((prepare R).derivatives ∪ (source R).derivatives) ∪ (prepare (source R)).derivatives ⊆
    ((prepare U).derivatives ∪ (source U).derivatives) ∪ (prepare (source U)).derivatives
  exact Finset.union_subset_union (Finset.union_subset_union (words subset) sourceSubset) (words sourceSubset)

/-- Extend a library at its literal three-branch preparation. The old
sources, growth functions, planned seeds and context source are retained.
All estimates and seeds belong to this same extended library.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem frameLibrary_extend_map_literal_with_recipes {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C} {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W) (c : ι)
    {P : PacketCore Tag F n b} (hc : (W c).core = P) (Y : FrameAtom C)
    (M : PreparedPacketEvaluationMap P Y.core) (hM : PreparedScaleLossTransport M)
    (hYcutoff : ∀ c r s, (Y.core.cutoff c).value r = (Y.core.cutoff c).value s)
    (hMinv : M.GrowthControlInvariant) (hLinv : L.GrowthControlInvariant) :
    let prepare' := frameMapLibraryPreparation M (L.growthBound c) prepare
    ∃ refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R),
      (∀ R, (prepare R).Refines (prepare' R) ∧
        (M.prepare (M.raised (L.growthBound c) R)).Refines (prepare' R) ∧
        (prepare (M.prepare (M.raised (L.growthBound c) R))).Refines (prepare' R)) ∧
      ∃ L' : FrameLibraryData D Src prepare' refines' (fun o => Option.elim o Y W),
        L'.GrowthControlInvariant ∧
        L'.contextSource = L.contextSource ∧
        L'.contextGrowthBound = L.contextGrowthBound ∧
        L'.plannedSeeds = L.plannedSeeds ∧
        (∀ i, L'.growthBound (some i) = L.growthBound i) ∧
        L'.growthBound none = (fun R => M.growthTransport R (L.growthBound c (M.prepare R))) ∧
        (∀ i, (L'.recipe (some i)).sourceCount = (L.recipe i).sourceCount ∧
          HEq (L'.recipe (some i)).source (L.recipe i).source) ∧
        ∀ maps, LiteralFrameLibrary maps L → maps M → LiteralFrameLibrary maps L' := by
  classical
  let R₁ : PacketRequest m n k b → PacketRequest m n k b := fun R =>
    M.prepare (M.raised (L.growthBound c) R)
  let prepare' := frameMapLibraryPreparation M (L.growthBound c) prepare
  have hprep : ∀ R, (prepare R).Refines (prepare' R) := fun R =>
    (OwningSymbols.unionReq_refines_left _ _).trans (OwningSymbols.unionReq_refines_left _ _)
  have hmap : ∀ R, (R₁ R).Refines (prepare' R) := fun R =>
    (OwningSymbols.unionReq_refines_right _ _).trans (OwningSymbols.unionReq_refines_left _ _)
  have hsrc : ∀ R, (prepare (R₁ R)).Refines (prepare' R) := fun R =>
    OwningSymbols.unionReq_refines_right _ _
  have refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R) :=
    fun R => (refines R).trans (hprep R)
  let w := fun R => M.sideNeed R (L.growthBound c (M.prepare R))
  let ρ := literalMapSeedRecipe (L.recipe c) hc Y M w prepare' refines' hsrc
  obtain ⟨σ, hσ, hseeds⟩ := literalMapSeedRecipe_sources D (L.recipe c) hc Y M w prepare' refines' hsrc
  have hest := FrameMaps.frameMapEstimates_exists D Src prepare refines W L (some c) hc Y M hM
    hMinv hLinv prepare' refines' hprep hsrc ρ σ hσ
  refine ⟨refines', (fun R => ⟨hprep R, hmap R, hsrc R⟩), ⟨{
    recipe := SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)
    context_cutoff_values := L.context_cutoff_values
    cutoff_values := fun o => by
      cases o with
      | none => exact hYcutoff
      | some i => exact L.cutoff_values i
    growthBound := fun o => Option.elim o
      (fun R => M.growthTransport R (L.growthBound c (M.prepare R))) L.growthBound
    seeds := fun o => match o with
      | none => hseeds (L.seeds c)
      | some i => FrameStateSeeds.mono (L.recipe i) hprep (L.seeds i)
    contextSource := L.contextSource
    contextSource_core := L.contextSource_core
    contextGrowthBound := L.contextGrowthBound
    growthBound_sameShape := fun o R R' h => match o with
      | none => ((hMinv R R' h).1 _).trans
          (congrArg (M.growthTransport R') (hLinv.1 c _ _ (hMinv R R' h).2))
      | some i => hLinv.1 i R R' h
    contextGrowthBound_sameShape := hLinv.2
    contextSeeds := L.contextSeeds
    plannedSeeds := L.plannedSeeds
    prepare_joinControls := by
      have hR₁ : PreparationKeepsJoins R₁ := FrameMaps.preparationKeepsJoins_of_same R₁
        (fun X Y => M.prepare_transitions (M.raised (L.growthBound c) X) (M.raised (L.growthBound c) Y)) fun R =>
        ⟨(M.controlsSame _).retainedJoins, (M.controlsSame _).maximumJoinEpsilon,
          (M.controlsSame _).normalizations⟩
      exact FrameMaps.preparationKeepsJoins_union
        (FrameMaps.preparationKeepsJoins_union L.prepare_joinControls hR₁)
        (FrameMaps.preparationKeepsJoins_comp L.prepare_joinControls hR₁)
    prepare_held := FrameMaps.extensionPreparation_keepsHeld L.prepare_held L.prepare_joinControls M (L.growthBound c)
    estimates := hest }, ?_, rfl, rfl, rfl, (fun _ => rfl), rfl, (fun _ => ⟨rfl, HEq.rfl⟩), ?_⟩⟩
  · unfold FrameLibraryData.GrowthControlInvariant
    refine ⟨fun o R R' h => ?_, hLinv.2⟩
    cases o with
    | none =>
        show M.growthTransport R (L.growthBound c (M.prepare R)) =
          M.growthTransport R' (L.growthBound c (M.prepare R'))
        rw [(hMinv R R' h).1, hLinv.1 c _ _ (hMinv R R' h).2]
    | some i => exact hLinv.1 i R R' h
  · intro maps source actual o
    cases o with
    | none => exact LiteralSeedRecipe.map (L.recipe c) hc Y M w prepare' refines' hsrc (source c) actual
    | some i => exact LiteralSeedRecipe.mono (L.recipe i) hprep (source i)

/-- The map extension retains the previous library's preparation and growth. -/
theorem frameLibrary_extend_map_literal {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C} {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W) (c : ι)
    {P : PacketCore Tag F n b} (hc : (W c).core = P) (Y : FrameAtom C)
    (M : PreparedPacketEvaluationMap P Y.core) (hM : PreparedScaleLossTransport M)
    (hYcutoff : ∀ c r s, (Y.core.cutoff c).value r = (Y.core.cutoff c).value s)
    (hMinv : M.GrowthControlInvariant) (hLinv : L.GrowthControlInvariant) :
    let prepare' := frameMapLibraryPreparation M (L.growthBound c) prepare
    ∃ refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R),
      (∀ R, (prepare R).Refines (prepare' R) ∧
        (M.prepare (M.raised (L.growthBound c) R)).Refines (prepare' R) ∧
        (prepare (M.prepare (M.raised (L.growthBound c) R))).Refines (prepare' R)) ∧
      ∃ L' : FrameLibraryData D Src prepare' refines' (fun o => Option.elim o Y W),
        L'.GrowthControlInvariant ∧
        L'.contextSource = L.contextSource ∧
        L'.contextGrowthBound = L.contextGrowthBound ∧
        L'.plannedSeeds = L.plannedSeeds ∧
        (∀ i, L'.growthBound (some i) = L.growthBound i) ∧
        L'.growthBound none = (fun R => M.growthTransport R (L.growthBound c (M.prepare R))) ∧
        ∀ i, (L'.recipe (some i)).sourceCount = (L.recipe i).sourceCount ∧
          HEq (L'.recipe (some i)).source (L.recipe i).source := by
  obtain ⟨refines', hprep, L', hinv, hcontext, hcontextGrowth, hseeds, hold, hnew, hrecipe, _⟩ :=
    frameLibrary_extend_map_literal_with_recipes L c hc Y M hM hYcutoff hMinv hLinv
  exact ⟨refines', hprep, L', hinv, hcontext, hcontextGrowth, hseeds, hold, hnew, hrecipe⟩



end Hilbert16.FrameMaps
