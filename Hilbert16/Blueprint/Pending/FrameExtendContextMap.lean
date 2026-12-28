import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.ExtensionKeepsHeld
import Hilbert16.FrameMaps.Pending.KeepsJoins
import Hilbert16.FrameMaps.Pending.MapEstimates
import Hilbert16.FrameMaps.Pending.MapRecipe
import Hilbert16.FramePolynomial.Recipes
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
/-! # A packet with a full map from the context joins the frame library

Source: 03-separation.tex:93–103,142–147,149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- **A packet with a full map from the context joins the library.** Let `M` be a full map, with
the factor-transport sidecar, from the context to a packet `Y` on the frame, whose growth constant and
preparation read only the shape of a request, over a library whose growth constants do too. With
`w R` the map's side need at the context's growth constant at the map's preparation, the library
extended by `Y` is again a frame library over the same base packets, with growth constants of the
same kind, at a preparation that contains the old one, the map's preparation of `R` with the side
weight raised by `w R`, and the old preparation of that request (so that the joint estimates of the
context hold on the map's base families). The recipe of `Y` has the context's base packet as source
and applies the map to the given evaluation of the context weakened to the map's preparation; its
state seeds are the context's.
Source: 03-separation.tex:93–103,142–147,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem FrameLibraryData.extend_context_map {C : PacketCore Tag F n b} {D : PacketData C}
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W)
    (Y : FrameAtom C) (M : PreparedPacketEvaluationMap C Y.core)
    (hM : PreparedScaleLossTransport M)
    (hYcutoff : ∀ c r s, (Y.core.cutoff c).value r = (Y.core.cutoff c).value s)
    (hMinv : M.GrowthControlInvariant) (hLinv : L.GrowthControlInvariant) :
    ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
      (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R) ∧
        (M.prepare (R.raiseSideWeight
          (M.sideNeed R (L.contextGrowthBound (M.prepare R))))).Refines (prepare' R) ∧
        (prepare (M.prepare (R.raiseSideWeight
          (M.sideNeed R (L.contextGrowthBound (M.prepare R)))))).Refines (prepare' R)) ∧
      ∃ L' : FrameLibraryData D Src prepare' refines' (fun o => Option.elim o Y W),
        L'.GrowthControlInvariant := by
  classical
  let R₁ : PacketRequest m n k b → PacketRequest m n k b := fun R =>
    M.prepare (M.raised L.contextGrowthBound R)
  let prepare' : PacketRequest m n k b → PacketRequest m n k b := fun R =>
    OwningSymbols.unionReq (OwningSymbols.unionReq (prepare R) (R₁ R)) (prepare (R₁ R))
  have hprep : ∀ R, (prepare R).Refines (prepare' R) := fun R =>
    (OwningSymbols.unionReq_refines_left _ _).trans (OwningSymbols.unionReq_refines_left _ _)
  have hmap : ∀ R, (R₁ R).Refines (prepare' R) := fun R =>
    (OwningSymbols.unionReq_refines_right _ _).trans (OwningSymbols.unionReq_refines_left _ _)
  have hsrc : ∀ R, (prepare (R₁ R)).Refines (prepare' R) := fun R =>
    OwningSymbols.unionReq_refines_right _ _
  have refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R) :=
    fun R => (refines R).trans (hprep R)
  obtain ⟨ρ, σ, hσ, hseeds⟩ := FrameMaps.seedRecipe_map_exists D
    (SeedRecipe.context Src prepare refines L.contextSource) rfl Y M
    (fun R => M.sideNeed R (L.contextGrowthBound (M.prepare R))) prepare' refines' hsrc
  have hest := FrameMaps.frameMapEstimates_exists D Src prepare refines W L none rfl Y M hM
    hMinv hLinv prepare' refines' hprep hsrc ρ σ hσ
  refine ⟨prepare', refines', fun R => ⟨hprep R, hmap R, hsrc R⟩, ⟨{
    recipe := SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)
    context_cutoff_values := L.context_cutoff_values
    cutoff_values := fun o => by
      cases o with
      | none => exact hYcutoff
      | some i => exact L.cutoff_values i
    growthBound := fun o => Option.elim o
      (fun R => M.growthTransport R (L.contextGrowthBound (M.prepare R))) L.growthBound
    seeds := fun o => match o with
      | none => hseeds L.contextSeeds
      | some i => FrameStateSeeds.mono (L.recipe i) hprep (L.seeds i)
    contextSource := L.contextSource
    contextSource_core := L.contextSource_core
    contextGrowthBound := L.contextGrowthBound
    growthBound_sameShape := fun o R R' h => match o with
      | none => ((hMinv R R' h).1 _).trans
          (congrArg (M.growthTransport R') (hLinv.2 _ _ (hMinv R R' h).2))
      | some i => hLinv.1 i R R' h
    contextGrowthBound_sameShape := hLinv.2
    contextSeeds := L.contextSeeds
    plannedSeeds := L.plannedSeeds
    prepare_joinControls := by
      have hR₁ : PreparationKeepsJoins R₁ := FrameMaps.preparationKeepsJoins_of_same R₁
        (fun X Y => M.prepare_transitions (M.raised L.contextGrowthBound X) (M.raised L.contextGrowthBound Y)) fun R =>
        ⟨(M.controlsSame _).retainedJoins, (M.controlsSame _).maximumJoinEpsilon,
          (M.controlsSame _).normalizations⟩
      exact FrameMaps.preparationKeepsJoins_union
        (FrameMaps.preparationKeepsJoins_union L.prepare_joinControls hR₁)
        (FrameMaps.preparationKeepsJoins_comp L.prepare_joinControls hR₁)
    prepare_held := FrameMaps.extensionPreparation_keepsHeld L.prepare_held L.prepare_joinControls M L.contextGrowthBound
    estimates := hest }, ?_⟩⟩
  unfold FrameLibraryData.GrowthControlInvariant
  refine ⟨fun o R R' h => ?_, hLinv.2⟩
  cases o with
  | none =>
      show M.growthTransport R (L.contextGrowthBound (M.prepare R)) =
        M.growthTransport R' (L.contextGrowthBound (M.prepare R'))
      rw [(hMinv R R' h).1, hLinv.2 _ _ (hMinv R R' h).2]
  | some i => exact hLinv.1 i R R' h

end Hilbert16.Blueprint
