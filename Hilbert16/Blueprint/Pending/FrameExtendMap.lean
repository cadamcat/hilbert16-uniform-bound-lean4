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
/-! # A packet with a full map from a library packet joins the frame library

Source: 03-separation.tex:93–103,142–147,149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- **A packet with a full map from a library packet joins the library.** Let `c` be a packet of a
frame library and `M` a full map, with the factor-transport sidecar, from the core of `c` to a packet
`Y` on the frame, whose growth constant and preparation read only the shape of a request, over a
library whose growth constants do too. With `w R` the map's side need at the growth constant of `c`
at the map's preparation, the library extended by `Y` is again a frame library over the same base
packets, with growth constants of the same kind, at a preparation that contains the old one, the
map's preparation of `R` with the side weight raised by `w R`, and the old preparation of that
request (so that the old estimates hold on the map's base families). The recipe of `Y` applies the
map to the result of `c`'s recipe at the map's preparation. `hc` lets the map's source be any core
equal to that of `c` (`P := (W c).core`, `hc := rfl`). A map from the context itself is
`FrameLibraryData.extend_context_map`.
Source: 03-separation.tex:93–103,142–147,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem FrameLibraryData.extend_map {C : PacketCore Tag F n b} {D : PacketData C} {β : Type}
    {Src : β → SeededFrameAtom C} {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W) (c : ι)
    {P : PacketCore Tag F n b} (hc : (W c).core = P) (Y : FrameAtom C)
    (M : PreparedPacketEvaluationMap P Y.core) (hM : PreparedScaleLossTransport M)
    (hYcutoff : ∀ c r s, (Y.core.cutoff c).value r = (Y.core.cutoff c).value s)
    (hMinv : M.GrowthControlInvariant) (hLinv : L.GrowthControlInvariant) :
    ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R)),
      (∀ R : PacketRequest m n k b, (prepare R).Refines (prepare' R) ∧
        (M.prepare (R.raiseSideWeight
          (M.sideNeed R (L.growthBound c (M.prepare R))))).Refines (prepare' R) ∧
        (prepare (M.prepare (R.raiseSideWeight
          (M.sideNeed R (L.growthBound c (M.prepare R)))))).Refines (prepare' R)) ∧
      ∃ L' : FrameLibraryData D Src prepare' refines' (fun o => Option.elim o Y W),
        L'.GrowthControlInvariant := by
  classical
  let R₁ : PacketRequest m n k b → PacketRequest m n k b := fun R =>
    M.prepare (M.raised (L.growthBound c) R)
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
  obtain ⟨ρ, σ, hσ, hseeds⟩ := FrameMaps.seedRecipe_map_exists D (L.recipe c) hc Y M
    (fun R => M.sideNeed R (L.growthBound c (M.prepare R))) prepare' refines' hsrc
  have hest := FrameMaps.frameMapEstimates_exists D Src prepare refines W L (some c) hc Y M hM
    hMinv hLinv prepare' refines' hprep hsrc ρ σ hσ
  refine ⟨prepare', refines', fun R => ⟨hprep R, hmap R, hsrc R⟩, ⟨{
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
    estimates := hest }, ?_⟩⟩
  unfold FrameLibraryData.GrowthControlInvariant
  refine ⟨fun o R R' h => ?_, hLinv.2⟩
  cases o with
  | none =>
      show M.growthTransport R (L.growthBound c (M.prepare R)) =
        M.growthTransport R' (L.growthBound c (M.prepare R'))
      rw [(hMinv R R' h).1, hLinv.1 c _ _ (hMinv R R' h).2]
  | some i => exact hLinv.1 i R R' h

end Hilbert16.Blueprint
