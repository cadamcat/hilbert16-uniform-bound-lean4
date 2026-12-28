import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.KeepsJoins
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedPlan
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.JointRequestKeepsHeld
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CanonicalCutJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyRecipe
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.ItemGuardLibraryEstimates
import Hilbert16.FramePolynomial.Pending.PayloadLibraryEstimates
import Hilbert16.FramePolynomial.Recipes
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Polynomial payload libraries at literal preparations

Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Extend the given library by the polynomial payload atom at the literal
union of its old preparation and its preparation of the canonical context cut.
The original library, context and growth functions are fixed before that cut.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77,95–127,245–313. -/
def framePolyPayloadLibraryData {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (X : ItemDomainLists m n b) :
    let Q := fun R => frameContextSourceRequest C (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound R)
    let prepare' := fun R => OwningSymbols.unionReq (prepare R) (prepare (Q R))
    let refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R) :=
      fun R => (refines R).trans (OwningSymbols.unionReq_refines_left (prepare R) (prepare (Q R)))
    FrameLibraryData D Src prepare' refines' (fun o => Option.elim o (framePolyPayloadAtom A p X) W) := by
  classical
  intro Q prepare' refines'
  let g := framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound
  let joint := framePolyCanonicalCutJoint A p
    (fun e => L.growthBound (index e))
    (fun e R R' h => L.growthBound_sameShape (index e) R R' h)
    L.contextGrowthBound L.contextGrowthBound_sameShape
  have hginv := joint.1
  have hQ := joint.2.1
  have hQjoin := joint.2.2.1
  have hrule := joint.2.2.2
  have hprep : ∀ R, (prepare R).Refines (prepare' R) :=
    fun R => OwningSymbols.unionReq_refines_left (prepare R) (prepare (Q R))
  have hQprep : ∀ R, (prepare (Q R)).Refines (prepare' R) :=
    fun R => OwningSymbols.unionReq_refines_right (prepare R) (prepare (Q R))
  let recipe := literalPolynomialSeedRecipe D Src prepare refines W L A index hindex p
    prepare' refines' Q hQ hQprep
  let ρ₀ := recipe.val
  let σ := Classical.choose recipe.property
  have hspec := Classical.choose_spec recipe.property
  let ρ₁ := framePolyGuardedRecipe A p ρ₀
  let ρ := framePolyPayloadRecipe A p X ρ₁
  have hseeds : FrameStateSeeds D Src prepare' refines' ρ :=
    ItemGuard.recipe_seeds ρ₁ (framePolyPayloadLists A p X)
      (ItemGuard.recipe_seeds ρ₀ (framePolyInitialSourceDomains A p) hspec.2.2)
  let sources := fun (N : ℕ) (source : Fin N → β) =>
    ∃ σ : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin N,
      (∀ e y, source (σ (some ⟨e, y⟩)) = (L.recipe (index e)).source y) ∧
        source (σ none) = L.contextSource
  have hsources : sources ρ.sourceCount ρ.source :=
    ItemGuard.recipe_sources ρ₁ (framePolyPayloadLists A p X) sources
      (ItemGuard.recipe_sources ρ₀ (framePolyInitialSourceDomains A p) sources ⟨σ, hspec.1, hspec.2.1⟩)
  have hest :=
    framePolyPayloadEstimates_of_productRule D Src prepare refines W L A index hindex p X
      Q g hQ hrule prepare' refines' hprep hQprep ρ (Classical.choose hsources)
      (Classical.choose_spec hsources).1 (Classical.choose_spec hsources).2
  have hcutoff : ∀ (c : (framePolyAtom A p).core.Cutoff) r s,
      ((framePolyAtom A p).core.cutoff c).value r = ((framePolyAtom A p).core.cutoff c).value s := by
    rintro (c | ⟨e, c⟩) r s
    · exact L.context_cutoff_values c r s
    · have hvalues := L.cutoff_values (index e)
      rw [hindex e] at hvalues
      exact hvalues c r s
  have hQkeeps : PreparationKeepsJoins Q :=
    FrameMaps.preparationKeepsJoins_of_same Q
      (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
      hQjoin
  exact {
    recipe := SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)
    context_cutoff_values := L.context_cutoff_values
    cutoff_values := fun o => by
      cases o with
      | none =>
          exact ItemGuard.atom_cutoffValues (framePolyGuardedAtom A p) (framePolyPayloadLists A p X)
            (ItemGuard.atom_cutoffValues (framePolyAtom A p) (framePolyInitialSourceDomains A p) hcutoff)
      | some i => exact L.cutoff_values i
    growthBound := fun o => Option.elim o g L.growthBound
    seeds := fun o => match o with
      | none => hseeds
      | some i => FrameStateSeeds.mono (L.recipe i) hprep (L.seeds i)
    contextSource := L.contextSource
    contextSource_core := L.contextSource_core
    contextGrowthBound := L.contextGrowthBound
    growthBound_sameShape := fun o R R' h => match o with
      | none => hginv R R' h
      | some i => L.growthBound_sameShape i R R' h
    contextGrowthBound_sameShape := L.contextGrowthBound_sameShape
    contextSeeds := L.contextSeeds
    plannedSeeds := L.plannedSeeds
    prepare_joinControls :=
      FrameMaps.preparationKeepsJoins_union L.prepare_joinControls
        (FrameMaps.preparationKeepsJoins_comp L.prepare_joinControls hQkeeps)
    prepare_held :=
      preparationKeepsHeld_extension L.prepare_held (frameJointRequest_cutKeepsHeld A p _ _) refines
        (fun R => ((polyTransitionClosure_refines A p R).trans
          (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans (hQ R))
        (fun _ _ sub => sub) (fun R => (L.prepare_joinControls R).1) (fun R => (hQkeeps R).1)
    estimates := hest }

/-- The polynomial extension keeps the existing recipes and constructs
the new evaluator from the literal input recipes. -/
theorem framePolyPayloadLibraryData_literal {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (X : ItemDomainLists m n b) (maps : FrameRecipeMaps C)
    (source : LiteralFrameLibrary maps L) :
    LiteralFrameLibrary maps (framePolyPayloadLibraryData D Src prepare refines W L A index hindex p X) := by
  intro i
  cases i with
  | none =>
    simp only [framePolyPayloadLibraryData, SeedRecipe.withNew]
    apply LiteralSeedRecipe.payload
    apply LiteralSeedRecipe.guarded
    exact LiteralSeedRecipe.polynomial L A index hindex p _ _ _ _ _ rfl (fun e => source (index e))
  | some i =>
    simp only [framePolyPayloadLibraryData, SeedRecipe.withNew]
    exact LiteralSeedRecipe.mono _ _ (source i)

end Hilbert16.FramePolynomial
