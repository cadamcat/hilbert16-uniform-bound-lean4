import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameStateSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.Pending.KeepsJoins
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CanonicalJoint
import Hilbert16.FramePolynomial.JointRequestKeepsHeld
import Hilbert16.FramePolynomial.Pending.FramePolyEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyRecipe
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Recipes
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Literal preparation of a polynomial library extension

Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Use the canonical estimates at the literal Q. Choose prepare' R as the
union of prepare R and prepare(Q R), and keep both branch refinements.
Build the original polynomial recipe and library record with those same
witnesses, then retain that whole library and the preparation equation. -/
/-- Select the extended library together with its literal preparation,
before either witness is hidden by an existence statement.
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem framePolyLibrary_extend_literal {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) :
    let Q := frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound
    ∃ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
      (L' : FrameLibraryData D Src prepare' refines'
        (fun o => Option.elim o (framePolyAtom A p) W)),
      (∀ R, prepare' R = OwningSymbols.unionReq (prepare R) (prepare (Q R))) ∧
      (∀ R, (prepare R).Refines (prepare' R)) ∧
      (∀ R, (prepare (Q R)).Refines (prepare' R)) := by
  classical
  let Q := frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound
  let g := framePolyGrowthBound A p (fun e => L.growthBound (index e)) L.contextGrowthBound
  obtain ⟨hginv, hQ, hQjoin, hrule⟩ := framePolyCanonicalJoint A p
    (fun e => L.growthBound (index e))
    (fun e R R' h => L.growthBound_sameShape (index e) R R' h)
    L.contextGrowthBound L.contextGrowthBound_sameShape
  let prepare' : PacketRequest m n k b → PacketRequest m n k b :=
    fun R => OwningSymbols.unionReq (prepare R) (prepare (Q R))
  have hprep : ∀ R, (prepare R).Refines (prepare' R) :=
    fun R => OwningSymbols.unionReq_refines_left (prepare R) (prepare (Q R))
  have hQprep : ∀ R, (prepare (Q R)).Refines (prepare' R) :=
    fun R => OwningSymbols.unionReq_refines_right (prepare R) (prepare (Q R))
  have refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R) :=
    fun R => (refines R).trans (hprep R)
  obtain ⟨ρ, σ, hσ, hctx, hseeds⟩ :=
    framePolyRecipe_exists D Src prepare refines W L A index hindex p
      prepare' refines' Q hQ hQprep
  have hest :=
    framePolyEstimates_of_productRule D Src prepare refines W L A index hindex p
      Q g hQ hrule prepare' refines' hprep hQprep ρ σ hσ hctx
  have hQkeeps : PreparationKeepsJoins Q :=
    FrameMaps.preparationKeepsJoins_of_same Q
      (frameJointRequest_transitions A p (fun e => L.growthBound (index e)) L.contextGrowthBound)
      hQjoin
  exact ⟨prepare', refines', {
    recipe := SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)
    context_cutoff_values := L.context_cutoff_values
    cutoff_values := fun o => by
      cases o with
      | none =>
          rintro (c | ⟨e, c⟩) r s
          · exact L.context_cutoff_values c r s
          · have hvalues := L.cutoff_values (index e)
            rw [hindex e] at hvalues
            exact hvalues c r s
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
      preparationKeepsHeld_extension L.prepare_held (frameJointRequest_keepsHeld A p _ _) refines
        (fun R => ((polyTransitionClosure_refines A p R).trans
          (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans (hQ R))
        (fun _ _ sub => sub) (fun R => (L.prepare_joinControls R).1) (fun R => (hQkeeps R).1)
    estimates := hest }, fun R => rfl, hprep, hQprep⟩

end Hilbert16.FramePolynomial
