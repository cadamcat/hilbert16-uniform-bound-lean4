import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.RecipeOverlayFrameEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.WithContext
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.GuardedPlan
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.GuardedLibraryEstimates
import Hilbert16.FramePolynomial.Pending.ItemGuardLibraryEstimates
import Hilbert16.FramePolynomial.Recipes
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Joint library estimates with retained polynomial payloads

Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Read the payload recipe in the guarded polynomial core and apply the
guarded joint-estimate producer at the same complete prefix. Copy the output
member by member, retaining all original indices, source data, fixed losses,
join weights/reserves, common threshold and common safe column. Old members
and the context retain their cutoff branches; no new source choice is made. -/
/-- Joint estimates for every tuple of original members and the payload
polynomial atom, with the original request and growth constants.
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313,407–429. -/
theorem framePolyPayloadEstimates_of_productRule {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (X : ItemDomainLists m n b)
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hJoint : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
      ∀ (prepare' : PacketRequest m n k b → PacketRequest m n k b)
        (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
        (hprep : ∀ R, (prepare R).Refines (prepare' R))
        (hQprep : ∀ R, (prepare (Q R)).Refines (prepare' R))
        (ρ : SeedRecipe Src prepare' refines' (framePolyPayloadAtom A p X))
        (σ : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin ρ.sourceCount),
        (∀ e y, ρ.source (σ (some ⟨e, y⟩)) = (L.recipe (index e)).source y) →
        ρ.source (σ none) = L.contextSource →
          ∀ (s' : ℕ) (index' : Fin s' → Option (Option ι)),
          RecipeOverlayFrameEstimates D Src prepare' refines' s'
            (fun e => Option.elim (index' e) (FrameAtom.context C)
              (fun o => Option.elim o (framePolyPayloadAtom A p X) W))
            (fun e => SeedRecipe.withContext
              (SeedRecipe.context Src prepare' refines' L.contextSource)
              (SeedRecipe.withNew ρ (fun i => (L.recipe i).mono hprep)) (index' e))
            (fun e => Option.elim (index' e) L.contextGrowthBound
              (fun o => Option.elim o g L.growthBound))
            (fun e => index' e = none) := by
  intro prepare' refines' hprep hQprep ρ σ hσ hctx s' index'
  exact ItemGuard.jointEstimates_of_sources D Src L.contextSource prepare' refines' W
    (fun i => (L.recipe i).mono hprep) (framePolyGuardedAtom A p) (framePolyPayloadLists A p X) s' index' _
    (fun N source => ∃ σ : Option (Σ e : Fin s, Fin (L.recipe (index e)).sourceCount) ≃ Fin N,
      (∀ e y, source (σ (some ⟨e, y⟩)) = (L.recipe (index e)).source y) ∧
        source (σ none) = L.contextSource)
    (fun ρ₀ hρ₀ => hρ₀.elim fun σ₀ h₀ => framePolyGuardedEstimates_of_productRule D Src prepare refines W L
      A index hindex p Q g hQ hJoint prepare' refines' hprep hQprep ρ₀ σ₀ h₀.1 h₀.2 s' index')
    ρ ⟨σ, hσ, hctx⟩

/-- Keep the differentiated bounds on the same family and evaluations after
adding the retained payload guards and completing the source lists.
Source: 04-calculus.tex:46–77,95–127,245–313. -/
def framePolyPayloadDifferentiatedBounds {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyGuardedCore A p) (T.test i)}
    (B : DifferentiatedPacketBounds T E) :
    DifferentiatedPacketBounds T (fun i => framePolyPayloadEvaluation A p X (E i)) :=
  ItemGuard.differentiatedBounds (framePolyGuardedCore A p) (framePolyPayloadLists A p X) B

end Hilbert16.FramePolynomial
