import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context2
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `RecipeOverlayFrameEstimates`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Joint estimates of a tuple of recipe packets at overlay requests: for a planned context request
`O` refining the preparation of `R'`, on every controlled family of `O`, from an evaluation of the
context and evaluations of every member's sources on the same branch satisfying their seed
conditions, joint frame estimates on the family weakened to `R'.frameOverlay O` that start from the
recipes' results, with label growth at the given constants, and whose re-evaluations of the members in
`keeps` keep the cutoff branches of their recipes' results (the seed gives the retained determinations,
cutoffs included).
Source: 03-separation.tex:78–105,149–172,174–204; 04-calculus.tex:93–127,280–313. -/
def RecipeOverlayFrameEstimates {C : PacketCore Tag F n b} (D : PacketData C) {β : Type}
    (Src : β → SeededFrameAtom C) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (s : ℕ) (Y : Fin s → FrameAtom C) (ρ : ∀ e, SeedRecipe Src prepare refines (Y e))
    (growthBound : Fin s → PacketRequest m n k b → ℝ) (keeps : Fin s → Prop) : Prop :=
  ∀ (R' O : PacketRequest m n k b) (hPO : (prepare R').Refines O),
    (∃ R₀, O = (D.plan R₀).working) →
    ∀ (κ : Type) (A : ControlledPacketTests F b O κ) (E : ∀ i, PacketEvaluation C (A.test i))
      (E₀ : ∀ e x i, PacketEvaluation (Src ((ρ e).source x)).core (A.test i)),
      (∀ e x i, (Src ((ρ e).source x)).Good O (A.test i) (E₀ e x i)) →
      ∀ hE₀ : (∀ e x i sign j, (E₀ e x i).lift sign j = (E i).lift sign j),
      ∃ B : FrameEstimates
          (A.weaken (PacketRequest.frameOverlay_refines_right ((refines R').trans hPO)) rfl)
          s Y (fun e i => (ρ e).target R' O hPO (A.test i) (E i) (fun x => E₀ e x i)
            (fun x => hE₀ e x i))
          (fun _ _ _ _ => True),
        (∀ e, B.growthBound e = growthBound e) ∧
          ∀ e, keeps e → ∀ i c, ((B.evaluation e i).cutoff c).lift =
            (((ρ e).target R' O hPO (A.test i) (E i) (fun x => E₀ e x i)
              (fun x => hE₀ e x i)).cutoff c).lift
