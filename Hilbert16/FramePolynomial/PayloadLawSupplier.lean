import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.CutPayloadData
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Complex datum laws through one original frame source -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {β : Type}

/-- The original source supplies the complex datum law for polynomial
payloads on its prepared libraries. A map or polynomial extension changes
the finite demands and recipes while retaining this same source.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,223–241,245–313. -/
def FramePayloadLawSupply (D : PacketData C) (Src : β → SeededFrameAtom C)
    (maps : FrameRecipeMaps C) (context : β) : Prop :=
  ∀ (hstates : ∀ h, ∃ Q : PacketRequest m n k b,
        (D.availability.state h).request = (D.plan Q).working)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    {s : ℕ} (A : PacketTuple C s) (index : Fin s → ι)
    (hindex : ∀ j, (W (index j)).core = A.core j)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b),
    FramePolyPayloadLaterFit prepare A p Z (fun j => L.growthBound (index j)) L.contextGrowthBound →
    L.contextSource = context →
    (∀ e, LiteralSeedRecipe Src maps context (L.recipe (index e))) →
    ComplexDatumLaw (framePolyPayloadCore A p Z)

/-- Actual inverse monomial maps can extend a prepared residual library.
Source: `04-calculus.tex:314–346`, `11-counting.tex:872–879`. -/
def NormalizationRecipeMaps (C : PacketCore Tag F n b) (maps : FrameRecipeMaps C) : Prop :=
  ∀ (B : FrameAtom C) (γ : Space m)
    (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (rep : ∀ sign j i, OrdinaryCoefficient n b (coeff sign j i)),
    MonomialScaleFormula B.core coeff rep → maps (displayedPreparedEvaluationMap F B.core γ coeff rep)

/-- Use the displayed map certificate across the stored source and target
core identities of the selected monomial. -/
theorem NormalizationRecipeMaps.displayedMap {maps : FrameRecipeMaps C}
    (normal : NormalizationRecipeMaps C maps) (B : FrameAtom C)
    (γ : Space m) (coeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (rep : ∀ sign j i, OrdinaryCoefficient n b (coeff sign j i))
    {U V : PacketCore Tag F n b} {M : PreparedPacketEvaluationMap U V}
    (source : B.core = U) (target : V = displayedCore F U γ coeff rep)
    (map : HEq M (displayedPreparedEvaluationMap F U γ coeff rep))
    (formula : MonomialScaleFormula U coeff rep) : maps M := by
  subst U V
  rw [eq_of_heq map]
  exact normal B γ coeff rep formula

/-- The selected library retains its evaluator provenance and the source
law for its literal extensions. -/
def FramePayloadLawOnLibrary {D : PacketData C} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W) : Prop :=
  ∃ (maps : FrameRecipeMaps C) (context : β),
    L.contextSource = context ∧ LiteralFrameLibrary maps L ∧ NormalizationRecipeMaps C maps ∧
      FramePayloadLawSupply D Src maps context

end Hilbert16.FramePolynomial
