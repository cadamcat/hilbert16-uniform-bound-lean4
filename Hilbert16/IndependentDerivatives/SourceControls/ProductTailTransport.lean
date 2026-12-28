import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.NormalTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-! # Source factors on literal products of coefficient tails

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Select the same two certified full factor bounds used for both label
and transition estimates. The half minimum is fixed at the finite factor
requests before the controlled family. -/
theorem normalProductTail_factorTransport {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (theta₁ theta₂ : PacketRequest m n k b → ℝ)
    (h₁ : TailFactorTransport T₁ theta₁) (h₂ : TailFactorTransport T₂ theta₂) :
    TailFactorTransport (normalProductTailCoreOf T₁ T₂ hN₁ hN₂ hπ hπ'
      (normalProductControl_of_origins hN₁ hN₂ h₁ h₂))
      (fun R => min (theta₁ (factorRequest T₁.atlas T₂.atlas true R))
        (theta₂ (factorRequest T₁.atlas T₂.atlas false R)) / 2) := by
  intro R hR hG W hW ι A E B K hK hside
  have FS := factorSpec hN₁ hN₂
  obtain ⟨TB₁, hTB₁⟩ := h₁ _ (FS.tail true R hR) (FS.guarded true R hG) W
    ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hside))
  obtain ⟨TB₂, hTB₂⟩ := h₂ _ (FS.tail false R hR) (FS.guarded false R hG) W
    ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK)
    ((le_max_right _ _).trans ((le_max_left _ _).trans hside))
  have paid := productMultiplierControl_of_origins (tailRequested p (π + π') R) hTB₁ hTB₂
  refine ⟨normalProductTailBoundsFromInputs T₁ T₂ hN₁ hN₂ hπ hπ' R hR W hW ι A E B
    TB₁ TB₂ paid K hK ((le_max_right _ _).trans hside), ?_⟩
  exact normalProductTailBoundsFromInputs_factor_output T₁ T₂ hN₁ hN₂ hπ hπ'
    R hR W hW ι A E B TB₁ TB₂ paid K hK ((le_max_right _ _).trans hside) _
    (hTB₁.mono (le_min hTB₁.factor_nonnegative hTB₂.factor_nonnegative) (min_le_left _ _))
    (hTB₂.mono (le_min hTB₁.factor_nonnegative hTB₂.factor_nonnegative) (min_le_right _ _))

/-- Literal normalization preserves each factor before applying the paired
product supplier on those normalized factor requests. -/
theorem productTail_factorTransport {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (theta₁ theta₂ : PacketRequest m n k b → ℝ)
    (h₁ : TailFactorTransport T₁ theta₁) (h₂ : TailFactorTransport T₂ theta₂) :
    TailFactorTransport (productTailCoreOf T₁ T₂ hπ hπ' (tailProductControl_of_origins h₁ h₂))
      (fun R => min (theta₁ (factorRequest (normalTailCoreOf T₁).atlas
          (normalTailCoreOf T₂).atlas true R))
        (theta₂ (factorRequest (normalTailCoreOf T₁).atlas
          (normalTailCoreOf T₂).atlas false R)) / 2) :=
  normalProductTail_factorTransport (normalTailCoreOf T₁) (normalTailCoreOf T₂)
    (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1 hπ hπ'
    theta₁ theta₂ (normalTail_factorTransport T₁ theta₁ h₁)
      (normalTail_factorTransport T₂ theta₂ h₂)

/-- Install the literal product tail in the coefficient, with both orders.
Source: 04-calculus.tex:245–268,407–429. -/
def productCoefOf {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} (G : CoefTail C D p π) (H : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : TailProductControl G.tail H.tail) : CoefTail C D p (π + π') where
  fn := fun sign => liftedMul (G.fn sign) (H.fn sign)
  tail := productTailCoreOf G.tail H.tail hπ hπ' control
  keeps := (productTailCoreOf_spec G.tail H.tail hπ hπ' control).2 G.keeps H.keeps

/-- The installed product coefficient and its full source supplier use the same
literal normalized factors, differentiated bounds and finite factor requests. -/
theorem productCoefOf_factorTransport {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π π' : Space p.val} (G : CoefTail C D p π) (H : CoefTail C D p π')
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (theta₁ theta₂ : PacketRequest m n k b → ℝ)
    (h₁ : TailFactorTransport G.tail theta₁) (h₂ : TailFactorTransport H.tail theta₂) :
    TailFactorTransport (productCoefOf G H hπ hπ' (tailProductControl_of_origins h₁ h₂)).tail
      (fun R => min (theta₁ (factorRequest (normalTailCoreOf G.tail).atlas
          (normalTailCoreOf H.tail).atlas true R))
        (theta₂ (factorRequest (normalTailCoreOf G.tail).atlas
          (normalTailCoreOf H.tail).atlas false R)) / 2) :=
  productTail_factorTransport G.tail H.tail hπ hπ' theta₁ theta₂ h₁ h₂

end Hilbert16.IndependentDerivatives

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

theorem normalTailCoreOf_readsWords {T : PacketTailCore C D p π g} (words : TailDemandReadsWords T) :
    TailDemandReadsWords (normalTailCoreOf T) :=
  words

theorem normalProductTailCoreOf_readsWords (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (n₁ : NormalAtlas p π T₁.atlas) (n₂ : NormalAtlas p π' T₂.atlas)
    (nonneg₁ : ∀ l, 0 ≤ π l) (nonneg₂ : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ n₁ n₂)
    (first : TailDemandReadsWords T₁) (second : TailDemandReadsWords T₂) :
    TailDemandReadsWords (normalProductTailCoreOf T₁ T₂ n₁ n₂ nonneg₁ nonneg₂ control) := by
  intro R Q r q subset
  have firstWords : (leftDemand T₁ T₂ n₁ n₂ R r).derivatives ⊆
      (leftDemand T₁ T₂ n₁ n₂ Q q).derivatives := by
    unfold leftDemand
    exact first _ _ subset
  have secondWords : (rightDemand T₁ T₂ n₁ n₂ R r).derivatives ⊆
      (rightDemand T₁ T₂ n₁ n₂ Q q).derivatives := by
    unfold rightDemand
    exact second _ _ subset
  change (R.derivatives ∪ (leftDemand T₁ T₂ n₁ n₂ R r).derivatives) ∪
      (rightDemand T₁ T₂ n₁ n₂ R r).derivatives ⊆
    (Q.derivatives ∪ (leftDemand T₁ T₂ n₁ n₂ Q q).derivatives) ∪
      (rightDemand T₁ T₂ n₁ n₂ Q q).derivatives
  exact Finset.union_subset_union (Finset.union_subset_union subset firstWords) secondWords

end Hilbert16.OwningSymbols
