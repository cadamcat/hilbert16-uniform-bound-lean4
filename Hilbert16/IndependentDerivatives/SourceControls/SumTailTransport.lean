import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SumTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.SumEvaluation
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # Source factors on literal sums of coefficient tails

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Choose full child bounds with their source certificates at the common
summand request, then build the full output from those same bounds. The
minimum factor depends on the finite request before the controlled family. -/
theorem sumTail_factorTransport {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (theta₁ theta₂ : PacketRequest m n k b → ℝ)
    (h₁ : TailFactorTransport T₁ theta₁) (h₂ : TailFactorTransport T₂ theta₂) :
    TailFactorTransport (sumTailCoreOf T₁ T₂)
      (fun R => min (theta₁ (summandRequest T₁.atlas T₂.atlas R))
        (theta₂ (summandRequest T₁.atlas T₂.atlas R))) := by
  intro R hR hG W hW ι A E B K hK hside
  have SS := summandSpec (p := p) (π := π) (n := n) (k := k) (b := b) T₁.atlas T₂.atlas
  obtain ⟨TB₁, hTB₁⟩ := h₁ _ (SS.tail R hR) (SS.guarded R hG) W
    ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (firstSummandLeafDemand_refines T₁ T₂ R hR) hK)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hside))
  obtain ⟨TB₂, hTB₂⟩ := h₂ _ (SS.tail R hR) (SS.guarded R hG) W
    ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (secondSummandLeafDemand_refines T₁ T₂ R hR) hK)
    ((le_max_right _ _).trans ((le_max_left _ _).trans hside))
  refine ⟨sumTailBoundsFromInputs T₁ T₂ R hR W hW ι A E B TB₁ TB₂ K hK
    ((le_max_right _ _).trans hside), ?_⟩
  have hspec := fun a => (sumEvaluation_with_zero T₁ T₂ R
    (T₁.evaluate _ (SS.tail R hR) W ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      (A.test a) (E a))
    (T₂.evaluate _ (SS.tail R hR) W ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      (A.test a) (E a))).choose_spec.1
  exact sumLabelBoundsOfInputs_factor_output T₁ T₂ R A E B _ _ _ hspec TB₁ TB₂ _
    (hTB₁.mono (le_min hTB₁.factor_nonnegative hTB₂.factor_nonnegative) (min_le_left _ _))
    (hTB₂.mono (le_min hTB₁.factor_nonnegative hTB₂.factor_nonnegative) (min_le_right _ _))

/-- The sum coefficient contains the literal sum tail and preserves both orders. -/
def sumCoefOf {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (G H : CoefTail C D p π) : CoefTail C D p π where
  fn := fun sign => liftedAdd (G.fn sign) (H.fn sign)
  tail := sumTailCoreOf G.tail H.tail
  keeps := sumTailCoreOf_keepsOrders G.tail H.tail G.keeps H.keeps

/-- The installed sum coefficient and its full source supplier use the same
literal tail, original differentiated bounds and finite summand request. -/
theorem sumCoefOf_factorTransport {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} (G H : CoefTail C D p π)
    (theta₁ theta₂ : PacketRequest m n k b → ℝ)
    (h₁ : TailFactorTransport G.tail theta₁) (h₂ : TailFactorTransport H.tail theta₂) :
    TailFactorTransport (sumCoefOf G H).tail
      (fun R => min (theta₁ (summandRequest G.tail.atlas H.tail.atlas R))
        (theta₂ (summandRequest G.tail.atlas H.tail.atlas R))) :=
  sumTail_factorTransport G.tail H.tail theta₁ theta₂ h₁ h₂

end Hilbert16.IndependentDerivatives

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

theorem sumTailCoreOf_readsWords (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (first : TailDemandReadsWords T₁) (second : TailDemandReadsWords T₂) :
    TailDemandReadsWords (sumTailCoreOf T₁ T₂) := by
  intro R Q r q subset
  have firstWords : (firstSummandDemand T₁ T₂ R r).derivatives ⊆
      (firstSummandDemand T₁ T₂ Q q).derivatives := by
    unfold firstSummandDemand
    exact first _ _ subset
  have secondWords : (secondSummandDemand T₁ T₂ R r).derivatives ⊆
      (secondSummandDemand T₁ T₂ Q q).derivatives := by
    unfold secondSummandDemand
    exact second _ _ subset
  change (R.derivatives ∪ (firstSummandDemand T₁ T₂ R r).derivatives) ∪
      (secondSummandDemand T₁ T₂ R r).derivatives ⊆
    (Q.derivatives ∪ (firstSummandDemand T₁ T₂ Q q).derivatives) ∪
      (secondSummandDemand T₁ T₂ Q q).derivatives
  exact Finset.union_subset_union (Finset.union_subset_union subset firstWords) secondWords

end Hilbert16.OwningSymbols
