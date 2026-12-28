import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestCanonicalSumSources
import Hilbert16.IndependentDerivatives.SourceControls.ArithmeticBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.ProductTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.ProductEvaluation
import Hilbert16.OwningSymbols.Pending.ProductTransitions
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # Canonical transitions and retained source choices for operational products -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives
open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected product also pays the canonical transition supplier's budget. -/
def canonicalNormalProductTail {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n+k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ hN₁ hN₂) :
    PacketTailCore C D p (π + π') (fun sign => liftedMul (g sign) (h sign)) :=
  enlargeTailSideNeed (normalProductTailCoreOf T₁ T₂ hN₁ hN₂ hπ hπ' control)
    (productTransitions_canonical_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose
    (productTransitions_canonical_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose_spec.1

theorem canonicalNormalProductTail_backstep {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n+k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ hN₁ hN₂)
    (h₁ : TailBackstepStable T₁) (h₂ : TailBackstepStable T₂) :
    TailBackstepStable (canonicalNormalProductTail T₁ T₂ hN₁ hN₂ hπ hπ' control) :=
  enlargeTailSideNeed_backstep _ _ _ (productTransitions_canonical_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose_spec.2.1
    (normalProductTail_backstep T₁ T₂ hN₁ hN₂ hπ hπ' control h₁ h₂)

/-- Canonical product transitions on the very evaluations whose source factors
control the label bounds. -/
theorem canonicalNormalProductTail_factorTransport {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (theta₁ theta₂ : PacketRequest m n k b → ℝ)
    (h₁ : TailFactorTransport T₁ theta₁) (h₂ : TailFactorTransport T₂ theta₂) :
    SourceTruncatedTailFactorTransport (canonicalNormalProductTail T₁ T₂ hN₁ hN₂ hπ hπ'
      (normalProductControl_of_origins hN₁ hN₂ h₁ h₂))
      (fun R => min (theta₁ (factorRequest T₁.atlas T₂.atlas true R))
        (theta₂ (factorRequest T₁.atlas T₂.atlas false R)) / 2) := by
  intro R hR hG W hW ι A E B K hK hside
  have sideOld : (normalProductTailCoreOf T₁ T₂ hN₁ hN₂ hπ hπ'
      (normalProductControl_of_origins hN₁ hN₂ h₁ h₂)).sideNeed R K ≤ R.minimumSideWeight :=
    (le_max_left _ _).trans hside
  have sideCanonical : (productTransitions_canonical_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose R K ≤ R.minimumSideWeight :=
    (le_max_right _ _).trans hside
  have FS := factorSpec hN₁ hN₂
  obtain ⟨TB₁, hTB₁⟩ := h₁ _ (FS.tail true R hR) (FS.guarded true R hG) W
    ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK)
    ((le_max_left _ _).trans ((le_max_left _ _).trans sideOld))
  obtain ⟨TB₂, hTB₂⟩ := h₂ _ (FS.tail false R hR) (FS.guarded false R hG) W
    ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK)
    ((le_max_right _ _).trans ((le_max_left _ _).trans sideOld))
  have paid := productMultiplierControl_of_origins (tailRequested p (π + π') R) hTB₁ hTB₂
  let TB := normalProductTailBoundsFromInputs T₁ T₂ hN₁ hN₂ hπ hπ' R hR W hW ι A E B
    TB₁ TB₂ paid K hK ((le_max_right _ _).trans sideOld)
  have hspec := fun a => (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
    (T₁.evaluate _ (FS.tail true R hR) W ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      (A.test a) (E a))
    (T₂.evaluate _ (FS.tail false R hR) W ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      (A.test a) (E a))).choose_spec.1
  obtain ⟨H,hH,K',⟨tr⟩⟩ := (productTransitions_canonical_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose_spec.2.2.2 R hR A E B _ _ _ hspec TB₁ TB₂ K hK
    (T₁.growthOfBase _ (FS.tail true R hR) W ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      ι A E _ (FS.tail true R hR) K (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK))
    (T₂.growthOfBase _ (FS.tail false R hR) W ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      ι A E _ (FS.tail false R hR) K (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK))
    sideCanonical hW
  refine ⟨{ toTailLabelBoundsOn := TB.toTailLabelBoundsOn
            transitionThreshold := H
            transitionThreshold_expressions := hH
            transitionConstant := K'
            transition := fun t ht => (tr t ht).val }, ?_, fun t ht => (tr t ht).property⟩
  exact normalProductTailBoundsFromInputs_factor_output T₁ T₂ hN₁ hN₂ hπ hπ'
    R hR W hW ι A E B TB₁ TB₂ paid K hK ((le_max_right _ _).trans sideOld) _
    (hTB₁.mono (le_min hTB₁.factor_nonnegative hTB₂.factor_nonnegative) (min_le_left _ _))
    (hTB₂.mono (le_min hTB₁.factor_nonnegative hTB₂.factor_nonnegative) (min_le_right _ _))

#print axioms canonicalNormalProductTail_factorTransport

end Hilbert16.IndependentDerivatives
