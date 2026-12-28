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
import Hilbert16.CleanRoom.Tools.RetestOperationalSourceChoices
import Hilbert16.IndependentDerivatives.SourceControls.ArithmeticBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SumTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.IndependentDerivatives.SourceControls.SumTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.SumEvaluation
import Hilbert16.OwningSymbols.Pending.SumTransitions
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # Canonical transitions and retained source choices for operational sums -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives
open Set Classical Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g h : Bool → LiftedFunction Tag (n+k)}

/-- Increase only the side budget of an operational formula, keeping
the original fixed array, demands and all independent evaluation data. -/
def enlargeTailSideNeed (T : PacketTailCore C D p π g)
    (need : PacketRequest m n k b → ℝ → ℝ)
    (raised : ∀ R W K, need (R.raiseSideWeight W) K = need R K) :
    PacketTailCore C D p π g where
  __ := T
  sideNeed := fun R K => max (T.sideNeed R K) (need R K)
  sideNeed_raiseSideWeight := fun R W K => congrArg₂ max (T.sideNeed_raiseSideWeight R W K) (raised R W K)
  bounds := fun R hR hG W hW ι A E B K hK hside =>
    T.bounds R hR hG W hW ι A E B K hK ((le_max_left _ _).trans hside)

theorem enlargeTailSideNeed_backstep (T : PacketTailCore C D p π g)
    (need : PacketRequest m n k b → ℝ → ℝ)
    (raised : ∀ R W K, need (R.raiseSideWeight W) K = need R K)
    (back : ∀ (R : PacketRequest m n k b) c (hc : R.backstep ≤ c) K, need (R.withBackstep c hc) K = need R K)
    (stable : TailBackstepStable T) : TailBackstepStable (enlargeTailSideNeed T need raised) :=
  ⟨stable.demand,stable.domain,fun R c hc K => congrArg₂ max (stable.side R c hc K) (back R c hc K),stable.covers⟩

/-- The selected sum pays also for the canonical truncation supplier,
whose finite request is chosen before the family. -/
def canonicalSumTail (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h) :
    PacketTailCore C D p π (fun sign => liftedAdd (g sign) (h sign)) :=
  enlargeTailSideNeed (sumTailCoreOf T₁ T₂) (sumTransitions_canonical_backstep T₁ T₂).choose
    (sumTransitions_canonical_backstep T₁ T₂).choose_spec.1

theorem canonicalSumTail_backstep (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (h₁ : TailBackstepStable T₁) (h₂ : TailBackstepStable T₂) :
    TailBackstepStable (canonicalSumTail T₁ T₂) :=
  enlargeTailSideNeed_backstep _ _ _ (sumTransitions_canonical_backstep T₁ T₂).choose_spec.2.1
    (sumTail_backstep T₁ T₂ h₁ h₂)

/-- Use the same selected label bounds and source origins, with the
canonical sum transitions on that very finite family. -/
theorem canonicalSumTail_factorTransport
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (theta₁ theta₂ : PacketRequest m n k b → ℝ)
    (h₁ : TailFactorTransport T₁ theta₁) (h₂ : TailFactorTransport T₂ theta₂) :
    SourceTruncatedTailFactorTransport (canonicalSumTail T₁ T₂)
      (fun R => min (theta₁ (summandRequest T₁.atlas T₂.atlas R))
        (theta₂ (summandRequest T₁.atlas T₂.atlas R))) := by
  intro R hR hG W hW ι A E B K hK hside
  have sideOld : (sumTailCoreOf T₁ T₂).sideNeed R K ≤ R.minimumSideWeight :=
    (le_max_left _ _).trans hside
  have sideCanonical : (sumTransitions_canonical_backstep T₁ T₂).choose R K ≤ R.minimumSideWeight :=
    (le_max_right _ _).trans hside
  have SS := summandSpec (p := p) (π := π) (n := n) (k := k) (b := b) T₁.atlas T₂.atlas
  obtain ⟨TB₁,hTB₁⟩ := h₁ _ (SS.tail R hR) (SS.guarded R hG) W
    ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (firstSummandLeafDemand_refines T₁ T₂ R hR) hK)
    ((le_max_left _ _).trans ((le_max_left _ _).trans sideOld))
  obtain ⟨TB₂,hTB₂⟩ := h₂ _ (SS.tail R hR) (SS.guarded R hG) W
    ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (secondSummandLeafDemand_refines T₁ T₂ R hR) hK)
    ((le_max_right _ _).trans ((le_max_left _ _).trans sideOld))
  have hspec := fun a => (sumEvaluation_with_zero T₁ T₂ R
    (T₁.evaluate _ (SS.tail R hR) W ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      (A.test a) (E a))
    (T₂.evaluate _ (SS.tail R hR) W ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      (A.test a) (E a))).choose_spec.1
  let TB := sumTailBoundsFromInputs T₁ T₂ R hR W hW ι A E B TB₁ TB₂ K hK
    ((le_max_right _ _).trans sideOld)
  obtain ⟨H,hH,K',⟨tr⟩⟩ := (sumTransitions_canonical_backstep T₁ T₂).choose_spec.2.2.2 R hR A E B _ _ _ hspec TB₁ TB₂ K hK
    (T₁.growthOfBase _ (SS.tail R hR) W ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      ι A E _ (SS.tail R hR) K (PacketRequest.GrowthExtension.refl _)
        (PacketLabelGrowth.of_refines (firstSummandLeafDemand_refines T₁ T₂ R hR) hK))
    (T₂.growthOfBase _ (SS.tail R hR) W ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      ι A E _ (SS.tail R hR) K (PacketRequest.GrowthExtension.refl _)
        (PacketLabelGrowth.of_refines (secondSummandLeafDemand_refines T₁ T₂ R hR) hK))
    sideCanonical hW
  refine ⟨{ toTailLabelBoundsOn := TB.toTailLabelBoundsOn
            transitionThreshold := H
            transitionThreshold_expressions := hH
            transitionConstant := K'
            transition := fun t ht => (tr t ht).val }, ?_, fun t ht => (tr t ht).property⟩
  exact sumLabelBoundsOfInputs_factor_output T₁ T₂ R A E B _ _ _ hspec TB₁ TB₂ _
    (hTB₁.mono (le_min hTB₁.factor_nonnegative hTB₂.factor_nonnegative) (min_le_left _ _))
    (hTB₂.mono (le_min hTB₁.factor_nonnegative hTB₂.factor_nonnegative) (min_le_right _ _))

#print axioms canonicalSumTail_factorTransport

end Hilbert16.IndependentDerivatives
