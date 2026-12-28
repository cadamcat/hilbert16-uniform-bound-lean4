import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularProductReserveLabels
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.CongruenceSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.ProductEvaluation
import Hilbert16.OwningSymbols.Pending.ProductTransitions
import Hilbert16.OwningSymbols.Pending.TailCongr
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # The source reserve of the original product tail

The label estimates and transition estimates use the same selected
factor bounds and the same output convolution. The reserve depth adds
one multiplication to the finite input demands.
Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:245–313,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
  (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)

/-- Read the stronger source factors together with the original
product transitions. -/
theorem normalProductTailBoundsFromInputs_with_reserve_and_count (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R)
    (W : PacketRequest m n k b)
    (hW : (productLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (TB₁ : OwningSymbols.TailBoundsOn
      (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B
      (fun a => T₁.evaluate _ ((factorSpec hN₁ hN₂).tail true R hR) W
        ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a)))
    (TB₂ : OwningSymbols.TailBoundsOn
      (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B
      (fun a => T₂.evaluate _ ((factorSpec hN₁ hN₂).tail false R hR) W
        ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a)))
    (paid : ProductMultiplierControl (tailRequested p (π + π') R)
      TB₁.toTailLabelBoundsOn TB₂.toTailLabelBoundsOn)
    (K : ℝ) (hK : PacketLabelGrowth A E (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) K)
    (hside : normalProductTailNeed T₁ T₂ hN₁ hN₂ hπ hπ' R K ≤ R.minimumSideWeight)
    {theta : ℝ} (leftSource : TailSourceFactorOutput B TB₁.toTailLabelBoundsOn theta)
    (rightSource : TailSourceFactorOutput B TB₂.toTailLabelBoundsOn theta) :
    ∃ out : OwningSymbols.TailBoundsOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A E B
      (fun a => (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
        (T₁.evaluate _ ((factorSpec hN₁ hN₂).tail true R hR) W
          ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a))
        (T₂.evaluate _ ((factorSpec hN₁ hN₂).tail false R hR) W
          ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a))).choose),
      TailSourceFactorOutput B out.toTailLabelBoundsOn (theta * B.joinReserve) ∧
        (TB₁.sourceCount = 0 → TB₂.sourceCount = 0 → out.sourceCount = 0) := by
  let FS := factorSpec hN₁ hN₂
  have htr := (productTransitions_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose_spec.2.2.2
  have hspec := fun a => (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
    (T₁.evaluate _ (FS.tail true R hR) W ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      (A.test a) (E a))
    (T₂.evaluate _ (FS.tail false R hR) W ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      (A.test a) (E a))).choose_spec.1
  have domains := fun a => (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
    (T₁.evaluate _ (FS.tail true R hR) W ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      (A.test a) (E a))
    (T₂.evaluate _ (FS.tail false R hR) W ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      (A.test a) (E a))).choose_spec.2
  obtain ⟨LB, empty, retain⟩ := productLabelBounds_with_reserveFactors_and_count_exists T₁ T₂ hN₁ hN₂
    hπ hπ' R A E B _ _ _ hspec domains TB₁ TB₂ paid
  let tr := htr R hR A E B _ _ _ hspec TB₁ TB₂ K hK
    (T₁.growthOfBase _ (FS.tail true R hR) W ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      ι A E _ (FS.tail true R hR) K (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK))
    (T₂.growthOfBase _ (FS.tail false R hR) W ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      ι A E _ (FS.tail false R hR) K (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK))
    hside hW
  exact ⟨{
    toTailLabelBoundsOn := LB
    transitionThreshold := tr.choose
    transitionThreshold_expressions := tr.choose_spec.1
    transitionConstant := tr.choose_spec.2.choose
    transition := Classical.choice tr.choose_spec.2.choose_spec }, retain theta leftSource rightSource, empty⟩


/-- The original reserve estimate of the selected full product. -/
theorem normalProductTailBoundsFromInputs_with_reserve (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R)
    (W : PacketRequest m n k b)
    (hW : (productLeafDemand T₁ T₂ hN₁ hN₂ R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (TB₁ : OwningSymbols.TailBoundsOn
      (tailRequested p π (factorRequest T₁.atlas T₂.atlas true R)) T₁.atlas A E B
      (fun a => T₁.evaluate _ ((factorSpec hN₁ hN₂).tail true R hR) W
        ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a)))
    (TB₂ : OwningSymbols.TailBoundsOn
      (tailRequested p π' (factorRequest T₁.atlas T₂.atlas false R)) T₂.atlas A E B
      (fun a => T₂.evaluate _ ((factorSpec hN₁ hN₂).tail false R hR) W
        ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a)))
    (paid : ProductMultiplierControl (tailRequested p (π + π') R)
      TB₁.toTailLabelBoundsOn TB₂.toTailLabelBoundsOn)
    (K : ℝ) (hK : PacketLabelGrowth A E (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) K)
    (hside : normalProductTailNeed T₁ T₂ hN₁ hN₂ hπ hπ' R K ≤ R.minimumSideWeight)
    {theta : ℝ} (leftSource : TailSourceFactorOutput B TB₁.toTailLabelBoundsOn theta)
    (rightSource : TailSourceFactorOutput B TB₂.toTailLabelBoundsOn theta) :
    ∃ out : OwningSymbols.TailBoundsOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A E B
      (fun a => (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
        (T₁.evaluate _ ((factorSpec hN₁ hN₂).tail true R hR) W
          ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a))
        (T₂.evaluate _ ((factorSpec hN₁ hN₂).tail false R hR) W
          ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a))).choose),
      TailSourceFactorOutput B out.toTailLabelBoundsOn (theta * B.joinReserve) := by
  obtain ⟨out, factors, _⟩ := normalProductTailBoundsFromInputs_with_reserve_and_count
    T₁ T₂ hN₁ hN₂ hπ hπ' R hR W hW ι A E B TB₁ TB₂ paid K hK hside leftSource rightSource
  exact ⟨out, factors⟩

/-- The literal normal tail is just a normalization, retaining the
underlying source factors and their input depth. -/
theorem normalTail_reserveTransport {depth : PacketRequest m n k b → ℕ} (h : TailReserveTransport T₁ depth) :
    TailReserveTransport (normalTailCoreOf T₁) depth := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, factor⟩ := h R hR hG W hW ι A E B K hK hside
  exact ⟨normalTailBoundsOf T₁ hR hW A E B TB,
    normalTailBoundsOf_factor_output T₁ hR hW A E B TB (B.joinReserve ^ depth R) factor⟩

/-- The selected normal product uses one reserve fraction beyond the
depths of its exact two factor demands. -/
theorem normalProductTail_reserveTransport
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ hN₁ hN₂)
    (depth₁ depth₂ : PacketRequest m n k b → ℕ)
    (h₁ : TailReserveTransport T₁ depth₁) (h₂ : TailReserveTransport T₂ depth₂) :
    TailReserveTransport (normalProductTailCoreOf T₁ T₂ hN₁ hN₂ hπ hπ' control)
      (fun R => depth₁ (factorRequest T₁.atlas T₂.atlas true R) +
        depth₂ (factorRequest T₁.atlas T₂.atlas false R) + 1) := by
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
  let depth := depth₁ (factorRequest T₁.atlas T₂.atlas true R) + depth₂ (factorRequest T₁.atlas T₂.atlas false R)
  have shrink {d : ℕ} (hd : d ≤ depth) : B.joinReserve ^ depth ≤ B.joinReserve ^ d := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hd
    rw [hj, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg B.joinReserve_positive.le _) (pow_le_one₀
      B.joinReserve_positive.le B.joinReserve_lt_one.le)
  obtain ⟨out, rate⟩ := normalProductTailBoundsFromInputs_with_reserve T₁ T₂ hN₁ hN₂ hπ hπ'
    R hR W hW ι A E B TB₁ TB₂ paid K hK ((le_max_right _ _).trans hside)
    (hTB₁.mono (pow_nonneg B.joinReserve_positive.le depth) (shrink (Nat.le_add_right ..)))
    (hTB₂.mono (pow_nonneg B.joinReserve_positive.le depth) (shrink (Nat.le_add_left ..)))
  refine ⟨out, ?_⟩
  change TailSourceFactorOutput B out.toTailLabelBoundsOn (B.joinReserve ^ (depth + 1))
  rw [pow_succ]
  exact rate

/-- The selected product first uses the literal normalizations of its two
inputs. This does not spend either source reserve. -/
theorem productTail_reserveTransport (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : TailProductControl T₁ T₂) (depth₁ depth₂ : PacketRequest m n k b → ℕ)
    (h₁ : TailReserveTransport T₁ depth₁) (h₂ : TailReserveTransport T₂ depth₂) :
    TailReserveTransport (productTailCoreOf T₁ T₂ hπ hπ' control)
      (fun R => depth₁ (factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas true R) +
        depth₂ (factorRequest (normalTailCoreOf T₁).atlas (normalTailCoreOf T₂).atlas false R) + 1) :=
  normalProductTail_reserveTransport (normalTailCoreOf T₁) (normalTailCoreOf T₂)
    (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1 hπ hπ' control depth₁ depth₂
    (normalTail_reserveTransport T₁ h₁) (normalTail_reserveTransport T₂ h₂)

/-- Replacing a tail root by its germ-equivalent expression keeps the
fraction carried by each of the selected source terms. -/
theorem congrTail_reserveTransport {g' : Bool → LiftedFunction Tag (n + k)} (hp : 0 < p.val)
    (hg : ∀ sign, LiftedGermEquiv (g sign) (g' sign))
    (hind : ∀ sign, (g' sign).IndependentBefore (fun l => (F.freeNode l).val) p.val)
    (hform : ∀ sign, ∃ f : Blueprint.PacketFormula C, LocalPacketFormula C (g' sign) f)
    {depth : PacketRequest m n k b → ℕ} (source : TailReserveTransport T₁ depth) :
    TailReserveTransport (congrTailCoreOf T₁ hp hg hind hform) depth := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, measured⟩ := source R hR hG W hW ι A E B K hK hside
  exact ⟨congrTailBoundsFromInput T₁ hp hg hind hform hR hW A E B TB,
    (congrTailBoundsFromInput_source_controls T₁ hp hg hind hform hR hW A E B TB _ measured).1⟩


#print axioms normalProductTailBoundsFromInputs_with_reserve
#print axioms normalTail_reserveTransport
#print axioms normalProductTail_reserveTransport
#print axioms productTail_reserveTransport
#print axioms congrTail_reserveTransport

end Hilbert16.CleanRoom
