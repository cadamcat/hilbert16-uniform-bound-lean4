import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequestShape
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.OpenProductDemandFloor
import Hilbert16.OwningSymbols.Pending.ProductArrayPrefix
import Hilbert16.OwningSymbols.Pending.ProductDemandFloor
import Hilbert16.OwningSymbols.Pending.ProductDemandMono
import Hilbert16.OwningSymbols.Pending.ProductDemandShape
import Hilbert16.OwningSymbols.Pending.ProductDemandSpec
import Hilbert16.OwningSymbols.Pending.ProductEvalWeaken
import Hilbert16.OwningSymbols.Pending.ProductEvaluation
import Hilbert16.OwningSymbols.Pending.ProductFormula
import Hilbert16.OwningSymbols.Pending.ProductGrowth
import Hilbert16.OwningSymbols.Pending.ProductItemFits
import Hilbert16.OwningSymbols.Pending.ProductLabelBounds
import Hilbert16.OwningSymbols.Pending.ProductTransitions
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Product tails with their explicit source-bearing bounds

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π π' : Space p.val}
  {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
  (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)

/-- The transition side budget is fixed before varying the controlled family.
See 04-calculus.tex:245–261,291–313,407–429. -/
def normalProductTailNeed (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    PacketRequest m n k b → ℝ → ℝ :=
  (productTransitions_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose

/-- The side budget of a product tail reads only the data of a request before the ceiling.
See 04-calculus.tex:245–261,291–313,407–429. -/
theorem normalProductTailNeed_beforeCeiling (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) :
    NeedBeforeCeiling (normalProductTailNeed T₁ T₂ hN₁ hN₂ hπ hπ') :=
  (productTransitions_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose_spec.2.2.1

/-- Assemble label and transition bounds from these same two full factor
bounds, retaining the paired source supplier before projection.
See 04-calculus.tex:245–261,291–313,407–429. -/
def normalProductTailBoundsFromInputs (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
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
    (hside : normalProductTailNeed T₁ T₂ hN₁ hN₂ hπ hπ' R K ≤ R.minimumSideWeight) :
    OwningSymbols.TailBoundsOn (tailRequested p (π + π') R) (productAtlas hN₁ hN₂) A E B
      (fun a => (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
        (T₁.evaluate _ ((factorSpec hN₁ hN₂).tail true R hR) W
          ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a))
        (T₂.evaluate _ ((factorSpec hN₁ hN₂).tail false R hR) W
          ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) (A.test a) (E a))).choose) := by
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
  let LB := (productLabelBounds_with_source_controls_exists T₁ T₂ hN₁ hN₂
    hπ hπ' R A E B _ _ _ hspec domains TB₁ TB₂ paid).choose
  let tr := htr R hR A E B _ _ _ hspec TB₁ TB₂ K hK
    (T₁.growthOfBase _ (FS.tail true R hR) W ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      ι A E _ (FS.tail true R hR) K (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK))
    (T₂.growthOfBase _ (FS.tail false R hR) W ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
      ι A E _ (FS.tail false R hR) K (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK))
    hside hW
  exact {
    toTailLabelBoundsOn := LB
    transitionThreshold := tr.choose
    transitionThreshold_expressions := tr.choose_spec.1
    transitionConstant := tr.choose_spec.2.choose
    transition := Classical.choice tr.choose_spec.2.choose_spec }

/-- The paired label supplier certifies the label part of those same full
bounds; transitions use the same input bounds and output evaluation. -/
theorem normalProductTailBoundsFromInputs_factor_output (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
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
    (theta : ℝ)
    (h₁ : TailSourceFactorOutput B TB₁.toTailLabelBoundsOn theta)
    (h₂ : TailSourceFactorOutput B TB₂.toTailLabelBoundsOn theta) :
    TailSourceFactorOutput B
      (normalProductTailBoundsFromInputs T₁ T₂ hN₁ hN₂ hπ hπ' R hR W hW ι A E B
        TB₁ TB₂ paid K hK hside).toTailLabelBoundsOn (theta / 2) := by
  let FS := factorSpec hN₁ hN₂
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
  exact (productLabelBounds_with_source_controls_exists T₁ T₂ hN₁ hN₂
    hπ hπ' R A E B _ _ _ hspec domains TB₁ TB₂ paid).choose_spec theta h₁ h₂

/-- The literal product core has the original product atlas and evaluation;
its full bounds use the two factors selected at their actual convolution.
Source: 04-calculus.tex:245–313,407–429. -/
def normalProductTailCoreOf (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ hN₁ hN₂) :
    PacketTailCore C D p (π + π') (fun sign => liftedMul (g sign) (h sign)) := by
  have FS := factorSpec hN₁ hN₂
  have DS := productDemand_spec T₁ T₂ hN₁ hN₂ hπ hπ'
  have hA := productAtlas_spec hN₁ hN₂
  have harray : (productAtlas hN₁ hN₂).tree.array = T₁.atlas.tree.array * T₂.atlas.tree.array := by
    rw [hA.1]
    rfl
  refine {
    atlas := productAtlas hN₁ hN₂
    root_eq := fun sign => by rw [hA.2.1 sign, T₁.root_eq sign, T₂.root_eq sign]
    prefix_support := by
      rw [harray]
      exact productArray_prefix _ _ T₁.prefix_support T₂.prefix_support
    formula := productAtlas_formula hN₁ hN₂ T₁.formula T₂.formula
    demand := productLeafDemand T₁ T₂ hN₁ hN₂
    demand_refines := fun R hR =>
      (productDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans (productDemand_refines_leaf T₁ T₂ hN₁ hN₂ R hR)
    demand_guarded := fun R hR hG => leafRoomRequestSelected_guarded _ (productCutLabels T₁ T₂ R) (DS.guarded R hR hG)
    demand_loose := fun R hR => (leafRoomRequestSelected_loose _ (productCutLabels T₁ T₂ R) _).trans (DS.loose R hR)
    demand_raiseSideWeight := fun R hR W =>
      (congrArg (leafRoomRequestSelected _ (productCutLabels T₁ T₂ R)) (DS.raiseSideWeight R hR W)).trans
        (leafRoomRequestSelected_raiseSideWeight _ (productCutLabels T₁ T₂ R) _ W)
    demand_transitions := productLeafDemand_transitions T₁ T₂ hN₁ hN₂
    demand_growthExtension := fun L R hL hR h =>
      leafRoomRequestSelected_growthExtension _ (productCutLabels_mono T₁ T₂ h.refines) (DS.growthExtension L R hL hR h)
    demand_mono := fun L R hL hR h => productLeafDemand_mono T₁ T₂ hN₁ hN₂ hL hR h
    demand_itemFits := productLeafDemand_itemFits T₁ T₂ hN₁ hN₂
    demand_floor := productLeafDemand_open_floor T₁ T₂ hN₁ hN₂ C.labelDomains_open T₁.demand_floor T₂.demand_floor
    evaluate := fun R hR W hW T E =>
      (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
        (T₁.evaluate _ (FS.tail true R hR) W ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW) T E)
        (T₂.evaluate _ (FS.tail false R hR) W ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
          T E)).choose
    evaluate_weaken := fun R hR W W' hW hW' h hB T E =>
      productEvalDomains_congr hN₁ hN₂
        (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
          (T₁.evaluate _ (FS.tail true R hR) W ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
            (T.weaken h) (E.weaken h))
          (T₂.evaluate _ (FS.tail false R hR) W ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
            (T.weaken h) (E.weaken h))).choose_spec.2
        (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
          (T₁.evaluate _ (FS.tail true R hR) W' ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW')
            T E)
          (T₂.evaluate _ (FS.tail false R hR) W' ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW')
            T E)).choose_spec.2
        (T₁.evaluate_weaken _ (FS.tail true R hR) W W'
          ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
          ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW') h hB T E)
        (T₂.evaluate_weaken _ (FS.tail false R hR) W W'
          ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
          ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW') h hB T E)
    demand_sameShape := fun _ _ hL hL' h => productLeafDemand_sameShape T₁ T₂ hN₁ hN₂ hL hL' h
    growth_sameShape := fun L L' h K => by
      simp only [T₁.growth_sameShape _ _ ((factorRequest_sameShape T₁.atlas T₂.atlas h).1 true) K,
        T₂.growth_sameShape _ _ ((factorRequest_sameShape T₁.atlas T₂.atlas h).1 false) K,
        (factorRequest_sameShape T₁.atlas T₂.atlas h).2]
    growth := fun L K => |T₁.growth (factorRequest T₁.atlas T₂.atlas true L) K| +
      |T₂.growth (factorRequest T₁.atlas T₂.atlas false L) K| + prodGrowthExtra T₁.atlas T₂.atlas L
    growth_raiseSideWeight := fun L W K => by
      rw [FS.raiseSideWeight true L W, FS.raiseSideWeight false L W, T₁.growth_raiseSideWeight,
        T₂.growth_raiseSideWeight]
      rfl
    growthOfBase := fun R hR W hW ι A E L hL K hLR hK =>
      productGrowth T₁ T₂ hN₁ hN₂ R L A E _ _ _
        (fun a => (productEvaluation_exists T₁ T₂ hN₁ hN₂ R
          (T₁.evaluate _ (FS.tail true R hR) W ((leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
            (A.test a) (E a))
          (T₂.evaluate _ (FS.tail false R hR) W ((rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR).trans hW)
            (A.test a) (E a))).choose_spec.1) _ _
        (T₁.growthOfBase _ (FS.tail true R hR) W _ ι A E _ (FS.tail true L hL) K
          (FS.growthExtension true L R hLR)
          (PacketLabelGrowth.of_refines (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ L hL) hK))
        (T₂.growthOfBase _ (FS.tail false R hR) W _ ι A E _ (FS.tail false L hL) K
          (FS.growthExtension false L R hLR)
          (PacketLabelGrowth.of_refines (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ L hL) hK))
    sideNeed := fun R K => max (max (T₁.sideNeed (factorRequest T₁.atlas T₂.atlas true R) K)
      (T₂.sideNeed (factorRequest T₁.atlas T₂.atlas false R) K)) (normalProductTailNeed T₁ T₂ hN₁ hN₂ hπ hπ' R K)
    sideNeed_raiseSideWeight := fun R W K => by
      rw [FS.raiseSideWeight true R W, FS.raiseSideWeight false R W, T₁.sideNeed_raiseSideWeight,
        T₂.sideNeed_raiseSideWeight, normalProductTailNeed,
        (productTransitions_backstep T₁ T₂ hN₁ hN₂ hπ hπ').choose_spec.1]
    bounds := ?_ }
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB₁, TB₂, paid⟩ := control R hR hG W hW ι A E B K
    (PacketLabelGrowth.of_refines (leftLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK)
    (PacketLabelGrowth.of_refines (rightLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR) hK)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hside))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hside))
  exact ⟨normalProductTailBoundsFromInputs T₁ T₂ hN₁ hN₂ hπ hπ' R hR W hW ι A E B
    TB₁ TB₂ paid K hK ((le_max_right _ _).trans hside)⟩

/-- The literal product preserves the array and both requested orders. -/
theorem normalProductTailCoreOf_spec (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ hN₁ hN₂) :
    (normalProductTailCoreOf T₁ T₂ hN₁ hN₂ hπ hπ' control).atlas.tree.array =
        T₁.atlas.tree.array * T₂.atlas.tree.array ∧
      (T₁.KeepsOrders → T₂.KeepsOrders →
        (normalProductTailCoreOf T₁ T₂ hN₁ hN₂ hπ hπ' control).KeepsOrders) := by
  constructor
  · change (productAtlas hN₁ hN₂).tree.array = _
    rw [(productAtlas_spec hN₁ hN₂).1]
    rfl
  intro h₁ h₂
  intro R hR
  change (productLeafDemand T₁ T₂ hN₁ hN₂ R hR).jetOrder = R.jetOrder ∧
    (productLeafDemand T₁ T₂ hN₁ hN₂ R hR).taylorOrder = R.taylorOrder
  simp only [productLeafDemand, leafRoomRequestSelected, PacketRequest.withRoom,
    productDemand, leftDemand, rightDemand, unionReq_jetOrder, unionReq_taylorOrder]
  rw [(h₁ _ _).1, (h₂ _ _).1, (h₁ _ _).2, (h₂ _ _).2]
  exact ⟨by simp [tailRequested, factorRequest], by simp [tailRequested, factorRequest]⟩


end

/-- Normalize the two original factors literally before forming their product
on the selected uses. Source: 04-calculus.tex:245–313,407–429. -/
def productTailCoreOf {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) (control : TailProductControl T₁ T₂) :
    PacketTailCore C D p (π + π') (fun sign => liftedMul (g sign) (h sign)) :=
  normalProductTailCoreOf (normalTailCoreOf T₁) (normalTailCoreOf T₂)
    (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1 hπ hπ' control

/-- Literal normalization and product retain the two original arrays and orders. -/
theorem productTailCoreOf_spec {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hπ : ∀ l, 0 ≤ π l) (hπ' : ∀ l, 0 ≤ π' l) (control : TailProductControl T₁ T₂) :
    (productTailCoreOf T₁ T₂ hπ hπ' control).atlas.tree.array =
        T₁.atlas.tree.array * T₂.atlas.tree.array ∧
      (T₁.KeepsOrders → T₂.KeepsOrders → (productTailCoreOf T₁ T₂ hπ hπ' control).KeepsOrders) := by
  have hs := normalProductTailCoreOf_spec (normalTailCoreOf T₁) (normalTailCoreOf T₂)
    (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1 hπ hπ' control
  refine ⟨?_, fun h₁ h₂ => hs.2 ((normalTailCoreOf_spec T₁).2.2.2 h₁)
    ((normalTailCoreOf_spec T₂).2.2.2 h₂)⟩
  exact hs.1.trans (by rw [(normalTailCoreOf_spec T₁).1, (normalTailCoreOf_spec T₂).1])

end Hilbert16.IndependentDerivatives
