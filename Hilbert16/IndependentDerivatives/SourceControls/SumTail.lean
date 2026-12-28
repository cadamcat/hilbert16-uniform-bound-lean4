import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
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
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SumLabelBounds
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.OpenSumDemandFloor
import Hilbert16.OwningSymbols.Pending.SumAtlasFormula
import Hilbert16.OwningSymbols.Pending.SumDemandFloor
import Hilbert16.OwningSymbols.Pending.SumDemandMono
import Hilbert16.OwningSymbols.Pending.SumDemandShape
import Hilbert16.OwningSymbols.Pending.SumDemandSpec
import Hilbert16.OwningSymbols.Pending.SumEvalWeaken
import Hilbert16.OwningSymbols.Pending.SumEvaluation
import Hilbert16.OwningSymbols.Pending.SumGrowth
import Hilbert16.OwningSymbols.Pending.SumItemFits
import Hilbert16.OwningSymbols.Pending.SumTransitions
import Hilbert16.OwningSymbols.Pending.SummandRequestShape
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Sum tails with their explicit source-bearing bounds

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The side budget chosen from the sum transition supplier, before requests
are answered by any controlled family.
See 04-calculus.tex:245–253,291–313,407–429. -/
def sumTailNeed {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h) :
    PacketRequest m n k b → ℝ → ℝ :=
  (sumTransitions_backstep T₁ T₂).choose

/-- The side budget of a sum tail reads only the data of a request before the ceiling.
See 04-calculus.tex:245–253,291–313,407–429. -/
theorem sumTailNeed_beforeCeiling {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h) :
    NeedBeforeCeiling (sumTailNeed T₁ T₂) :=
  (sumTransitions_backstep T₁ T₂).choose_spec.2.2.1

/-- Assemble full sum bounds from these same two full child bounds. The
analytic bounds, explicit source union and transition data are selected
before the resulting bound record is projected.
See 04-calculus.tex:245–253,291–313,407–429. -/
def sumTailBoundsFromInputs {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W : PacketRequest m n k b) (hW : (sumLeafDemand T₁ T₂ R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (TB₁ : OwningSymbols.TailBoundsOn
      (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A E B
      (fun a => T₁.evaluate _ ((summandSpec T₁.atlas T₂.atlas).tail R hR) W
        ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW) (A.test a) (E a)))
    (TB₂ : OwningSymbols.TailBoundsOn
      (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A E B
      (fun a => T₂.evaluate _ ((summandSpec T₁.atlas T₂.atlas).tail R hR) W
        ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW) (A.test a) (E a)))
    (K : ℝ) (hK : PacketLabelGrowth A E (sumLeafDemand T₁ T₂ R hR) K)
    (hside : sumTailNeed T₁ T₂ R K ≤ R.minimumSideWeight) :
    OwningSymbols.TailBoundsOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) A E B
      (fun a => (sumEvaluation_with_zero T₁ T₂ R
        (T₁.evaluate _ ((summandSpec T₁.atlas T₂.atlas).tail R hR) W
          ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW) (A.test a) (E a))
        (T₂.evaluate _ ((summandSpec T₁.atlas T₂.atlas).tail R hR) W
          ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW) (A.test a) (E a))).choose) := by
  let SS := summandSpec (p := p) (π := π) (n := n) (k := k) (b := b) T₁.atlas T₂.atlas
  have htr := (sumTransitions_backstep T₁ T₂).choose_spec.2.2.2
  have hspec := fun a => (sumEvaluation_with_zero T₁ T₂ R
    (T₁.evaluate _ (SS.tail R hR) W ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      (A.test a) (E a))
    (T₂.evaluate _ (SS.tail R hR) W ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      (A.test a) (E a))).choose_spec.1
  let LB := sumLabelBoundsOfInputs T₁ T₂ R A E B _ _ _ hspec TB₁ TB₂
  let tr := htr R hR A E B _ _ _ hspec TB₁ TB₂ K hK
    (T₁.growthOfBase _ (SS.tail R hR) W ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      ι A E _ (SS.tail R hR) K (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (firstSummandLeafDemand_refines T₁ T₂ R hR) hK))
    (T₂.growthOfBase _ (SS.tail R hR) W ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
      ι A E _ (SS.tail R hR) K (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (secondSummandLeafDemand_refines T₁ T₂ R hR) hK))
    hside hW
  exact {
    toTailLabelBoundsOn := LB
    transitionThreshold := tr.choose
    transitionThreshold_expressions := tr.choose_spec.1
    transitionConstant := tr.choose_spec.2.choose
    transition := Classical.choice tr.choose_spec.2.choose_spec }

/-- The literal sum core uses an explicit sum atlas and the same paired
source-bearing full bounds at every request. Source: 04-calculus.tex:245–313. -/
def sumTailCoreOf {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h) :
    PacketTailCore C D p π (fun sign => liftedAdd (g sign) (h sign)) := by
  have SS := summandSpec (p := p) (π := π) (n := n) (k := k) (b := b) T₁.atlas T₂.atlas
  have DS := sumDemand_spec T₁ T₂
  have hA := sumAtlas_spec T₁.atlas T₂.atlas
  have harray : (sumAtlas T₁.atlas T₂.atlas).tree.array =
      T₁.atlas.tree.array + T₂.atlas.tree.array := by
    rw [hA.1]
    rfl
  refine {
    atlas := sumAtlas T₁.atlas T₂.atlas
    root_eq := fun sign => by rw [hA.2 sign, T₁.root_eq sign, T₂.root_eq sign]
    prefix_support := fun sign ν hν j hj => by
      rw [harray] at hν
      by_cases h₁ : (T₁.atlas.tree.array sign).coeff ν = 0
      · have h₂ : (T₂.atlas.tree.array sign).coeff ν ≠ 0 := by
          intro h₂
          apply hν
          change (T₁.atlas.tree.array sign).coeff ν + (T₂.atlas.tree.array sign).coeff ν = 0
          rw [h₁, h₂, add_zero]
        exact T₂.prefix_support sign ν h₂ j hj
      · exact T₁.prefix_support sign ν h₁ j hj
    formula := sumAtlas_formula T₁.formula T₂.formula
    demand := sumLeafDemand T₁ T₂
    demand_refines := fun R hR =>
      (sumDemand_refines T₁ T₂ R hR).trans (sumDemand_refines_leaf T₁ T₂ R hR)
    demand_guarded := fun R hR hG => leafRoomRequestSelected_guarded _ (sumCutLabels T₁ T₂ R) (DS.guarded R hR hG)
    demand_loose := fun R hR => (leafRoomRequestSelected_loose _ (sumCutLabels T₁ T₂ R) _).trans (DS.loose R hR)
    demand_raiseSideWeight := fun R hR W =>
      (congrArg (leafRoomRequestSelected _ (sumCutLabels T₁ T₂ R)) (DS.raiseSideWeight R hR W)).trans
        (leafRoomRequestSelected_raiseSideWeight _ (sumCutLabels T₁ T₂ R) _ W)
    demand_transitions := sumLeafDemand_transitions T₁ T₂
    demand_growthExtension := fun L R hL hR h =>
      leafRoomRequestSelected_growthExtension _ (sumCutLabels_mono T₁ T₂ h.refines) (DS.growthExtension L R hL hR h)
    demand_mono := fun L R hL hR h => sumLeafDemand_mono T₁ T₂ hL hR h
    demand_itemFits := sumLeafDemand_itemFits T₁ T₂
    demand_floor := sumLeafDemand_open_floor T₁ T₂ C.labelDomains_open T₁.demand_floor T₂.demand_floor
    evaluate := fun R hR W hW T E =>
      (sumEvaluation_with_zero T₁ T₂ R
        (T₁.evaluate _ (SS.tail R hR) W ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW) T E)
        (T₂.evaluate _ (SS.tail R hR) W ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
          T E)).choose
    evaluate_weaken := fun R hR W W' hW hW' h hB T E =>
      sumEvalSpec_domain_congr
        (sumEvaluation_with_zero T₁ T₂ R
          (T₁.evaluate _ (SS.tail R hR) W ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
            (T.weaken h) (E.weaken h))
          (T₂.evaluate _ (SS.tail R hR) W ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
            (T.weaken h) (E.weaken h))).choose_spec.1
        (sumEvaluation_with_zero T₁ T₂ R
          (T₁.evaluate _ (SS.tail R hR) W' ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW')
            T E)
          (T₂.evaluate _ (SS.tail R hR) W' ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW')
            T E)).choose_spec.1
        (T₁.evaluate_weaken _ (SS.tail R hR) W W'
          ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
          ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW') h hB T E)
        (T₂.evaluate_weaken _ (SS.tail R hR) W W'
          ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
          ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW') h hB T E)
    demand_sameShape := fun _ _ hL hL' h => sumLeafDemand_sameShape T₁ T₂ hL hL' h
    growth_sameShape := fun L L' h K => by
      simp only [T₁.growth_sameShape _ _ (summandRequest_sameShape T₁.atlas T₂.atlas h) K,
        T₂.growth_sameShape _ _ (summandRequest_sameShape T₁.atlas T₂.atlas h) K]
    growth := fun L K => |T₁.growth (summandRequest T₁.atlas T₂.atlas L) K| +
      |T₂.growth (summandRequest T₁.atlas T₂.atlas L) K| + 1
    growth_raiseSideWeight := fun L W K => by
      rw [SS.raiseSideWeight L W, T₁.growth_raiseSideWeight, T₂.growth_raiseSideWeight]
    growthOfBase := fun R hR W hW ι A E L hL K hLR hK =>
      sumGrowth T₁ T₂ R L hLR A E _ _ _
        (fun a => (sumEvaluation_with_zero T₁ T₂ R
          (T₁.evaluate _ (SS.tail R hR) W ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
            (A.test a) (E a))
          (T₂.evaluate _ (SS.tail R hR) W ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW)
            (A.test a) (E a))).choose_spec) _ _
        (T₁.growthOfBase _ (SS.tail R hR) W _ ι A E _ (SS.tail L hL) K
          (SS.growthExtension L R hLR)
          (PacketLabelGrowth.of_refines (firstSummandLeafDemand_refines T₁ T₂ L hL) hK))
        (T₂.growthOfBase _ (SS.tail R hR) W _ ι A E _ (SS.tail L hL) K
          (SS.growthExtension L R hLR)
          (PacketLabelGrowth.of_refines (secondSummandLeafDemand_refines T₁ T₂ L hL) hK))
    sideNeed := fun R K => max (max (T₁.sideNeed (summandRequest T₁.atlas T₂.atlas R) K)
      (T₂.sideNeed (summandRequest T₁.atlas T₂.atlas R) K)) (sumTailNeed T₁ T₂ R K)
    sideNeed_raiseSideWeight := fun R W K => by
      rw [SS.raiseSideWeight R W, T₁.sideNeed_raiseSideWeight, T₂.sideNeed_raiseSideWeight, sumTailNeed,
        (sumTransitions_backstep T₁ T₂).choose_spec.1]
    bounds := ?_ }
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB₁⟩ := T₁.bounds _ (SS.tail R hR) (SS.guarded R hG) W
    ((firstSummandLeafDemand_refines T₁ T₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (firstSummandLeafDemand_refines T₁ T₂ R hR) hK)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hside))
  obtain ⟨TB₂⟩ := T₂.bounds _ (SS.tail R hR) (SS.guarded R hG) W
    ((secondSummandLeafDemand_refines T₁ T₂ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (secondSummandLeafDemand_refines T₁ T₂ R hR) hK)
    ((le_max_right _ _).trans ((le_max_left _ _).trans hside))
  exact ⟨sumTailBoundsFromInputs T₁ T₂ R hR W hW ι A E B TB₁ TB₂ K hK
    ((le_max_right _ _).trans hside)⟩

/-- The literal sum core preserves both requested orders. -/
theorem sumTailCoreOf_keepsOrders {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (h₁ : T₁.KeepsOrders) (h₂ : T₂.KeepsOrders) : (sumTailCoreOf T₁ T₂).KeepsOrders := by
  change _
  intro R hR
  change (sumLeafDemand T₁ T₂ R hR).jetOrder = R.jetOrder ∧
    (sumLeafDemand T₁ T₂ R hR).taylorOrder = R.taylorOrder
  simp only [sumLeafDemand, leafRoomRequestSelected, PacketRequest.withRoom,
    sumDemand, firstSummandDemand, secondSummandDemand, unionReq_jetOrder,
    unionReq_taylorOrder]
  rw [(h₁ _ _).1, (h₂ _ _).1, (h₁ _ _).2, (h₂ _ _).2]
  exact ⟨by simp [tailRequested, summandRequest], by simp [tailRequested, summandRequest]⟩

end Hilbert16.IndependentDerivatives
