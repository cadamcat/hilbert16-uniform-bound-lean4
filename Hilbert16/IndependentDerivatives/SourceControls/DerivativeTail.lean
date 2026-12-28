import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeMultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.DerivAtlas
import Hilbert16.OwningSymbols.Pending.DerivDemandMono
import Hilbert16.OwningSymbols.Pending.DerivDemandShape
import Hilbert16.OwningSymbols.Pending.DerivDemandSpec
import Hilbert16.OwningSymbols.Pending.DerivEvalWeaken
import Hilbert16.OwningSymbols.Pending.DerivEvaluation
import Hilbert16.OwningSymbols.Pending.DerivFormula
import Hilbert16.OwningSymbols.Pending.DerivGrowth
import Hilbert16.OwningSymbols.Pending.DerivGrowthShape
import Hilbert16.OwningSymbols.Pending.DerivItemFits
import Hilbert16.OwningSymbols.Pending.DerivLabelBounds
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Pending.DerivTransitions
import Hilbert16.OwningSymbols.Pending.OpenDerivDemandFloor
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Derivative tails with their original source-bearing bounds

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

/-- The transition side budget precedes the controlled family.
See 04-calculus.tex:351–402,407–429. -/
def derivativeTailNeed : PacketRequest m n k b → ℝ → ℝ :=
  (derivTransitions_with_shape T slot σ).choose

/-- The transition side budget reads only the data of a request before the ceiling. -/
theorem derivativeTailNeed_beforeCeiling : NeedBeforeCeiling (derivativeTailNeed T slot σ) :=
  needBeforeCeiling_of_sameShape (derivTransitions_with_shape T slot σ).choose_spec.2.1

/-- Label and transition estimates use the same full input bounds. The
transition truncations are the canonical truncations of the derivative tree.
The indicated pair of jets is paid on its own use, 04-calculus.tex:356–402,407–429. -/
def derivativeTailBoundsFromInputs
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W : PacketRequest m n k b)
    (hW : (derivLeafDemand T slot σ R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : OwningSymbols.TailBoundsOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E B (fun a => T.evaluate _
        ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR) W
        ((derivTailLeafDemand_refines T slot σ R hR).trans hW) (A.test a) (E a)))
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas A E B (fun a => (σ q h).evaluate _
        ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R) W
        (((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
          ((derivDemand_refines_leaf T slot σ R hR).trans hW)) (A.test a) (E a)))
    (paid : ∀ q hq, DerivativeMultiplierControl (symAtlas T.atlas σ) p π q
      (tailRequested p π R) TB.toTailLabelBoundsOn (TBs q hq))
    (K : ℝ) (hK : PacketLabelGrowth A E (derivLeafDemand T slot σ R hR) K)
    (hside : derivativeTailNeed T slot σ R K ≤ R.minimumSideWeight) :
    { TB' : OwningSymbols.TailBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B
      (fun a => (derivEvaluation_exists T slot σ R
        (T.evaluate _ ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR) W
          ((derivTailLeafDemand_refines T slot σ R hR).trans hW) (A.test a) (E a))
        (fun q h => (σ q h).evaluate _
          ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R) W
          (((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
            ((derivDemand_refines_leaf T slot σ R hR).trans hW)) (A.test a) (E a))).choose) //
      ∀ t ht, (TB'.transition t ht).truncation =
        sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget } := by
  have DRS := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  have hsymL : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (q : Fin m) (h : p ≤ q),
      ((σ q h).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        (DRS.symbol q h R)).Refines (derivLeafDemand T slot σ R hR) :=
    fun R hR q h => ((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
      (derivDemand_refines_leaf T slot σ R hR)
  have hspec := fun a => (derivEvaluation_exists T slot σ R
    (T.evaluate _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
      (A.test a) (E a))
    (fun q h => (σ q h).evaluate _ (DRS.symbol q h R) W
      ((hsymL R hR q h).trans hW) (A.test a) (E a))).choose_spec.1
  have hD := fun a => (derivEvaluation_exists T slot σ R
    (T.evaluate _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
      (A.test a) (E a))
    (fun q h => (σ q h).evaluate _ (DRS.symbol q h R) W
      ((hsymL R hR q h).trans hW) (A.test a) (E a))).choose_spec.2
  let LB := (derivLabelBounds_with_source_controls_exists T slot σ R A E B _ _ _ hspec hD TB TBs paid).choose
  let tr := (derivTransitions_with_shape T slot σ).choose_spec.2.2 R hR A E B _ _ _ hspec TB TBs
    (fun q h t ht => ((TBs q h).transition t ht).truncation_terms)
    K hK
    (T.growthOfBase _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
      ι A E _ (DRS.tail R hR) K (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (derivTailLeafDemand_refines T slot σ R hR) hK))
    (fun q h => (σ q h).growthOfBase _ (DRS.symbol q h R) W
      ((hsymL R hR q h).trans hW) ι A E _ (DRS.symbol q h R) K
      (PacketRequest.GrowthExtension.refl _)
      (PacketLabelGrowth.of_refines (hsymL R hR q h) hK)) hside hW
  exact ⟨{
    toTailLabelBoundsOn := LB
    transitionThreshold := tr.choose
    transitionThreshold_expressions := tr.choose_spec.1
    transitionConstant := tr.choose_spec.2.choose
    transition := fun t ht => ((Classical.choice tr.choose_spec.2.choose_spec) t ht).1 },
    fun t ht => ((Classical.choice tr.choose_spec.2.choose_spec) t ht).2⟩

/-- The paired label certificate applies to the label part of these same full
bounds, with both relative factors reduced by one half, 04-calculus.tex:407–429. -/
theorem derivativeTailBoundsFromInputs_factor_output
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W : PacketRequest m n k b)
    (hW : (derivLeafDemand T slot σ R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E)
    (TB : OwningSymbols.TailBoundsOn
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas A E B (fun a => T.evaluate _
        ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR) W
        ((derivTailLeafDemand_refines T slot σ R hR).trans hW) (A.test a) (E a)))
    (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas A E B (fun a => (σ q h).evaluate _
        ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R) W
        (((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
          ((derivDemand_refines_leaf T slot σ R hR).trans hW)) (A.test a) (E a)))
    (paid : ∀ q hq, DerivativeMultiplierControl (symAtlas T.atlas σ) p π q
      (tailRequested p π R) TB.toTailLabelBoundsOn (TBs q hq))
    (K : ℝ) (hK : PacketLabelGrowth A E (derivLeafDemand T slot σ R hR) K)
    (hside : derivativeTailNeed T slot σ R K ≤ R.minimumSideWeight)
    (theta : ℝ) (hT : TailSourceFactorOutput B TB.toTailLabelBoundsOn theta)
    (hS : ∀ q h, SharedTailSourceFactorOutput B (TBs q h) theta) :
    TailSourceFactorOutput B
      (derivativeTailBoundsFromInputs T slot σ R hR W hW ι A E B TB TBs paid K hK hside).val.toTailLabelBoundsOn
      (theta / 2) := by
  have DRS := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  have hsymL : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (q : Fin m) (h : p ≤ q),
      ((σ q h).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        (DRS.symbol q h R)).Refines (derivLeafDemand T slot σ R hR) :=
    fun R hR q h => ((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
      (derivDemand_refines_leaf T slot σ R hR)
  have hspec := fun a => (derivEvaluation_exists T slot σ R
    (T.evaluate _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
      (A.test a) (E a))
    (fun q h => (σ q h).evaluate _ (DRS.symbol q h R) W
      ((hsymL R hR q h).trans hW) (A.test a) (E a))).choose_spec.1
  have hD := fun a => (derivEvaluation_exists T slot σ R
    (T.evaluate _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
      (A.test a) (E a))
    (fun q h => (σ q h).evaluate _ (DRS.symbol q h R) W
      ((hsymL R hR q h).trans hW) (A.test a) (E a))).choose_spec.2
  exact (derivLabelBounds_with_source_controls_exists T slot σ R A E B _ _ _ hspec hD TB TBs paid).choose_spec
    theta hT hS

/-- The literal derivative atlas and evaluation retain their estimates
on the selected finite requests, 04-calculus.tex:245–313,356–402,407–429. -/
def derivativeTailCoreOf
    (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) :
    PacketTailCore C D p π (fun sign => liftedIndependentJet (g sign) [slot]) := by
  have DRS := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  have DS := derivDemand_spec T slot σ
  have hA := derivAtlas_spec T slot σ
  have hsymL : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (q : Fin m) (h : p ≤ q),
      ((σ q h).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        (DRS.symbol q h R)).Refines (derivLeafDemand T slot σ R hR) :=
    fun R hR q h => (DS.symbol_refines R hR q h).trans (derivDemand_refines_leaf T slot σ R hR)
  refine {
    atlas := derivAtlas T slot σ
    root_eq := fun sign => by
      rw [hA.2.2.2 sign]
      unfold derivRaw
      rw [if_pos (by simp)]
      change derivSlotTerm T.atlas slot sign ⟨p.castSucc, π⟩ = _
      rw [derivSlotTerm, if_pos (hroot sign), T.root_eq sign]
    prefix_support := hA.2.2.1
    formula := derivAtlas_formula T slot σ
    demand := derivLeafDemand T slot σ
    demand_refines := fun R hR =>
      (derivDemand_refines T slot σ R hR).trans (derivDemand_refines_leaf T slot σ R hR)
    demand_guarded := fun R hR hG =>
      leafRoomRequestSelected_guarded _ (derivCutLabels T slot σ R) (DS.guarded R hR hG)
    demand_loose := fun R hR =>
      (leafRoomRequestSelected_loose _ (derivCutLabels T slot σ R) _).trans (DS.loose R hR)
    demand_raiseSideWeight := fun R hR W =>
      (congrArg (leafRoomRequestSelected _ (derivCutLabels T slot σ R))
        (DS.raiseSideWeight R hR W)).trans
        (leafRoomRequestSelected_raiseSideWeight _ (derivCutLabels T slot σ R) _ W)
    demand_transitions := derivLeafDemand_transitions T slot σ
    demand_growthExtension := fun L R hL hR h =>
      leafRoomRequestSelected_growthExtension _ (derivCutLabels_mono T slot σ h.refines)
        (DS.growthExtension L R hL hR h)
    demand_mono := fun L R hL hR h => derivLeafDemand_mono T slot σ hL hR h
    demand_itemFits := derivLeafDemand_itemFits T slot σ
    demand_floor := derivLeafDemand_open_floor T slot σ C.labelDomains_open T.demand_floor
      (fun q hq => (σ q hq).demand_floor)
    evaluate := fun R hR W hW Tst E =>
      (derivEvaluation_exists T slot σ R
        (T.evaluate _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW) Tst E)
        (fun q h => (σ q h).evaluate _ (DRS.symbol q h R) W
          ((hsymL R hR q h).trans hW) Tst E)).choose
    evaluate_weaken := fun R hR W W' hW hW' h hB Tst E =>
      derivEvalDomains_congr π T.atlas σ (derivAtlas T slot σ)
        (derivEvaluation_exists T slot σ R
          (T.evaluate _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
            (Tst.weaken h) (E.weaken h))
          (fun q hq => (σ q hq).evaluate _ (DRS.symbol q hq R) W
            ((hsymL R hR q hq).trans hW) (Tst.weaken h) (E.weaken h))).choose_spec.2
        (derivEvaluation_exists T slot σ R
          (T.evaluate _ (DRS.tail R hR) W' ((derivTailLeafDemand_refines T slot σ R hR).trans hW')
            Tst E)
          (fun q hq => (σ q hq).evaluate _ (DRS.symbol q hq R) W'
            ((hsymL R hR q hq).trans hW') Tst E)).choose_spec.2
        (T.evaluate_weaken _ (DRS.tail R hR) W W'
          ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
          ((derivTailLeafDemand_refines T slot σ R hR).trans hW') h hB Tst E)
        (fun q hq => (σ q hq).evaluate_weaken _ (DRS.symbol q hq R) W W'
          ((hsymL R hR q hq).trans hW) ((hsymL R hR q hq).trans hW') h hB Tst E)
    demand_sameShape := fun _ _ hL hL' h => derivLeafDemand_sameShape T slot σ hL hL' h
    growth_sameShape := fun L L' h K => by
      simp only [T.growth_sameShape _ _ (derivGrowth_sameShape T slot σ h).1 K,
        (derivGrowth_sameShape T slot σ h).2.1 K, (derivGrowth_sameShape T slot σ h).2.2]
    growth := fun L K => |T.growth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot L) K| +
      ∑ q : Fin m, |symGrowth T slot σ L K q| + derivGrowthExtra T slot σ L
    growth_raiseSideWeight := fun L W K => by
      have hx : derivGrowthExtra T slot σ (L.raiseSideWeight W) = derivGrowthExtra T slot σ L := rfl
      have hs : ∑ q : Fin m, |symGrowth T slot σ (L.raiseSideWeight W) K q| =
          ∑ q : Fin m, |symGrowth T slot σ L K q| := by
        refine Finset.sum_congr rfl fun q _ => ?_
        unfold symGrowth
        split
        · rename_i h
          rw [(DRS.raiseSideWeight L W).2 q, (σ q h).growth_raiseSideWeight]
        · rfl
      rw [(DRS.raiseSideWeight L W).1, T.growth_raiseSideWeight, hx, hs]
    growthOfBase := fun R hR W hW ι A E L hL K hLR hK =>
      derivGrowth T slot σ R A E L _ _ _
        (fun a => (derivEvaluation_exists T slot σ R
          (T.evaluate _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
            (A.test a) (E a))
          (fun q h => (σ q h).evaluate _ (DRS.symbol q h R) W
            ((hsymL R hR q h).trans hW) (A.test a) (E a))).choose_spec.1) _ _
        (T.growthOfBase _ (DRS.tail R hR) W _ ι A E _ (DRS.tail L hL) K
          (DRS.growthExtension L R hLR).1
          (PacketLabelGrowth.of_refines (derivTailLeafDemand_refines T slot σ L hL) hK))
        (fun q h => by
          have hq := (σ q h).growthOfBase _ (DRS.symbol q h R) W
            ((hsymL R hR q h).trans hW) ι A E _ (DRS.symbol q h L) K
            ((DRS.growthExtension L R hLR).2 q)
            (PacketLabelGrowth.of_refines (hsymL L hL q h) hK)
          unfold symGrowth
          rw [dif_pos h]
          exact hq)
    sideNeed := fun R K => max (max
      (T.sideNeed (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K)
      (∑ q : Fin m, |symSideNeed T slot σ R K q|)) (derivativeTailNeed T slot σ R K)
    sideNeed_raiseSideWeight := fun R W K => by
      have hs : ∑ q : Fin m, |symSideNeed T slot σ (R.raiseSideWeight W) K q| =
          ∑ q : Fin m, |symSideNeed T slot σ R K q| := by
        refine Finset.sum_congr rfl fun q _ => ?_
        unfold symSideNeed
        split
        · rename_i h
          rw [(DRS.raiseSideWeight R W).2 q, (σ q h).sideNeed_raiseSideWeight]
        · rfl
      rw [(DRS.raiseSideWeight R W).1, T.sideNeed_raiseSideWeight, derivativeTailNeed,
        (derivTransitions_with_shape T slot σ).choose_spec.1, hs]
    bounds := ?_ }
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, TBs, paid⟩ := control R hR hG W hW ι A E B K hK
    ((le_max_left _ _).trans hside)
  exact ⟨(derivativeTailBoundsFromInputs T slot σ R hR W hW ι A E B TB TBs paid K hK
    ((le_max_right _ _).trans hside)).val⟩

/-- The literal derivative obeys the formal array rule and preserves both
orders when its tail and owning symbols do, 04-calculus.tex:356–402. -/
theorem derivativeTailCoreOf_spec
    (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ) :
    (∀ sign, ((derivativeTailCoreOf T slot σ hroot control).atlas.tree.array sign).toHahnSeries =
      (slotDerivativeArray slot (T.atlas.tree.array sign)).toHahnSeries +
        ∑ q : Fin m, if h : p ≤ q then
          (exponentWeightArray q (T.atlas.tree.array sign)).toHahnSeries *
            ((σ q h).atlas.tree.array sign).toHahnSeries else 0) ∧
    (T.KeepsOrders → (∀ (q : Fin m) (h : p ≤ q) (R : PacketRequest m n k b) (hR : TailRequest q R),
      ((σ q h).demand R hR).jetOrder = R.jetOrder ∧
        ((σ q h).demand R hR).taylorOrder = R.taylorOrder) →
      (derivativeTailCoreOf T slot σ hroot control).KeepsOrders) := by
  refine ⟨(derivAtlas_spec T slot σ).2.1, ?_⟩
  intro hT hσ R hR
  change (derivLeafDemand T slot σ R hR).jetOrder = R.jetOrder ∧
    (derivLeafDemand T slot σ R hR).taylorOrder = R.taylorOrder
  have hsym : (symbolDemands T slot σ R).jetOrder = R.jetOrder ∧
      (symbolDemands T slot σ R).taylorOrder = R.taylorOrder := by
    unfold symbolDemands
    induction (bandsFrom p).attach.toList with
    | nil => exact ⟨rfl, rfl⟩
    | cons q l ih =>
      rw [List.foldr_cons, unionReq_jetOrder, unionReq_taylorOrder, ih.1, ih.2, symbolDemandAt,
        (hσ _ _ _ _).1, (hσ _ _ _ _).2]
      exact ⟨by simp [derivSymbolRequest], by simp [derivSymbolRequest]⟩
  simp only [derivLeafDemand, leafRoomRequestSelected, PacketRequest.withRoom,
    derivDemand, derivTailDemand, unionReq_jetOrder, unionReq_taylorOrder]
  rw [(hT _ _).1, (hT _ _).2, hsym.1, hsym.2]
  exact ⟨by simp [tailRequested, derivTailRequest], by simp [tailRequested, derivTailRequest]⟩

end

end Hilbert16.IndependentDerivatives
