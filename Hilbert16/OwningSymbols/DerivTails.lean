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
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LeafRoomDemand
import Hilbert16.OwningSymbols.LiftedConstants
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
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Independent derivatives of tails

The independent derivative of a tail beginning at band `p` is a tail: its atlas is the
derivative atlas (slot derivatives of the raws plus the mixed fiber products with the owning
symbols), its tree the formal monomial rule. A request is answered by the tail at the
slot-extended tail request and by every symbol at its request.
Source: 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The retained children of an owning symbol's transitions are below one more than the
budget, as for packet transitions (`UniformTransition.truncation_terms`).
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109. -/
theorem symbolTransition_retained {C : PacketCore Tag F n b} {q : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (S : OwningDerivativeSymbol C q slot)
    (R : PacketRequest m n k b) (hR : TailRequest q R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (S.demand R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (K : ℝ) (hK : PacketLabelGrowth A E (S.demand R hR) K)
    (hS : S.sideNeed R K ≤ R.minimumSideWeight) :
    ∀ t ht, ∀ a ∈ (((S.bounds R hR hG W hW ι A E B K hK hS).some).transition t ht).truncation.terms,
      a < max 0 t.budget + 1 :=
  fun t ht => ((S.bounds R hR hG W hW ι A E B K hK hS).some.transition t ht).truncation_terms

/-- A tail whose bounds are available with every transition at the source truncation of its
tree, the truncation a plan fixes before any family. Source: 04-calculus.tex:101–127,356–402. -/
def PacketTailCore.SourceTruncated {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {root : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π root) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (T.demand R hR).Refines W)
    (ι : Type) (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (T.demand R hR) K → T.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : TailBoundsOn (tailRequested p π R) T.atlas A E B
        (fun a => T.evaluate R hR W hW (A.test a) (E a)),
        ∀ t ht, (TB.transition t ht).truncation =
          sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues t.budget

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

theorem symSideNeed_le (R : PacketRequest m n k b) (K : ℝ) (q : Fin m) (h : p ≤ q) :
    (σ q h).sideNeed (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K ≤
      ∑ q' : Fin m, |symSideNeed T slot σ R K q'| := by
  have h1 : (σ q h).sideNeed (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) K =
      symSideNeed T slot σ R K q := by
    unfold symSideNeed
    rw [dif_pos h]
  rw [h1]
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun q' => |symSideNeed T slot σ R K q'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q))

/-- The selected tail and symbol bounds pay for the two factors on
each actual mixed derivative term. The finite requests precede the family.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:245–313,356–402,407–429. -/
def DerivativeProductControl : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R), TailUsesGuarded R →
    ∀ (W : PacketRequest m n k b) (hW : (derivLeafDemand T slot σ R hR).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (derivLeafDemand T slot σ R hR) K →
      max (T.sideNeed (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K)
        (∑ q : Fin m, |symSideNeed T slot σ R K q|) ≤ R.minimumSideWeight →
      ∃ (TB : TailBoundsOn
            (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
            T.atlas A E B (fun a => T.evaluate _
              ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR) W
              ((derivTailLeafDemand_refines T slot σ R hR).trans hW) (A.test a) (E a)))
        (TBs : ∀ q (h : p ≤ q), Blueprint.TailBoundsOn
          (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
          (σ q h).atlas A E B (fun a => (σ q h).evaluate _
            ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R) W
            (((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
              ((derivDemand_refines_leaf T slot σ R hR).trans hW)) (A.test a) (E a))),
        ∀ q hq, Hilbert16.IndependentDerivatives.DerivativeMultiplierControl
          (symAtlas T.atlas σ) p π q (tailRequested p π R) TB.toTailLabelBoundsOn (TBs q hq)

/-- The independent derivative of a tail. Source: 04-calculus.tex:245–313,356–402. -/
theorem tailDerivative_of_tools (control : DerivativeProductControl T slot σ)
    (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π) :
    ∃ T' : PacketTailCore C D p π (fun sign => liftedIndependentJet (g sign) [slot]),
      (∀ sign, (T'.atlas.tree.array sign).toHahnSeries =
        (slotDerivativeArray slot (T.atlas.tree.array sign)).toHahnSeries +
          ∑ q : Fin m, if h : p ≤ q then
            (exponentWeightArray q (T.atlas.tree.array sign)).toHahnSeries *
              ((σ q h).atlas.tree.array sign).toHahnSeries
          else 0) ∧
      (T.KeepsOrders → (∀ (q : Fin m) (h : p ≤ q) (R : PacketRequest m n k b) (hR : TailRequest q R),
        ((σ q h).demand R hR).jetOrder = R.jetOrder ∧
          ((σ q h).demand R hR).taylorOrder = R.taylorOrder) → T'.KeepsOrders) ∧
      T'.SourceTruncated := by
  obtain ⟨need, hneed, htr⟩ := derivTransitions_exists T slot σ
  have DRS := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  have DS := derivDemand_spec T slot σ
  have hA := derivAtlas_spec T slot σ
  have hsymL : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (q : Fin m) (h : p ≤ q),
      ((σ q h).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R)).Refines
          (derivLeafDemand T slot σ R hR) :=
    fun R hR q h => (DS.symbol_refines R hR q h).trans (derivDemand_refines_leaf T slot σ R hR)
  have hstrong : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R),
      TailUsesGuarded R → ∀ (W : PacketRequest m n k b) (hW : (derivLeafDemand T slot σ R hR).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι)
      (E : ∀ a, PacketEvaluation C (A.test a)) (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (derivLeafDemand T slot σ R hR) K →
      max (max (T.sideNeed (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) K)
        (∑ q : Fin m, |symSideNeed T slot σ R K q|)) (need R K) ≤ R.minimumSideWeight →
      ∃ TB : TailBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B
        (fun a => (derivEvaluation_exists T slot σ R
          (T.evaluate _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
            (A.test a) (E a))
          (fun q h => (σ q h).evaluate _ (DRS.symbol q h R) W
            ((hsymL R hR q h).trans hW) (A.test a) (E a))).choose),
        ∀ t ht, (TB.transition t ht).truncation =
          sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues
            t.budget := by
    intro R hR hG W hW ι A E B K hK hside
    obtain ⟨TB, TBs, paid⟩ := control R hR hG W hW ι A E B K hK
      ((le_max_left _ _).trans hside)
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
    obtain ⟨LB⟩ := derivLabelBounds_exists T slot σ R A E B _ _ _ hspec hD TB TBs paid
    obtain ⟨H, hH, K', ⟨TR⟩⟩ := htr R hR A E B _ _ _ hspec TB TBs
      (fun q h t ht => ((TBs q h).transition t ht).truncation_terms)
      K hK
      (T.growthOfBase _ (DRS.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
        ι A E _ (DRS.tail R hR) K (PacketRequest.GrowthExtension.refl _)
        (PacketLabelGrowth.of_refines (derivTailLeafDemand_refines T slot σ R hR) hK))
      (fun q h => (σ q h).growthOfBase _ (DRS.symbol q h R) W
        ((hsymL R hR q h).trans hW) ι A E _ (DRS.symbol q h R) K
        (PacketRequest.GrowthExtension.refl _)
        (PacketLabelGrowth.of_refines (hsymL R hR q h) hK))
      ((le_max_right _ _).trans hside) hW
    exact ⟨{
      toTailLabelBoundsOn := LB
      transitionThreshold := H
      transitionThreshold_expressions := hH
      transitionConstant := K'
      transition := fun t ht => (TR t ht).1 }, fun t ht => (TR t ht).2⟩
  refine ⟨{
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
      (∑ q : Fin m, |symSideNeed T slot σ R K q|)) (need R K)
    sideNeed_raiseSideWeight := fun R W K => by
      have hs : ∑ q : Fin m, |symSideNeed T slot σ (R.raiseSideWeight W) K q| =
          ∑ q : Fin m, |symSideNeed T slot σ R K q| := by
        refine Finset.sum_congr rfl fun q _ => ?_
        unfold symSideNeed
        split
        · rename_i h
          rw [(DRS.raiseSideWeight R W).2 q, (σ q h).sideNeed_raiseSideWeight]
        · rfl
      rw [(DRS.raiseSideWeight R W).1, T.sideNeed_raiseSideWeight, hneed, hs]
    bounds := fun R hR hG W hW ι A E B K hK hside =>
      ⟨(hstrong R hR hG W hW ι A E B K hK hside).choose⟩ }, hA.2.1, ?_,
    fun R hR hG W hW ι A E B K hK hside => hstrong R hR hG W hW ι A E B K hK hside⟩
  intro hT hσ R hR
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

end Hilbert16.OwningSymbols
