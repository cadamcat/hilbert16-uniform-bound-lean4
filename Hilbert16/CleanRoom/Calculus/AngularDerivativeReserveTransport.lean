import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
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
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredDerivativeLabel
import Hilbert16.CleanRoom.Calculus.AngularMeasuredTailFloor
import Hilbert16.CleanRoom.Calculus.AngularTailReserveTransport
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeContributions
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DerivativeMultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SharedTailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.DerivDemandSpec
import Hilbert16.OwningSymbols.Pending.DerivEvaluation
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Pending.DerivTransitions
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The reserve fraction on the actual differentiated tail

The supported source sum and the canonical transition truncations use
the same tail and owning symbol evaluations. The construction depth is
fixed by the finite request. Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:245–313,356–402,407–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

/-- The canonical cuts and the selected source factors keep the
measured label prices on the actual derivative tail. -/
theorem derivativeTailBoundsFromInputs_with_labelCharges_and_count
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
    {theta : ℝ} (tailSource : TailSourceFactorOutput B TB.toTailLabelBoundsOn theta)
    (symbolSource : ∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) theta)
    {rate : Bool → (j : Fin m) → Space j.val → ℝ} {symbolRate : ℝ}
    (measuredTail : ∃ r, r < 1 ∧ TailSourceFloorsByLabel TB.toTailLabelBoundsOn r rate)
    (measuredSymbols : ∀ q hq, ∃ r, r < 1 ∧
      TailSourceFloor (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise) r symbolRate)
    (symbolBudget : ∀ sign j α, rate sign j α ≤ symbolRate)
    (mixedBudget : ∀ sign (j : Fin m) (α a b' : Space j.val) (q : Fin m) (depth : q.val < j.val),
      (a, b') ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α →
      UnderPrefix p π ⟨j.castSucc, a⟩ → UnderPrefix q 0 ⟨j.castSucc, b'⟩ →
      a ⟨q.val, depth⟩ ≠ 0 → rate sign j α ≤ rate sign j a) :
    ∃ TB' : OwningSymbols.TailBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B
      (fun a => (derivEvaluation_exists T slot σ R
        (T.evaluate _ ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR) W
          ((derivTailLeafDemand_refines T slot σ R hR).trans hW) (A.test a) (E a))
        (fun q h => (σ q h).evaluate _
          ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R) W
          (((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
            ((derivDemand_refines_leaf T slot σ R hR).trans hW)) (A.test a) (E a))).choose),
      TailSourceFactorOutput B TB'.toTailLabelBoundsOn (theta * B.joinReserve) ∧
      (∃ r, B.joinReserve ≤ r ∧ r < 1 ∧ TailSourceFloorsByLabel TB'.toTailLabelBoundsOn r rate) ∧
      (TB.sourceCount = 0 → (∀ q hq, (TBs q hq).sourceCount = 0) → TB'.sourceCount = 0) ∧
      ∀ t ht, (TB'.transition t ht).truncation =
        sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget := by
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
  obtain ⟨LB, empty, floor, retain⟩ := derivLabelBounds_with_measuredLabelSources_and_count_exists T slot σ R A E B
    _ _ _ hspec hD TB TBs paid measuredTail measuredSymbols symbolBudget mixedBudget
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
    retain theta tailSource symbolSource, floor, empty,
    fun t ht => ((Classical.choice tr.choose_spec.2.choose_spec) t ht).2⟩

/-- The original reserve estimate with measured tail source prices. -/
theorem derivativeTailBoundsFromInputs_with_labelCharges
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
    {theta : ℝ} (tailSource : TailSourceFactorOutput B TB.toTailLabelBoundsOn theta)
    (symbolSource : ∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) theta)
    {rate : Bool → (j : Fin m) → Space j.val → ℝ} {symbolRate : ℝ}
    (measuredTail : ∃ r, r < 1 ∧ TailSourceFloorsByLabel TB.toTailLabelBoundsOn r rate)
    (measuredSymbols : ∀ q hq, ∃ r, r < 1 ∧
      TailSourceFloor (derivativeSymbolLabels (TBs q hq) (paid q hq).pointwise) r symbolRate)
    (symbolBudget : ∀ sign j α, rate sign j α ≤ symbolRate)
    (mixedBudget : ∀ sign (j : Fin m) (α a b' : Space j.val) (q : Fin m) (depth : q.val < j.val),
      (a, b') ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc α →
      UnderPrefix p π ⟨j.castSucc, a⟩ → UnderPrefix q 0 ⟨j.castSucc, b'⟩ →
      a ⟨q.val, depth⟩ ≠ 0 → rate sign j α ≤ rate sign j a) :
    ∃ TB' : OwningSymbols.TailBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B
      (fun a => (derivEvaluation_exists T slot σ R
        (T.evaluate _ ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR) W
          ((derivTailLeafDemand_refines T slot σ R hR).trans hW) (A.test a) (E a))
        (fun q h => (σ q h).evaluate _
          ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R) W
          (((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
            ((derivDemand_refines_leaf T slot σ R hR).trans hW)) (A.test a) (E a))).choose),
      TailSourceFactorOutput B TB'.toTailLabelBoundsOn (theta * B.joinReserve) ∧
      (∃ r, B.joinReserve ≤ r ∧ r < 1 ∧ TailSourceFloorsByLabel TB'.toTailLabelBoundsOn r rate) ∧
      ∀ t ht, (TB'.transition t ht).truncation =
        sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget := by
  obtain ⟨out, factor, floor, _, transitions⟩ := derivativeTailBoundsFromInputs_with_labelCharges_and_count
    T slot σ R hR W hW ι A E B TB TBs paid K hK hside tailSource symbolSource
    measuredTail measuredSymbols symbolBudget mixedBudget
  exact ⟨out, factor, floor, transitions⟩

/-- The stronger source factors and the canonical transition truncations
are read on one chosen derivative tail. -/
theorem derivativeTailBoundsFromInputs_with_reserve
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
    {theta : ℝ} (tailSource : TailSourceFactorOutput B TB.toTailLabelBoundsOn theta)
    (symbolSource : ∀ q hq, SharedTailSourceFactorOutput B (TBs q hq) theta) :
    ∃ TB' : OwningSymbols.TailBoundsOn (tailRequested p π R) (derivAtlas T slot σ) A E B
      (fun a => (derivEvaluation_exists T slot σ R
        (T.evaluate _ ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).tail R hR) W
          ((derivTailLeafDemand_refines T slot σ R hR).trans hW) (A.test a) (E a))
        (fun q h => (σ q h).evaluate _
          ((derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot).symbol q h R) W
          (((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
            ((derivDemand_refines_leaf T slot σ R hR).trans hW)) (A.test a) (E a))).choose),
      TailSourceFactorOutput B TB'.toTailLabelBoundsOn (theta * B.joinReserve) ∧
      ∀ t ht, (TB'.transition t ht).truncation =
        sourcePrefixTruncation (derivAtlas T slot σ).tree t.sign t.band t.prefixValues t.budget := by
  obtain ⟨bounds, source, _, truncation⟩ :=
    derivativeTailBoundsFromInputs_with_labelCharges T slot σ R hR W hW ι A E B TB TBs paid
      K hK hside tailSource symbolSource
      (rate := fun _ _ _ => 0) (symbolRate := 0)
      ⟨0, zero_lt_one, fun _ _ _ _ _ _ _ _ _ => by simp⟩
      (fun _ _ => ⟨0, zero_lt_one, fun _ _ _ _ _ _ _ _ _ => by simp⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl)
  exact ⟨bounds, source, truncation⟩

/-- The finite derivative depth bounds the depths of all actual input
tails and allows one multiplication of each live Leibniz term. -/
def derivativeReserveDepth (depthT : PacketRequest m n k b → ℕ)
    (depthS : ∀ q : Fin m, p ≤ q → PacketRequest m n k b → ℕ)
    (R : PacketRequest m n k b) : ℕ :=
  depthT (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) +
    ∑ q : Fin m, if h : p ≤ q then
      depthS q h (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) else 0

/-- The selected derivative tail pays a reserve fraction using the depth
of the actual coefficient and symbol demands. -/
theorem derivativeTailReserveTransport
    (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ)
    (depthT : PacketRequest m n k b → ℕ)
    (depthS : ∀ q : Fin m, p ≤ q → PacketRequest m n k b → ℕ)
    (hT : TailReserveTransport T depthT)
    (hS : ∀ q h, SymbolReserveTransport (σ q h) (depthS q h)) :
    TruncatedTailReserveTransport (derivativeTailCoreOf T slot σ hroot control)
      (fun R => derivativeReserveDepth T slot σ depthT depthS R + 1) := by
  intro R hR hG W hW ι A E B K hK hside
  have DRS := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  have hsymL : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (q : Fin m) (h : p ≤ q),
      ((σ q h).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        (DRS.symbol q h R)).Refines (derivLeafDemand T slot σ R hR) :=
    fun R hR q h => ((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
      (derivDemand_refines_leaf T slot σ R hR)
  obtain ⟨TB, hTB⟩ := hT _ (DRS.tail R hR) (DRS.guarded R hG).1 W
    ((derivTailLeafDemand_refines T slot σ R hR).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (derivTailLeafDemand_refines T slot σ R hR) hK)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hside))
  have hsupplier := fun q (h : p ≤ q) => hS q h _ (DRS.symbol q h R) ((DRS.guarded R hG).2 q) W
    ((hsymL R hR q h).trans hW) ι A E B K
    (PacketLabelGrowth.of_refines (hsymL R hR q h) hK)
    ((symSideNeed_le T slot σ R K q h).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hside)))
  let TBs := fun q (h : p ≤ q) => (hsupplier q h).choose
  have hTBs := fun q (h : p ≤ q) => (hsupplier q h).choose_spec
  let depth := derivativeReserveDepth T slot σ depthT depthS R
  have hdepthT : depthT (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) ≤ depth := Nat.le_add_right ..
  have hdepthS (q : Fin m) (h : p ≤ q) :
      depthS q h (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) ≤ depth := by
    have one := Finset.single_le_sum (s := Finset.univ)
      (f := fun l : Fin m => if h : p ≤ l then
        depthS l h (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π l R) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    rw [dite_eq_left h] at one
    exact one.trans (Nat.le_add_left ..)
  have shrink {d : ℕ} (h : d ≤ depth) : B.joinReserve ^ depth ≤ B.joinReserve ^ d := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg B.joinReserve_positive.le _) (pow_le_one₀
      B.joinReserve_positive.le B.joinReserve_lt_one.le)
  have paid := fun q (h : p ≤ q) =>
    derivativeMultiplierControl_of_origins (symAtlas T.atlas σ) p π q (tailRequested p π R)
      hTB (hTBs q h)
  obtain ⟨out, rate, truncation⟩ := derivativeTailBoundsFromInputs_with_reserve T slot σ R hR W hW
    ι A E B TB TBs paid K hK ((le_max_right _ _).trans hside)
    (hTB.mono (pow_nonneg B.joinReserve_positive.le depth) (shrink hdepthT))
    (fun q h => (hTBs q h).mono (pow_nonneg B.joinReserve_positive.le depth) (shrink (hdepthS q h)))
  refine ⟨out, ?_, truncation⟩
  change TailSourceFactorOutput B out.toTailLabelBoundsOn (B.joinReserve ^ (depth + 1))
  rw [pow_succ]
  exact rate


#print axioms derivativeTailBoundsFromInputs_with_labelCharges
#print axioms derivativeTailBoundsFromInputs_with_reserve
#print axioms derivativeTailReserveTransport

end Hilbert16.CleanRoom
