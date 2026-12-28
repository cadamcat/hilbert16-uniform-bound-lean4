import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.IndependentDerivatives.SourceControls.BackstepRequests
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Pending.DerivDemandSpec
import Hilbert16.OwningSymbols.Pending.DerivEvalWeaken
import Hilbert16.OwningSymbols.Pending.DerivEvaluation
import Hilbert16.OwningSymbols.Pending.DerivOccurrences
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.Pending.DerivTransitions
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Derivative requests on a longer backward interval

Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,245–313,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

set_option maxHeartbeats 1600000 in
/-- Extend the backward interval before taking the finite union of the
differentiated request and the symbol requests at the contributing bands.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:245–313,356–402. -/
theorem derivDemand_backstep (ht : TailBackstepStable T)
    (hs : ∀ q h, SymbolBackstepStable (σ q h)) (R : PacketRequest m n k b)
    (hR : PrefixTailRequest p π R) (c : ℝ) (hc : R.backstep ≤ c) :
    derivLeafDemand T slot σ (R.withBackstep c hc) hR =
      setBackstep c (R.backstep_positive.trans_le hc) (derivLeafDemand T slot σ R hR) := by
  let X := R.withBackstep c hc
  have h0 := R.backstep_positive.trans_le hc
  have ds := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  have htail : derivTailDemand T slot σ X hR = setBackstep c h0 (derivTailDemand T slot σ R hR) :=
    ht.demand _ (ds.tail R hR) c hc (ds.tail X hR)
  have joined : symbolDemands T slot σ X = setBackstep c h0 (symbolDemands T slot σ R) := by
    unfold symbolDemands
    induction (bandsFrom p).attach.toList with
    | nil => rfl
    | cons q qs ih =>
      have hq : symbolDemandAt T slot σ X q = setBackstep c h0 (symbolDemandAt T slot σ R q) :=
        (hs q.1 (mem_bandsFrom q.2)).demand _ (ds.symbol q.1 (mem_bandsFrom q.2) R)
          c hc (ds.symbol q.1 (mem_bandsFrom q.2) X)
      simp only [List.foldr_cons, hq, ih, setBackstep_union]
  have base : tailRequested p π X = setBackstep c h0 (tailRequested p π R) := rfl
  have joined' : derivDemand T slot σ X hR = setBackstep c h0 (derivDemand T slot σ R hR) := by
    unfold derivDemand
    rw [htail, joined, base, setBackstep_union, setBackstep_union]
  change leafRoomRequestSelected _ (derivCutLabels T slot σ R) (derivDemand T slot σ X hR) = _
  rw [joined']
  exact setBackstep_leaf c h0 _ _ _

set_option maxHeartbeats 2400000 in
/-- All derivative terms on the fixed family use the same test and input
domains. The growth estimate at the transition reads only its finite shape.
Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,288–313,356–402. -/
theorem derivativeTail_backstep
    (hroot : ∀ sign, reachableRawPrefix T.atlas.tree sign (Nat.le_of_lt p.isLt) π)
    (control : DerivativeProductControl T slot σ)
    (ht : TailBackstepStable T) (hs : ∀ q h, SymbolBackstepStable (σ q h)) :
    TailBackstepStable (derivativeTailCoreOf T slot σ hroot control) := by
  have ds := derivRequestSpec T.atlas (symAtlas T.atlas σ) p π slot
  have hsym : ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (q : Fin m) (h : p ≤ q),
      ((σ q h).demand (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)
        (ds.symbol q h R)).Refines (derivLeafDemand T slot σ R hR) :=
    fun R hR q h => ((derivDemand_spec T slot σ).symbol_refines R hR q h).trans
      (derivDemand_refines_leaf T slot σ R hR)
  refine ⟨fun R hR c hc _ => derivDemand_backstep T slot σ ht hs R hR c hc, ?_, ?_, ?_⟩
  · intro R hR c hc hX W hW hW' U E
    let X := R.withBackstep c hc
    exact derivEvalDomains_congr_requests π T.atlas σ (derivAtlas T slot σ)
      (derivEvaluation_exists T slot σ X
        (T.evaluate _ (ds.tail X hX) W ((derivTailLeafDemand_refines T slot σ X hX).trans hW') U E)
        (fun q h => (σ q h).evaluate _ (ds.symbol q h X) W
          ((hsym X hX q h).trans hW') U E)).choose_spec.2
      (derivEvaluation_exists T slot σ R
        (T.evaluate _ (ds.tail R hR) W ((derivTailLeafDemand_refines T slot σ R hR).trans hW) U E)
        (fun q h => (σ q h).evaluate _ (ds.symbol q h R) W
          ((hsym R hR q h).trans hW) U E)).choose_spec.2
      (ht.domain _ (ds.tail R hR) c hc (ds.tail X hX) W
        ((derivTailLeafDemand_refines T slot σ R hR).trans hW)
        ((derivTailLeafDemand_refines T slot σ X hX).trans hW') U E)
      (fun q h => (hs q h).domain _ (ds.symbol q h R) c hc (ds.symbol q h X) W
        ((hsym R hR q h).trans hW) ((hsym X hX q h).trans hW') U E)
  · intro R c hc K
    have sym : ∑ q : Fin m, |symSideNeed T slot σ (R.withBackstep c hc) K q| =
        ∑ q : Fin m, |symSideNeed T slot σ R K q| := by
      refine Finset.sum_congr rfl fun q _ => congrArg abs ?_
      unfold symSideNeed
      split
      · rename_i h
        exact (hs q h).side (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R) c hc K
      · rfl
    exact congrArg₂ max (congrArg₂ max
      (ht.side (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R) c hc K) sym)
      ((derivTransitions_with_shape T slot σ).choose_spec.2.1 _ _ (sameShape_withBackstep R c hc) K)
  · intro R hR W hW U E z cover sign x used
    have hL := (derivTailLeafDemand_refines T slot σ R hR).trans hW
    have dom := (derivEvaluation_exists T slot σ R
      (T.evaluate _ (ds.tail R hR) W hL U E)
      (fun q h => (σ q h).evaluate _ (ds.symbol q h R) W
        ((hsym R hR q h).trans hW) U E)).choose_spec.2
    have base := ht.covers _ (ds.tail R hR) W hL U E z cover
    refine (dom sign x z).mpr ⟨base sign x
      ((deriv_direct_occurrence T.atlas (symAtlas T.atlas σ) slot R).main used), ?_, ?_⟩
    · intro q hq hl pr hpr hp
      exact base sign _ ((deriv_left_occurrence (x := x) (pr := pr) T.atlas (symAtlas T.atlas σ)
        slot R hq hl hpr hp).main used)
    · intro q hq hl pr hpr hp
      exact (hs q hq).covers _ (ds.symbol q hq R) W ((hsym R hR q hq).trans hW) U E z cover sign _
        ((deriv_right_occurrence (x := x) (pr := pr) T.atlas (symAtlas T.atlas σ)
          R hq hl hpr hp).main used)

end Hilbert16.IndependentDerivatives
