import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeKept
import Hilbert16.IndependentDerivatives.Basic
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeTail
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.DerivTails
import Hilbert16.OwningSymbols.Pending.DerivDemandSpec
import Hilbert16.OwningSymbols.Pending.DerivEvaluation
import Hilbert16.OwningSymbols.Pending.DerivLabelBounds
import Hilbert16.OwningSymbols.Pending.DerivOccurrences
import Hilbert16.OwningSymbols.Pending.DerivRequests
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The columns of a derivative at one point

The raws of the derivative of a scalar are the slot jets of the raws of the scalar and the products of the raws of its mixed fibers
with the raws of the owning symbols. At one point where the scale is at least one, they grow at most like a multiple of the scale when
the raws of the scalar and the raws of the symbols, at the words and labels which the derivative asks there, do.
Source: `03-separation.tex:149–172`; `04-calculus.tex:95–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Tail

variable {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m) (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, (⟨0, hm⟩ : Fin m) ≤ q → OwningDerivativeSymbol C q slot)
  (hroot : ∀ sign, reachableRawPrefix (packetTailCoreOfBase C D hm).atlas.tree sign (Nat.le_of_lt (⟨0, hm⟩ : Fin m).isLt)
    (0 : Space 0))
  (control : DerivativeProductControl (packetTailCoreOfBase C D hm) slot σ)

/-- At one point the raw of the derivative tail grows at most like a multiple of the scale when the raws of the scalar and the raws
of the symbols which it reads there do. Source: `04-calculus.tex:95–127,356–402`. -/
theorem derivativeTail_point (R : PacketRequest m n k b) (K : ℝ) : ∃ K' : ℝ,
    ∀ (hR : PrefixTailRequest ⟨0, hm⟩ 0 R) {W : PacketRequest m n k b}
      (hW : ((derivativeTailCoreOf (packetTailCoreOfBase C D hm) slot σ hroot control).demand R hR).Refines W) {ι : Type}
      {A : ControlledPacketTests F b W ι} {a : ι} (E : PacketEvaluation C (A.test a)) {sign : Bool} {j : Fin m} {α : Space j.val}
      {z : ℂ} (s : ℝ), 0 ≤ K → 1 ≤ s →
      (A.test a).MainDemandAt (tailRequested ⟨0, hm⟩ 0 R) sign ⟨j.castSucc, α⟩ z →
      z ∈ ((derivativeTailCoreOf (packetTailCoreOfBase C D hm) slot σ hroot control).evaluate R hR W hW (A.test a) E).domain sign
        ⟨j.castSucc, α⟩ →
      (∀ (β : Space j.val) v, v ∈ (derivTailRequest (packetTailCoreOfBase C D hm).atlas
          (symAtlas (packetTailCoreOfBase C D hm).atlas σ) ⟨0, hm⟩ 0 slot R).derivatives →
        (A.test a).MainDemandAt (tailRequested ⟨0, hm⟩ 0 (derivTailRequest (packetTailCoreOfBase C D hm).atlas
          (symAtlas (packetTailCoreOfBase C D hm).atlas σ) ⟨0, hm⟩ 0 slot R)) sign ⟨j.castSucc, β⟩ z →
        z ∈ E.domain sign ⟨j.castSucc, β⟩ → logPlusNorm ((E.raw sign ⟨j.castSucc, β⟩).jet v z) ≤ K * s) →
      (∀ q (hq : (⟨0, hm⟩ : Fin m) ≤ q)
        (hq' : TailRequest q (derivSymbolRequest (packetTailCoreOfBase C D hm).atlas (symAtlas (packetTailCoreOfBase C D hm).atlas σ)
          ⟨0, hm⟩ 0 q R))
        (hWq : ((σ q hq).demand _ hq').Refines W) (β : Space j.val) v,
        v ∈ R.derivatives →
        (A.test a).MainDemandAt (requestedTailRequest q (derivSymbolRequest (packetTailCoreOfBase C D hm).atlas
          (symAtlas (packetTailCoreOfBase C D hm).atlas σ) ⟨0, hm⟩ 0 q R)) sign ⟨j.castSucc, β⟩ z →
        logPlusNorm ((((σ q hq).evaluate _ hq' W hWq (A.test a) E).raw sign ⟨j.castSucc, β⟩).jet v z) ≤ K * s) →
      ∀ word ∈ R.derivatives,
        logPlusNorm ((((derivativeTailCoreOf (packetTailCoreOfBase C D hm) slot σ hroot control).evaluate R hR W hW (A.test a)
          E).raw sign ⟨j.castSucc, α⟩).jet word z) ≤ K' * s := by
  obtain ⟨K', hK'⟩ := exists_derivJet_point_bound (packetTailCoreOfBase C D hm) slot σ R K
  refine ⟨K', fun hR W hW ι A a E sign j α z s hK hs hα hz base symb word hword => ?_⟩
  have DRS := derivRequestSpec (packetTailCoreOfBase C D hm).atlas (symAtlas (packetTailCoreOfBase C D hm).atlas σ) ⟨0, hm⟩ 0 slot
  have hL := (derivEvaluation_exists (packetTailCoreOfBase C D hm) slot σ R
    ((packetTailCoreOfBase C D hm).evaluate _ (DRS.tail R hR) W
      ((derivTailLeafDemand_refines (packetTailCoreOfBase C D hm) slot σ R hR).trans hW) (A.test a) E)
    (fun q h => (σ q h).evaluate _ (DRS.symbol q h R) W
      ((((derivDemand_spec (packetTailCoreOfBase C D hm) slot σ).symbol_refines R hR q h).trans
        (derivDemand_refines_leaf (packetTailCoreOfBase C D hm) slot σ R hR)).trans hW) (A.test a) E)).choose_spec.1
  refine hK' _ _ _ hL hα.requestedMainLabel word hword hz s hK hs ?_ ?_
  · exact base α (word ++ [slot])
      (by
        simp only [derivTailRequest, slotWords, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨word, hword, rfl⟩)
      ((deriv_direct_occurrence (packetTailCoreOfBase C D hm).atlas (symAtlas (packetTailCoreOfBase C D hm).atlas σ) slot R).main hα)
      (hL.1 sign _ z hz).1
  · intro q hq hql pr hpr hU1 hU2 v hv
    refine ⟨base pr.1 v ?_ ((deriv_left_occurrence (x := ⟨j.castSucc, α⟩) (π := 0) (pr := pr)
      (packetTailCoreOfBase C D hm).atlas (symAtlas (packetTailCoreOfBase C D hm).atlas σ) slot R hq hql hpr hU1).main hα)
      ((hL.1 sign _ z hz).2 q hq hql pr hpr hU1 hU2).1, ?_⟩
    · simp only [derivTailRequest, slotWords, Finset.mem_union]
      exact Or.inl (R.derivatives_sublist word hword v hv)
    · exact symb q hq _ _ pr.2 v (R.derivatives_sublist word hword v hv)
        ((deriv_right_occurrence (x := ⟨j.castSucc, α⟩) (π := 0) (pr := pr)
          (packetTailCoreOfBase C D hm).atlas (symAtlas (packetTailCoreOfBase C D hm).atlas σ) R hq hql hpr hU2).main hα)

end Tail

#print axioms derivativeTail_point

end Hilbert16.CleanRoom.JointGrowth
