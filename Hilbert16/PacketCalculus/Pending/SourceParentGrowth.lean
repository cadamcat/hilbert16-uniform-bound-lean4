import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceExpansionGrowth
import Hilbert16.PacketCalculus.Pending.TerminalSourceExpansionGrowth
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceChildScopedEval
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Raw factor growth reconstructed from its actual source remainder -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:291–309.
Join Cq.threshold with the nonterminal and terminal finite expansion growth
thresholds, and add their nonnegative constants. Split the owning band
into its nonterminal/terminal cases. Unfold the actual source remainder
and parent wrappers: parent=source remainder+finite expansion. The
remainder bound uses this EXACT M and Cq. Since M>=0 and the phase is
nonnegative, exp(-M*S)<=exp((1-min 0(childLowerBound))*S). Add its bound
to the appropriate expansion bound. Product factor budgets are >=1, so
they meet hM; no arbitrary raw-growth exponent is introduced.
-/
/-- A controlled source at a nonnegative budget has the raw growth
envelope needed at its actual deeper product budget.
Source: 04-calculus.tex:291–309. -/
theorem polySourceParent_growth_of_control
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight)
    (q : PacketPolynomial s)
    (Cq : PolySourceRemainderControl A p hsrc A_base E_base B_base q) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (α : Space t.band.val) (M : ℝ) (_hM : 0 ≤ M)
        (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖(polySourceParentEvaluation A p hsrc (E_base i) t ht q α M hq).jet word z‖ ≤
          D * Real.exp ((1 - min 0
              (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨Hn, Dn, hDn, hEn, hn⟩ :=
    polySourceExpansion_growth A p hsrc A_base E_base B_base K hG hside
  obtain ⟨Ht, Dt, hDt, hEt, ht⟩ :=
    polyTerminalSourceExpansion_growth A p hsrc A_base E_base B_base
  let H : RateThreshold m :=
    ⟨Cq.threshold.comparisons ++ Hn.comparisons ++ Ht.comparisons⟩
  let D : ℝ := Cq.constant + Dn + Dt
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith [Cq.constant_nonnegative, hDn, hDt]
  have hExponents : ∀ e ∈ H.comparisons,
      ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1 := by
    intro e he
    dsimp [H] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact Cq.exponents e he
      · exact hEn e he
    · exact hEt e he
  have hCReady : ∀ (i : ι) (u : ℝ),
      H.Ready (A_base.test i).path u →
        Cq.threshold.Ready (A_base.test i).path u := by
    intro i u h e he
    exact h e (List.mem_append_left _ (List.mem_append_left _ he))
  have hnReady : ∀ (i : ι) (u : ℝ),
      H.Ready (A_base.test i).path u → Hn.Ready (A_base.test i).path u := by
    intro i u h e he
    exact h e (List.mem_append_left _ (List.mem_append_right _ he))
  have htReady : ∀ (i : ι) (u : ℝ),
      H.Ready (A_base.test i).path u → Ht.Ready (A_base.test i).path u := by
    intro i u h e he
    exact h e (List.mem_append_right _ he)
  refine ⟨H, D, hD, hExponents, ?_⟩
  intro t htR α M hM hq i word hw z hz hB hH
  have hscale : 0 ≤
      (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re :=
    ((A_base.test i).geometry.scale_re_positive le_rfl hz.1).le
  have hreadyC := hCReady i z.re hH
  have hreadyN := hnReady i z.re hH
  have hreadyT := htReady i z.re hH
  let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
  let lower := childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α
  have hS : 0 ≤ S := hscale
  have hcoef : 0 ≤ 1 - min 0 lower := by
    have := min_le_left (0 : ℝ) lower
    dsimp [lower]
    linarith
  have hexpDecay : Real.exp (-M * S) ≤ Real.exp ((1 - min 0 lower) * S) := by
    apply Real.exp_le_exp.mpr
    have hMS : 0 ≤ M * S := mul_nonneg hM hS
    have htarget : 0 ≤ (1 - min 0 lower) * S := mul_nonneg hcoef hS
    linarith
  by_cases hj : t.band.val + 1 < m
  · have hrem := Cq.nonterminal t htR hj α M hq i word hw z hz hB hreadyC
    have hexp := hn t htR hj q α M hq i word hw z hz hB hreadyN
    have hdecomp :
        (polySourceParentEvaluation A p hsrc (E_base i) t htR q α M hq).jet word z =
          polySourceNonterminalRemainderJet A p hsrc (E_base i) t htR hj q α M hq
              word z +
            ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
                t.sign t.band α M).terms.attach,
              ((wordSplits word).map fun uv =>
                ExponentialMonomial.transitionWeightJet (E_base i) t.sign t.band a.1 uv.1 z *
                  (polySourceChildEvaluation A p hsrc (E_base i) t htR hj q α M hq
                    a.1 a.2).jet uv.2 z).sum := by
      unfold polySourceNonterminalRemainderJet polySubNonterminalTransitionRemainderJet
      exact (sub_add_cancel _ _).symm
    have hsum : Cq.constant * Real.exp ((1 - min 0 lower) * S) +
          Dn * Real.exp ((1 - min 0 lower) * S) ≤ D * Real.exp ((1 - min 0 lower) * S) := by
      dsimp [D]
      calc
        _ = (Cq.constant + Dn) * Real.exp ((1 - min 0 lower) * S) := by ring
        _ ≤ (Cq.constant + Dn + Dt) * Real.exp ((1 - min 0 lower) * S) :=
          mul_le_mul_of_nonneg_right (by linarith [hDt]) (Real.exp_nonneg _)
    calc
      ‖(polySourceParentEvaluation A p hsrc (E_base i) t htR q α M hq).jet word z‖ ≤
          ‖polySourceNonterminalRemainderJet A p hsrc (E_base i) t htR hj q α M hq
              word z‖ +
            ‖∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
                t.sign t.band α M).terms.attach,
              ((wordSplits word).map fun uv =>
                ExponentialMonomial.transitionWeightJet (E_base i) t.sign t.band a.1 uv.1 z *
                  (polySourceChildEvaluation A p hsrc (E_base i) t htR hj q α M hq
                    a.1 a.2).jet uv.2 z).sum‖ := by
          rw [hdecomp]
          exact norm_add_le _ _
      _ ≤ Cq.constant * Real.exp (-M * S) +
          Dn * Real.exp ((1 - min 0 lower) * S) := add_le_add hrem hexp
      _ ≤ Cq.constant * Real.exp ((1 - min 0 lower) * S) +
          Dn * Real.exp ((1 - min 0 lower) * S) :=
          add_le_add (mul_le_mul_of_nonneg_left hexpDecay Cq.constant_nonnegative) le_rfl
      _ ≤ D * Real.exp ((1 - min 0 lower) * S) := hsum
  · have hlast : t.band.val + 1 = m := by omega
    have hrem := Cq.terminal t htR hlast α M hq i word hw z hz hB hreadyC
    have hexp := ht t htR hlast q α M hq i word hw z hz hB.1.2 hreadyT
    have hdecomp :
        (polySourceParentEvaluation A p hsrc (E_base i) t htR q α M hq).jet word z =
          polySourceTerminalRemainderJet A p hsrc (E_base i) t htR hlast q α M hq
              word z +
            ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
                t.sign t.band α M).terms,
              ((wordSplits word).map fun uv =>
                ExponentialMonomial.transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
                  complexIndependentJet uv.2
                    (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                      (ExponentialMonomial.castLeaf (PacketLabel.child t.band α a) hlast)).value
                      (ExponentialMonomial.ordinaryProjection y)) ((A_base.test i).input z)).sum := by
      simp [polySourceParentEvaluation, polySourceTerminalRemainderJet,
        polySubTerminalTransitionRemainderJet, sub_add_cancel]
    have hsum : Cq.constant * Real.exp ((1 - min 0 lower) * S) +
          Dt * Real.exp ((1 - min 0 lower) * S) ≤ D * Real.exp ((1 - min 0 lower) * S) := by
      dsimp [D]
      calc
        _ = (Cq.constant + Dt) * Real.exp ((1 - min 0 lower) * S) := by ring
        _ ≤ (Cq.constant + Dn + Dt) * Real.exp ((1 - min 0 lower) * S) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          linarith [hDn]
    calc
      ‖(polySourceParentEvaluation A p hsrc (E_base i) t htR q α M hq).jet word z‖ ≤
          ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t htR hlast q α M hq
              word z‖ +
            ‖∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
                t.sign t.band α M).terms,
              ((wordSplits word).map fun uv =>
                ExponentialMonomial.transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
                  complexIndependentJet uv.2
                    (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                      (ExponentialMonomial.castLeaf (PacketLabel.child t.band α a) hlast)).value
                      (ExponentialMonomial.ordinaryProjection y)) ((A_base.test i).input z)).sum‖ := by
          rw [hdecomp]
          exact norm_add_le _ _
      _ ≤ Cq.constant * Real.exp (-M * S) +
          Dt * Real.exp ((1 - min 0 lower) * S) := add_le_add hrem hexp
      _ ≤ Cq.constant * Real.exp ((1 - min 0 lower) * S) +
          Dt * Real.exp ((1 - min 0 lower) * S) :=
          add_le_add (mul_le_mul_of_nonneg_left hexpDecay Cq.constant_nonnegative) le_rfl
      _ ≤ D * Real.exp ((1 - min 0 lower) * S) := hsum

end Hilbert16.PacketCalculus.SourceAlgebra
