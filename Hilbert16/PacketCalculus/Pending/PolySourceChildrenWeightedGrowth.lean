import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildrenFringeGrowth
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Exact exponential growth of all retained weighted source children -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem list_sum_mul_right_real {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/- Source: 04-calculus.tex:291–309.
Combine polySourceChildren_fringe_growth at delta/2 with
transitionWeightJet_family_small_loss at delta/2. Keep the resulting
exp((delta-a)*S) exactly, without assuming a is above the recursive budget.
The sublist closure requests both halves of every word split. The child
norm contributes exp(polySourceChildGrowth), already in the explicit
polySourceChildWeightFactor. Concatenate thresholds and their provenance.
No monotonic comparison with the requested budget is used here.
-/
/-- Every retained source child has its exact exponential factor with the
fixed source-margin loss, including children below the requested budget.
Source: 04-calculus.tex:291–309. -/
theorem polySourceChildren_weighted_growth
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ (H : RateThreshold m) (B : ℝ), 1 ≤ B ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
          t.sign t.band α M).terms)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
            (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet
              uv.2 z).sum‖ ≤
          polySourceChildWeightFactor F t.band a B (polySourceChildGrowth A p R K) word *
            Real.exp ((polySourceMargin A.toPacketTuple p R - a) *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let δ := polySourceMargin A.toPacketTuple p R
  have hδ : 0 < δ := polySourceMargin_spec A.toPacketTuple p R |>.1
  obtain ⟨H_child, h_child_expr, h_child⟩ :=
    polySourceChildren_fringe_growth A p hsrc A_base E_base
      B_base.toUniformPacketBounds K hG hside
  obtain ⟨B, hB, hweight⟩ :=
    transitionWeightJet_family_small_loss (A := A_base) (E := E_base) B_base
      (δ / 2) (by linarith)
  let H_weight := transitionWeightLossThreshold A_base (δ / 2)
  let H : RateThreshold m := ⟨H_child.comparisons ++ H_weight.comparisons⟩
  refine ⟨H, B, hB, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h_child_expr e he
    · exact transitionWeightLossThreshold_expressions A_base (δ / 2) e he
  · intro t ht hj q α M hq a ha i word hword z hz hb hready
    have hready_child : H_child.Ready (A_base.test i).path z.re := by
      intro e he
      exact hready e (List.mem_append_left _ he)
    have hready_weight : H_weight.Ready (A_base.test i).path z.re := by
      intro e he
      exact hready e (List.mem_append_right _ he)
    let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
    have hterm : ∀ uv ∈ wordSplits word,
        ‖transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
          (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet
            uv.2 z‖ ≤
          (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (polySourceChildGrowth A p R K)) *
            Real.exp ((δ - a) * S) := by
      intro uv huv
      have hsub := wordSplits_sublist word uv huv
      have huv₁R : uv.1 ∈ R.derivatives := R.derivatives_sublist word hword uv.1 hsub.1
      have huv₂R : uv.2 ∈ R.derivatives := R.derivatives_sublist word hword uv.2 hsub.2
      have huv₁Q : uv.1 ∈ Q.derivatives := by
        exact hsrc.2.2.1 (((polyOrdinaryEvaluationMap
          { A.toPacketTuple with evaluationMap := A.evaluationMap } p).refines R).2.2.1 huv₁R)
      have hzbelow : z ∈ ((A_base.test i).geometry.room t.sign t.band).belowSide :=
        BandRoom.fringe_subset_belowSide _ hz
      have hwt := hweight i t.sign t.band a uv.1 huv₁Q z hzbelow hb.1.2 hready_weight
      have hchild_log := h_child t ht hj q α M hq a ha i uv.2 huv₂R z hz hb hready_child
      have hchild_norm := norm_le_exp_of_logPlusNorm hchild_log
      have hprod := mul_le_mul hwt hchild_norm (norm_nonneg _)
        (mul_nonneg (transitionWeightJetFactor_nonneg F t.band uv.1 a B
          (((m : ℝ) + 1) * Real.exp 1)) (Real.exp_nonneg _))
      rw [norm_mul]
      calc
        _ ≤ (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(a - δ / 2) * S)) *
            Real.exp (δ / 2 * S + polySourceChildGrowth A p R K) := hprod
        _ = transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(a - δ / 2) * S +
                (δ / 2 * S + polySourceChildGrowth A p R K)) := by
              rw [mul_assoc, ← Real.exp_add]
        _ = transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (polySourceChildGrowth A p R K + (δ - a) * S) := by
              congr 2
              ring
        _ = (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (polySourceChildGrowth A p R K)) * Real.exp ((δ - a) * S) := by
              rw [Real.exp_add]
              ring
    have hsum := (norm_list_sum_le_map (wordSplits word) fun uv =>
        transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
          (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet
            uv.2 z).trans
      (list_sum_le_sum_map (wordSplits word)
        (fun uv => ‖transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
          (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet
            uv.2 z‖)
        (fun uv =>
          (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (polySourceChildGrowth A p R K)) * Real.exp ((δ - a) * S))
        (fun uv huv => hterm uv huv))
    calc
      _ ≤ ((wordSplits word).map fun uv =>
          (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (polySourceChildGrowth A p R K)) * Real.exp ((δ - a) * S)).sum := hsum
      _ = (((wordSplits word).map fun uv =>
            transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (polySourceChildGrowth A p R K)).sum) * Real.exp ((δ - a) * S) := by
            exact list_sum_mul_right_real (wordSplits word)
              (fun uv => transitionWeightJetFactor F t.band uv.1 a B
                (((m : ℝ) + 1) * Real.exp 1) * Real.exp (polySourceChildGrowth A p R K)) _
      _ = polySourceChildWeightFactor F t.band a B (polySourceChildGrowth A p R K) word *
            Real.exp ((polySourceMargin A.toPacketTuple p R - a) *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            simp only [polySourceChildWeightFactor, δ, S]

end Hilbert16.PacketCalculus.SourceAlgebra
