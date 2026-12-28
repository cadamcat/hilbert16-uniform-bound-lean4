import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildFringe
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Weighted recursive source children on the actual input family

Source: 04-calculus.tex:280–309; 03-separation.tex:142–155.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

variable (Cinput : Fin s → ℝ)
  (hG : ∀ e, PacketLabelGrowth
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))

local notation "Cin" => ∑ e : Fin s, |Cinput e|
local notation "ChildK" => frameSourceChildGrowth A p R Cin
local notation "Child" => frameSourceChildEvaluation A p R X O hsrc hXO T context source bands

private theorem list_sum_mul_right_real {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

include hG in
/-- Every retained child has its precise exponential factor with the finite source-margin loss. -/
theorem frameSourceChildren_weighted_growth
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (hside : 4 * (ChildK + 1) / polySourceMargin A p R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (B : ℝ), 1 ≤ B ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
          t.sign t.band α M).terms)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (context i) t.sign t.band a uv.1 z *
            (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a ha).jet
              uv.2 z).sum‖ ≤
          polySourceChildWeightFactor F t.band a B (ChildK) word *
            Real.exp ((polySourceMargin A p R - a) *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  let δ := polySourceMargin A p R
  have hδ : 0 < δ := polySourceMargin_spec A p R |>.1
  obtain ⟨H_child, h_child_expr, h_child⟩ :=
    frameSourceChildren_fringe_growth A p R X O hsrc hXO T context source bands Cinput hG
      Bctx.toUniformPacketBounds hside
  obtain ⟨B, hB, hweight⟩ :=
    transitionWeightJet_family_small_loss Bctx
      (δ / 2) (by linarith)
  let H_weight := transitionWeightLossThreshold (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (δ / 2)
  let H : RateThreshold m := ⟨H_child.comparisons ++ H_weight.comparisons⟩
  refine ⟨H, B, hB, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact h_child_expr e he
    · exact transitionWeightLossThreshold_expressions (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (δ / 2) e he
  · intro t ht hj q α M hq a ha i word hword z hz nextD hb hready
    have hready_child : H_child.Ready (T.test i).path z.re := by
      intro e he
      exact hready e (List.mem_append_left _ he)
    have hready_weight : H_weight.Ready (T.test i).path z.re := by
      intro e he
      exact hready e (List.mem_append_right _ he)
    let S := (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
    have hterm : ∀ uv ∈ wordSplits word,
        ‖transitionWeightJet (context i) t.sign t.band a uv.1 z *
          (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a ha).jet
            uv.2 z‖ ≤
          (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (ChildK)) *
            Real.exp ((δ - a) * S) := by
      intro uv huv
      have hsub := wordSplits_sublist word uv huv
      have huv₁R : uv.1 ∈ R.derivatives := R.derivatives_sublist word hword uv.1 hsub.1
      have huv₂R : uv.2 ∈ R.derivatives := R.derivatives_sublist word hword uv.2 hsub.2
      have huv₁Q : uv.1 ∈ (X.frameOverlay O).derivatives :=
        (((polyTransitionClosure_refines A p R).trans
          (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc).2.2.1 huv₁R
      have hzbelow : z ∈ ((T.test i).geometry.room t.sign t.band).belowSide :=
        BandRoom.fringe_subset_belowSide _ hz
      have hwt := hweight i t.sign t.band a uv.1 huv₁Q z (by
        change z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign t.band).belowSide
        rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
        exact hzbelow) hb.2 hready_weight
      change ‖transitionWeightJet (context i) t.sign t.band a uv.1 z‖ ≤
        transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (-(a - δ / 2) * S) at hwt
      have hchild_log := h_child t ht hj q α M hq a ha i uv.2 huv₂R z hz nextD hb hready_child
      have hchild_norm := norm_le_exp_of_logPlusNorm hchild_log
      have hprod := mul_le_mul hwt hchild_norm (norm_nonneg _)
        (mul_nonneg (transitionWeightJetFactor_nonneg F t.band uv.1 a B
          (((m : ℝ) + 1) * Real.exp 1)) (Real.exp_nonneg _))
      rw [norm_mul]
      calc
        _ ≤ (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(a - δ / 2) * S)) *
            Real.exp (δ / 2 * S + ChildK) := hprod
        _ = transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(a - δ / 2) * S +
                (δ / 2 * S + ChildK)) := by
              rw [mul_assoc, ← Real.exp_add]
        _ = transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (ChildK + (δ - a) * S) := by
              congr 2
              ring
        _ = (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (ChildK)) * Real.exp ((δ - a) * S) := by
              rw [Real.exp_add]
              ring
    have hsum := (norm_list_sum_le_map (wordSplits word) fun uv =>
        transitionWeightJet (context i) t.sign t.band a uv.1 z *
          (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a ha).jet
            uv.2 z).trans
      (list_sum_le_sum_map (wordSplits word)
        (fun uv => ‖transitionWeightJet (context i) t.sign t.band a uv.1 z *
          (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a ha).jet
            uv.2 z‖)
        (fun uv =>
          (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (ChildK)) * Real.exp ((δ - a) * S))
        (fun uv huv => hterm uv huv))
    calc
      _ ≤ ((wordSplits word).map fun uv =>
          (transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (ChildK)) * Real.exp ((δ - a) * S)).sum := hsum
      _ = (((wordSplits word).map fun uv =>
            transitionWeightJetFactor F t.band uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (ChildK)).sum) * Real.exp ((δ - a) * S) := by
            exact list_sum_mul_right_real (wordSplits word)
              (fun uv => transitionWeightJetFactor F t.band uv.1 a B
                (((m : ℝ) + 1) * Real.exp 1) * Real.exp (ChildK)) _
      _ = polySourceChildWeightFactor F t.band a B (ChildK) word *
            Real.exp ((polySourceMargin A p R - a) *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            simp only [polySourceChildWeightFactor, δ, S]

include hG in
/-- Every added nonterminal source child decays at its exact recursive budget. -/
theorem frameSourceChildren_weighted_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (hside : 4 * (ChildK + 1) / polySourceMargin A p R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (B : ℝ), 1 ≤ B ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
          t.sign t.band α M).terms) (_habove : M < a)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (context i) t.sign t.band a uv.1 z *
            (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj q α M hq a ha).jet
              uv.2 z).sum‖ ≤
          polySourceChildWeightFactor F t.band a B (ChildK) word *
            Real.exp (-M *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, hB, hprov, hbound⟩ := frameSourceChildren_weighted_growth A p R X O hsrc hXO
    T context source bands Cinput hG Bctx hside
  refine ⟨H, B, hB, hprov, ?_⟩
  intro t ht hj q α M hq a ha habove i word hw z hz nextD hb hr
  have h := hbound t ht hj q α M hq a ha i word hw z hz nextD hb hr
  have hgap := (polySourceMargin_spec A p R).2.2 t ht (q, α, M) hq a ha habove
  have hS : 0 ≤ (((T.test i).geometry.determination t.sign t.band).scale t.band z).re :=
    packetTestScale_nonneg (T.test i) t.sign t.band z hz.1
  have hexp : Real.exp ((polySourceMargin A p R - a) *
      (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) ≤
      Real.exp (-M * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hS)
  have hfac : 0 ≤ polySourceChildWeightFactor F t.band a B ChildK word := by
    unfold polySourceChildWeightFactor
    apply List.sum_nonneg
    intro v hv
    obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hv
    exact mul_nonneg (transitionWeightJetFactor_nonneg F t.band uv.1 a B
      (((m : ℝ) + 1) * Real.exp 1)) (Real.exp_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left hexp hfac)

end Hilbert16.FramePolynomial
