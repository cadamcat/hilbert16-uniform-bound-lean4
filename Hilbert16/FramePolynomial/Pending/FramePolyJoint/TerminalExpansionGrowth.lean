import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceExpansions
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalChildren
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalThreshold
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Support growth of actual terminal source expansions

Source: 04-calculus.tex:291–309.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.CleanRoom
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

include hsrc in
/-- The actual finite terminal coefficient expansion grows at its exact support lower bound. -/
theorem frameTerminalSourceExpansion_growth
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      PaidByNumericalTail T Bctx.threshold H ∧
      ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (_hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        Bctx.threshold.Ready (T.test i).path z.re →
        H.Ready (T.test i).path z.re →
        ‖∑ a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
            t.sign t.band α M).terms,
          ((wordSplits word).map fun uv =>
            transitionWeightJet (context i) t.sign t.band a uv.1 z *
              complexIndependentJet uv.2
                (fun y => (polyTerminalCoefficient A q t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((T.test i).input z)).sum‖ ≤
          D * Real.exp ((1 - min 0
              (childLowerBound (polyRawFamily A q).tree t.sign t.band α)) *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨Dcoef, hDcoef, hcoeff⟩ :=
    frameRecursiveTerminalCoefficients_bounded A p R X O hsrc hXO T
  obtain ⟨B, hB, hweight⟩ :=
    transitionWeightJet_family_small_loss Bctx 1 (by norm_num)
  let L := transitionWeightLossThreshold (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) 1
  let H : RateThreshold m := ⟨Bctx.threshold.comparisons ++ L.comparisons⟩
  obtain ⟨Denv, hDenv, hfinite⟩ :=
    polySourceChild_finite_bounds A p R B (Real.log Dcoef)
  have hDcoef_pos : 0 < Dcoef := lt_of_lt_of_le (by norm_num) hDcoef
  have numeric : CommonFar T L :=
    transitionWeightLossThreshold_commonFar (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) 1
  have baseline : PaidByNumericalTail T Bctx.threshold Bctx.threshold :=
    PaidByNumericalTail.of_ready_imp (fun _ _ h => h)
  refine ⟨H, Denv ^ 2, by positivity, ?_, baseline.append (PaidByNumericalTail.of_commonFar numeric), ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Bctx.threshold_expressions e he
    · exact transitionWeightLossThreshold_expressions (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) 1 e he
  · intro t ht hlast q α M hq i word hw z hz hready hH
    let S := (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
    let terms := (sourcePrefixTruncation (polyRawFamily A q).tree
      t.sign t.band α M).terms
    have hRX : R.Refines X :=
      ((polyTransitionClosure_refines A p R).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
    have hRtoQ : ∀ u : List (ComplexDerivativeSlot (n + k)),
        u ∈ R.derivatives → u ∈ (X.frameOverlay O).derivatives :=
      fun _ hu => hRX.2.2.1 hu
    have hLready : L.Ready (T.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append_right _ he)
    have hbelow : z ∈ ((T.test i).geometry.room t.sign t.band).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    have hS : 0 ≤ S :=
      (T.test i).geometry.scale_re_positive le_rfl hz.1 |>.le
    rcases hfinite t ht q α M hq with ⟨hcard, hfactor⟩
    have hchild : ∀ a ∈ terms,
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (context i) t.sign t.band a uv.1 z *
            complexIndependentJet uv.2
              (fun y => (polyTerminalCoefficient A q t.sign
                (castLeaf (PacketLabel.child t.band α a) hlast)).value
                (ordinaryProjection y)) ((T.test i).input z)).sum‖ ≤
          polySourceChildWeightFactor F t.band a B (Real.log Dcoef) word *
            Real.exp ((1 - a) * S) := by
      intro a ha
      have hterms :
          ((wordSplits word).map fun uv =>
            ‖transitionWeightJet (context i) t.sign t.band a uv.1 z *
              complexIndependentJet uv.2
                (fun y => (polyTerminalCoefficient A q t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((T.test i).input z)‖).sum ≤
          polySourceChildWeightFactor F t.band a B (Real.log Dcoef) word *
            Real.exp ((1 - a) * S) := by
        calc
          _ ≤ ((wordSplits word).map fun uv =>
              transitionWeightJetFactor F t.band uv.1 a B
                (((m : ℝ) + 1) * Real.exp 1) * Dcoef *
                Real.exp ((1 - a) * S)).sum := by
                apply list_sum_le_sum_map
                intro uv huv
                have hsplit := wordSplits_sublist word uv huv
                have hweightWordR := R.derivatives_sublist word hw uv.1 hsplit.1
                have hcoefficientWordR := R.derivatives_sublist word hw uv.2 hsplit.2
                have hweightWord := hRtoQ uv.1 hweightWordR
                have hwt := hweight i t.sign t.band a uv.1 hweightWord z (by
                  change z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign t.band).belowSide
                  rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
                  exact hbelow)
                  hready hLready
                change ‖transitionWeightJet (context i) t.sign t.band a uv.1 z‖ ≤
                  transitionWeightJetFactor F t.band uv.1 a B
                    (((m : ℝ) + 1) * Real.exp 1) * Real.exp (-(a - 1) * S) at hwt
                rw [show -(a - 1) * S = (1 - a) * S by ring] at hwt
                have hcoef := hcoeff t ht hlast q α M hq a ha i uv.2
                  hcoefficientWordR z hz.1
                rw [norm_mul]
                calc
                  _ ≤ (transitionWeightJetFactor F t.band uv.1 a B
                        (((m : ℝ) + 1) * Real.exp 1) *
                        Real.exp ((1 - a) * S)) * Dcoef :=
                    mul_le_mul hwt hcoef (norm_nonneg _)
                      (mul_nonneg (transitionWeightJetFactor_nonneg F t.band uv.1 a B
                        (((m : ℝ) + 1) * Real.exp 1)) (Real.exp_nonneg _))
                  _ = transitionWeightJetFactor F t.band uv.1 a B
                        (((m : ℝ) + 1) * Real.exp 1) * Dcoef *
                        Real.exp ((1 - a) * S) := by ring
          _ = (((wordSplits word).map fun uv =>
                transitionWeightJetFactor F t.band uv.1 a B
                  (((m : ℝ) + 1) * Real.exp 1) * Dcoef).sum) *
              Real.exp ((1 - a) * S) := by
                have hsum_mul : ∀ l : List ℝ, ∀ c : ℝ,
                    l.sum * c = (l.map fun x => x * c).sum := by
                  intro l
                  induction l with
                  | nil => intro c; simp
                  | cons x xs ih =>
                    intro c
                    rw [List.sum_cons, List.map_cons, List.sum_cons, add_mul, ih]
                simpa only [List.map_map, Function.comp_def] using
                  (hsum_mul ((wordSplits word).map fun uv =>
                    transitionWeightJetFactor F t.band uv.1 a B
                      (((m : ℝ) + 1) * Real.exp 1) * Dcoef)
                    (Real.exp ((1 - a) * S))).symm
          _ = polySourceChildWeightFactor F t.band a B (Real.log Dcoef) word *
                Real.exp ((1 - a) * S) := by
                simp [polySourceChildWeightFactor, Real.exp_log hDcoef_pos]
      exact (norm_list_sum_le_map (wordSplits word) (fun uv =>
        transitionWeightJet (context i) t.sign t.band a uv.1 z *
          complexIndependentJet uv.2
            (fun y => (polyTerminalCoefficient A q t.sign
              (castLeaf (PacketLabel.child t.band α a) hlast)).value
              (ordinaryProjection y)) ((T.test i).input z))).trans hterms
    have hlower : ∀ a ∈ terms,
        1 - a ≤ 1 - min 0
          (childLowerBound (polyRawFamily A q).tree t.sign t.band α) := by
      intro a ha
      have hchildMem := ((sourcePrefixTruncation
        (polyRawFamily A q).tree t.sign t.band α M).exact_terms a).mp ha |>.1
      have hbound := childLowerBound_le
        (polyRawFamily A q).tree t.sign t.band α hchildMem
      have hmin : min 0 (childLowerBound
          (polyRawFamily A q).tree t.sign t.band α) ≤ a :=
        (min_le_right 0 _).trans hbound
      linarith
    calc
      _ ≤ ∑ a ∈ terms,
          ‖((wordSplits word).map fun uv =>
            transitionWeightJet (context i) t.sign t.band a uv.1 z *
              complexIndependentJet uv.2
                (fun y => (polyTerminalCoefficient A q t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((T.test i).input z)).sum‖ :=
        norm_sum_le _ _
      _ ≤ ∑ a ∈ terms, Denv * Real.exp
          ((1 - min 0 (childLowerBound (polyRawFamily A q).tree
            t.sign t.band α)) * S) := by
        apply Finset.sum_le_sum
        intro a ha
        have hlocal := hchild a ha
        have hfactorle := hfactor a ha word hw
        have hexp := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (hlower a ha) hS)
        calc
          _ ≤ polySourceChildWeightFactor F t.band a B (Real.log Dcoef) word *
                Real.exp ((1 - a) * S) := hlocal
          _ ≤ Denv * Real.exp ((1 - a) * S) :=
                mul_le_mul_of_nonneg_right hfactorle (Real.exp_nonneg _)
          _ ≤ Denv * Real.exp
                ((1 - min 0 (childLowerBound (polyRawFamily A q).tree
                  t.sign t.band α)) * S) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (terms.card : ℝ) * (Denv * Real.exp
          ((1 - min 0 (childLowerBound (polyRawFamily A q).tree
            t.sign t.band α)) * S)) := by simp
      _ ≤ Denv * (Denv * Real.exp
          ((1 - min 0 (childLowerBound (polyRawFamily A q).tree
            t.sign t.band α)) * S)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (by linarith) (Real.exp_nonneg _))
      _ = Denv ^ 2 * Real.exp
          ((1 - min 0 (childLowerBound (polyRawFamily A q).tree
            t.sign t.band α)) * S) := by ring

end Hilbert16.FramePolynomial
