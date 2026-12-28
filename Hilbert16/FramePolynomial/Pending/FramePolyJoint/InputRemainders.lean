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
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildWeights
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalInputRemainders
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Actual nonterminal input remainders at canonical source truncations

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
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

variable (Bctx : DifferentiatedPacketBounds
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
  (Bin : ∀ e, DifferentiatedPacketBounds
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e))
  (Cinput : Fin s → ℝ)
  (hG : ∀ e, PacketLabelGrowth
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))

local notation "ChildK" => frameSourceChildGrowth A p R (∑ e : Fin s, |Cinput e|)

include Bin hG hsrc bands in
/-- The actual input's canonical source remainder has one uniform exponential bound. -/
theorem frameInputNonterminalSource_remainder_bound
    (hside : 4 * (ChildK + 1) / polySourceMargin A p R ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ x ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, x.1 = u.1) ∧
      (m = 1 → H.comparisons = []) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (e : Fin s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (.input e, α, M) ∈ polyTransitionSources A
          t.sign p t.band t.prefixValues t.budget)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖transitionRemainderJet (source e i) ⟨t.sign, t.band, α, M⟩
          (sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms word z‖ ≤
          D * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  by_cases oneBand : m = 1
  · refine ⟨⟨[]⟩, 0, le_rfl, fun _ h => by simp at h, fun _ => rfl, ?_⟩
    intro t ht next
    omega
  · have hRX : R.Refines X :=
      ((polyTransitionClosure_refines A p R).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
    obtain ⟨Hchild, B, hB, hchildProv, hchild⟩ :=
      frameSourceChildren_weighted_bound A p R X O hsrc hXO T context source bands
        Cinput hG Bctx hside
    obtain ⟨Dfinite, hDfinite, hfinite⟩ :=
      polySourceChild_finite_bounds A p R B ChildK
    have hDfinite0 : 0 ≤ Dfinite := zero_le_one.trans hDfinite
    let H : RateThreshold m := ⟨Hchild.comparisons ++
      (List.finRange s).flatMap fun e => (Bin e).threshold.comparisons⟩
    have hinput_mem (e : Fin s) (x : RateExpression m × ℝ)
        (hx : x ∈ (Bin e).threshold.comparisons) :
        x ∈ (List.finRange s).flatMap fun e => (Bin e).threshold.comparisons :=
      List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hx⟩
    have hprov : ∀ x ∈ H.comparisons,
        ∃ u ∈ T.threshold.comparisons, x.1 = u.1 := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hchildProv x hx
      · obtain ⟨e, _, hx⟩ := List.mem_flatMap.mp hx
        exact (Bin e).threshold_expressions x hx
    have hreadyChild (i : ι) (u : ℝ)
        (hr : H.Ready (T.test i).path u) : Hchild.Ready (T.test i).path u := by
      intro x hx
      exact hr x (List.mem_append_left _ hx)
    have hreadyBin (e : Fin s) (i : ι) (u : ℝ)
        (hr : H.Ready (T.test i).path u) :
        (Bin e).threshold.Ready (T.test i).path u := by
      intro x hx
      exact hr x (List.mem_append_right _ (hinput_mem e x hx))
    have hconst_nonneg : 0 ≤ ∑ e : Fin s, (Bin e).constant :=
      Finset.sum_nonneg fun e _ => (Bin e).constant_positive.le
    have hconst_le (e : Fin s) :
        (Bin e).constant ≤ ∑ j : Fin s, (Bin j).constant :=
      Finset.single_le_sum (fun j _ => (Bin j).constant_positive.le)
        (Finset.mem_univ e)
    let D := (∑ e : Fin s, (Bin e).constant) + Dfinite * Dfinite
    refine ⟨H, D, by dsimp [D]; positivity, hprov, fun h => (oneBand h).elim, ?_⟩
    intro t ht hj e α M hq i word hw z hz nextD hbaseReady hReady
    let tin : TransitionRequest m := ⟨t.sign, t.band, α, M⟩
    let U := (Bin e).transition tin
      (frameSourceInputTransition A p R X hsrc t ht e α M hq)
    let all := (sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms
    let extra := all \ U.truncation.terms
    have hwSrc : word ∈ (X.frameOverlay O).derivatives := hRX.2.2.1 hw
    have hextra : ∀ c ∈ extra,
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (source e i) t.sign t.band c uv.1 z *
            ((source e i).raw t.sign (PacketLabel.child t.band α c)).jet uv.2 z).sum‖ ≤
          Dfinite * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      intro c hc
      rcases Finset.mem_sdiff.mp hc with ⟨hc, hnot⟩
      have hM : M < c := source_extra_budget_lt U.truncation hc hnot
      have hcPoly : c ∈ (sourcePrefixTruncation (polyRawFamily A (.input e)).tree
          t.sign t.band α M).terms := hc
      have hweighted := hchild t ht hj (.input e) α M hq c hcPoly hM i word hw z hz nextD
        hbaseReady (hreadyChild i z.re hReady)
      have hjet : ((wordSplits word).map fun uv =>
          transitionWeightJet (source e i) t.sign t.band c uv.1 z *
            ((source e i).raw t.sign (PacketLabel.child t.band α c)).jet uv.2 z).sum =
          ((wordSplits word).map fun uv =>
            transitionWeightJet (context i) t.sign t.band c uv.1 z *
              (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i
                t ht hj (.input e) α M hq c hcPoly).jet uv.2 z).sum := by
        apply list_sum_congr
        intro uv _
        rw [frameInput_transitionWeightJet A X O hXO T context source bands e i
          t.sign t.band c uv.1 hz.1]
        rfl
      rw [hjet]
      exact hweighted.trans (mul_le_mul_of_nonneg_right
        ((hfinite t ht (.input e) α M hq).2 c hcPoly word hw) (Real.exp_nonneg _))
    have hrem := uniformTransition_source_remainder_estimate U i word hwSrc (by
      change z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign t.band).fringe
      rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
      exact hz)
      ⟨hbaseReady.1,hreadyBin e i z.re hReady⟩ hextra
    have hcard : (extra.card : ℝ) ≤ Dfinite := by
      calc
        (extra.card : ℝ) ≤ (all.card : ℝ) := by
          exact_mod_cast Finset.card_mono Finset.sdiff_subset
        _ ≤ Dfinite := (hfinite t ht (.input e) α M hq).1
    have hcoef : (Bin e).constant + (extra.card : ℝ) * Dfinite ≤ D :=
      add_le_add (hconst_le e) (mul_le_mul_of_nonneg_right hcard hDfinite0)
    exact hrem.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _))

end Hilbert16.FramePolynomial
