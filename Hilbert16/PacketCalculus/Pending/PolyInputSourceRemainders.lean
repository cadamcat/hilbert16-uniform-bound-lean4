import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolyInputChildrenWeighted
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Input transition remainders at the common source truncations -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:291–309.
Use input_source_remainder_norm_le with the ACTUAL transported input bound
and its own truncation. For every member of the stated sdiff,
source_extra_budget_lt supplies M<a; apply polyInputChildren_weighted_bound.
Bound the sdiff cardinal by its source cardinal and use the finite count
envelope of polySourceChild_finite_bounds. Sum absolute input constants
over Fin s. Join the child threshold with the finitely many input thresholds;
their provenance is the choose_spec of PreparedBoundsTransport.boundsOfBase.
Derivatives of the ordinary source request are exactly R.derivatives, and
preparation refinement supplies their Q membership. No common input
truncation or next-band terminal coefficient bound is assumed.
-/
/-- All nonterminal recursive input transitions have the requested source
remainder estimate on the same prepared parent family.
Source: 04-calculus.tex:291–309. -/
theorem polyInputSource_remainder_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions)
        (_hj : t.band.val + 1 < m) (e : Fin s)
        (α : Space t.band.val) (M : ℝ)
        (_hq : (.input e, α, M) ∈ polyTransitionSources A.toPacketTuple
          t.sign p t.band t.prefixValues t.budget)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        let Ein := (A.evaluationMap e).evaluateOverlay
          (((commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
            (polyTransitionClosure A.toPacketTuple p R))).source e).trans hsrc) (E_base i)
        ‖transitionRemainderJet Ein ⟨t.sign, t.band, α, M⟩
          (sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms word z‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  let Rsrc := polyOrdinarySourceRequest A.toPacketTuple p
    (polyTransitionClosure A.toPacketTuple p R)
  let Bin := fun e : Fin s => inputBoundsOfBase A p hsrc A_base E_base B_base K hG hside e
  have hRprep : R.Refines (polyPrepReq A.toPacketTuple A.evaluationMap p R) := by
    change R.Refines ((polyOrdinaryEvaluationMap A p).prepare R)
    exact (polyOrdinaryEvaluationMap A p).refines R
  have hRQ : R.Refines Q := hRprep.trans hsrc
  have hRsrc : R.Refines Rsrc :=
    (polyTransitionClosure_refines A.toPacketTuple p R).trans
      (polyOrdinarySourceRequest_refines A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R))
  obtain ⟨Hchild, Dchild, hDchild, hchildProv, hchild⟩ :=
    polyInputChildren_weighted_bound A p hsrc A_base E_base B_base K hG hside
  obtain ⟨Dfinite, hDfinite, hfinite⟩ :=
    polySourceChild_finite_bounds A.toPacketTuple p R Dchild
      (polySourceChildGrowth A p R K)
  let H : RateThreshold m := ⟨Hchild.comparisons ++
    (List.finRange s).flatMap fun e => (Bin e).threshold.comparisons⟩
  have hinput_mem (e : Fin s) (x : RateExpression m × ℝ)
      (hx : x ∈ (Bin e).threshold.comparisons) :
      x ∈ (List.finRange s).flatMap fun e => (Bin e).threshold.comparisons :=
    List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hx⟩
  have hprov : ∀ x ∈ H.comparisons,
      ∃ u ∈ A_base.threshold.comparisons, x.1 = u.1 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hchildProv x hx
    · obtain ⟨e, _, hx⟩ := List.mem_flatMap.mp hx
      exact (Bin e).threshold_expressions x hx
  have hreadyChild (i : ι) (u : ℝ) (hr : H.Ready (A_base.test i).path u) :
      Hchild.Ready (A_base.test i).path u := by
    intro x hx
    exact hr x (List.mem_append_left _ hx)
  have hreadyBin (e : Fin s) (i : ι) (u : ℝ)
      (hr : H.Ready (A_base.test i).path u) :
      (Bin e).threshold.Ready (A_base.test i).path u := by
    intro x hx
    exact hr x (List.mem_append_right _ (hinput_mem e x hx))
  have hconst_nonneg : 0 ≤ ∑ e : Fin s, (Bin e).constant :=
    Finset.sum_nonneg fun e _ => (Bin e).constant_positive.le
  have hconst_le (e : Fin s) :
      (Bin e).constant ≤ ∑ e : Fin s, (Bin e).constant := by
    exact Finset.single_le_sum (fun j _ => (Bin j).constant_positive.le)
      (Finset.mem_univ e)
  let D := (∑ e : Fin s, (Bin e).constant) + Dfinite * Dchild
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨H, D, hD, hprov, ?_⟩
  intro t ht hj e α M hq i word hw z hz hbaseReady hReady
  let tin : TransitionRequest m := ⟨t.sign, t.band, α, M⟩
  let U := (Bin e).transition tin
    (source_input_transition_mem A.toPacketTuple p R t ht e α M hq)
  let extra := (sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms \
    U.truncation.terms
  have hwQ : word ∈ Q.derivatives := hRQ.2.2.1 hw
  have hwSrc : word ∈ Rsrc.derivatives := hRsrc.2.2.1 hw
  have hrem := input_source_remainder_norm_le A p hsrc A_base E_base B_base K hG hside
    e t ht α M hq i word hwQ hwSrc hz ⟨hbaseReady.1.1, hreadyBin e i z.re hReady⟩
  have hextra (c : ℝ) (hc : c ∈ extra) :
      ‖((wordSplits word).map fun qp =>
        transitionWeightJet
            ((A.evaluationMap e).evaluateOverlay
              (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i))
            t.sign t.band c qp.1 z *
          (((A.evaluationMap e).evaluateOverlay
              (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i)).raw
            t.sign (PacketLabel.child t.band α c)).jet qp.2 z).sum‖ ≤
        Dchild * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    rcases Finset.mem_sdiff.mp hc with ⟨hc, hnot⟩
    have hM : M < c := source_extra_budget_lt U.truncation hc hnot
    exact hchild t ht hj e α M hq c hc hM i word hw z hz hbaseReady
      (hreadyChild i z.re hReady)
  have hsum :
      (∑ c ∈ extra,
        ‖((wordSplits word).map fun qp =>
          transitionWeightJet
              ((A.evaluationMap e).evaluateOverlay
                (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i))
              t.sign t.band c qp.1 z *
            (((A.evaluationMap e).evaluateOverlay
                (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i)).raw
              t.sign (PacketLabel.child t.band α c)).jet qp.2 z).sum‖) ≤
        Dfinite * Dchild * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    have hterm : ∀ c ∈ extra,
        ‖((wordSplits word).map fun qp =>
          transitionWeightJet
              ((A.evaluationMap e).evaluateOverlay
                (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i))
              t.sign t.band c qp.1 z *
            (((A.evaluationMap e).evaluateOverlay
                (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i)).raw
              t.sign (PacketLabel.child t.band α c)).jet qp.2 z).sum‖ ≤
        Dchild * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      fun c hc => hextra c hc
    calc
      _ ≤ ∑ _c ∈ extra, Dchild * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
        Finset.sum_le_sum fun c hc => hterm c hc
      _ = (extra.card : ℝ) * (Dchild * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Dfinite * Dchild * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        have hcard : (extra.card : ℝ) ≤ Dfinite := by
          calc
            (extra.card : ℝ) ≤
                ((sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms.card : ℝ) := by
              exact_mod_cast
                (Finset.card_mono Finset.sdiff_subset)
            _ ≤ Dfinite := by
              simpa [PacketPolynomial.input, polyRawFamily] using
                (hfinite t ht (.input e) α M hq).1
        calc
          (extra.card : ℝ) * (Dchild * Real.exp (-M *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)) =
              ((extra.card : ℝ) * Dchild) * Real.exp (-M *
                (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by ring
          _ ≤ (Dfinite * Dchild) * Real.exp (-M *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard hDchild) (Real.exp_pos _).le
          _ = Dfinite * Dchild * Real.exp (-M *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by ring
  have hrem' :
      ‖transitionRemainderJet
          ((A.evaluationMap e).evaluateOverlay
            (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i))
          tin (sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms word z‖ ≤
        (Bin e).constant * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
          ∑ c ∈ extra,
            ‖((wordSplits word).map fun qp =>
              transitionWeightJet
                  ((A.evaluationMap e).evaluateOverlay
                    (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i))
                  t.sign t.band c qp.1 z *
                (((A.evaluationMap e).evaluateOverlay
                    (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i)).raw
                  t.sign (PacketLabel.child t.band α c)).jet qp.2 z).sum‖ := by
    simpa [Bin, Rsrc, tin, U, extra] using hrem
  dsimp only
  calc
    _ ≤ (Bin e).constant * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
        ∑ c ∈ extra,
          ‖((wordSplits word).map fun qp =>
            transitionWeightJet
                ((A.evaluationMap e).evaluateOverlay
                  (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i))
                t.sign t.band c qp.1 z *
              (((A.evaluationMap e).evaluateOverlay
                  (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i)).raw
                t.sign (PacketLabel.child t.band α c)).jet qp.2 z).sum‖ := hrem'
    _ ≤ (∑ e : Fin s, (Bin e).constant) * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
        Dfinite * Dchild * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hconst_le e) (Real.exp_pos _).le) hsum
    _ = D * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      dsimp [D]
      ring

end Hilbert16.PacketCalculus.SourceAlgebra
