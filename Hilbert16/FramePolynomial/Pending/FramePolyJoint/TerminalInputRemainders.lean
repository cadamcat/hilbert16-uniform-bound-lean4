import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderAdd
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalChildren
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalInputTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalThreshold
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionRemainders
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Actual terminal input remainders at the canonical source truncations

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.CleanRoom
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra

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

local notation "Tin" => T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl

variable (Bctx : DifferentiatedPacketBounds
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
  (Bin : ∀ e, DifferentiatedPacketBounds
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e))

include Bin in
/-- Actual terminal input remainders have one uniform bound at their canonical source truncations. -/
theorem frameInputTerminalSource_remainder_bound :
    ∀ base : RateThreshold m,
      (∀ i u e, base.Ready (T.test i).path u → (Bin e).threshold.Ready (T.test i).path u) →
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      PaidByNumericalTail T base H ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (e : Fin s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (.input e, α, M) ∈ polyTransitionSources A
          t.sign p t.band t.prefixValues t.budget)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast (.input e) α M hq
          word z‖ ≤
          D * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  intro base inputReady
  have hRX : R.Refines X :=
    ((polyTransitionClosure_refines A p R).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  obtain ⟨Hchild, Dchild, hDchild, hchildProv, childNumerical, hchild⟩ :=
    frameTerminalChildren_weighted_bound A p R X O hsrc hXO T context Bctx
  obtain ⟨Dfinite, hDfinite, hfinite⟩ :=
    polySourceChild_finite_bounds A p R Dchild
      0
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
  have hconst_sum_le (e : Fin s) :
      (Bin e).constant ≤ ∑ j : Fin s, (Bin j).constant :=
    Finset.single_le_sum (fun j _ => (Bin j).constant_positive.le)
      (Finset.mem_univ e)
  let D := (∑ e : Fin s, (Bin e).constant) + Dfinite * Dchild
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have inputTail : PaidByNumericalTail T base ⟨(List.finRange s).flatMap fun e => (Bin e).threshold.comparisons⟩ := by
    apply PaidByNumericalTail.of_ready_imp
    intro i u ready d hd
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hd
    exact inputReady i u e ready d he
  refine ⟨H, D, hD, hprov, (PaidByNumericalTail.of_commonFar childNumerical).append inputTail, ?_⟩
  intro t ht hlast e α M hq i word hw z hz hbaseReady hReady
  let tin : TransitionRequest m := ⟨t.sign, t.band, α, M⟩
  let U := (Bin e).transition tin
    (frameSourceInputTransition A p R X hsrc t ht e α M hq)
  let Ein := source e i
  let all := (sourcePrefixTruncation
    (polyRawFamily A (.input e)).tree t.sign t.band α M).terms
  let extra := all \ U.truncation.terms
  let childTerm (c : ℝ) : ℂ :=
    ((wordSplits word).map fun qp =>
      transitionWeightJet (context i) t.sign t.band c qp.1 z *
        complexIndependentJet qp.2
          (fun y => (polyTerminalCoefficient A (.input e) t.sign
            (castLeaf (PacketLabel.child t.band α c) hlast)).value (ordinaryProjection y))
          ((T.test i).input z)).sum
  have hterms : U.truncation.terms ⊆ all := by
    change U.truncation.terms ⊆
      (sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms
    exact truncation_terms_subset_source U.truncation U.truncation_terms
  have hwSrc : word ∈ (X.frameOverlay O).derivatives := hRX.2.2.1 hw
  have hzIn : z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign t.band).fringe := by
    rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
    exact hz
  have hrem := uniformTransition_remainder_estimate U i word hwSrc hzIn
    ⟨hbaseReady.1,hreadyBin e i z.re hReady⟩
  have hchildD : ∀ c ∈ U.truncation.terms,
      z ∈ Ein.domain t.sign (PacketLabel.child t.band α c) := by
    intro c hc
    have hdom : ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).admittedRegion
        (Bin e).threshold t.sign t.band .fringe ⊆
        Ein.domain t.sign (PacketLabel.child t.band α c) := by
      apply (U.evaluation i).atom_domains
        (.raw t.sign (PacketLabel.child t.band α c))
      change _ ∈ [_] ++ ([] ++ (PacketFormula.sum _).atoms)
      apply List.mem_append_right
      apply List.mem_append_right
      apply (formula_sum_atoms _ _).mpr
      exact ⟨_, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩,
        by simp [PacketFormula.atoms, tin]⟩
    exact hdom ⟨ hzIn,hbaseReady.1,hreadyBin e i z.re hReady⟩
  have hdom : ∀ c ∈ U.truncation.terms,
      (T.test i).ordinary.value z ∈
        (polyTerminalCoefficient A (.input e) t.sign
          (castLeaf (PacketLabel.child t.band α c) hlast)).domain := by
    intro c hc
    have hc' : c ∈ all := hterms hc
    exact frameSourceTerminalCoefficient_domain A p R X O hsrc hXO T t ht hlast
      (.input e) α M hq c hc' i z hz.1
  have hparent := frameSourceParentPrefixes A p R X hsrc t ht
    (.input e) α M hq
  have htermsCore : ∀ c ∈ U.truncation.terms,
      c ∈ (A.core e).tree.children t.sign t.band α := by
    intro c hc
    exact ((U.truncation.exact_terms c).mp hc).1
  have hret : frameSubTerminalRemainderJet A X O hXO T context source bands i tin hlast (.input e) U.truncation.terms hparent word z =
      transitionRemainderJet Ein tin U.truncation.terms word z := by
    exact frameSubTerminalRemainderJet_input_terms A X O hXO T context source bands i tin hlast e U.truncation.terms
      htermsCore hparent word hz.1 hchildD hdom
  have hsplit : frameSubTerminalRemainderJet A X O hXO T context source bands i tin hlast (.input e) all hparent word z =
      frameSubTerminalRemainderJet A X O hXO T context source bands i tin hlast (.input e) U.truncation.terms hparent word z -
        ∑ c ∈ extra, childTerm c := by
    unfold frameSubTerminalRemainderJet
    have hs := Finset.sum_sdiff hterms (f := childTerm)
    rw [← hs]
    dsimp [childTerm]
    ring
  have hterm : ∀ c ∈ extra,
      ‖childTerm c‖ ≤ Dchild * Real.exp (-M *
        (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    intro c hc
    rcases Finset.mem_sdiff.mp hc with ⟨hc, hnot⟩
    have hM : M < c := by
      simpa [polyRawFamily] using source_extra_budget_lt U.truncation hc hnot
    exact hchild t ht hlast (.input e) α M hq c hc hM i word hw z hz hbaseReady.2
      (hreadyChild i z.re hReady)
  have hsum :
      (∑ c ∈ extra, ‖childTerm c‖) ≤ Dfinite * Dchild * Real.exp (-M *
        (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    calc
      _ ≤ ∑ _c ∈ extra, Dchild * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
        Finset.sum_le_sum fun c hc => hterm c hc
      _ = (extra.card : ℝ) * (Dchild * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Dfinite * Dchild * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        have hcard : (extra.card : ℝ) ≤ Dfinite := by
          calc
            (extra.card : ℝ) ≤ (all.card : ℝ) := by
              exact_mod_cast Finset.card_mono Finset.sdiff_subset
            _ ≤ Dfinite := by
              simpa [all, PacketPolynomial.input, polyRawFamily] using
                (hfinite t ht (.input e) α M hq).1
        calc
          (extra.card : ℝ) * (Dchild * Real.exp (-M *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) =
              ((extra.card : ℝ) * Dchild) * Real.exp (-M *
                (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            ring
          _ ≤ (Dfinite * Dchild) * Real.exp (-M *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard hDchild) (Real.exp_pos _).le
          _ = Dfinite * Dchild * Real.exp (-M *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            ring
  have hconst_le : (Bin e).constant ≤ ∑ j : Fin s, (Bin j).constant :=
    hconst_sum_le e
  change ‖frameSubTerminalRemainderJet A X O hXO T context source bands i tin hlast (.input e) all hparent word z‖ ≤ _
  rw [hsplit, hret]
  calc
    _ ≤ ‖transitionRemainderJet Ein tin U.truncation.terms word z‖ +
        ∑ c ∈ extra, ‖childTerm c‖ := by
      calc
        _ ≤ ‖transitionRemainderJet Ein tin U.truncation.terms word z‖ +
            ‖∑ c ∈ extra, childTerm c‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ (Bin e).constant * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) +
        Dfinite * Dchild * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      add_le_add hrem hsum
    _ ≤ (∑ j : Fin s, (Bin j).constant) * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) +
        Dfinite * Dchild * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      add_le_add
        (mul_le_mul_of_nonneg_right hconst_le (Real.exp_pos _).le) le_rfl
    _ = D * Real.exp (-M *
          (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      dsimp [D]
      ring

end Hilbert16.FramePolynomial
