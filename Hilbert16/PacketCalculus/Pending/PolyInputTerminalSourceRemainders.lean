import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.Pending.PolyTerminalChildrenWeighted
import Hilbert16.PacketCalculus.Pending.SourceTerminalDomains
import Hilbert16.PacketCalculus.Pending.TerminalInputTermsTransport
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Terminal input remainders at their actual recursive source truncations -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:46–53,291–309; 03-separation.tex:132–141.
Let U be inputBoundsOfBase's transition at the actual source input transition
(source_input_transition_mem). Split the source truncation into U's own terms
and the finite sdiff (truncation_terms_subset_source, Finset.sum_sdiff).
On U's terms: U's formula evaluation puts the fringe in the input's leaf
domains (the atom-domain step of transitionFormula_jet_eq), and
polySourceTerminalCoefficient_domain puts the ordinary value in the input
coefficient domains; the argument of
polySubTerminalTransitionRemainderJet_input_eq with these terms gives the
prepared input's remainder, bounded by input_transition_remainder_estimate.
Each sdiff term exceeds M (source_extra_budget_lt): bound it in coefficient
form by polyTerminalChildren_weighted_bound at q=.input e, and the count by
polySourceChild_finite_bounds. Never evaluate a raw input jet at a sdiff leaf.
Join the thresholds; D = sum of input constants + count times child bound.
-/
/-- Terminal recursive input remainders, in their actual ordinary-coefficient
form, have one uniform source estimate.
Source: 04-calculus.tex:46–53,291–309. -/
theorem polyInputTerminalSource_remainder_bound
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
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (e : Fin s)
        (α : Space t.band.val) (M : ℝ)
        (hq : (.input e, α, M) ∈ polyTransitionSources A.toPacketTuple
          t.sign p t.band t.prefixValues t.budget)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast (.input e) α M hq
          word z‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  let Rsrc := polyOrdinarySourceRequest A.toPacketTuple p
    (polyTransitionClosure A.toPacketTuple p R)
  let Bin := fun e : Fin s =>
    inputBoundsOfBase A p hsrc A_base E_base B_base K hG hside e
  have hRprep : R.Refines (polyPrepReq A.toPacketTuple A.evaluationMap p R) := by
    change R.Refines ((polyOrdinaryEvaluationMap A p).prepare R)
    exact (polyOrdinaryEvaluationMap A p).refines R
  have hRQ : R.Refines Q := hRprep.trans hsrc
  have hRsrc : R.Refines Rsrc :=
    (polyTransitionClosure_refines A.toPacketTuple p R).trans
      (polyOrdinarySourceRequest_refines A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R))
  obtain ⟨Hchild, Dchild, hDchild, hchildProv, hchild⟩ :=
    polyTerminalChildren_weighted_bound A p hsrc A_base E_base B_base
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
  have hreadyChild (i : ι) (u : ℝ)
      (hr : H.Ready (A_base.test i).path u) : Hchild.Ready (A_base.test i).path u := by
    intro x hx
    exact hr x (List.mem_append_left _ hx)
  have hreadyBin (e : Fin s) (i : ι) (u : ℝ)
      (hr : H.Ready (A_base.test i).path u) :
      (Bin e).threshold.Ready (A_base.test i).path u := by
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
  refine ⟨H, D, hD, hprov, ?_⟩
  intro t ht hlast e α M hq i word hw z hz hbaseReady hReady
  let tin : TransitionRequest m := ⟨t.sign, t.band, α, M⟩
  let U := (Bin e).transition tin
    (source_input_transition_mem A.toPacketTuple p R t ht e α M hq)
  let Ein := (A.evaluationMap e).evaluateOverlay
    (((commonSourcePreparation A Rsrc).source e).trans hsrc) (E_base i)
  let all := (sourcePrefixTruncation
    (polyRawFamily A.toPacketTuple (.input e)).tree t.sign t.band α M).terms
  let extra := all \ U.truncation.terms
  let childTerm (c : ℝ) : ℂ :=
    ((wordSplits word).map fun qp =>
      transitionWeightJet (E_base i) t.sign t.band c qp.1 z *
        complexIndependentJet qp.2
          (fun y => (polyTerminalCoefficient A.toPacketTuple (.input e) t.sign
            (castLeaf (PacketLabel.child t.band α c) hlast)).value (ordinaryProjection y))
          ((A_base.test i).input z)).sum
  have hterms : U.truncation.terms ⊆ all := by
    change U.truncation.terms ⊆
      (sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms
    exact truncation_terms_subset_source U.truncation U.truncation_terms
  have hwQ : word ∈ Q.derivatives := hRQ.2.2.1 hw
  have hwSrc : word ∈ Rsrc.derivatives := hRsrc.2.2.1 hw
  have hSO := PacketRequest.overlay_refines_right ((commonSourcePreparation A Rsrc).refines.trans hsrc)
  have hzIn : z ∈ (((A_base.test i).weaken hSO).geometry.room t.sign t.band).fringe := by
    rw [(A_base.test i).weaken_room_of_backstep hSO rfl]
    exact hz
  have hrem := uniformTransition_remainder_estimate U i word hwSrc hzIn
    ⟨hbaseReady.1.1,hreadyBin e i z.re hReady⟩
  have hchildD : ∀ c ∈ U.truncation.terms,
      z ∈ Ein.domain t.sign (PacketLabel.child t.band α c) := by
    intro c hc
    have hdom : ((A_base.test i).weaken hSO).admittedRegion (Bin e).threshold t.sign t.band .fringe ⊆
        Ein.domain t.sign (PacketLabel.child t.band α c) := by
      apply (U.evaluation i).atom_domains
        (.raw t.sign (PacketLabel.child t.band α c))
      change _ ∈ [_] ++ ([] ++ (PacketFormula.sum _).atoms)
      apply List.mem_append_right
      apply List.mem_append_right
      apply (formula_sum_atoms _ _).mpr
      exact ⟨_, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩,
        by simp [PacketFormula.atoms, tin]⟩
    exact hdom ⟨ hzIn, hbaseReady.1.1, hreadyBin e i z.re hReady⟩
  have hdom : ∀ c ∈ U.truncation.terms,
      (A_base.test i).ordinary.value z ∈
        (polyTerminalCoefficient A.toPacketTuple (.input e) t.sign
          (castLeaf (PacketLabel.child t.band α c) hlast)).domain := by
    intro c hc
    have hc' : c ∈ all := hterms hc
    exact polySourceTerminalCoefficient_domain A p hsrc A_base t ht hlast
      (.input e) α M hq c hc' i hz.1
  have hparent := source_parent_prefixes A.toPacketTuple p R t ht
    (.input e) α M hq
  have htermsCore : ∀ c ∈ U.truncation.terms,
      c ∈ (A.core e).tree.children t.sign t.band α := by
    intro c hc
    exact ((U.truncation.exact_terms c).mp hc).1
  have hret : polySubTerminalTransitionRemainderJet A.toPacketTuple A.evaluationMap p
      R Q hsrc (E_base i) tin hlast (.input e) U.truncation.terms hparent word z =
      transitionRemainderJet Ein tin U.truncation.terms word z := by
    exact polySubTerminalTransitionRemainderJet_input_terms_eq A.toPacketTuple
      A.evaluationMap p R Q hsrc (E_base i) tin hlast e U.truncation.terms
      htermsCore hparent word hz.1 hchildD hdom
  have hsplit : polySubTerminalTransitionRemainderJet A.toPacketTuple A.evaluationMap p
      R Q hsrc (E_base i) tin hlast (.input e) all hparent word z =
      polySubTerminalTransitionRemainderJet A.toPacketTuple A.evaluationMap p
        R Q hsrc (E_base i) tin hlast (.input e) U.truncation.terms hparent word z -
        ∑ c ∈ extra, childTerm c := by
    unfold polySubTerminalTransitionRemainderJet
    have hs := Finset.sum_sdiff hterms (f := childTerm)
    rw [← hs]
    dsimp [childTerm]
    ring
  have hterm : ∀ c ∈ extra,
      ‖childTerm c‖ ≤ Dchild * Real.exp (-M *
        (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
    intro c hc
    rcases Finset.mem_sdiff.mp hc with ⟨hc, hnot⟩
    have hM : M < c := by
      simpa [polyRawFamily] using source_extra_budget_lt U.truncation hc hnot
    exact hchild t ht hlast (.input e) α M hq c hc hM i word hw z hz hbaseReady.1.2
      (hreadyChild i z.re hReady)
  have hsum :
      (∑ c ∈ extra, ‖childTerm c‖) ≤ Dfinite * Dchild * Real.exp (-M *
        (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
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
            (extra.card : ℝ) ≤ (all.card : ℝ) := by
              exact_mod_cast Finset.card_mono Finset.sdiff_subset
            _ ≤ Dfinite := by
              simpa [all, PacketPolynomial.input, polyRawFamily] using
                (hfinite t ht (.input e) α M hq).1
        calc
          (extra.card : ℝ) * (Dchild * Real.exp (-M *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)) =
              ((extra.card : ℝ) * Dchild) * Real.exp (-M *
                (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            ring
          _ ≤ (Dfinite * Dchild) * Real.exp (-M *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard hDchild) (Real.exp_pos _).le
          _ = Dfinite * Dchild * Real.exp (-M *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
            ring
  have hconst_le : (Bin e).constant ≤ ∑ j : Fin s, (Bin j).constant :=
    hconst_sum_le e
  change ‖polySubTerminalTransitionRemainderJet A.toPacketTuple A.evaluationMap p
      R Q hsrc (E_base i) tin hlast (.input e) all hparent word z‖ ≤ _
  rw [hsplit, hret]
  calc
    _ ≤ ‖transitionRemainderJet Ein tin U.truncation.terms word z‖ +
        ∑ c ∈ extra, ‖childTerm c‖ := by
      calc
        _ ≤ ‖transitionRemainderJet Ein tin U.truncation.terms word z‖ +
            ‖∑ c ∈ extra, childTerm c‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ (Bin e).constant * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
        Dfinite * Dchild * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      add_le_add hrem hsum
    _ ≤ (∑ j : Fin s, (Bin j).constant) * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
        Dfinite * Dchild * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      add_le_add
        (mul_le_mul_of_nonneg_right hconst_le (Real.exp_pos _).le) le_rfl
    _ = D * Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
      dsimp [D]
      ring

end Hilbert16.PacketCalculus.SourceAlgebra
