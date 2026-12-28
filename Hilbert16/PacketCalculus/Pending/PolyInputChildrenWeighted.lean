import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.Pending.PolySourceChildrenWeighted
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceChildScopedEval
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Weighted children of the actual prepared input evaluations -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:291–309.
Take the threshold and B from polySourceChildren_weighted_bound, and the
finite envelope from polySourceChild_finite_bounds at its actual B and
polySourceChildGrowth. At q=.input e, unfold polySourceChildEvaluation and
use polySubFringeScopedEval_input_jet_eq on each Leibniz split. Transport the
weight by transitionWeightJet_evaluateWeaken_eq using A.logarithm e and
fringe_subset_domain. Both evaluations use the SAME parent preparation.
Multiply the coefficient envelope by the positive exponential; keep the
threshold and its existing comparison provenance.
-/
/-- Weighted input children above their actual recursive budget have one
uniform bound on the original common fringe.
Source: 04-calculus.tex:291–309. -/
theorem polyInputChildren_weighted_bound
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
        (_hj : t.band.val + 1 < m) (e : Fin s)
        (α : Space t.band.val) (M : ℝ)
        (_hq : (.input e, α, M) ∈ polyTransitionSources A.toPacketTuple
          t.sign p t.band t.prefixValues t.budget)
        (a : ℝ) (_ha : a ∈ (sourcePrefixTruncation (A.core e).tree
          t.sign t.band α M).terms) (_habove : M < a)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        let Ein := (A.evaluationMap e).evaluateOverlay
          (((commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
            (polyTransitionClosure A.toPacketTuple p R))).source e).trans hsrc) (E_base i)
        ‖((wordSplits word).map fun qp =>
          transitionWeightJet Ein t.sign t.band a qp.1 z *
            (Ein.raw t.sign (PacketLabel.child t.band α a)).jet qp.2 z).sum‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨H, B, hB, hcmp, hbound⟩ :=
    polySourceChildren_weighted_bound A p hsrc A_base E_base B_base K hG hside
  obtain ⟨D, hD₁, hD⟩ :=
    polySourceChild_finite_bounds A.toPacketTuple p R B
      (polySourceChildGrowth A p R K)
  refine ⟨H, D, le_trans (by norm_num) hD₁, hcmp, ?_⟩
  intro t ht hj e α M hq a ha habove i word hword z hz hreadyB hreadyH
  let Ein := (A.evaluationMap e).evaluateOverlay
    (((commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
      (polyTransitionClosure A.toPacketTuple p R))).source e).trans hsrc) (E_base i)
  have hweighted := hbound t ht hj (.input e) α M hq a ha habove i word hword z hz
    hreadyB hreadyH
  have hfactor : polySourceChildWeightFactor F t.band a B
      (polySourceChildGrowth A p R K) word ≤ D :=
    (hD t ht (.input e) α M hq).2 a ha word hword
  have hweight (qp : List (ComplexDerivativeSlot (n + k)) ×
      List (ComplexDerivativeSlot (n + k))) :
      transitionWeightJet Ein t.sign t.band a qp.1 z =
        transitionWeightJet (E_base i) t.sign t.band a qp.1 z := by
    exact transitionWeightJet_evaluateWeaken_eq (A.evaluationMap e) (A.logarithm e)
      (((commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R))).source e).trans hsrc)
      (E_base i) t.sign t.band a qp.1 hz.1
  have hchild (qp : List (ComplexDerivativeSlot (n + k)) ×
      List (ComplexDerivativeSlot (n + k))) :
      (polySourceChildEvaluation A p hsrc (E_base i) t ht hj (.input e) α M hq a ha).jet
          qp.2 z = (Ein.raw t.sign (PacketLabel.child t.band α a)).jet qp.2 z := by
    calc
      _ = (Ein.raw t.sign
          ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, Fin.snoc α a⟩).jet qp.2 z := by
        simpa [polySourceChildEvaluation, Ein, polyOperandEvaluation] using
          (polySubFringeScopedEval_input_jet_eq A.toPacketTuple A.evaluationMap p R Q hsrc
            (E_base i) t hj e (Fin.snoc α a)
            (source_child_prefixes A.toPacketTuple p R t ht (.input e) α M hq a ha)
            qp.2 z)
      _ = (Ein.raw t.sign (PacketLabel.child t.band α a)).jet qp.2 z := rfl
  have hsum :
      ((wordSplits word).map fun qp =>
        transitionWeightJet Ein t.sign t.band a qp.1 z *
          (Ein.raw t.sign (PacketLabel.child t.band α a)).jet qp.2 z).sum =
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E_base i) t.sign t.band a qp.1 z *
          (polySourceChildEvaluation A p hsrc (E_base i) t ht hj (.input e) α M hq a ha).jet
            qp.2 z).sum := by
    apply list_sum_congr
    intro qp _
    rw [hweight, ← hchild]
  dsimp only
  rw [hsum]
  calc
    ‖((wordSplits word).map fun qp =>
        transitionWeightJet (E_base i) t.sign t.band a qp.1 z *
          (polySourceChildEvaluation A p hsrc (E_base i) t ht hj (.input e) α M hq a ha).jet
            qp.2 z).sum‖ ≤
      polySourceChildWeightFactor F t.band a B (polySourceChildGrowth A p R K) word *
        Real.exp (-M *
          (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      hweighted
    _ ≤ D * Real.exp (-M *
        (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)

end Hilbert16.PacketCalculus.SourceAlgebra
