import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceChildGrowthSpec
import Hilbert16.PacketCalculus.Pending.PolySourceChildrenOwnGrowth
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-! # The fixed source margin pays for recursive child growth -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:299–309; 03-separation.tex:142–155.
Use polySourceChildren_own_growth on fringe_subset_next_belowSide. The
nonnegative common coefficient comes from polySourceChildGrowth_spec; take
eta=polySourceMargin/2 in next_phase_growth_at_margin. Its side demand is
exactly the margin contribution of polySideNeed. Pass from R.minimumSideWeight
to Q.minimumSideWeight using preparation refinement and hsrc. Concatenate
the two comparison thresholds and their provenance, then apply the generic
next-phase estimate to the actual scoped child jet value.
-/
/-- All recursive child jets spend half the fixed source margin on the
preceding owning fringe, with their common finite coefficient as additive loss.
Source: 04-calculus.tex:299–309; 03-separation.tex:142–155. -/
theorem polySourceChildren_fringe_growth
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : UniformPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ H : RateThreshold m,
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
        logPlusNorm ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet word z) ≤
          (polySourceMargin A.toPacketTuple p R / 2) *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re +
          polySourceChildGrowth A p R K := by
  obtain ⟨Hown, hownExpr, hown⟩ := polySourceChildren_own_growth A p hsrc A_base E_base K hG
  have hMargin := polySourceMargin_spec A.toPacketTuple p R
  have hChild := polySourceChildGrowth_spec A p R K
  have hweight : R.minimumSideWeight ≤ Q.minimumSideWeight := hsrc.2.2.2.2.1
  let c := polySourceChildGrowth A p R K
  let eta := polySourceMargin A.toPacketTuple p R / 2
  have hDemand : 2 * (c + 1) / eta ≤ Q.minimumSideWeight := by
    calc
      2 * (c + 1) / eta = 4 * (c + 1) / polySourceMargin A.toPacketTuple p R := by
        dsimp [eta]
        field_simp [ne_of_gt hMargin.1]
        <;> ring
      _ ≤ polySideNeed A p R K := hChild.2.2
      _ ≤ R.minimumSideWeight := hside
      _ ≤ Q.minimumSideWeight := hweight
  obtain ⟨Hphase, hphaseExpr, hphase⟩ :=
    next_phase_growth_at_margin B_base c hChild.1 eta
      (by dsimp [eta]; exact div_pos hMargin.1 (by norm_num)) hDemand
  let H : RateThreshold m := ⟨Hown.comparisons ++ Hphase.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hownExpr e he
    · exact hphaseExpr e he
  · intro t ht hj q α M hq a ha i word hw z hz hB hH
    have hownReady : Hown.Ready (A_base.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inl he))
    have hphaseReady : Hphase.Ready (A_base.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inr he))
    have hownBound := hown t ht hj q α M hq a ha i word hw z hz ⟨hB.1.1, hownReady⟩ hB.2
    have hphaseBound := hphase i t.sign t.band hj z hz hB.1.2 hphaseReady
      ((polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet word z)
      hownBound
    simpa [eta, c] using hphaseBound

end Hilbert16.PacketCalculus.SourceAlgebra
