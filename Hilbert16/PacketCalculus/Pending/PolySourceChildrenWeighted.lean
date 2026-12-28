import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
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
import Hilbert16.Separation.CollarDefects
/-! # Differentiated weighted source children above their recursive budgets -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem list_sum_map_mul_right_real {α : Type} (L : List α)
    (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, add_mul]

/- Source: 04-calculus.tex:299–309.
Combine polySourceChildren_fringe_growth and the proved
transitionWeightJet_family_small_loss at loss delta/2, where delta is the
common polySourceMargin. Every Leibniz split is requested by sublist closure;
preparation refinement also puts its weight word in Q.derivatives. The
source-margin certificate gives delta<=a-M for the SAME recursive budget M.
Convert logPlusNorm to the child norm bound with prefactor exp(K_child).
Use the triangle inequality and factor the common exp(-M*S) through the
finite wordSplits sum. The stated prefactor is that ACTUAL sum; no maximum
over unbounded labels or family members is needed.
-/
/-- Every added source child above its own recursive budget has the target
exponential decay, with an explicit finite Leibniz prefactor.
Source: 04-calculus.tex:299–309. -/
theorem polySourceChildren_weighted_bound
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
        (_habove : M < a) (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
        H.Ready (A_base.test i).path z.re →
        ‖((wordSplits word).map fun qp =>
          transitionWeightJet (E_base i) t.sign t.band a qp.1 z *
            (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet
              qp.2 z).sum‖ ≤
          polySourceChildWeightFactor F t.band a B (polySourceChildGrowth A p R K) word *
            Real.exp (-M *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨Hfringe, hfringeExpressions, hfringe⟩ :=
    polySourceChildren_fringe_growth A p hsrc A_base E_base B_base.toUniformPacketBounds K hG hside
  let δ := polySourceMargin A.toPacketTuple p R
  have hδ : 0 < δ := (polySourceMargin_spec A.toPacketTuple p R).1
  let η := δ / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨Bweight, hBweight, hweight⟩ :=
    transitionWeightJet_family_small_loss B_base η hη
  let Hweight := transitionWeightLossThreshold A_base η
  let H : RateThreshold m := ⟨Hfringe.comparisons ++ Hweight.comparisons⟩
  have hprepDerivatives : R.derivatives ⊆ Q.derivatives :=
    (((polyOrdinaryEvaluationMap
      { A.toPacketTuple with evaluationMap := A.evaluationMap } p).refines R).2.2.1).trans
      hsrc.2.2.1
  refine ⟨H, Bweight, hBweight, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp (by simpa [H] using he) with he | he
    · exact hfringeExpressions e he
    · exact transitionWeightLossThreshold_expressions A_base η e he
  · intro t ht hj q α M hq a ha habove i word hword z hz hbaseReady hReady
    let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
    have hReadyFringe : Hfringe.Ready (A_base.test i).path z.re := by
      intro e he
      exact hReady e (by simp [H, he])
    have hReadyWeight : Hweight.Ready (A_base.test i).path z.re := by
      intro e he
      exact hReady e (by simp [H, he])
    have hS : 0 ≤ S := by
      dsimp [S]
      exact ((A_base.test i).geometry.scale_re_positive le_rfl hz.1).le
    have hmargin := (polySourceMargin_spec A.toPacketTuple p R).2.2
      t ht (q, α, M) hq a ha habove
    have hrate : M ≤ a - 2 * η := by
      dsimp [η, δ]
      linarith
    have hchild := hfringe t ht hj q α M hq a ha i word hword z hz
      hbaseReady hReadyFringe
    have hweightRoom := BandRoom.fringe_subset_belowSide _ hz
    have hterm : ∀ qp ∈ wordSplits word,
        ‖transitionWeightJet (E_base i) t.sign t.band a qp.1 z *
          (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet
            qp.2 z‖ ≤
          transitionWeightJetFactor F t.band qp.1 a Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (polySourceChildGrowth A p R K) * Real.exp (-M * S) := by
      intro qp hqp
      have hsub := wordSplits_sublist word qp hqp
      have hwordWeight : qp.1 ∈ Q.derivatives :=
        hprepDerivatives (R.derivatives_sublist word hword qp.1 hsub.1)
      have hwordChild : qp.2 ∈ R.derivatives :=
        R.derivatives_sublist word hword qp.2 hsub.2
      have hwt := hweight i t.sign t.band a qp.1 hwordWeight z hweightRoom
        hbaseReady.1.2 hReadyWeight
      have hchildLog := hfringe t ht hj q α M hq a ha i qp.2 hwordChild z hz
        hbaseReady hReadyFringe
      have hchildNorm := Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hchildLog
      have hfactorNonneg := transitionWeightJetFactor_nonneg F t.band qp.1 a Bweight
        (((m : ℝ) + 1) * Real.exp 1)
      have hexpChildNonneg := Real.exp_nonneg (polySourceChildGrowth A p R K)
      have hweightUpperNonneg : 0 ≤
          transitionWeightJetFactor F t.band qp.1 a Bweight
            (((m : ℝ) + 1) * Real.exp 1) * Real.exp (-(a - η) * S) :=
        mul_nonneg hfactorNonneg (Real.exp_nonneg _)
      rw [norm_mul]
      calc
        _ ≤ (transitionWeightJetFactor F t.band qp.1 a Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(a - η) * S)) *
            ‖(polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet
              qp.2 z‖ := mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
        _ ≤ (transitionWeightJetFactor F t.band qp.1 a Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(a - η) * S)) *
            Real.exp (η * S + polySourceChildGrowth A p R K) :=
              mul_le_mul_of_nonneg_left hchildNorm hweightUpperNonneg
        _ = (transitionWeightJetFactor F t.band qp.1 a Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (polySourceChildGrowth A p R K)) *
            Real.exp (-(a - 2 * η) * S) := by
              calc
                _ = transitionWeightJetFactor F t.band qp.1 a Bweight
                      (((m : ℝ) + 1) * Real.exp 1) *
                    (Real.exp (-(a - η) * S) *
                      Real.exp (η * S + polySourceChildGrowth A p R K)) := by
                        rw [mul_assoc]
                _ = transitionWeightJetFactor F t.band qp.1 a Bweight
                      (((m : ℝ) + 1) * Real.exp 1) *
                    Real.exp (-(a - η) * S +
                      (η * S + polySourceChildGrowth A p R K)) := by
                        rw [← Real.exp_add]
                _ = transitionWeightJetFactor F t.band qp.1 a Bweight
                      (((m : ℝ) + 1) * Real.exp 1) *
                    Real.exp (polySourceChildGrowth A p R K + -(a - 2 * η) * S) := by
                        congr 2 <;> ring
                _ = transitionWeightJetFactor F t.band qp.1 a Bweight
                      (((m : ℝ) + 1) * Real.exp 1) *
                    (Real.exp (polySourceChildGrowth A p R K) *
                      Real.exp (-(a - 2 * η) * S)) := by
                        rw [Real.exp_add]
                _ = _ := by rw [mul_assoc]
        _ ≤ (transitionWeightJetFactor F t.band qp.1 a Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (polySourceChildGrowth A p R K)) * Real.exp (-M * S) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_right (by linarith) hS))
                (mul_nonneg hfactorNonneg hexpChildNonneg)
    calc
      _ ≤ ((wordSplits word).map fun qp =>
            ‖transitionWeightJet (E_base i) t.sign t.band a qp.1 z *
              (polySourceChildEvaluation A p hsrc (E_base i) t ht hj q α M hq a ha).jet
                qp.2 z‖).sum := norm_list_sum_le_map _ _
      _ ≤ ((wordSplits word).map fun qp =>
            transitionWeightJetFactor F t.band qp.1 a Bweight
                (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (polySourceChildGrowth A p R K) * Real.exp (-M * S)).sum :=
            List.sum_le_sum hterm
      _ = polySourceChildWeightFactor F t.band a Bweight
            (polySourceChildGrowth A p R K) word * Real.exp (-M * S) := by
            rw [polySourceChildWeightFactor, list_sum_map_mul_right_real]

end Hilbert16.PacketCalculus.SourceAlgebra
