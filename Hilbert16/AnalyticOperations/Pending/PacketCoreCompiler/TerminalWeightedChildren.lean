import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalChildValues
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalGhostChildren
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalInputJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedRawChildTuple
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.Retest.FormalArray
/-! # Differentiated terminal children with their full owning exponent -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceAlgebra
  Hilbert16.ExponentialMonomial Set Metric

private theorem sum_map_mul_real {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map fun a => f a * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, add_mul]

/-- A bounded original child jet and a small-loss weight estimate control
the complete Leibniz convolution with its exact owning exponent. -/
theorem weightedRawChildJet_norm_le_of_jet_bounds
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (α : Space j.val)
    (a Bw D η : ℝ) (hD : 0 < D) (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ)
    (hweight : ∀ w, w.Sublist word →
      ‖transitionWeightJet E sign j a w z‖ ≤
        transitionWeightJetFactor F j w a Bw (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (-(a - η) * ((T.geometry.determination sign j).scale j z).re))
    (hchild : ∀ w, w.Sublist word →
      ‖(E.raw sign (PacketLabel.child j α a)).jet w z‖ ≤ D) :
    ‖weightedRawChildJet E sign j α a word z‖ ≤
      polySourceChildWeightFactor F j a Bw (Real.log D) word *
        Real.exp (-(a - η) * ((T.geometry.determination sign j).scale j z).re) := by
  let S := ((T.geometry.determination sign j).scale j z).re
  let factor := fun uv : List (ComplexDerivativeSlot (n + k)) ×
      List (ComplexDerivativeSlot (n + k)) =>
    transitionWeightJetFactor F j uv.1 a Bw (((m : ℝ) + 1) * Real.exp 1) *
      Real.exp (Real.log D)
  have hterm : ∀ uv ∈ wordSplits word,
      ‖transitionWeightJet E sign j a uv.1 z *
        (E.raw sign (PacketLabel.child j α a)).jet uv.2 z‖ ≤
      factor uv * Real.exp (-(a - η) * S) := by
    intro uv huv
    have hsub := wordSplits_sublist word uv huv
    rw [norm_mul]
    calc
      _ ≤ (transitionWeightJetFactor F j uv.1 a Bw (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (-(a - η) * S)) * D :=
        mul_le_mul (hweight uv.1 hsub.1) (hchild uv.2 hsub.2) (norm_nonneg _)
          (mul_nonneg (transitionWeightJetFactor_nonneg F j uv.1 a Bw _) (Real.exp_nonneg _))
      _ = _ := by dsimp [factor]; rw [Real.exp_log hD]; ring
  change ‖((wordSplits word).map _).sum‖ ≤ _
  apply (norm_list_sum_le_map _ _).trans
  calc
    _ ≤ ((wordSplits word).map fun uv => factor uv * Real.exp (-(a - η) * S)).sum :=
      List.sum_le_sum hterm
    _ = _ := sum_map_mul_real (wordSplits word) factor _

/-- A finite ordinary ball and the finite derivative order are chosen
before the controlled family. All original terminal children then share
one prefactor and threshold, with any fixed positive exponent loss.
Only their actual evaluation coverage and ordinary restriction are used. -/
theorem exists_terminal_weighted_child_jet_bounds
    {Tag : Type} {d n k s : ℕ} {F : FlagSignature (d + 1) k} {b : Space n}
    {C : PacketCore Tag F n b} (A : PacketTuple C s) (sign : Bool) (α : Space d)
    (children : Fin s → Finset ℝ) (r : ℕ) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ {R : PacketRequest (d + 1) n k b} {ι : Type}
        (tests : ControlledPacketTests F b R ι)
        (E : ∀ i p, PacketEvaluation (A.core i) (tests.test p))
        (bounds : ∀ i, DifferentiatedPacketBounds tests (E i)),
        jetWords (n + k) r ⊆ R.derivatives → ∀ η : ℝ, 0 < η →
        ∃ M : ℝ, 1 ≤ M ∧ (∀ i, ((children i).card : ℝ) ≤ M) ∧
          ∃ H : RateThreshold (d + 1),
            (∀ e ∈ H.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
            ∀ i p a, a ∈ children i → ∀ word : List (ComplexDerivativeSlot (n + k)),
              word.length ≤ r → ∀ z,
              z ∈ ((tests.test p).geometry.room sign (Fin.last d)).belowSide →
              z ∈ (E i p).domain sign (PacketLabel.child (Fin.last d) α a) →
              (tests.test p).ordinary.value z ∈ closedBall (fun j => (b j : ℂ)) radius →
              H.Ready (tests.test p).path z.re →
              ‖weightedRawChildJet (E i p) sign (Fin.last d) α a word z‖ ≤
                M * Real.exp (-(a - η) *
                  (((tests.test p).geometry.determination sign (Fin.last d)).scale
                    (Fin.last d) z).re) := by
  classical
  obtain ⟨radius, D, hradius, hD, hdom, hcoeff⟩ := exists_finite_terminal_jet_bounds
    A.core (lastChildLeaves sign α children) (jetWords (n + k) r)
  refine ⟨radius, hradius, ?_⟩
  intro R ι tests E bounds hwords η hη
  choose Bw hBw hweight using fun i => transitionWeightJet_family_small_loss (bounds i) η hη
  obtain ⟨M, hM, hfinite⟩ := exists_weighted_child_finite_envelope F (Fin.last d)
    children (jetWords (n + k) r) Bw (fun _ => Real.log D)
  let H : RateThreshold (d + 1) :=
    ⟨((List.finRange s).flatMap fun i => (bounds i).threshold.comparisons) ++
      (transitionWeightLossThreshold tests η).comparisons⟩
  refine ⟨M, hM, fun i => (hfinite i).1, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
      exact (bounds i).threshold_expressions e hi
    · exact transitionWeightLossThreshold_expressions tests η e he
  · intro i p a ha word hw z hz hcoverage ho hr
    have hb : (bounds i).threshold.Ready (tests.test p).path z.re := fun e he =>
      hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, by simp, he⟩))
    have hloss : (transitionWeightLossThreshold tests η).Ready (tests.test p).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    have hraw : ∀ w, w.Sublist word →
        ‖((E i p).raw sign (PacketLabel.child (Fin.last d) α a)).jet w z‖ ≤ D := by
      intro w hsub
      have hl := mem_lastChildLeaves sign α children i ha
      change ‖((E i p).raw sign (PacketLabel.leaf (d + 1) (Fin.snoc α a))).jet w z‖ ≤ D
      rw [terminal_evaluation_jet_eq (E i p) sign (Fin.snoc α a) hcoverage
        (hdom i _ _ hl ho) w]
      apply hcoeff i _ _ hl w (mem_jetWords.mpr (hsub.length_le.trans hw))
      have hproj : ordinaryProjection ((tests.test p).input z) =
          (tests.test p).ordinary.value z := by
        funext q
        simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
      rwa [hproj]
    have hbound := weightedRawChildJet_norm_le_of_jet_bounds (E i p) sign (Fin.last d)
      α a (Bw i) D η hD word z
      (fun w hsub => hweight i p sign (Fin.last d) a w
        (hwords (mem_jetWords.mpr (hsub.length_le.trans hw))) z hz hb hloss) hraw
    exact hbound.trans (mul_le_mul_of_nonneg_right
      ((hfinite i).2 a ha word (mem_jetWords.mpr hw)) (Real.exp_nonneg _))

end Hilbert16.AnalyticOperations
