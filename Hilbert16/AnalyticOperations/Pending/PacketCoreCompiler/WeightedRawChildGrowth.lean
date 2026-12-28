import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PositiveChildValues
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.Separation.CollarDefects
/-! # Exact owning-exponent decay of differentiated original raw children -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.PacketCalculus.SourceAlgebra
  Hilbert16.ExponentialMonomial

private theorem sum_map_mul_real {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map fun a => f a * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, add_mul]

/-- Every original requested raw child retains its exact owning exponent
in all differentiated weight convolutions, with any fixed positive loss.
The side demand pays the actual next-band growth coefficient.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,288–313. -/
theorem weighted_raw_child_jet_growth_shared_words
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R L : PacketRequest m n k b} {ι : Type}
    {tests : ControlledPacketTests F b R ι} {E : ∀ p, PacketEvaluation C (tests.test p)}
    (B : DifferentiatedPacketBounds tests E) {K : ℝ} (hK : 0 ≤ K)
    (growth : PacketLabelGrowth tests E L K)
    (η : ℝ) (hη : 0 < η)
    (hside : 2 * (K + 1) / (η / 2) ≤ R.minimumSideWeight) :
    ∃ Bw : ℝ, 1 ≤ Bw ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      ∀ p sign (j : Fin m) (hj : j.val + 1 < m) (α : Space j.val) (a : ℝ),
        (sign, PacketLabel.child j α a) ∈ L.labels →
        ∀ word ∈ R.derivatives, word ∈ L.derivatives → ∀ z,
          z ∈ ((tests.test p).geometry.room sign j).fringe →
          (tests.test p).InWindow H z.re →
          ‖weightedRawChildJet (E p) sign j α a word z‖ ≤
            polySourceChildWeightFactor F j a Bw K word * Real.exp
              (-(a - η) * (((tests.test p).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Hg, hHg, hGrowth⟩ := growth
  obtain ⟨Hp, hHp, hphase⟩ := next_phase_growth_at_margin B.toUniformPacketBounds K hK
    (η / 2) (by positivity) hside
  obtain ⟨Bw, hBw, hweight⟩ := transitionWeightJet_family_small_loss B (η / 2) (by positivity)
  let Hw := transitionWeightLossThreshold tests (η / 2)
  let H : RateThreshold m :=
    ⟨B.threshold.comparisons ++ (Hg.comparisons ++ (Hp.comparisons ++ Hw.comparisons))⟩
  refine ⟨Bw, hBw, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · rcases List.mem_append.mp he with he | he
      · exact hHg e he
      · rcases List.mem_append.mp he with he | he
        · exact hHp e he
        · exact transitionWeightLossThreshold_expressions tests (η / 2) e he
  · rintro p sign j hj α a hlabel word hword hwordL z hz ⟨after,hr⟩
    have hb : B.threshold.Ready (tests.test p).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hg : Hg.Ready (tests.test p).path z.re :=
      fun e he => hr e (List.mem_append_right _ (List.mem_append_left _ he))
    have hp : Hp.Ready (tests.test p).path z.re :=
      fun e he => hr e (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ he)))
    have hw : Hw.Ready (tests.test p).path z.re :=
      fun e he => hr e (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ he)))
    let S := (((tests.test p).geometry.determination sign j).scale j z).re
    let factor := fun uv : List (ComplexDerivativeSlot (n + k)) ×
        List (ComplexDerivativeSlot (n + k)) =>
      transitionWeightJetFactor F j uv.1 a Bw (((m : ℝ) + 1) * Real.exp 1) * Real.exp K
    have hterm : ∀ uv ∈ wordSplits word,
        ‖transitionWeightJet (E p) sign j a uv.1 z *
          ((E p).raw sign (PacketLabel.child j α a)).jet uv.2 z‖ ≤
          factor uv * Real.exp (-(a - η) * S) := by
      intro uv huv
      have hsub := wordSplits_sublist word uv huv
      have hw₁ := R.derivatives_sublist word hword uv.1 hsub.1
      have hw₂ := L.derivatives_sublist word hwordL uv.2 hsub.2
      have hwt := hweight p sign j a uv.1 hw₁ z (BandRoom.fringe_subset_belowSide _ hz) hb hw
      have hnext := (fringe_subset_next_belowSide (tests.test p).geometry hj hz).1
      have hraw := hGrowth.raw_growth p sign ⟨j.val + 1, hj⟩ (Fin.snoc α a)
        uv.2 hw₂ z ⟨⟨hnext,after,hg⟩,Or.inl ⟨_,_,rfl,hlabel,hnext⟩⟩
      have hsmall := hphase p sign j hj z hz hb hp
        (((E p).raw sign (PacketLabel.child j α a)).jet uv.2 z) hraw
      have hnorm := Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hsmall
      have hn := transitionWeightJetFactor_nonneg F j uv.1 a Bw
        (((m : ℝ) + 1) * Real.exp 1)
      rw [norm_mul]
      calc
        _ ≤ (transitionWeightJetFactor F j uv.1 a Bw (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (-(a - η / 2) * S)) * Real.exp (η / 2 * S + K) :=
          mul_le_mul hwt hnorm (norm_nonneg _) (mul_nonneg hn (Real.exp_nonneg _))
        _ = factor uv * Real.exp (-(a - η) * S) := by
          rw [mul_assoc, ← Real.exp_add,
            show -(a - η / 2) * S + (η / 2 * S + K) = K + -(a - η) * S by ring,
            Real.exp_add]
          exact (mul_assoc _ _ _).symm
    change ‖((wordSplits word).map _).sum‖ ≤ _
    apply (norm_list_sum_le_map _ _).trans
    calc
      _ ≤ ((wordSplits word).map fun uv => factor uv * Real.exp (-(a - η) * S)).sum :=
        List.sum_le_sum hterm
      _ = _ := sum_map_mul_real (wordSplits word) factor _

/-- The weighted child estimate when every tested derivative is covered
by the fixed growth request. -/
theorem weighted_raw_child_jet_growth
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R L : PacketRequest m n k b} {ι : Type}
    {tests : ControlledPacketTests F b R ι} {E : ∀ p, PacketEvaluation C (tests.test p)}
    (B : DifferentiatedPacketBounds tests E) {K : ℝ} (hK : 0 ≤ K)
    (growth : PacketLabelGrowth tests E L K) (hwords : R.derivatives ⊆ L.derivatives)
    (η : ℝ) (hη : 0 < η)
    (hside : 2 * (K + 1) / (η / 2) ≤ R.minimumSideWeight) :
    ∃ Bw : ℝ, 1 ≤ Bw ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
      ∀ p sign (j : Fin m) (hj : j.val + 1 < m) (α : Space j.val) (a : ℝ),
        (sign, PacketLabel.child j α a) ∈ L.labels →
        ∀ word ∈ R.derivatives, ∀ z,
          z ∈ ((tests.test p).geometry.room sign j).fringe →
          (tests.test p).InWindow H z.re →
          ‖weightedRawChildJet (E p) sign j α a word z‖ ≤
            polySourceChildWeightFactor F j a Bw K word * Real.exp
              (-(a - η) * (((tests.test p).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Bw, large, H, expressions, estimate⟩ :=
    weighted_raw_child_jet_growth_shared_words B hK growth η hη hside
  exact ⟨Bw, large, H, expressions, fun p sign j hj α a label word hw =>
    estimate p sign j hj α a label word hw (hwords hw)⟩

#print axioms weighted_raw_child_jet_growth_shared_words
#print axioms weighted_raw_child_jet_growth

end Hilbert16.AnalyticOperations
