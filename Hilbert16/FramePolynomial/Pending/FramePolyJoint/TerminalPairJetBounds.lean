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
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalChildren
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Finite jet bounds for actual terminal source pairs

Source: 04-calculus.tex:46–49,280–309; 03-separation.tex:142–155.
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

private theorem list_sum_mul_right_real {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

include hsrc in
/-- All allocations of actual terminal coefficient pairs have target-budget decay. -/
theorem frameTerminalPairJet_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context) :
    ∃ (H : RateThreshold m) (B D : ℝ), 1 ≤ B ∧ 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      CommonFar T H ∧
      ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m)
        (f : PacketPolynomial s) (α : Space t.band.val) (Mf : ℝ)
        (_hf : (f, α, Mf) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (_ha : a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree
          t.sign t.band α Mf).terms)
        (g : PacketPolynomial s) (β : Space t.band.val) (Mg : ℝ)
        (_hg : (g, β, Mg) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget)
        (c : ℝ) (_hc : c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree
          t.sign t.band β Mg).terms)
        (M : ℝ) (_hgap : M + 1 ≤ a + c) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        Bctx.threshold.Ready (T.test i).path z.re →
        H.Ready (T.test i).path z.re →
        ‖polySourceWeightedPairJet (context i) t.sign t.band (a + c)
            (fun u => complexIndependentJet u
              (fun y => (polyTerminalCoefficient A f t.sign
                (castLeaf (PacketLabel.child t.band α a) hlast)).value
                (ordinaryProjection y)) ((T.test i).input z))
            (fun v => complexIndependentJet v
              (fun y => (polyTerminalCoefficient A g t.sign
                (castLeaf (PacketLabel.child t.band β c) hlast)).value
                (ordinaryProjection y)) ((T.test i).input z)) word z‖ ≤
          polySourcePairJetFactor F t.band (a + c) B (D ^ 2) word *
            Real.exp (-M *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨D, hD, hcoef⟩ :=
    frameRecursiveTerminalCoefficients_bounded A p R X O hsrc hXO T
  let η : ℝ := 1 / 2
  have hη : 0 < η := by norm_num [η]
  obtain ⟨B, hB, hweight⟩ :=
    transitionWeightJet_family_small_loss Bctx η hη
  let H := transitionWeightLossThreshold (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) η
  have hH : ∀ e ∈ H.comparisons,
      ∃ u ∈ T.threshold.comparisons, e.1 = u.1 := by
    intro e he
    exact transitionWeightLossThreshold_expressions (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) η e he
  refine ⟨H, B, D, hB, hD, hH,
    transitionWeightLossThreshold_commonFar (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) η, ?_⟩
  intro t ht hlast f α Mf hf a ha g β Mg hg c hc M hgap i word hw z hz hb hready
  simp only [polySourceWeightedPairJet]
  let S := (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
  let decay := Real.exp (-M * S)
  let factor := fun (uv : List (ComplexDerivativeSlot (n + k)) ×
      List (ComplexDerivativeSlot (n + k)))
      (_vw : List (ComplexDerivativeSlot (n + k)) ×
        List (ComplexDerivativeSlot (n + k))) =>
    transitionWeightJetFactor F t.band uv.1 (a + c) B (((m : ℝ) + 1) * Real.exp 1) * D ^ 2
  have hRX : R.Refines X :=
    ((polyTransitionClosure_refines A p R).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  have hderivatives : R.derivatives ⊆ (X.frameOverlay O).derivatives := hRX.2.2.1
  have hinner : ∀ uv ∈ wordSplits word,
      ‖((wordSplits uv.2).map fun vw =>
        transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z *
          (complexIndependentJet vw.1
              (fun y => (polyTerminalCoefficient A f t.sign
                (castLeaf (PacketLabel.child t.band α a) hlast)).value
                (ordinaryProjection y)) ((T.test i).input z) *
            complexIndependentJet vw.2
              (fun y => (polyTerminalCoefficient A g t.sign
                (castLeaf (PacketLabel.child t.band β c) hlast)).value
                (ordinaryProjection y)) ((T.test i).input z))).sum‖ ≤
        ((wordSplits uv.2).map fun vw => factor uv vw * decay).sum := by
    intro uv huv
    calc
      _ ≤ ((wordSplits uv.2).map fun vw =>
          ‖transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z *
            (complexIndependentJet vw.1
                (fun y => (polyTerminalCoefficient A f t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((T.test i).input z) *
              complexIndependentJet vw.2
                (fun y => (polyTerminalCoefficient A g t.sign
                  (castLeaf (PacketLabel.child t.band β c) hlast)).value
                  (ordinaryProjection y)) ((T.test i).input z))‖).sum :=
        norm_list_sum_le_map _ _
      _ ≤ ((wordSplits uv.2).map fun vw => factor uv vw * decay).sum :=
        List.sum_le_sum (by
          intro vw hvw
          have hsplit := wordSplits_sublist word uv huv
          have hsplit' := wordSplits_sublist uv.2 vw hvw
          have hu : uv.1 ∈ R.derivatives := R.derivatives_sublist word hw uv.1 hsplit.1
          have hv : vw.1 ∈ R.derivatives :=
            R.derivatives_sublist word hw vw.1 (hsplit'.1.trans hsplit.2)
          have hw' : vw.2 ∈ R.derivatives :=
            R.derivatives_sublist word hw vw.2 (hsplit'.2.trans hsplit.2)
          have hweight' :
              ‖transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z‖ ≤
                transitionWeightJetFactor F t.band uv.1 (a + c) B
                  (((m : ℝ) + 1) * Real.exp 1) *
                Real.exp (-((a + c) - η) * S) := by
            have hwt := hweight i t.sign t.band (a + c) uv.1
              (hderivatives hu) z (BandRoom.fringe_subset_belowSide _ (by
                change z ∈ (((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).geometry.room t.sign t.band).fringe
                rw [(T.test i).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl]
                exact hz)) hb hready
            change ‖transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z‖ ≤
              transitionWeightJetFactor F t.band uv.1 (a + c) B
                (((m : ℝ) + 1) * Real.exp 1) *
                Real.exp (-((a + c) - η) * S) at hwt
            exact hwt
          have hleft := hcoef t ht hlast f α Mf hf a ha i vw.1 hv z hz.1
          have hright := hcoef t ht hlast g β Mg hg c hc i vw.2 hw' z hz.1
          let leftJet := complexIndependentJet vw.1
            (fun y => (polyTerminalCoefficient A f t.sign
              (castLeaf (PacketLabel.child t.band α a) hlast)).value
              (ordinaryProjection y)) ((T.test i).input z)
          let rightJet := complexIndependentJet vw.2
            (fun y => (polyTerminalCoefficient A g t.sign
              (castLeaf (PacketLabel.child t.band β c) hlast)).value
              (ordinaryProjection y)) ((T.test i).input z)
          have hD0 : 0 ≤ D := le_trans zero_le_one hD
          have hprod : ‖leftJet * rightJet‖ ≤ D ^ 2 := by
            rw [norm_mul]
            calc
              _ ≤ D * D := mul_le_mul hleft hright (norm_nonneg _) hD0
              _ = D ^ 2 := by ring
          have hscale : 0 ≤ S :=
            ((T.test i).geometry.scale_re_positive le_rfl hz.1).le
          have hrateCoeff : -((a + c) - η) ≤ -M := by
            dsimp [η]
            linarith
          have hrate := mul_le_mul_of_nonneg_right hrateCoeff hscale
          let W := transitionWeightJetFactor F t.band uv.1 (a + c) B
            (((m : ℝ) + 1) * Real.exp 1)
          have hW : 0 ≤ W :=
            transitionWeightJetFactor_nonneg F t.band uv.1 (a + c) B
              (((m : ℝ) + 1) * Real.exp 1)
          have hweight_nonneg : 0 ≤ W * Real.exp (-((a + c) - η) * S) :=
            mul_nonneg hW (Real.exp_nonneg _)
          calc
            ‖transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z *
                (leftJet * rightJet)‖
                ≤ (W * Real.exp (-((a + c) - η) * S)) * D ^ 2 := by
                  calc
                    _ = ‖transitionWeightJet (context i) t.sign t.band
                        (a + c) uv.1 z‖ * ‖leftJet * rightJet‖ := norm_mul _ _
                    _ ≤ (W * Real.exp (-((a + c) - η) * S)) * D ^ 2 :=
                      mul_le_mul hweight' hprod (norm_nonneg _) hweight_nonneg
            _ ≤ (W * Real.exp (-M * S)) * D ^ 2 := by
                  apply mul_le_mul_of_nonneg_right _ (sq_nonneg D)
                  exact mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr hrate) hW
            _ = factor uv vw * decay := by
                  simp only [factor, decay, W]
                  ring)
  calc
    ‖((wordSplits word).map fun uv =>
        ((wordSplits uv.2).map fun vw =>
          transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z *
            (complexIndependentJet vw.1
                (fun y => (polyTerminalCoefficient A f t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((T.test i).input z) *
              complexIndependentJet vw.2
                (fun y => (polyTerminalCoefficient A g t.sign
                  (castLeaf (PacketLabel.child t.band β c) hlast)).value
                  (ordinaryProjection y)) ((T.test i).input z))).sum).sum‖ ≤
      ((wordSplits word).map fun uv =>
        ‖((wordSplits uv.2).map fun vw =>
          transitionWeightJet (context i) t.sign t.band (a + c) uv.1 z *
            (complexIndependentJet vw.1
                (fun y => (polyTerminalCoefficient A f t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((T.test i).input z) *
              complexIndependentJet vw.2
                (fun y => (polyTerminalCoefficient A g t.sign
                  (castLeaf (PacketLabel.child t.band β c) hlast)).value
                  (ordinaryProjection y)) ((T.test i).input z))).sum‖).sum :=
        norm_list_sum_le_map _ _
    _ ≤ ((wordSplits word).map fun uv =>
        ((wordSplits uv.2).map fun vw => factor uv vw * decay).sum).sum :=
      List.sum_le_sum hinner
    _ = polySourcePairJetFactor F t.band (a + c) B (D ^ 2) word * decay := by
      simp_rw [list_sum_mul_right_real]
      simp [polySourcePairJetFactor, factor, decay]


end Hilbert16.FramePolynomial
