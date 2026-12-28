import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Finite differentiated weighted source-pair bounds -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem polyTerminalCoefficientJet_family_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (_hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (_ha : a ∈ (sourcePrefixTruncation
          (polyRawFamily A.toPacketTuple q).tree t.sign t.band α M).terms)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).domain →
        ‖complexIndependentJet word
          (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
            (castLeaf (PacketLabel.child t.band α a) hlast)).value (ordinaryProjection y))
          ((A_base.test i).input z)‖ ≤ D := by
  classical
  let Rc := polyTransitionClosure A.toPacketTuple p R
  obtain ⟨K, hK, hlargerK, hKdom⟩ :=
    polyOrdinarySourceRoom_recursiveTerminal_compact A.toPacketTuple p Rc
  have hprep : (polyOrdinarySourceRequest A.toPacketTuple p Rc).Refines
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) :=
    (commonSourcePreparation { A.toPacketTuple with evaluationMap := A.evaluationMap }
      (polyOrdinarySourceRequest A.toPacketTuple p Rc)).refines
  have hQK : ∀ w ∈ Q.ordinary.larger, w ∈ K := fun w hw =>
    hlargerK (hprep.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hsrc.2.2.2.2.2.2.2.2.2.2.2.2.1 hw))
  let leaves := polyRecursiveTerminalLeaves A.toPacketTuple p Rc
  have hKdom' : ∀ x ∈ leaves,
      K ⊆ (polyTerminalCoefficient A.toPacketTuple x.1 x.2.1 x.2.2).domain := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    by_cases hlast : t.band.val + 1 = m
    · rw [dite_eq_left hlast] at hx
      obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨a, ha, hEq⟩ := List.mem_map.mp hx
      have hdom := hKdom t ht hlast v.1 v.2.1 v.2.2 hv a
        (Finset.mem_toList.mp ha)
      rw [← hEq]
      exact hdom
    · rw [dite_eq_right hlast] at hx
      simp at hx
  let J : (PacketPolynomial s × Bool × Space m) →
      List (ComplexDerivativeSlot (n + k)) → ℝ := fun x word =>
    if hx : x ∈ leaves then
      max 1 (ordinaryCoefficient_jet_bounded (k := k)
        (polyTerminalCoefficient A.toPacketTuple x.1 x.2.1 x.2.2) hK
        (hKdom' x hx) word).choose
    else 1
  have hJ : ∀ x word, 1 ≤ J x word := by
    intro x word
    dsimp [J]
    split <;> simp
  let terms := leaves.toFinset ×ˢ R.derivatives
  let D : ℝ := 1 + ∑ y ∈ terms, J y.1 y.2
  have hJsum_nonneg : 0 ≤ ∑ y ∈ terms, J y.1 y.2 := by
    apply Finset.sum_nonneg
    intro y hy
    exact le_trans zero_le_one (hJ y.1 y.2)
  have hD : 1 ≤ D := by
    dsimp [D]
    linarith
  have hJleD : ∀ x ∈ leaves, ∀ word ∈ R.derivatives, J x word ≤ D := by
    intro x hx word hw
    have hmemTerms : (x, word) ∈ terms := by
      dsimp [terms]
      exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hx, hw⟩
    have hsingle := Finset.single_le_sum
      (f := fun y => J y.1 y.2)
      (fun y _ => le_trans zero_le_one (hJ y.1 y.2))
      hmemTerms
    change J x word ≤ 1 + ∑ y ∈ terms, J y.1 y.2
    exact hsingle.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
  refine ⟨D, hD, ?_⟩
  intro t ht hlast q α M hq a ha i word hw z hz
  have hmem : (q, t.sign, castLeaf (PacketLabel.child t.band α a) hlast) ∈ leaves := by
    apply List.mem_flatMap.mpr
    refine ⟨t, ?_, ?_⟩
    · simpa [Rc, polyTransitionClosure] using ht
    · rw [dite_eq_left hlast]
      apply List.mem_flatMap.mpr
      refine ⟨(q, α, M), hq, ?_⟩
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
  have hordK : (A_base.test i).ordinary.value z ∈ K :=
    hQK _ ((A_base.test i).room_ordinary_range hz).2
  have hprojK : ordinaryProjection ((A_base.test i).input z) ∈ K := by
    rw [ordinaryProjection_test_input]
    exact hordK
  have hcoef := (ordinaryCoefficient_jet_bounded (k := k)
    (polyTerminalCoefficient A.toPacketTuple q t.sign
      (castLeaf (PacketLabel.child t.band α a) hlast)) hK
    (hKdom' _ hmem) word).choose_spec
    ((A_base.test i).input z) hprojK
  have hcoefJ :
      ‖complexIndependentJet word
        (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
          (castLeaf (PacketLabel.child t.band α a) hlast)).value (ordinaryProjection y))
        ((A_base.test i).input z)‖ ≤
        J (q, t.sign, castLeaf (PacketLabel.child t.band α a) hlast) word := by
    dsimp [J]
    rw [dif_pos hmem]
    exact hcoef.trans (le_max_right _ _)
  exact hcoefJ.trans (hJleD _ hmem word hw)

private theorem list_sum_mul_right_real {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/- Source: 04-calculus.tex:46–49,299–309.
Keep the threshold, B and D from polyTerminalSourcePair_weighted_bound.
Expand the finite weighted-pair jet and apply the triangle inequality
at both list sums. Both nested coefficient words and the weight word
are requested by sublist closure. Apply the pointwise terminal pair
bound, factor out exp(-M*S), and unfold polySourcePairJetFactor.
-/
/-- The complete terminal pair jet, including every derivative allocation,
has the target-budget decay with its actual finite prefactor.
Source: 04-calculus.tex:46–49,299–309. -/
theorem polyTerminalPairJet_bound
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) :
    ∃ (H : RateThreshold m) (B D : ℝ), 1 ≤ B ∧ 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m)
        (f : PacketPolynomial s) (α : Space t.band.val) (Mf : ℝ)
        (_hf : (f, α, Mf) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (_ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band α Mf).terms)
        (g : PacketPolynomial s) (β : Space t.band.val) (Mg : ℝ)
        (_hg : (g, β, Mg) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (c : ℝ) (_hc : c ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
          t.sign t.band β Mg).terms)
        (M : ℝ) (_hgap : M + 1 ≤ a + c) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        B_base.threshold.Ready (A_base.test i).path z.re →
        H.Ready (A_base.test i).path z.re →
        ‖polySourceWeightedPairJet (E_base i) t.sign t.band (a + c)
            (fun u => complexIndependentJet u
              (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign
                (castLeaf (PacketLabel.child t.band α a) hlast)).value
                (ordinaryProjection y)) ((A_base.test i).input z))
            (fun v => complexIndependentJet v
              (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign
                (castLeaf (PacketLabel.child t.band β c) hlast)).value
                (ordinaryProjection y)) ((A_base.test i).input z)) word z‖ ≤
          polySourcePairJetFactor F t.band (a + c) B (D ^ 2) word *
            Real.exp (-M *
              (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨D, hD, hcoef⟩ :=
    polyTerminalCoefficientJet_family_bound A p hsrc A_base
  let η : ℝ := 1 / 2
  have hη : 0 < η := by norm_num [η]
  obtain ⟨B, hB, hweight⟩ :=
    transitionWeightJet_family_small_loss B_base η hη
  let H := transitionWeightLossThreshold A_base η
  have hH : ∀ e ∈ H.comparisons,
      ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1 := by
    intro e he
    exact transitionWeightLossThreshold_expressions A_base η e he
  refine ⟨H, B, D, hB, hD, hH, ?_⟩
  intro t ht hlast f α Mf hf a ha g β Mg hg c hc M hgap i word hw z hz hb hready
  simp only [polySourceWeightedPairJet]
  let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
  let decay := Real.exp (-M * S)
  let factor := fun (uv : List (ComplexDerivativeSlot (n + k)) ×
      List (ComplexDerivativeSlot (n + k)))
      (_vw : List (ComplexDerivativeSlot (n + k)) ×
        List (ComplexDerivativeSlot (n + k))) =>
    transitionWeightJetFactor F t.band uv.1 (a + c) B (((m : ℝ) + 1) * Real.exp 1) * D ^ 2
  have hderivatives : R.derivatives ⊆ Q.derivatives :=
    (((polyOrdinaryEvaluationMap
      { A.toPacketTuple with evaluationMap := A.evaluationMap } p).refines R).2.2.1).trans
      hsrc.2.2.1
  have hinner : ∀ uv ∈ wordSplits word,
      ‖((wordSplits uv.2).map fun vw =>
        transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z *
          (complexIndependentJet vw.1
              (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign
                (castLeaf (PacketLabel.child t.band α a) hlast)).value
                (ordinaryProjection y)) ((A_base.test i).input z) *
            complexIndependentJet vw.2
              (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign
                (castLeaf (PacketLabel.child t.band β c) hlast)).value
                (ordinaryProjection y)) ((A_base.test i).input z))).sum‖ ≤
        ((wordSplits uv.2).map fun vw => factor uv vw * decay).sum := by
    intro uv huv
    calc
      _ ≤ ((wordSplits uv.2).map fun vw =>
          ‖transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z *
            (complexIndependentJet vw.1
                (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z) *
              complexIndependentJet vw.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign
                  (castLeaf (PacketLabel.child t.band β c) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z))‖).sum :=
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
              ‖transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z‖ ≤
                transitionWeightJetFactor F t.band uv.1 (a + c) B
                  (((m : ℝ) + 1) * Real.exp 1) *
                Real.exp (-((a + c) - η) * S) := by
            simpa only [S] using hweight i t.sign t.band (a + c) uv.1
              (hderivatives hu) z (BandRoom.fringe_subset_belowSide _ hz) hb hready
          have hleft := hcoef t ht hlast f α Mf hf a ha i vw.1 hv z hz.1
          have hright := hcoef t ht hlast g β Mg hg c hc i vw.2 hw' z hz.1
          let leftJet := complexIndependentJet vw.1
            (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign
              (castLeaf (PacketLabel.child t.band α a) hlast)).value
              (ordinaryProjection y)) ((A_base.test i).input z)
          let rightJet := complexIndependentJet vw.2
            (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign
              (castLeaf (PacketLabel.child t.band β c) hlast)).value
              (ordinaryProjection y)) ((A_base.test i).input z)
          have hD0 : 0 ≤ D := le_trans zero_le_one hD
          have hprod : ‖leftJet * rightJet‖ ≤ D ^ 2 := by
            rw [norm_mul]
            calc
              _ ≤ D * D := mul_le_mul hleft hright (norm_nonneg _) hD0
              _ = D ^ 2 := by ring
          have hscale : 0 ≤ S :=
            ((A_base.test i).geometry.scale_re_positive le_rfl hz.1).le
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
            ‖transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z *
                (leftJet * rightJet)‖
                ≤ (W * Real.exp (-((a + c) - η) * S)) * D ^ 2 := by
                  calc
                    _ = ‖transitionWeightJet (E_base i) t.sign t.band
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
          transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z *
            (complexIndependentJet vw.1
                (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z) *
              complexIndependentJet vw.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign
                  (castLeaf (PacketLabel.child t.band β c) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z))).sum).sum‖ ≤
      ((wordSplits word).map fun uv =>
        ‖((wordSplits uv.2).map fun vw =>
          transitionWeightJet (E_base i) t.sign t.band (a + c) uv.1 z *
            (complexIndependentJet vw.1
                (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z) *
              complexIndependentJet vw.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign
                  (castLeaf (PacketLabel.child t.band β c) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z))).sum‖).sum :=
        norm_list_sum_le_map _ _
    _ ≤ ((wordSplits word).map fun uv =>
        ((wordSplits uv.2).map fun vw => factor uv vw * decay).sum).sum :=
      List.sum_le_sum hinner
    _ = polySourcePairJetFactor F t.band (a + c) B (D ^ 2) word * decay := by
      simp_rw [list_sum_mul_right_real]
      simp [polySourcePairJetFactor, factor, decay]

end Hilbert16.PacketCalculus.SourceAlgebra
