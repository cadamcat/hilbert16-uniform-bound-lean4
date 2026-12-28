import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveChildren
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Weighting a deleted child with normalized jets

A deleted child whose jets along all subwords of a word are at most `exp (-κ Re Z_j)` on the owning fringe gives, after
multiplication by the weight `W_j ^ a`, a weighted child jet at most the polynomial weight factor times
`exp (-(a + κ - η) Re Z_j)`, at the forward targets of one common far threshold of the response. The weight factor is
independent of the member and the point. Source: `04-calculus.tex:301–309,513–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

private theorem norm_list_sum_le' {α : Type} (l : List α) (f : α → ℂ) :
    ‖(l.map f).sum‖ ≤ (l.map fun x => ‖f x‖).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem list_sum_le' {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_mul' {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- On a response, a deleted child with normalized jets `exp (-κ Re Z_j)` along the subwords of a requested word has
its weighted child jet at most the weight factor times `exp (-(a + κ - η) Re Z_j)` on the owning fringe at the forward
targets of one common far threshold. Source: `04-calculus.tex:301–309,513–534`. -/
theorem normalizedChild_bound (O : FlagPacketResponse A seed)
    (forward : ∃ H : RateThreshold m, CommonFar A H ∧ ResponseAtTargets O H)
    {asked : PacketRequest m n k b} (wordsR : ∀ word ∈ asked.derivatives, word ∈ R.derivatives)
    {η : ℝ} (hη : 0 < η) :
    ∃ (B : ℝ) (H : RateThreshold m), 1 ≤ B ∧ CommonFar A H ∧
      ∀ i (t : TransitionRequest m) (a κ : ℝ), ∀ word ∈ asked.derivatives, ∀ z,
        z ∈ ((O.family.test i).geometry.room t.sign t.band).fringe → ForwardTarget A H i z →
        (∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist word →
          ‖((O.evaluation i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z‖ ≤
            Real.exp (-κ * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re)) →
        ‖transitionChildJet (O.evaluation i) t a word z‖ ≤
          childWeightFactor F t.band word a B *
            Real.exp (-(a + κ - η) * (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨G, cG, readyG⟩ := forward
  obtain ⟨H₀, c₀, ready, _⟩ := exists_response_window O cG readyG
  obtain ⟨B, hB, weight⟩ := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJet_family_small_loss O.bounds η hη
  let Hw := Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightLossThreshold O.family η
  have cw : CommonFar A Hw := Hilbert16.ExponentialMonomial.transitionWeightLossThreshold_commonFar O.family η
  let far : RateThreshold m := ⟨H₀.comparisons ++ Hw.comparisons⟩
  refine ⟨B, far, hB, c₀.append cw, ?_⟩
  intro i t a κ word hword z fringe target childSmall
  have t₀ : ForwardTarget A H₀ i z := target.left
  have tw : ForwardTarget A Hw i z := target.right
  have bready : O.bounds.threshold.Ready (O.family.test i).path z.re := (ready i z t₀).2
  have wready : Hw.Ready (O.family.test i).path z.re := (O.ready_iff i Hw z.re).mpr tw.2.2
  have room : z ∈ ((O.family.test i).geometry.room t.sign t.band).domain := fringe.1
  have below : z ∈ ((O.family.test i).geometry.room t.sign t.band).belowSide :=
    ((O.family.test i).geometry.room t.sign t.band).fringe_subset_belowSide fringe
  set S := (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re with hS
  let D : ℝ := ((m : ℝ) + 1) * Real.exp 1
  rw [← explicitChildJet_eq (O.evaluation i) t a word room]
  unfold explicitChildJet
  have term : ∀ qp ∈ wordSplits word,
      ‖Hilbert16.ExponentialMonomial.transitionWeightJet (O.evaluation i) t.sign t.band a qp.1 z *
        ((O.evaluation i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤
      Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a B D *
        Real.exp (-(a + κ - η) * S) := by
    intro qp hqp
    have hsub := Hilbert16.PacketCalculus.wordSplits_sublist word qp hqp
    have w₁ : qp.1 ∈ asked.derivatives := asked.derivatives_sublist word hword qp.1 hsub.1
    have hw := weight i t.sign t.band a qp.1 (wordsR _ w₁) z below bready wready
    have hc := childSmall qp.2 hsub.2
    rw [norm_mul]
    calc _ ≤ (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a B D *
            Real.exp (-(a - η) * S)) * Real.exp (-κ * S) :=
          mul_le_mul hw hc (norm_nonneg _)
            (mul_nonneg (Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor_nonneg _ _ _ _ _ _)
              (Real.exp_nonneg _))
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  calc _ ≤ ((wordSplits word).map fun qp =>
          ‖Hilbert16.ExponentialMonomial.transitionWeightJet (O.evaluation i) t.sign t.band a qp.1 z *
            ((O.evaluation i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖).sum :=
        norm_list_sum_le' _ _
    _ ≤ ((wordSplits word).map fun qp =>
          Hilbert16.PacketCalculus.SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a B D *
            Real.exp (-(a + κ - η) * S)).sum :=
        list_sum_le' _ _ _ term
    _ = childWeightFactor F t.band word a B * Real.exp (-(a + κ - η) * S) := by
        rw [list_sum_mul']
        rfl

#print axioms normalizedChild_bound

end Hilbert16.CleanRoom
