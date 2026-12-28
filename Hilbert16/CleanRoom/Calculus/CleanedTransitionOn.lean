import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Cleanup on a set of selected points

The loss of a deleted child is estimated at the very point where
the remainder is read. It suffices to control the jets in a family
of words closed under sublists.
Source: `03-separation.tex:91–147`, `04-calculus.tex:407–432,494–537,839–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Cleanup

variable {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

private theorem norm_list_sum_le {α : Type} (l : List α) (f : α → ℂ) :
    ‖(l.map f).sum‖ ≤ (l.map fun x => ‖f x‖).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem list_sum_le {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_mul {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem cleanedTransitionOn_of_childDecay {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {c₀ K₀ θ κ : ℝ} {H₀ : RateThreshold m} (hc₀ : 0 ≤ c₀) (hK₀ : 0 ≤ K₀)
    (H₀_expressions : ∀ e ∈ H₀.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (point : ι → ℂ → Prop) (read : List (ComplexDerivativeSlot (n + k)) → Prop)
    (down : ∀ w u, read w → u.Sublist w → read u)
    (decay : ∀ i, ∀ z ∈ (A.test i).admittedRegion H₀ t.sign t.band .fringe,
      point i z → ∀ a ∈ (B.transition t ht).truncation.terms, a < 0 →
      ∀ u ∈ R.derivatives, read u → ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z‖ ≤
        K₀ * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re))
    (hκ : ∀ a ∈ (B.transition t ht).truncation.terms, a < 0 → t.budget + 1 - a ≤ κ)
    (angles : ∀ i, (A.test i).geometry.epsilon t.band ≤ θ) (hθ : 2 * θ * κ ≤ c₀) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe, point i z →
        ∀ word ∈ R.derivatives, read word →
          ‖transitionRemainderJet (E i) t ((B.transition t ht).truncation.terms.filter (0 ≤ ·)) word z‖ ≤
            K * Real.exp (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set U := B.transition t ht with hU
  set T := U.truncation.terms with hT
  obtain ⟨Bw, _, weight⟩ := SourceAlgebra.transitionWeightJet_family_small_loss B 1 one_pos
  obtain ⟨Hs, Hs_expr, scale⟩ := exists_far_fringe_scale_re_le A
  let Hw := SourceAlgebra.transitionWeightLossThreshold A 1
  let K : ℝ := B.constant + K₀ * ∑ word ∈ R.derivatives, ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ (Hw.comparisons ++ (Hs.comparisons ++ H₀.comparisons))⟩
  have hsum0 : 0 ≤ ∑ word ∈ R.derivatives, ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => deletedWeightFactor_nonneg _ _ _ _ _
  refine ⟨K, H, add_nonneg B.constant_positive.le (mul_nonneg hK₀ hsum0), ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact B.threshold_expressions e h1
    rcases List.mem_append.mp h2 with h2 | h3
    · exact SourceAlgebra.transitionWeightLossThreshold_expressions A 1 e h2
    rcases List.mem_append.mp h3 with h3 | h4
    · exact Hs_expr e h3
    · exact H₀_expressions e h4
  intro i z hz here word hword selected
  obtain ⟨fringe, back, ready⟩ := hz
  have rB : B.threshold.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
  have rW : Hw.Ready (A.test i).path z.re := fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have rS : Hs.Ready (A.test i).path z.re := fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
  have r0 : H₀.Ready (A.test i).path z.re := fun e he =>
    ready e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
  have fringe' : z ∈ ((A.test i).geometry.room t.sign t.band).fringe := fringe
  have below : z ∈ ((A.test i).geometry.room t.sign t.band).belowSide :=
    ((A.test i).geometry.room t.sign t.band).fringe_subset_belowSide fringe'
  set S := (((A.test i).geometry.determination t.sign t.band).scale t.band z).re with hS
  set V := (A.test i).path.joinCost t.band z.re with hV
  have hS0 : 0 ≤ S := (scale_re_pos_belowSide (A.test i).geometry below.1 below.2).le
  have hV0 : 0 ≤ V := by
    have hst : ((A.test i).geometry.room t.sign t.band).start < z.re := fringe'.1.1
    have hrate := (A.test i).geometry.rates_positive t.sign t.band z.re hst
    simp only [hV, FreePath.joinCost, FreePath.scale]
    exact (div_pos (Real.exp_pos _) hrate).le
  have hSV : S ≤ 2 * θ * V := by
    have h := scale i t.sign t.band z fringe' back rS
    have he := angles i
    nlinarith
  have raw := SourceAlgebra.uniformTransition_remainder_estimate U i word hword fringe' ⟨back, rB⟩
  have each : ∀ a ∈ T.filter (· < 0),
      ‖((wordSplits word).map fun qp =>
          transitionWeightJet (E i) t.sign t.band a qp.1 z *
            ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z).sum‖ ≤
        deletedWeightFactor F t.band word a Bw * K₀ * Real.exp (-t.budget * S) := by
    intro a ha
    obtain ⟨haT, hneg⟩ := Finset.mem_filter.mp ha
    have hexp : Real.exp (-(a - 1) * S) * Real.exp (-c₀ * V) ≤ Real.exp (-t.budget * S) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk := hκ a haT hneg
      rcases le_or_gt (t.budget + 1 - a) 0 with hle | hgt
      · nlinarith [mul_nonneg hc₀ hV0]
      · have hκ0 : 0 ≤ κ := hgt.le.trans hk
        have h1 : (t.budget + 1 - a) * S ≤ κ * S := mul_le_mul_of_nonneg_right hk hS0
        have h2 : κ * S ≤ κ * (2 * θ * V) := mul_le_mul_of_nonneg_left hSV hκ0
        have h3 : κ * (2 * θ * V) ≤ c₀ * V := by nlinarith
        nlinarith
    have term : ∀ qp ∈ wordSplits word,
        ‖transitionWeightJet (E i) t.sign t.band a qp.1 z *
          ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖ ≤
        SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) *
          (K₀ * Real.exp (-t.budget * S)) := by
      intro qp hqp
      have hsub := wordSplits_sublist word qp hqp
      have w₁ : qp.1 ∈ R.derivatives := R.derivatives_sublist word hword qp.1 hsub.1
      have w₂ : qp.2 ∈ R.derivatives := R.derivatives_sublist word hword qp.2 hsub.2
      have hw := weight i t.sign t.band a qp.1 w₁ z below rB rW
      have hc := decay i z ⟨fringe, back, r0⟩ here a haT hneg qp.2 w₂ (down word qp.2 selected hsub.2)
      have hf := SourceAlgebra.transitionWeightJetFactor_nonneg F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1)
      rw [norm_mul]
      calc _ ≤ (SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(a - 1) * S)) * (K₀ * Real.exp (-c₀ * V)) :=
            mul_le_mul hw hc (norm_nonneg _) (mul_nonneg hf (Real.exp_nonneg _))
        _ = SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) * K₀ *
              (Real.exp (-(a - 1) * S) * Real.exp (-c₀ * V)) := by ring
        _ ≤ SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) * K₀ *
              Real.exp (-t.budget * S) :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg hf hK₀)
        _ = _ := by ring
    calc _ ≤ ((wordSplits word).map fun qp =>
            ‖transitionWeightJet (E i) t.sign t.band a qp.1 z *
              ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z‖).sum :=
          norm_list_sum_le _ _
      _ ≤ ((wordSplits word).map fun qp =>
            SourceAlgebra.transitionWeightJetFactor F t.band qp.1 a Bw (((m : ℝ) + 1) * Real.exp 1) *
              (K₀ * Real.exp (-t.budget * S))).sum :=
          list_sum_le _ _ _ term
      _ = deletedWeightFactor F t.band word a Bw * K₀ * Real.exp (-t.budget * S) := by
          rw [list_sum_mul, mul_assoc]
          rfl
  have hwordSum : ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw ≤
      ∑ word ∈ R.derivatives, ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw :=
    Finset.single_le_sum (f := fun word => ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw)
      (fun _ _ => Finset.sum_nonneg fun _ _ => deletedWeightFactor_nonneg _ _ _ _ _) hword
  rw [transitionRemainderJet_filter_nonneg]
  calc _ ≤ ‖transitionRemainderJet (E i) t T word z‖ +
          ‖∑ a ∈ T.filter (· < 0),
            ((wordSplits word).map fun qp =>
              transitionWeightJet (E i) t.sign t.band a qp.1 z *
                ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z).sum‖ :=
        norm_add_le _ _
    _ ≤ B.constant * Real.exp (-t.budget * S) +
          ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw * K₀ * Real.exp (-t.budget * S) :=
        add_le_add raw ((norm_sum_le _ _).trans (Finset.sum_le_sum each))
    _ = (B.constant + K₀ * ∑ a ∈ T.filter (· < 0), deletedWeightFactor F t.band word a Bw) *
          Real.exp (-t.budget * S) := by
        rw [add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ K * Real.exp (-t.budget * S) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hwordSum hK₀)

#print axioms cleanedTransitionOn_of_childDecay

end Cleanup

end Hilbert16.CleanRoom.Cleanup
