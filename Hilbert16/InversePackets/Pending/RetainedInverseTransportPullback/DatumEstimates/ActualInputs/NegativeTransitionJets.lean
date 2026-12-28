import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Differentiated sums for the negative children of one transition -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The singleton band monomial has the explicit transition weight jets at
every owning band. Source: 04-calculus.tex:301–309,356–367. -/
theorem transitionWeightJet_eq_explicit (E : PacketEvaluation C T) (t : TransitionRequest m)
    (a : ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ (T.geometry.room t.sign t.band).domain) :
    transitionWeightJet E t a word z =
      Hilbert16.ExponentialMonomial.transitionWeightJet E t.sign t.band a word z := by
  let γ : Space m := Pi.single t.band a
  obtain ⟨W, room, _, hzW, htag, hcover⟩ :=
    bandMonomial_local_coverage E t.sign t.band γ z hz
  change CurrentRoom C t.sign t.band at room
  have hx : T.input z ∈ room.domain := hcover z ⟨hzW, hz⟩
  have hevaluation := evaluation_jet_at_representative (bandMonomialEvaluation E t.sign t.band γ)
    hz ⟨room, hx, htag⟩ word
  change transitionWeightJet E t a word z =
    complexIndependentJet word (room.monomialValue γ) (T.input z) at hevaluation
  rw [hevaluation, funext (transitionWeightValue room a)]
  exact Hilbert16.ExponentialMonomial.transitionWeightJet_eq_complexIndependentJet
    E t.sign t.band a word hz room hx htag

/-- A finite collection of normalized negative raw jets supplies the
differentiated deletion bound at the original transition budget on
any supplied subset of the owning fringe, for words closed under subwords. The normalization includes the fixed
loss of the weight jets. The same constant works for each exact cutoff
whose deleted children have been paid.
Source: 04-calculus.tex:504–534. -/
theorem negativeTransition_selected_jets_on_paid_region {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m)
    (paid : Finset ℝ) (words : Finset (List (ComplexDerivativeSlot (n + k))))
    (region : ι → Set ℂ)
    (inside : ∀ i, region i ⊆ ((A.test i).geometry.room t.sign t.band).fringe)
    (closed : SublistClosed words) (requested : words ⊆ R.derivatives)
    {η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (Hraw : RateThreshold m)
    (hHraw : ∀ e ∈ Hraw.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (raw : ∀ a ∈ paid, a ∈ C.tree.children t.sign t.band t.prefixValues → a < 0 →
      ∀ w ∈ words, ∀ i z,
        z ∈ region i →
        (A.test i).workingAnchor ≤ z.re → Hraw.Ready (A.test i).path z.re →
        ‖Complex.exp (((t.budget + η - a : ℝ) : ℂ) *
            ((A.test i).geometry.determination t.sign t.band).scale t.band z) *
          ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet w z‖ ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ (U : PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget),
        U.terms.filter (· < 0) ⊆ paid →
        ∀ word ∈ words, ∀ i z,
          z ∈ region i →
          (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
          ∑ a ∈ U.terms.filter (· < 0), ‖transitionChildJet (E i) t a word z‖ ≤
            M * Real.exp
              (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨Bw, _, weight⟩ := transitionWeightJet_family_small_loss B η hη
  let Hweight := transitionWeightLossThreshold A η
  let H : RateThreshold m := ⟨Hraw.comparisons ++ (B.threshold.comparisons ++ Hweight.comparisons)⟩
  let factor (a : ℝ) (w : List (ComplexDerivativeSlot (n + k))) :=
    transitionWeightJetFactor F t.band w a Bw (((m : ℝ) + 1) * Real.exp 1)
  let N : ℝ := ∑ a ∈ paid, ∑ w ∈ words, factor a w
  let S : ℝ := ∑ w ∈ words, (2 : ℝ) ^ w.length
  have hf (a : ℝ) (w : List (ComplexDerivativeSlot (n + k))) : 0 ≤ factor a w :=
    transitionWeightJetFactor_nonneg F t.band w a Bw _
  have hN : 0 ≤ N := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun w _ => hf a w
  have hS : 0 ≤ S := Finset.sum_nonneg fun w _ => by positivity
  refine ⟨(paid.card : ℝ) * (S * (N * K)), by positivity, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHraw e he
    · exact (List.mem_append.mp he).elim (B.threshold_expressions e)
        (transitionWeightLossThreshold_expressions A η e)
  intro U sub word hw i z hregion hanchor hready
  have hz := inside i hregion
  have hr : Hraw.Ready (A.test i).path z.re := fun e he => hready e (by simp [H, he])
  have hb : B.threshold.Ready (A.test i).path z.re := fun e he => hready e (by simp [H, he])
  have hwgt : Hweight.Ready (A.test i).path z.re := fun e he => hready e (by simp [H, he])
  let scale := ((A.test i).geometry.determination t.sign t.band).scale t.band z
  let terms := U.terms.filter (· < 0)
  have support (a : ℝ) (ha : a ∈ terms) :
      a ∈ C.tree.children t.sign t.band t.prefixValues :=
    ((U.exact_terms a).mp (Finset.mem_filter.mp ha).1).1
  have hterm (a : ℝ) (ha : a ∈ terms) :
      ‖transitionChildJet (E i) t a word z‖ ≤
        S * (N * K) * Real.exp (-t.budget * scale.re) := by
    let product (uv : List (ComplexDerivativeSlot (n + k)) ×
        List (ComplexDerivativeSlot (n + k))) :=
      transitionWeightJet (E i) t a uv.1 z *
        ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet uv.2 z
    have hsplit (uv : List (ComplexDerivativeSlot (n + k)) ×
        List (ComplexDerivativeSlot (n + k))) (huv : uv ∈ wordSplits word) :
        ‖product uv‖ ≤ N * K * Real.exp (-t.budget * scale.re) := by
      obtain ⟨h₁, h₂⟩ := wordSplits_sublist word uv huv
      have hw₁ := closed word hw uv.1 h₁
      have hw₂ := closed word hw uv.2 h₂
      have hfactor : factor a uv.1 ≤ N :=
        (Finset.single_le_sum (f := factor a) (fun w _ => hf a w) hw₁).trans
          (Finset.single_le_sum (f := fun a => ∑ w ∈ words, factor a w)
            (fun a _ => Finset.sum_nonneg fun w _ => hf a w) (sub ha))
      have hweight : ‖transitionWeightJet (E i) t a uv.1 z‖ ≤
          N * Real.exp (-(a - η) * scale.re) := by
        rw [transitionWeightJet_eq_explicit (E i) t a uv.1 z hz.1]
        exact (weight i t.sign t.band a uv.1 (requested hw₁) z
          (BandRoom.fringe_subset_belowSide _ hz) hb hwgt).trans
          (mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _))
      have hraw := raw a (sub ha) (support a ha) (Finset.mem_filter.mp ha).2 uv.2 hw₂ i z
        hregion hanchor hr
      rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul] at hraw
      change Real.exp ((t.budget + η - a) * scale.re) * _ ≤ K at hraw
      have hchild := mul_le_mul_of_nonneg_left hraw
        (Real.exp_nonneg (-((t.budget + η - a) * scale.re)))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hchild
      change ‖_ * _‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ (N * Real.exp (-(a - η) * scale.re)) *
              (Real.exp (-((t.budget + η - a) * scale.re)) * K) :=
          mul_le_mul hweight hchild (norm_nonneg _) (mul_nonneg hN (Real.exp_nonneg _))
        _ = N * K * Real.exp (-t.budget * scale.re) := by
          rw [show -t.budget * scale.re =
              -(a - η) * scale.re + -((t.budget + η - a) * scale.re) by ring, Real.exp_add]
          ring
    have hsum := list_sum_le_length_mul ((wordSplits word).map fun uv => ‖product uv‖)
      (N * K * Real.exp (-t.budget * scale.re))
      (fun v hv => by
        obtain ⟨uv, huv, rfl⟩ := List.mem_map.mp hv
        exact hsplit uv huv)
    have hlength : ((2 : ℝ) ^ word.length) ≤ S :=
      Finset.single_le_sum (f := fun w => (2 : ℝ) ^ w.length) (fun _ _ => by positivity) hw
    change ‖((wordSplits word).map product).sum‖ ≤ _
    refine (norm_list_sum_le_map _ _).trans (hsum.trans ?_)
    rw [List.length_map, wordSplits_card, Nat.cast_pow, Nat.cast_ofNat, mul_assoc S (N * K)]
    exact mul_le_mul_of_nonneg_right hlength (by positivity)
  have hcard : (terms.card : ℝ) ≤ paid.card := by exact_mod_cast Finset.card_le_card sub
  change ∑ a ∈ terms, ‖transitionChildJet (E i) t a word z‖ ≤ _
  calc
    _ ≤ ∑ _a ∈ terms, S * (N * K) * Real.exp (-t.budget * scale.re) :=
      Finset.sum_le_sum hterm
    _ = (terms.card : ℝ) * (S * (N * K) * Real.exp (-t.budget * scale.re)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc (paid.card : ℝ) (S * (N * K))]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- The differentiated deletion bound on the full owning fringe for a
finite set of words closed under subwords.
Source: 04-calculus.tex:504–534. -/
theorem negativeTransition_selected_jets_on_paid_children {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m)
    (paid : Finset ℝ) (words : Finset (List (ComplexDerivativeSlot (n + k))))
    (closed : SublistClosed words) (requested : words ⊆ R.derivatives)
    {η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (Hraw : RateThreshold m)
    (hHraw : ∀ e ∈ Hraw.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (raw : ∀ a ∈ paid, a ∈ C.tree.children t.sign t.band t.prefixValues → a < 0 →
      ∀ w ∈ words, ∀ i z,
        z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
        (A.test i).workingAnchor ≤ z.re → Hraw.Ready (A.test i).path z.re →
        ‖Complex.exp (((t.budget + η - a : ℝ) : ℂ) *
            ((A.test i).geometry.determination t.sign t.band).scale t.band z) *
          ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet w z‖ ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ (U : PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget),
        U.terms.filter (· < 0) ⊆ paid →
        ∀ word ∈ words, ∀ i z,
          z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
          ∑ a ∈ U.terms.filter (· < 0), ‖transitionChildJet (E i) t a word z‖ ≤
            M * Real.exp
              (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
  negativeTransition_selected_jets_on_paid_region B t paid words
    (fun i => ((A.test i).geometry.room t.sign t.band).fringe) (fun _ => subset_rfl)
    closed requested hη hK Hraw hHraw raw

/-- The differentiated deletion bound for all words of the working request.
Source: 04-calculus.tex:504–534. -/
theorem negativeTransition_jets_on_paid_children {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m)
    (paid : Finset ℝ)
    {η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (Hraw : RateThreshold m)
    (hHraw : ∀ e ∈ Hraw.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (raw : ∀ a ∈ paid, a ∈ C.tree.children t.sign t.band t.prefixValues → a < 0 →
      ∀ w ∈ R.derivatives, ∀ i z,
        z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
        (A.test i).workingAnchor ≤ z.re → Hraw.Ready (A.test i).path z.re →
        ‖Complex.exp (((t.budget + η - a : ℝ) : ℂ) *
            ((A.test i).geometry.determination t.sign t.band).scale t.band z) *
          ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet w z‖ ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ (U : PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget),
        U.terms.filter (· < 0) ⊆ paid →
        ∀ word ∈ R.derivatives, ∀ i z,
          z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
          ∑ a ∈ U.terms.filter (· < 0), ‖transitionChildJet (E i) t a word z‖ ≤
            M * Real.exp
              (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
  negativeTransition_selected_jets_on_paid_children B t paid R.derivatives
    R.derivatives_sublist (fun _ hw => hw) hη hK Hraw hHraw raw

/-- Paying the complete finite negative support makes the deletion bound
independent of which permitted cutoff is used. -/
theorem negativeTransition_jets_of_normalized_raw {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (t : TransitionRequest m)
    (paid : Finset ℝ)
    (covers : ∀ a ∈ C.tree.children t.sign t.band t.prefixValues, a < 0 → a ∈ paid)
    {η K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (Hraw : RateThreshold m)
    (hHraw : ∀ e ∈ Hraw.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (raw : ∀ a ∈ paid, a ∈ C.tree.children t.sign t.band t.prefixValues → a < 0 →
      ∀ w ∈ R.derivatives, ∀ i z,
        z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
        (A.test i).workingAnchor ≤ z.re → Hraw.Ready (A.test i).path z.re →
        ‖Complex.exp (((t.budget + η - a : ℝ) : ℂ) *
            ((A.test i).geometry.determination t.sign t.band).scale t.band z) *
          ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet w z‖ ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ (U : PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget),
        ∀ word ∈ R.derivatives, ∀ i z,
          z ∈ ((A.test i).geometry.room t.sign t.band).fringe →
          (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
          ∑ a ∈ U.terms.filter (· < 0), ‖transitionChildJet (E i) t a word z‖ ≤
            M * Real.exp
              (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨M, hM, H, expr, bound⟩ :=
    negativeTransition_jets_on_paid_children B t paid hη hK Hraw hHraw raw
  refine ⟨M, hM, H, expr, fun U => bound U ?_⟩
  intro a ha
  obtain ⟨hterm, hnegative⟩ := Finset.mem_filter.mp ha
  exact covers a ((U.exact_terms a).mp hterm).1 hnegative

#print axioms transitionWeightJet_eq_explicit
#print axioms negativeTransition_selected_jets_on_paid_region
#print axioms negativeTransition_selected_jets_on_paid_children
#print axioms negativeTransition_jets_on_paid_children
#print axioms negativeTransition_jets_of_normalized_raw

end Hilbert16.InversePackets.DatumEstimates
