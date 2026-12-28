import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedOldAngularEstimates
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.PositiveBounds.OuterFringeGrowth
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # The finite gap between adjacent cleaned zero prefixes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The positive gap of the zero-prefix children fixes a common precision
before requests, families or transition cuts are chosen.
Source: `04-calculus.tex:569–586`. -/
theorem positiveZeroPrefixGap (C : PacketCore Tag F n b) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      ∀ sign (j : Fin m) a, a ∈ C.tree.children sign j 0 → 0 < a → 4 * p ≤ a := by
  classical
  let children := (Finset.univ : Finset (Bool × Fin m)).biUnion
    (fun x => (C.tree.children_left_finite x.1 x.2 0 1).toFinset.filter (0 < ·))
  let rates := insert 1 children
  have nonempty : rates.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let c := rates.min' nonempty
  have hc : c ∈ rates := Finset.min'_mem _ _
  have cpos : 0 < c := by
    rcases Finset.mem_insert.mp hc with heq | hchild
    · rw [heq]; norm_num
    · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hchild
      exact (Finset.mem_filter.mp h).2
  have hc1 : c ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine ⟨c / 4, by positivity, by linarith, ?_⟩
  intro sign j a ha hapos
  have hca : c ≤ a := by
    by_cases h : a ≤ 1
    · apply Finset.min'_le
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨(sign, j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨
          (C.tree.children_left_finite sign j 0 1).mem_toFinset.mpr ⟨ha, h⟩, hapos⟩⟩
    · exact hc1.trans (le_of_not_ge h)
  linarith

/-- A margin for the positive child jets at the queried fringe points suffices
for the adjacent gap on the original cleaned transition.
Source: `04-calculus.tex:299–304,569–586`. -/
theorem adjacentGap_of_paid_child_growth {Q : PacketRequest m n k b}
    (P : PlannedPacketRequest C Q) {ι : Type}
    {A : ControlledPacketTests F b P.working ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (Z : CleanedZeroPrefixFamily P A E)
    (limit : ComplexSpace n → ℂ) (sign : Bool) (j : Fin m)
    (ht : (⟨sign, j, 0, 1⟩ : TransitionRequest m) ∈ P.working.transitions)
    (paid : ∀ i, ((A.test i).geometry.room sign j).fringe ⊆
      (E i).domain sign (PacketLabel.child j 0 0))
    (zeroJet : ∀ i word z, z ∈ ((A.test i).geometry.room sign j).fringe →
      ((E i).raw sign (PacketLabel.child j 0 0)).jet word z =
        nextZeroPrefixJet (E i) limit sign j word z)
    {p K : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (gap : ∀ a ∈ C.tree.children sign j 0, 0 < a → 4 * p ≤ a)
    (region : ι → ℂ → Prop) (words : Finset (List (ComplexDerivativeSlot (n + k))))
    (hwords : words ⊆ P.working.derivatives)
    (subwords : ∀ w ∈ words, ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist w → u ∈ words)
    (Hchild : RateThreshold m)
    (hexpr : ∀ e ∈ Hchild.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (growth : ∀ i a, a ∈ (P.truncation ⟨sign, j, 0, 1⟩ ht).terms → 0 < a →
      ∀ w ∈ words, ∀ z,
        z ∈ ((A.test i).geometry.room sign j).fringe → region i z →
        (A.test i).workingAnchor ≤ z.re → Hchild.Ready (A.test i).path z.re →
        logPlusNorm (((E i).raw sign (PacketLabel.child j 0 a)).jet w z) ≤
          p * (((A.test i).geometry.determination sign j).scale j z).re + K) :
    ∃ M : ℝ, 0 < M ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ word ∈ words, ∀ i z,
        z ∈ ((A.test i).geometry.room sign j).fringe → region i z →
        (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
        ‖((E i).raw sign ⟨j.castSucc, 0⟩).jet word z -
          nextZeroPrefixJet (E i) limit sign j word z‖ ≤
          M * Real.exp (-p * (((A.test i).geometry.determination sign j).scale j z).re) := by
  classical
  let t : TransitionRequest m := ⟨sign, j, 0, 1⟩
  let terms := (P.truncation t ht).terms
  let positiveTerms := terms.filter (0 < ·)
  obtain ⟨Bw, _, weight⟩ := transitionWeightJet_family_small_loss B p hp
  let Hweight := transitionWeightLossThreshold A p
  let H : RateThreshold m :=
    ⟨Z.threshold.comparisons ++ (B.threshold.comparisons ++
      (Hchild.comparisons ++ Hweight.comparisons))⟩
  let V := (((m : ℕ) : ℝ) + 1) * Real.exp 1
  let f := fun a (w : List (ComplexDerivativeSlot (n + k))) =>
    transitionWeightJetFactor F j w a Bw V
  let N : ℝ := 1 + ∑ a ∈ positiveTerms, ∑ w ∈ P.working.derivatives, f a w
  have hf : ∀ a w, 0 ≤ f a w := fun a w => transitionWeightJetFactor_nonneg F j w a Bw V
  have hN : 0 ≤ N := add_nonneg zero_le_one
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun w _ => hf a w)
  have hfN (a : ℝ) (ha : a ∈ positiveTerms)
      (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ P.working.derivatives) :
      f a w ≤ N := by
    have hw' := Finset.single_le_sum (f := f a) (fun w _ => hf a w) hw
    have ha' := Finset.single_le_sum (f := fun a => ∑ w ∈ P.working.derivatives, f a w)
      (fun a _ => Finset.sum_nonneg fun w _ => hf a w) ha
    exact (hw'.trans ha').trans (le_add_of_nonneg_left zero_le_one)
  let S : ℝ := 1 + ∑ w ∈ P.working.derivatives, (2 : ℝ) ^ w.length
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let M := Z.constant + (positiveTerms.card : ℝ) * (S * N * Real.exp K)
  have hM : 0 < M := add_pos_of_pos_of_nonneg Z.constant_positive (by positivity)
  refine ⟨M, hM, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | he
    · exact Z.threshold_expressions e h
    rcases List.mem_append.mp he with h | he
    · exact B.threshold_expressions e h
    rcases List.mem_append.mp he with h | he
    · exact hexpr e h
    · exact transitionWeightLossThreshold_expressions A p e he
  intro word hw₀ i z hz hregion hanchor ready
  have hw := hwords hw₀
  have hzZ : Z.threshold.Ready (A.test i).path z.re := fun e he => ready e (by simp [H, he])
  have hzB : B.threshold.Ready (A.test i).path z.re := fun e he => ready e (by simp [H, he])
  have hzg : Hchild.Ready (A.test i).path z.re := fun e he => ready e (by simp [H, he])
  have hzw : Hweight.Ready (A.test i).path z.re := fun e he => ready e (by simp [H, he])
  let phase := (((A.test i).geometry.determination sign j).scale j z).re
  have hphase : 0 ≤ phase := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
  let s := fun a : ℝ => ((wordSplits word).map fun uv =>
    transitionWeightJet (E i) sign j a uv.1 z *
      ((E i).raw sign (PacketLabel.child j 0 a)).jet uv.2 z).sum
  have hzero : s 0 = ((E i).raw sign (PacketLabel.child j 0 0)).jet word z :=
    wordSplits_transitionWeightJet_zero (E i) sign j word z
      (fun w => ((E i).raw sign (PacketLabel.child j 0 0)).jet w z)
  have hpositive : ∀ a ∈ positiveTerms, ‖s a‖ ≤ S * N * Real.exp K * Real.exp (-p * phase) := by
    intro a ha
    have hterm := (Finset.mem_filter.mp ha).1
    have hchild := ((P.truncation t ht).exact_terms a).mp hterm |>.1
    have haPos := (Finset.mem_filter.mp ha).2
    have haGap := gap a hchild haPos
    let t' : TransitionRequest m := ⟨sign, j, 0, p⟩
    have hraw := weighted_child_jet_norm_le (E i) t' a word z hN (Real.exp_nonneg K)
      hphase (by change p + 2 * p ≤ a; linarith) ?_ ?_
    · have hpow : (2 : ℝ) ^ word.length ≤ S :=
        (Finset.single_le_sum (f := fun w => (2 : ℝ) ^ w.length)
          (fun _ _ => by positivity) hw).trans (le_add_of_nonneg_left zero_le_one)
      apply hraw.trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hN) (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    · intro uv huv
      have hw₁ := P.working.derivatives_sublist word hw uv.1 (wordSplits_sublist word uv huv).1
      exact (weight i sign j a uv.1 hw₁ z (BandRoom.fringe_subset_belowSide _ hz) hzB hzw).trans
        (mul_le_mul_of_nonneg_right (hfN a ha uv.1 hw₁) (Real.exp_nonneg _))
    · intro uv huv
      have hw₂ := subwords word hw₀ uv.2 (wordSplits_sublist word uv huv).2
      rw [← Real.exp_add, add_comm K]
      exact norm_le_exp_of_logPlusNorm (growth i a hterm haPos uv.2 hw₂ z hz hregion hanchor hzg)
  have hsum : ∑ a ∈ terms.filter (0 ≤ ·), s a = s 0 + ∑ a ∈ positiveTerms, s a := by
    by_cases h0 : 0 ∈ terms
    · have hsets : terms.filter (0 ≤ ·) = insert 0 positiveTerms := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, positiveTerms]
        constructor
        · rintro ⟨ha, hnonneg⟩
          rcases eq_or_lt_of_le hnonneg with h | h
          · exact Or.inl h.symm
          · exact Or.inr ⟨ha, h⟩
        · rintro (rfl | ⟨ha, h⟩)
          · exact ⟨h0, le_rfl⟩
          · exact ⟨ha, h.le⟩
      rw [hsets, Finset.sum_insert (by simp [positiveTerms])]
    · have habsent : 0 ∉ C.tree.children sign j 0 := by
        intro ha
        exact h0 ((P.truncation t ht).exact_terms 0 |>.mpr
          ⟨ha, zero_lt_one.trans (P.truncation t ht).deeper⟩)
      have hdom := paid i hz
      have hs0 : s 0 = 0 := by
        rw [hzero]
        let f := C.raw sign (PacketLabel.child j 0 0)
        obtain ⟨r, jets⟩ := ((E i).raw sign (PacketLabel.child j 0 0)).sample_representative hdom
        have near : ∀ᶠ x in 𝓝 ((A.test i).input z), x ∈ f.domain r.representative :=
          (f.domain_open r.representative).mem_nhds r.contains
        have germ : f.value r.representative =ᶠ[𝓝 ((A.test i).input z)] (0 : ComplexSpace (n + k) → ℂ) :=
          near.mono fun x hx => C.absent_raw sign j 0 0 habsent r.representative x hx
        calc
          _ = complexIndependentJet word (f.value r.representative) ((A.test i).input z) := jets word
          _ = complexIndependentJet word 0 ((A.test i).input z) :=
            (complexIndependentJet_eventuallyEq germ word).self_of_nhds
          _ = 0 := congrFun (Hilbert16.Blueprint.complexIndependentJet_zero word) ((A.test i).input z)
      have hsets : terms.filter (0 ≤ ·) = positiveTerms := by
        ext a
        simp only [Finset.mem_filter, positiveTerms]
        exact ⟨fun ⟨ha, h⟩ => ⟨ha, lt_of_le_of_ne h (by rintro rfl; exact h0 ha)⟩,
          fun ⟨ha, h⟩ => ⟨ha, h.le⟩⟩
      rw [hsets, hs0, zero_add]
  let R := transitionRemainderJet (E i) t (terms.filter (0 ≤ ·)) word z
  have hR : ‖R‖ ≤ Z.constant * Real.exp (-p * phase) := by
    have hc := Z.estimate i t ht rfl word hw z hz hanchor hzZ
    have inWindow : z ∈ (A.test i).admittedRegion Z.threshold sign j .fringe :=
      ⟨hz, (sub_le_self _ P.working.backstep_nonnegative).trans hanchor, hzZ⟩
    have heq := transitionFormula_jet_eq_on (E := E i) t (terms.filter (0 ≤ ·))
      (D := (A.test i).admittedRegion Z.threshold sign j .fringe)
      (fun _ hw => hw.1) (Z.transition i t ht rfl) word inWindow
    rw [heq] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by change -1 * phase ≤ -p * phase; nlinarith)) Z.constant_positive.le)
  have hid : ((E i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (E i) limit sign j word z = R + ∑ a ∈ positiveTerms, s a := by
    rw [← zeroJet i word z hz]
    change _ = (_ - ∑ a ∈ terms.filter (0 ≤ ·), s a) + ∑ a ∈ positiveTerms, s a
    rw [hsum, hzero]
    ring
  rw [hid]
  calc
    _ ≤ ‖R‖ + ∑ a ∈ positiveTerms, ‖s a‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ Z.constant * Real.exp (-p * phase) +
          ∑ _a ∈ positiveTerms, S * N * Real.exp K * Real.exp (-p * phase) :=
      add_le_add hR (Finset.sum_le_sum hpositive)
    _ = M * Real.exp (-p * phase) := by
      simp [M, Finset.sum_const, nsmul_eq_mul]
      ring


#print axioms positiveZeroPrefixGap
#print axioms adjacentGap_of_paid_child_growth

end Hilbert16.CleanRoom
