import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedRemainder
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFiberTerms
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowing
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The increment of the zero prefixes along every word

The zero prefix of a band minus the zero prefix of the next band is, along every word, the remainder of the transition
over the zero child and the positive terms plus the weighted positive children: the weight of the zero child has no
derivatives (`PositiveAnalytic.zero_prefix_sub_next_zero`). With the cleaned transitions of the members and their weighted
positive children at half the least positive child exponent, the increment is exponentially small at a gap fixed by the
trees, for every member and every word up to the request's longest (`PositiveAnalytic.zero_prefix_increment_words`).
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,494–499`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero prefix of a band minus the zero prefix of the next band is the remainder over the zero child and a set of
nonzero children plus their weighted children, along every word. -/
theorem zero_prefix_sub_next_zero {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation K T) (sign : Bool) (j : Fin m) (Mb : ℝ) (P : Finset ℝ) (hP : (0 : ℝ) ∉ P)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (Ev.raw sign ⟨j.castSucc, 0⟩).jet w z - (Ev.raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z =
      transitionRemainderJet Ev ⟨sign, j, 0, Mb⟩ (insert 0 P) w z +
        ∑ c ∈ P, ((wordSplits w).map fun qp => transitionWeightJet Ev sign j c qp.1 z *
          (Ev.raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum := by
  classical
  rw [← child_zero_zero j]
  unfold transitionRemainderJet
  rw [Finset.sum_insert hP]
  have h0 := wordSplits_transitionWeightJet_zero Ev sign j w z
    (fun w => (Ev.raw sign (PacketLabel.child j 0 0)).jet w z)
  dsimp only at h0 ⊢
  rw [h0]
  ring

variable {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- **The increment of the zero prefixes along every word.** With the cleaned transitions of the members at their
truncations at a budget `Mb ≥ 1` and their weighted positive children at half the least positive child exponent `cg`
of the truncations, every member's zero prefix minus its next zero prefix is at most one constant times
`exp (-min (cg / 2) 1 · Re Z_(j,j))` along every word up to the request's longest, on the admitted owning fringe past one
threshold in the expressions of the family. -/
theorem zero_prefix_increment_words (sign : Bool) (j : Fin m) {Mb : ℝ} (hMb : 1 ≤ Mb)
    (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zero : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      0 ∉ (A.core i).tree.children sign j 0 → z ∈ (E i q).domain sign (PacketLabel.child j 0 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, Mb⟩ ((Bd i).transition _ ht).truncation.terms Kc Hc)
    (weighted : ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - childrenGap (fun i => ((Bd i).transition _ ht).truncation) / 2) *
                (((fam.test q).geometry.determination sign j).scale j z).re)) :
    ∃ (Hi : RateThreshold m) (Cinc : ℝ), 0 ≤ Cinc ∧
      (∀ e ∈ Hi.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ z ∈ (fam.test q).admittedRegion Hi sign j .fringe,
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
          ‖((E i q).raw sign ⟨j.castSucc, 0⟩).jet w z - ((E i q).raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z‖ ≤
            Cinc * Real.exp (-min (childrenGap (fun i => ((Bd i).transition _ ht).truncation) / 2) 1 *
              (((fam.test q).geometry.determination sign j).scale j z).re) := by
  classical
  let trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb := fun i => ((Bd i).transition _ ht).truncation
  obtain ⟨hcg, hcgle⟩ := childrenGap_spec trunc
  choose Kc Hc hKc hHc hcl using cleaned
  obtain ⟨Mc, Hw, hMc, hHw, hw⟩ := weighted
  let Hi : RateThreshold m :=
    ⟨((List.finRange s).flatMap fun i => (Bd i).threshold.comparisons ++ (Hc i).comparisons) ++ Hw.comparisons⟩
  have rBd : ∀ i (P : FreePath F) u, Hi.Ready P u → (Bd i).threshold.Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _ he⟩))
  have rHc : ∀ i (P : FreePath F) u, Hi.Ready P u → (Hc i).Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_right _ he⟩))
  have rHw : ∀ (P : FreePath F) u, Hi.Ready P u → Hw.Ready P u := fun P u hr e he =>
    hr e (List.mem_append_right _ he)
  set gap := min (childrenGap trunc / 2) 1 with hgap
  set Cinc : ℝ := ∑ i, (Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc) with hCinc
  have hterm0 : ∀ i, 0 ≤ Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc := fun i =>
    add_nonneg (hKc i) (mul_nonneg (Nat.cast_nonneg _) hMc)
  refine ⟨Hi, Cinc, Finset.sum_nonneg fun i _ => hterm0 i, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h1
      rcases List.mem_append.mp h3 with h4 | h5
      · exact (Bd i).threshold_expressions e h4
      · exact hHc i e h5
    · exact hHw e h2
  intro q i z hz w hwlen
  have hdom := (fam.test q).admittedRegion_subset_domain Hi sign j .fringe hz
  have hX : 0 ≤ (((fam.test q).geometry.determination sign j).scale j z).re :=
    (scale_re_pos_of_room (fam.test q).geometry (le_refl j) hdom).le
  set X := (((fam.test q).geometry.determination sign j).scale j z).re with hXdef
  have hgap_le_Mb : gap ≤ Mb := (min_le_right _ _).trans hMb
  have hEgap : 0 ≤ Real.exp (-gap * X) := (Real.exp_pos _).le
  have hzBd : z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe :=
    ⟨hz.1, hz.2.1, rBd i _ _ hz.2.2⟩
  have hzHc : z ∈ (fam.test q).admittedRegion (Hc i) sign j .fringe := ⟨hz.1, hz.2.1, rHc i _ _ hz.2.2⟩
  have hP : (0 : ℝ) ∉ (trunc i).terms.filter (0 < ·) := by
    simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]
  rw [zero_prefix_sub_next_zero (E i q) sign j Mb _ hP w z]
  have hrem : ‖transitionRemainderJet (E i q) ⟨sign, j, 0, Mb⟩ (insert 0 ((trunc i).terms.filter (0 < ·))) w z‖ ≤
      Kc i * Real.exp (-gap * X) := by
    have h0 : 0 ≤ Mb := le_trans zero_le_one hMb
    rw [transitionRemainderJet_insert_zero (E i q) (⟨sign, j, 0, Mb⟩ : TransitionRequest m) (trunc i) h0 w
      (fun hn => zero i q z hzBd hn)]
    refine (hcl i q z hzHc w (words w hwlen)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hKc i))
    have := mul_le_mul_of_nonneg_right hgap_le_Mb hX
    change -Mb * X ≤ -gap * X
    linarith
  have hsum : ‖∑ c ∈ (trunc i).terms.filter (0 < ·), ((wordSplits w).map fun qp =>
      transitionWeightJet (E i q) sign j c qp.1 z * ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
      ((trunc i).terms.filter (0 < ·)).card * Mc * Real.exp (-gap * X) := by
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ c ∈ (trunc i).terms.filter (0 < ·), ‖((wordSplits w).map fun qp =>
        transitionWeightJet (E i q) sign j c qp.1 z * ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
        Mc * Real.exp (-gap * X) := by
      intro c hc
      refine (hw q i c hc z hzBd (rHw _ _ hz.2.2) w hwlen).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMc)
      show -(c - childrenGap trunc / 2) * X ≤ -gap * X
      have hcg' : childrenGap trunc ≤ c := hcgle i c hc
      have hg2 : gap ≤ childrenGap trunc / 2 := min_le_left _ _
      have := mul_le_mul_of_nonneg_right (show gap ≤ c - childrenGap trunc / 2 by linarith) hX
      linarith
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hi : Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc ≤ Cinc :=
    Finset.single_le_sum (f := fun i => Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc)
      (fun i _ => hterm0 i) (Finset.mem_univ i)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Kc i * Real.exp (-gap * X) + ((trunc i).terms.filter (0 < ·)).card * Mc * Real.exp (-gap * X) :=
        add_le_add hrem hsum
    _ = (Kc i + ((trunc i).terms.filter (0 < ·)).card * Mc) * Real.exp (-gap * X) := by ring
    _ ≤ Cinc * Real.exp (-gap * X) := mul_le_mul_of_nonneg_right hi hEgap

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.zero_prefix_sub_next_zero
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.zero_prefix_increment_words
