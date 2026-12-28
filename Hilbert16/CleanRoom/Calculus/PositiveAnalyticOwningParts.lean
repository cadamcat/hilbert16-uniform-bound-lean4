import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedRemainder
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowing
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningFamily
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeaken
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The members' owning data from their bounds

The members' data for the owning transition of a band (`PositiveAnalytic.OwningMemberInputs`) on a weakened family,
from the members' differentiated bounds at the zero-prefix transition of the band at a deeper budget. The owning
fringe lies in the domains of the parent and of every retained child, since the members' transition is evaluated there
(`PositiveAnalytic.transition_paid_domains`). The remainder over the zero child and the positive children is the cleaned
one (`PositiveAnalytic.cleaned_remainder_insert_zero`). What remains to be given are the domain of an absent zero child,
the increment of the zero prefixes and the weighted children at the owning loss rate
(`PositiveAnalytic.owningMemberInputs_of_parts`). The increment itself follows from the cleaned remainder and the
weighted children at half the least positive child exponent of the truncations: the zero prefix minus its zero child is
the remainder plus the weighted positive children, so it is exponentially small at a gap fixed by the tree
(`PositiveAnalytic.zero_prefix_increment`). The weighted children are then asked at one rate fixed by the tree, the
budget and the word length (`PositiveAnalytic.owningChildRate`, `PositiveAnalytic.owningMemberInputs_of_cleaned`).
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,494–499`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

section Paid

variable {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation K T}

/-- The parent of a transition is an atom of its formula. -/
theorem transition_parent_atom (t : TransitionRequest m) (terms : Finset ℝ) :
    PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∈
      (Hilbert16.Blueprint.PacketFormula.transition (C := K) t.sign t.band t.prefixValues terms.toList).atoms := by
  change PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∈ [_] ++ ([] ++ _)
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-- Every retained child of a transition is an atom of its formula. -/
theorem transition_child_atom (t : TransitionRequest m) {terms : Finset ℝ} {a : ℝ} (ha : a ∈ terms) :
    PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues a) ∈
      (Hilbert16.Blueprint.PacketFormula.transition (C := K) t.sign t.band t.prefixValues terms.toList).atoms := by
  change PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues a) ∈ [_] ++ ([] ++ _)
  apply List.mem_append_right
  apply List.mem_append_right
  refine (Hilbert16.PacketCalculus.formula_sum_atoms _ _).mpr
    ⟨_, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩, ?_⟩
  simp [Hilbert16.Blueprint.PacketFormula.atoms]

/-- **The paid domains of a transition.** Where a transition is evaluated, its parent and every retained child are. -/
theorem transition_paid_domains (t : TransitionRequest m) (terms : Finset ℝ) {D : Set ℂ}
    (V : FormulaEvaluation E (Hilbert16.Blueprint.PacketFormula.transition t.sign t.band t.prefixValues terms.toList) D)
    {z : ℂ} (hz : z ∈ D) :
    z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∧
      ∀ a ∈ terms, z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
  ⟨V.atom_domains _ (transition_parent_atom t terms) hz,
    fun _ ha => V.atom_domains _ (transition_child_atom t ha) hz⟩

end Paid

section Weaken

variable {K : PacketCore Tag F n b} {R O : PacketRequest m n k b} {T : PacketTest F n b O}

/-- The weight jets of a weakened evaluation are those of the evaluation. -/
theorem transitionWeightJet_weaken (E : PacketEvaluation K T) (h : R.Refines O) (sign : Bool) (j : Fin m) (c : ℝ)
    (q₁ : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionWeightJet (E.weaken h) sign j c q₁ z = transitionWeightJet E sign j c q₁ z := rfl

/-- The transition remainders of a weakened evaluation are those of the evaluation. -/
theorem transitionRemainderJet_weaken (E : PacketEvaluation K T) (h : R.Refines O) (t : TransitionRequest m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionRemainderJet (E.weaken h) t terms word z = transitionRemainderJet E t terms word z := rfl

end Weaken

variable {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι) (h : R'.Refines O)
  (htay : R'.taylorOrder = O.taylorOrder) (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q))
  (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- **The members' owning data from their bounds.** On the weakening of a family on which every member has
differentiated bounds at the zero-prefix transition `⟨sign, j, 0, Mb⟩` of a band, at a deeper budget `Mb ≥ max 0 M + 1`
and with every word up to the weakened request's longest: the members' owning data at the budget `M` hold, given the
cleaned transitions of the members at their truncations, the domain of the zero child on the fringe where it is not in
the tree, an exponentially small increment of the zero prefixes at a gap `gap > 0` and weighted positive children which
lose at most the owning loss rate at that gap. The truncations are those of the members' bounds. -/
theorem owningMemberInputs_of_parts (H : RegularOperation A B) (sign : Bool) (j : Fin m) {M Mb : ℝ}
    (hMb : max 0 M + 1 ≤ Mb) (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zero : ∀ i q, ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
      0 ∉ (A.core i).tree.children sign j 0 → z ∈ (E i q).domain sign (PacketLabel.child j 0 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, Mb⟩ ((Bd i).transition _ ht).truncation.terms Kc Hc)
    {gap : ℝ} (hgap : 0 < gap)
    (increment : ∃ (Hi : RateThreshold m) (Cinc : ℝ),
      (∀ e ∈ Hi.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ z ∈ (fam.test q).admittedRegion Hi sign j .fringe,
        ‖(fun i => ((E i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
          ((E i q).raw sign (PacketLabel.child j 0 0)).jet [] z)‖ ≤
            Cinc * Real.exp (-gap * (((fam.test q).geometry.determination sign j).scale j z).re))
    (weighted : ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length →
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - owningLossRate H (ordinaryLimitTuple B (fun j => (b j : ℂ))) (admissionBall H) M
                (R'.derivatives.sup List.length) (childrenGap (fun i => ((Bd i).transition _ ht).truncation)) gap) *
                (((fam.test q).geometry.determination sign j).scale j z).re)) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M := by
  classical
  choose Kc Hc hKc hHc hcl using cleaned
  obtain ⟨Hi, Cinc, hHi, hinc⟩ := increment
  let trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb := fun i => ((Bd i).transition _ ht).truncation
  let Hth : RateThreshold m :=
    ⟨((List.finRange s).flatMap fun i => (Bd i).threshold.comparisons ++ (Hc i).comparisons) ++ Hi.comparisons⟩
  have rBd : ∀ i (P : FreePath F) u, Hth.Ready P u → (Bd i).threshold.Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _ he⟩))
  have rHc : ∀ i (P : FreePath F) u, Hth.Ready P u → (Hc i).Ready P u := fun i P u hr e he =>
    hr e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_right _ he⟩))
  have rHi : ∀ (P : FreePath F) u, Hth.Ready P u → Hi.Ready P u := fun P u hr e he =>
    hr e (List.mem_append_right _ he)
  have hMb0 : 0 ≤ Mb := by
    have := le_max_left 0 M
    linarith
  have reg : ∀ H₀ : RateThreshold m, (∀ (P : FreePath F) u, Hth.Ready P u → H₀.Ready P u) → ∀ q,
      ((fam.weaken h htay).test q).admittedRegion Hth sign j .fringe ⊆
        (fam.test q).admittedRegion H₀ sign j .fringe :=
    fun H₀ hr q => admittedRegion_weaken h (T := fam.test q) (fun u hu => hr _ u hu) sign j .fringe
  have paid : ∀ q i, ∀ z ∈ ((fam.weaken h htay).test q).admittedRegion Hth sign j .fringe,
      z ∈ (E i q).domain sign ⟨j.castSucc, 0⟩ ∧
        ∀ a ∈ (trunc i).terms, z ∈ (E i q).domain sign (PacketLabel.child j 0 a) :=
    fun q i z hz => transition_paid_domains (⟨sign, j, 0, Mb⟩ : TransitionRequest m) (trunc i).terms
      (((Bd i).transition _ ht).evaluation q) (reg _ (rBd i) q hz)
  have zeroDom : ∀ q i, ∀ z ∈ ((fam.weaken h htay).test q).admittedRegion Hth sign j .fringe,
      z ∈ (E i q).domain sign (PacketLabel.child j 0 0) := by
    intro q i z hz
    by_cases h0 : (0 : ℝ) ∈ (A.core i).tree.children sign j 0
    · exact (paid q i z hz).2 0 (((trunc i).exact_terms 0).mpr ⟨h0, hMb0.trans_lt (trunc i).deeper⟩)
    · exact zero i q z (reg _ (rBd i) q hz) h0
  refine ⟨Hth, Mb, trunc, Cinc, gap, ∑ i, Kc i, ?_, hMb, hgap, Finset.sum_nonneg fun i _ => hKc i,
    fun q i z hz => (paid q i z hz).1, fun q i z hz => zeroDom q i z hz,
    fun q i c hc z hz => (paid q i z hz).2 c hc, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h1
      rcases List.mem_append.mp h3 with h4 | h5
      · exact (Bd i).threshold_expressions e h4
      · exact hHc i e h5
    · exact hHi e h2
  · intro q z hz
    exact hinc q z (reg _ rHi q hz)
  · intro q i z hz w hw
    have heq := transitionRemainderJet_insert_zero (E i q) (⟨sign, j, 0, Mb⟩ : TransitionRequest m) (trunc i) hMb0 w
      (fun _ => zeroDom q i z hz)
    have hb := hcl i q z (reg _ (rHc i) q hz) w (words w hw)
    have hKle : Kc i ≤ ∑ i, Kc i := Finset.single_le_sum (fun i _ => hKc i) (Finset.mem_univ i)
    calc ‖transitionRemainderJet ((E i q).weaken h) ⟨sign, j, 0, Mb⟩ (insert 0 ((trunc i).terms.filter (0 < ·))) w z‖
        = ‖transitionRemainderJet (E i q) ⟨sign, j, 0, Mb⟩ (((Bd i).transition _ ht).truncation.terms.filter
            (0 ≤ ·)) w z‖ := by rw [transitionRemainderJet_weaken, heq]
      _ ≤ Kc i * Real.exp (-Mb * (((fam.test q).geometry.determination sign j).scale j z).re) := hb
      _ ≤ (∑ i, Kc i) * Real.exp (-Mb * (((fam.test q).geometry.determination sign j).scale j z).re) :=
        mul_le_mul_of_nonneg_right hKle (Real.exp_pos _).le
  · obtain ⟨Mc, Hw, hMc, hHw, hw⟩ := weighted
    refine ⟨Mc, Hw, hMc, hHw, fun q i c hc z hz hr w' hw' => ?_⟩
    exact hw q i c hc z (reg _ (rBd i) q hz) hr w' hw'


/-- The zero prefix of a band minus its zero child is the remainder over the zero child and the positive terms plus the
weighted positive children, at the empty word. -/
theorem zero_prefix_sub_zero_child {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation K T) (sign : Bool) (j : Fin m) (Mb : ℝ) (P : Finset ℝ) (hP : (0 : ℝ) ∉ P) (z : ℂ) :
    (Ev.raw sign ⟨j.castSucc, 0⟩).jet [] z - (Ev.raw sign (PacketLabel.child j 0 0)).jet [] z =
      transitionRemainderJet Ev ⟨sign, j, 0, Mb⟩ (insert 0 P) [] z +
        ∑ c ∈ P, ((wordSplits []).map fun qp => transitionWeightJet Ev sign j c qp.1 z *
          (Ev.raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum := by
  classical
  unfold transitionRemainderJet
  rw [Finset.sum_insert hP]
  have h0 := wordSplits_transitionWeightJet_zero Ev sign j [] z
    (fun w => (Ev.raw sign (PacketLabel.child j 0 0)).jet w z)
  dsimp only at h0 ⊢
  rw [h0]
  ring

/-- **The increment of the zero prefixes from the cleaned remainder.** With the cleaned transitions of the members at
their truncations and the weighted positive children at half the least positive child exponent `cg` of the
truncations, the zero prefixes of the members minus their zero children are at most a constant times
`exp (-min (cg / 2) 1 · Re Z_(j,j))` on the admitted owning fringe past one threshold in the expressions of the family. -/
theorem zero_prefix_increment (sign : Bool) (j : Fin m) {Mb : ℝ} (hMb : 1 ≤ Mb)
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
    ∃ (Hi : RateThreshold m) (Cinc : ℝ), (∀ e ∈ Hi.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ z ∈ (fam.test q).admittedRegion Hi sign j .fringe,
        ‖(fun i => ((E i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
          ((E i q).raw sign (PacketLabel.child j 0 0)).jet [] z)‖ ≤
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
  refine ⟨Hi, Cinc, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h1
      rcases List.mem_append.mp h3 with h4 | h5
      · exact (Bd i).threshold_expressions e h4
      · exact hHc i e h5
    · exact hHw e h2
  intro q z hz
  have hdom := (fam.test q).admittedRegion_subset_domain Hi sign j .fringe hz
  have hX : 0 ≤ (((fam.test q).geometry.determination sign j).scale j z).re :=
    (scale_re_pos_of_room (fam.test q).geometry (le_refl j) hdom).le
  set X := (((fam.test q).geometry.determination sign j).scale j z).re with hXdef
  have hgap_le_Mb : gap ≤ Mb := (min_le_right _ _).trans hMb
  have hEgap : 0 ≤ Real.exp (-gap * X) := (Real.exp_pos _).le
  have hC0 : 0 ≤ Cinc * Real.exp (-gap * X) := mul_nonneg (Finset.sum_nonneg fun i _ => hterm0 i) hEgap
  refine (pi_norm_le_iff_of_nonneg hC0).mpr fun i => ?_
  have hzBd : z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe :=
    ⟨hz.1, hz.2.1, rBd i _ _ hz.2.2⟩
  have hzHc : z ∈ (fam.test q).admittedRegion (Hc i) sign j .fringe := ⟨hz.1, hz.2.1, rHc i _ _ hz.2.2⟩
  have hP : (0 : ℝ) ∉ (trunc i).terms.filter (0 < ·) := by
    simp only [Finset.mem_filter, lt_irrefl, and_false, not_false_eq_true]
  show ‖((E i q).raw sign ⟨j.castSucc, 0⟩).jet [] z - ((E i q).raw sign (PacketLabel.child j 0 0)).jet [] z‖ ≤ _
  rw [zero_prefix_sub_zero_child (E i q) sign j Mb _ hP z]
  have hrem : ‖transitionRemainderJet (E i q) ⟨sign, j, 0, Mb⟩ (insert 0 ((trunc i).terms.filter (0 < ·))) [] z‖ ≤
      Kc i * Real.exp (-gap * X) := by
    have h0 : 0 ≤ Mb := le_trans zero_le_one hMb
    rw [transitionRemainderJet_insert_zero (E i q) (⟨sign, j, 0, Mb⟩ : TransitionRequest m) (trunc i) h0 []
      (fun hn => zero i q z hzBd hn)]
    refine (hcl i q z hzHc [] (words [] (Nat.zero_le _))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hKc i))
    have := mul_le_mul_of_nonneg_right hgap_le_Mb hX
    change -Mb * X ≤ -gap * X
    linarith
  have hsum : ‖∑ c ∈ (trunc i).terms.filter (0 < ·), ((wordSplits []).map fun qp =>
      transitionWeightJet (E i q) sign j c qp.1 z * ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
      ((trunc i).terms.filter (0 < ·)).card * Mc * Real.exp (-gap * X) := by
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ c ∈ (trunc i).terms.filter (0 < ·), ‖((wordSplits []).map fun qp =>
        transitionWeightJet (E i q) sign j c qp.1 z * ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
        Mc * Real.exp (-gap * X) := by
      intro c hc
      refine (hw q i c hc z hzBd (rHw _ _ hz.2.2) [] (Nat.zero_le _)).trans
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

/-- The weighted positive children at a loss rate give them at every larger rate, on the owning fringe where the own
scale has a nonnegative real part. -/
theorem weighted_rate_mono (sign : Bool) (j : Fin m) {Mb : ℝ}
    (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions) (N : ℕ) {ρ₀ ρ : ℝ} (hρ : ρ₀ ≤ ρ)
    (weighted : ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ₀) * (((fam.test q).geometry.determination sign j).scale j z).re)) :
    ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧
      (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q i, ∀ c ∈ ((Bd i).transition _ ht).truncation.terms.filter (0 < ·),
        ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          ‖((wordSplits w).map fun qp => transitionWeightJet (E i q) sign j c qp.1 z *
            ((E i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Mc, Hw, hMc, hHw, hw⟩ := weighted
  refine ⟨Mc, Hw, hMc, hHw, fun q i c hc z hz hr w hwl => (hw q i c hc z hz hr w hwl).trans ?_⟩
  have hdom := (fam.test q).admittedRegion_subset_domain (Bd i).threshold sign j .fringe hz
  have hX := (scale_re_pos_of_room (fam.test q).geometry (le_refl j) hdom).le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMc
  have := mul_le_mul_of_nonneg_right hρ hX
  linarith

/-- The rate at which the weighted positive children of the owning transition are asked: at most half the least
positive child exponent `cg` and at most the owning loss rate at the gap `min (cg / 2) 1`. It reads the operation, the
budget, the word length and `cg` only. -/
def owningChildRate (H : RegularOperation A B) (M : ℝ) (N : ℕ) (cg : ℝ) : ℝ :=
  min (cg / 2) (owningLossRate H (ordinaryLimitTuple B (fun j => (b j : ℂ))) (admissionBall H) M N cg (min (cg / 2) 1))

theorem owningChildRate_pos (H : RegularOperation A B) (M : ℝ) (N : ℕ) {cg : ℝ} (hcg : 0 < cg) :
    0 < owningChildRate H M N cg :=
  lt_min (half_pos hcg) (owningLossRate_pos H _ _ _ _ _ _)

/-- **The members' owning data from their cleaned transitions and weighted children.** As
`owningMemberInputs_of_parts`, with the increment of the zero prefixes derived at the gap `min (cg / 2) 1` of the
truncations (`zero_prefix_increment`): given the cleaned transitions, the domain of an absent zero child and the
weighted positive children at the one rate `owningChildRate`, fixed by the truncations, the budget and the word length. -/
theorem owningMemberInputs_of_cleaned (H : RegularOperation A B) (sign : Bool) (j : Fin m) {M Mb : ℝ}
    (hMb : max 0 M + 1 ≤ Mb) (ht : (⟨sign, j, 0, Mb⟩ : TransitionRequest m) ∈ O.transitions)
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
              Mc * Real.exp (-(c - owningChildRate H M (R'.derivatives.sup List.length)
                (childrenGap (fun i => ((Bd i).transition _ ht).truncation))) *
                (((fam.test q).geometry.determination sign j).scale j z).re)) :
    OwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j M := by
  have hMb1 : 1 ≤ Mb := by
    have := le_max_left 0 M
    linarith
  obtain ⟨hcg, -⟩ := childrenGap_spec (fun i => ((Bd i).transition _ ht).truncation)
  obtain ⟨Hi, Cinc, hHi, hinc⟩ := zero_prefix_increment fam E Bd sign j hMb1 ht words zero cleaned
    (weighted_rate_mono fam E Bd sign j ht _ (min_le_left _ _) weighted)
  exact owningMemberInputs_of_parts fam h htay E Bd H sign j hMb ht words zero cleaned
    (lt_min (half_pos hcg) one_pos) ⟨Hi, Cinc, hHi, hinc⟩
    (weighted_rate_mono fam E Bd sign j ht _ (min_le_right _ _) weighted)

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.transition_parent_atom
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.transition_child_atom
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.transition_paid_domains
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.transitionWeightJet_weaken
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.transitionRemainderJet_weaken
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_of_parts
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.zero_prefix_sub_zero_child
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.zero_prefix_increment
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.weighted_rate_mono
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningChildRate_pos
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.owningMemberInputs_of_cleaned
