import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticColumnGrowth
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketDesign.DerivativeCore
/-! # The cleaned remainder with the zero child kept

The owning transitions of the members are read with the zero child kept and the positive children of a truncation,
the terms `insert 0 (terms.filter (0 < ·))`. When the zero child is in the tree this is the truncation with its negative
terms deleted (`Cleanup.insert_zero_filter_pos`). When it is not, the child is absent and all its jets vanish, so
adding it to the terms does not change the remainder (`PositiveAnalytic.transitionRemainderJet_insert_absent`). Either
way the cleaned transition of a family (`Cleanup.CleanedTransition`, `04-calculus.tex:494–499`) bounds the remainder
in that form (`PositiveAnalytic.cleaned_remainder_insert_zero`).
Source: `04-calculus.tex:494–499`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The jets of an absent child vanish wherever the child is evaluated: its raw is zero on its domain. -/
theorem absent_child_jet (E : PacketEvaluation C T) {sign : Bool} {j : Fin m} {α : Space j.val} {a : ℝ}
    (ha : a ∉ C.tree.children sign j α) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ E.domain sign (PacketLabel.child j α a)) :
    (E.raw sign (PacketLabel.child j α a)).jet word z = 0 := by
  obtain ⟨W, r, _, hzW, _, hlocal⟩ := (E.raw sign (PacketLabel.child j α a)).locally_represented z hz
  rw [(hlocal z ⟨hzW, hz⟩).2 word]
  exact (Hilbert16.PacketDesign.complexIndependentJet_eqOn
    ((C.raw sign (PacketLabel.child j α a)).domain_open r)
    (fun x hx => C.absent_raw sign j α a ha r x hx) word
    (hlocal z ⟨hzW, hz⟩).1).trans
      (congrFun (Hilbert16.PacketDesign.complexIndependentJet_zero word) (T.input z))

/-- Adding an absent child to the terms of a transition does not change its remainder at a point where the child is
evaluated. -/
theorem transitionRemainderJet_insert_absent (E : PacketEvaluation C T) (t : TransitionRequest m) (terms : Finset ℝ)
    {a : ℝ} (ha : a ∉ C.tree.children t.sign t.band t.prefixValues) (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a)) :
    transitionRemainderJet E t (insert a terms) word z = transitionRemainderJet E t terms word z := by
  classical
  by_cases hmem : a ∈ terms
  · rw [Finset.insert_eq_of_mem hmem]
  · unfold transitionRemainderJet
    rw [Finset.sum_insert hmem]
    have hzero : ((wordSplits word).map fun qp => transitionWeightJet E t.sign t.band a qp.1 z *
        (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z).sum = 0 := by
      have hpt : ∀ qp : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k)),
          transitionWeightJet E t.sign t.band a qp.1 z *
            (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z = 0 := fun qp => by
        rw [absent_child_jet E ha qp.2 hz, mul_zero]
      simp only [hpt, List.map_const', List.sum_replicate, smul_zero]
    rw [hzero, zero_add]

/-- **The remainder with the zero child kept.** For the terms of a truncation at a nonnegative budget, the remainder
over the zero child and the positive terms is the remainder with the negative terms deleted, wherever the zero child is
evaluated or is in the tree. -/
theorem transitionRemainderJet_insert_zero (E : PacketEvaluation C T) (t : TransitionRequest m) {B : ℝ}
    (τ : PrefixTruncation C.tree t.sign t.band t.prefixValues B) (hB : 0 ≤ B)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : 0 ∉ C.tree.children t.sign t.band t.prefixValues →
      z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues 0)) :
    transitionRemainderJet E t (insert 0 (τ.terms.filter (0 < ·))) word z =
      transitionRemainderJet E t (τ.terms.filter (0 ≤ ·)) word z := by
  classical
  by_cases h0 : (0 : ℝ) ∈ C.tree.children t.sign t.band t.prefixValues
  · have hterm : (0 : ℝ) ∈ τ.terms := (τ.exact_terms 0).mpr ⟨h0, hB.trans_lt τ.deeper⟩
    rw [Cleanup.insert_zero_filter_pos hterm]
  · have hterm : (0 : ℝ) ∉ τ.terms := fun h => h0 ((τ.exact_terms 0).mp h).1
    have hsame : τ.terms.filter (0 ≤ ·) = τ.terms.filter (0 < ·) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha, hnn⟩
        refine ⟨ha, lt_of_le_of_ne hnn ?_⟩
        rintro rfl
        exact hterm ha
      · rintro ⟨ha, hpos⟩
        exact ⟨ha, hpos.le⟩
    rw [hsame]
    exact transitionRemainderJet_insert_absent E t _ h0 word (hz h0)

variable {ι : Type}

/-- **The cleaned remainder in the form the owning transition reads.** A cleaned transition of a family at the terms of
a truncation at a nonnegative budget bounds, at every point of the admitted owning fringe where the zero child is
evaluated, the remainder over the zero child and the positive terms along every requested word. -/
theorem cleaned_remainder_insert_zero {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {B : ℝ} (τ : PrefixTruncation C.tree t.sign t.band t.prefixValues B) (hB : 0 ≤ B)
    {K : ℝ} {H : RateThreshold m} (cleaned : Cleanup.CleanedTransition A E t τ.terms K H)
    (zero : ∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe,
      0 ∉ C.tree.children t.sign t.band t.prefixValues →
        z ∈ (E i).domain t.sign (PacketLabel.child t.band t.prefixValues 0)) :
    ∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe, ∀ word ∈ R.derivatives,
      ‖transitionRemainderJet (E i) t (insert 0 (τ.terms.filter (0 < ·))) word z‖ ≤
        K * Real.exp (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  intro i z hz word hword
  rw [transitionRemainderJet_insert_zero (E i) t τ hB word (zero i z hz)]
  exact cleaned i z hz word hword

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.absent_child_jet
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.transitionRemainderJet_insert_absent
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.transitionRemainderJet_insert_zero
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.cleaned_remainder_insert_zero
