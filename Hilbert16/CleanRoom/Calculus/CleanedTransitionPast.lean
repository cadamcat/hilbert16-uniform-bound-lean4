import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CleanedTransitionOn
import Hilbert16.CleanRoom.Calculus.FringeInner
import Hilbert16.CleanRoom.Calculus.ZeroLeafWords
import Hilbert16.ExponentialMonomial.MonomialEstimates
/-! # The cleaned transitions past a distance from the cut, from the leaf on the inner part

The cleaned transition of `CleanedTransitions` at the points at least `D₀` past the cut of their member. The decay of
the deleted children is asked only there, and on a family whose band angle is at most half of `θ`, whose side weight
is at least `A₁` and whose side power is `2`, the fringe far out lies in the inner part at `θ` and `A₁`, so the leaf on
the inner part (`ZeroSubtreeChildDecayInnerPast`) gives it. The reader pays `D₀` by reading the members on the family
with earlier anchors.
Source: `03-separation.tex:50–56`; `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Cleanup

variable {Tag : Type} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The cleaned transition of a family past the distance `D₀` from the cuts: on the owning fringe past the threshold
`H`, at the points at least `D₀` past the cut of their member, the transition with the negative local exponents of
`terms` deleted has, along every requested word, a remainder at most `K exp (-budget Re Z_j)`. -/
def CleanedTransitionPast (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (t : TransitionRequest m) (terms : Finset ℝ) (K : ℝ) (H : RateThreshold m) (D₀ : ℝ) : Prop :=
  ∀ i, ∀ z ∈ (A.test i).admittedRegion H t.sign t.band .fringe, (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re →
    ∀ word ∈ R.derivatives,
      ‖transitionRemainderJet (E i) t (terms.filter (0 ≤ ·)) word z‖ ≤
        K * Real.exp (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)

/-- **The cleaned transition past a distance from the cut.** As `cleanedTransition_of_childDecay`, with the decay of
the deleted children only at the points at least `D₀` past the cut of their member, and the cleaned transition there. -/
theorem cleanedTransitionPast_of_childDecay {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {c₀ K₀ θ κ : ℝ} {H₀ : RateThreshold m} (hc₀ : 0 ≤ c₀) (hK₀ : 0 ≤ K₀)
    (H₀_expressions : ∀ e ∈ H₀.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (D₀ : ℝ)
    (decay : ∀ i, ∀ z ∈ (A.test i).admittedRegion H₀ t.sign t.band .fringe,
      (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re → ∀ a ∈ (B.transition t ht).truncation.terms, a < 0 →
      ∀ u ∈ R.derivatives, ‖((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z‖ ≤
        K₀ * Real.exp (-c₀ * (A.test i).path.joinCost t.band z.re))
    (hκ : ∀ a ∈ (B.transition t ht).truncation.terms, a < 0 → t.budget + 1 - a ≤ κ)
    (angles : ∀ i, (A.test i).geometry.epsilon t.band ≤ θ) (hθ : 2 * θ * κ ≤ c₀) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      CleanedTransitionPast A E t (B.transition t ht).truncation.terms K H D₀ := by
  obtain ⟨K, H, nonnegative, names, estimates⟩ := cleanedTransitionOn_of_childDecay B ht hc₀ hK₀
    H₀_expressions (fun i z => (A.test i).workingAnchor - R.backstep + D₀ ≤ z.re)
    (fun _ => True) (fun _ _ _ _ => trivial)
    (fun i z hz past a ha neg u hu _ => decay i z hz past a ha neg u hu) hκ angles hθ
  exact ⟨K, H, nonnegative, names, fun i z hz past w hw => estimates i z hz past w hw trivial⟩

/-- In a controlled family one logarithm threshold puts the points of the forward range where the common flag error is
below one. -/
theorem exists_far_error_lt_one (A : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).fringe →
      (A.test i).workingAnchor - R.backstep ≤ z.re → H.Ready (A.test i).path z.re →
      (A.test i).geometry.error.value z.re < 1 := by
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨⟨[]⟩, fun e he => by simp at he, fun i sign j => j.elim0⟩
  let s : Fin m := ⟨m - 1, by omega⟩
  refine ⟨⟨[(RateExpression.logarithm s, Real.exp U)]⟩, fun e he => ?_, fun i sign j z hz hback ready => ?_⟩
  · rw [List.mem_singleton] at he
    subst he
    obtain ⟨d, hd, same⟩ := A.logarithm_comparisons s
    exact ⟨d, hd, same.symm⟩
  have h1 := ready _ (List.mem_singleton_self _)
  change Real.exp U ≤ (A.test i).path.referenceLog s z.re at h1
  have hsmall : (A.test i).path.smallestNode = s := by
    have := (A.test i).path.smallest_last
    exact Fin.ext (by simp only [s]; omega)
  have hstart : (A.test i).path.start < z.re := by
    have := hz.1.1
    rw [(A.test i).geometry.common_start sign j] at this
    exact lt_of_le_of_lt (A.test i).geometry.path_start this
  rw [← hsmall, (A.test i).path.smallest_log z.re hstart] at h1
  have hU' : U ≤ z.re := Real.exp_le_exp.mp h1
  exact (A.geometry_error_bound i z.re hback).trans_lt (hU z.re hU')

/-- **The cleaned transition past a distance from the cut, from the leaf on the inner part.** At a requested
zero-prefix transition of a family with differentiated bounds, the decay of the deleted children along every requested
word on the inner part at `θ` and `A₁` past `D₀`, at the rate `c₀`, gives the cleaned transition past `D₀` with one
constant and one threshold in the expressions of the family, once the band angles of the family are at most `θ'` with
`2 θ' ≤ θ` and `2 θ' κ ≤ c₀`, `κ` above `budget + 1 - a` for the negative terms `a`, the side weights are at least
`A₁` and the side powers are `2`. -/
theorem cleanedTransitionPast_of_inner {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {t : TransitionRequest m} (ht : t ∈ R.transitions)
    {θ A₁ c₀ K₀ θ' κ D₀ : ℝ} {H₀ : RateThreshold m} (hc₀ : 0 ≤ c₀) (hK₀ : 0 ≤ K₀)
    (H₀_expressions : ∀ e ∈ H₀.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1)
    (decay : ZeroSubtreeChildDecayInnerPast A E t (B.transition t ht).truncation.terms θ A₁ c₀ K₀ H₀ D₀)
    (hκ : ∀ a ∈ (B.transition t ht).truncation.terms, a < 0 → t.budget + 1 - a ≤ κ)
    (angles : ∀ i, (A.test i).geometry.epsilon t.band ≤ θ') (hθθ : 2 * θ' ≤ θ) (hθ : 2 * θ' * κ ≤ c₀)
    (weights : ∀ i, A₁ ≤ (A.test i).geometry.sideWeight) (powers : ∀ i, (A.test i).geometry.sidePower = 2) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ s ∈ A.threshold.comparisons, e.1 = s.1) ∧
      CleanedTransitionPast A E t (B.transition t ht).truncation.terms K H D₀ := by
  obtain ⟨He, He_expr, herr⟩ := exists_far_error_lt_one A
  let H₁ : RateThreshold m := ⟨H₀.comparisons ++ He.comparisons⟩
  refine cleanedTransitionPast_of_childDecay B ht (H₀ := H₁) hc₀ hK₀ ?_ D₀ ?_ hκ angles hθ
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact H₀_expressions e h1
    · exact He_expr e h2
  · intro i z hz hpast a ha hneg u hu
    obtain ⟨fringe, back, ready⟩ := hz
    have r0 : H₀.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
    have re : He.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_right _ he)
    have hlt := herr i t.sign t.band z fringe back re
    have hinner : InnerVertical (A.test i) θ A₁ t.sign t.band z :=
      innerVertical_of_mem_fringe (A.test i) fringe hlt (by linarith [angles i]) (weights i) (powers i)
    exact decay i z ⟨fringe, back, r0⟩ hpast hinner a ha hneg u hu

end Cleanup

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.CleanedTransitionPast
#print axioms Hilbert16.CleanRoom.Cleanup.cleanedTransitionPast_of_childDecay
#print axioms Hilbert16.CleanRoom.Cleanup.exists_far_error_lt_one
#print axioms Hilbert16.CleanRoom.Cleanup.cleanedTransitionPast_of_inner
