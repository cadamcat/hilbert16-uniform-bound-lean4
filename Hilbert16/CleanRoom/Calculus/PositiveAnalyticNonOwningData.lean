import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLastBand
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowing
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowingThreshold
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTerminalChildren
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWeightedChildren
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.FormalArray
/-! # The members' non-owning data at every band

The members' data for the transition of a nonzero prefix (`PositiveAnalytic.NonOwningMemberInputs`) on the weakening of
a family on which every member has differentiated bounds at its transitions at the member prefixes, cut canonically.
The domain of an absent zero child at a member prefix follows from its demand, by the coverage of the bounds
(`PositiveAnalytic.nonOwningZero_of_demand`). Below the last band the weighted canonical children at every member prefix
lose at most the one rate `PositiveAnalytic.memberChildRate` by the growth of the members, where the children are
demanded on the owning fringe in the request of the growth and the side weight is at least four times the growth
constant over that rate (`PositiveAnalytic.nonOwningMemberInputs_of_growth`). At the last band the children of every
prefix are terminal labels, bounded where the room of the request fits their coefficients, so their weighted children
lose at most any positive rate (`PositiveAnalytic.weighted_terminal_children_at`); there the cleaned transition at the
zero prefix holds for positive members (`PositiveAnalytic.cleaned_last`), and the non-owning data follow from the
positivity, the fit of the room and the demand of the zero children alone (`PositiveAnalytic.nonOwningMemberInputs_last`).
Together: `PositiveAnalytic.nonOwningMemberInputs_of_band`.
Source: `04-calculus.tex:95–109,141–158,291–306,407–415,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### The terminal children at a prefix -/

section Member

variable {K : PacketCore Tag F n b} {O : PacketRequest m n k b} {ι : Type} {fam : ControlledPacketTests F b O ι}
  {E : ∀ q, PacketEvaluation K (fam.test q)}

/-- **The weighted terminal children at a prefix.** At the last band, where the room of the request fits the
coefficients of the children of the truncation of a requested transition `⟨sign, j, α, Mb⟩`, its weighted children lose
at most any positive rate `ρ` of their exponents along every requested word, past one threshold in the expressions of the
family. -/
theorem weighted_terminal_children_at (Bd : DifferentiatedPacketBounds fam E) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 = m) {α : Space j.val} {Mb : ℝ} (ht : (⟨sign, j, α, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    {ρ : ℝ} (hρ : 0 < ρ)
    (fits : ∀ c ∈ (Bd.transition _ ht).truncation.terms, ∀ h : (PacketLabel.child j α c).1 = Fin.last m,
      closure O.ordinary.larger ⊆ (K.coefficient sign ((PacketLabel.child j α c).terminalExponent h)).domain) :
    ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧ (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ (Bd.transition _ ht).truncation.terms,
        ∀ z ∈ (fam.test q).admittedRegion Bd.threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
            ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  obtain ⟨M, M0, bound⟩ := exists_terminal_child_bound (fam := fam) (E := E) sign j hj α _ fits
  have hη : 0 < ρ / 2 := half_pos hρ
  have narrowed : ∀ q, ∀ c ∈ (Bd.transition _ ht).truncation.terms,
      ∀ z ∈ (fam.test q).admittedRegion Bd.threshold sign j .fringe, ∀ word ∈ O.derivatives,
        ‖((E q).raw sign (PacketLabel.child j α c)).jet word z‖ ≤
          M * Real.exp (ρ / 2 * (((fam.test q).geometry.determination sign j).scale j z).re) := by
    intro q c hc z hz word hword
    have room := (fam.test q).admittedRegion_subset_domain Bd.threshold sign j .fringe hz
    have dom : z ∈ (E q).domain sign (PacketLabel.child j α c) :=
      (transition_paid_domains (⟨sign, j, α, Mb⟩ : TransitionRequest m) _
        ((Bd.transition _ ht).evaluation q) hz).2 c hc
    have hX := (scale_re_pos_of_room (fam.test q).geometry (le_refl j) room).le
    calc ‖((E q).raw sign (PacketLabel.child j α c)).jet word z‖ ≤ M := bound q c hc sign j z room dom word hword
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * Real.exp (ρ / 2 * (((fam.test q).geometry.determination sign j).scale j z).re) :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hη.le hX)) M0
  obtain ⟨Mc, Hw, hMc, hHw, hw⟩ :=
    weighted_children_of_narrowed Bd sign j α _ hη M0 Bd.threshold_expressions narrowed
  refine ⟨Mc, Hw, hMc, hHw, fun q c hc z hz hr w hw' => ?_⟩
  have hbound := hw q c hc z hz hr w hw'
  rwa [show 2 * (ρ / 2) = ρ by ring] at hbound

end Member

/-! ### The members -/

variable {C : PacketCore Tag F n b} {s : ℕ} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- **The domain of the zero children from their demand.** Where the zero child of every member prefix is demanded in
the family's request on the admitted owning fringe past the threshold of a member's bounds, it is evaluated there, by
the coverage of the bounds, also where it is not a child. -/
theorem nonOwningZero_of_demand (sign : Bool) (j : Fin m) {μ : Space j.val}
    (demand : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        (fam.test q).MainDemandAt O sign (PacketLabel.child j ν 0) z) :
    ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0) :=
  fun i q ν hν z hz _ => ((Bd i).coverage q z hz.2).1 sign _ (demand i q ν hν z hz)

/-- **The members' non-owning data below the last band, from their growth.** Below the last band, on the weakening of a
family on which every member has differentiated bounds at its transitions `⟨sign, j, ν, memberBudget⟩` at every member
prefix `ν`, cut canonically, with the retained children `S` of the output below `max 0 M + 1` and every word up to the
weakened request's longest: the members' non-owning data hold, given the cleaned transitions at the zero prefix, the
domain of an absent zero child at the member prefixes, label growth of every member at a request `L` asking every word
of the family's request, the canonical children at every member prefix demanded in `L` on the owning fringe past a
threshold of the family, and side weights of the tests at least four times the growth constant over the rate
`memberChildRate`. -/
theorem nonOwningMemberInputs_of_growth (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)
    (H : RegularOperation A B) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m) {μ : Space j.val} {M : ℝ}
    {S : Finset ℝ} (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (hcanon : ∀ i ν (hν : ν ∈ sourcePrefixes A sign j.castSucc μ),
      ((Bd i).transition _ (htr ν hν)).truncation.terms =
        (sourcePrefixTruncation (A.core i).tree sign j ν (memberBudget A ⟨sign, j, μ, M⟩)).terms)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zeroAt : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, μ, M⟩⟩
        (sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, μ, M⟩)).terms Kc Hc)
    {L : PacketRequest m n k b} {Kg : ℝ} (G : ∀ i, PacketLabelGrowth fam (E i) L Kg) (hKg : 0 ≤ Kg)
    (wordsL : O.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (demand : ∀ i q, ∀ α ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
      ∀ z ∈ (fam.test q).admittedRegion Hd sign j .fringe,
        (fam.test q).MainDemandAt L sign (PacketLabel.child j α c) z)
    (side : ∀ q, 4 * Kg ≤ memberChildRate H S sign j μ M (R'.derivatives.sup List.length) *
      (fam.test q).geometry.sideWeight) :
    NonOwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j μ M S :=
  nonOwningMemberInputs_of_parts fam h htay E Bd H hS htr hcanon words zeroAt cleaned fun i α hα =>
    weighted_children_of_growth fam (Bd i) (G i) hKg sign j hj α
      (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms
      (memberChildRate_pos H S sign j μ M _) wordsL hHd (fun q c hc z hz => demand i q α hα c hc z hz) side

/-- **The members' non-owning data at the last band, from the terminal children.** As
`nonOwningMemberInputs_of_growth`, at the last band, with the growth, the demand of the children and the side weights
replaced by the fit of the room of the request to the coefficients of the canonical children at every member prefix. -/
theorem nonOwningMemberInputs_terminal (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)
    (H : RegularOperation A B) {sign : Bool} {j : Fin m} (hj : j.val + 1 = m) {μ : Space j.val} {M : ℝ}
    {S : Finset ℝ} (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (hcanon : ∀ i ν (hν : ν ∈ sourcePrefixes A sign j.castSucc μ),
      ((Bd i).transition _ (htr ν hν)).truncation.terms =
        (sourcePrefixTruncation (A.core i).tree sign j ν (memberBudget A ⟨sign, j, μ, M⟩)).terms)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zeroAt : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0))
    (cleaned : ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, μ, M⟩⟩
        (sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, μ, M⟩)).terms Kc Hc)
    (fits : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
      ∀ hc : (PacketLabel.child j α c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j α c).terminalExponent hc)).domain) :
    NonOwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j μ M S :=
  nonOwningMemberInputs_of_parts fam h htay E Bd H hS htr hcanon words zeroAt cleaned fun i α hα => by
    obtain ⟨Mc, Hw, hMc, hHw, hw⟩ := weighted_terminal_children_at (Bd i) sign j hj (htr α hα)
      (memberChildRate_pos H S sign j μ M (R'.derivatives.sup List.length))
      (fun c hc => fits i α hα c (by rw [← hcanon i α hα]; exact hc))
    exact ⟨Mc, Hw, hMc, hHw, fun q c hc z hz hr w hw' => hw q c (by rw [hcanon i α hα]; exact hc) z hz hr w hw'⟩

/-- **The members' non-owning data at the last band.** At the last band, for positive members, the members' non-owning
data hold where the zero children of the member prefixes are demanded on the owning fringe and the room of the request
fits the coefficients of the canonical children at every member prefix: the cleaned transition at the zero prefix is
`cleaned_last`. -/
theorem nonOwningMemberInputs_last (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)
    (H : RegularOperation A B) {sign : Bool} {j : Fin m} (hj : j.val + 1 = m) {μ : Space j.val} {M : ℝ}
    {S : Finset ℝ} (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (hcanon : ∀ i ν (hν : ν ∈ sourcePrefixes A sign j.castSucc μ),
      ((Bd i).transition _ (htr ν hν)).truncation.terms =
        (sourcePrefixTruncation (A.core i).tree sign j ν (memberBudget A ⟨sign, j, μ, M⟩)).terms)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (positive : ∀ i, (A.core i).tree.array.IsPositive)
    (zeroDemand : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        (fam.test q).MainDemandAt O sign (PacketLabel.child j ν 0) z)
    (fits : ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
      ∀ hc : (PacketLabel.child j α c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j α c).terminalExponent hc)).domain) :
    NonOwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j μ M S := by
  have h0src := zero_mem_sourcePrefixes A sign j.castSucc μ
  refine nonOwningMemberInputs_terminal fam E Bd h htay H hj hS htr hcanon words
    (nonOwningZero_of_demand fam E Bd sign j zeroDemand) (fun i => ?_) fits
  obtain ⟨Kc, Hc, hKc, hHc, hcl⟩ := cleaned_last fam E Bd sign j hj (htr 0 h0src) positive
    (fun i c hc _ => fits i 0 h0src c (by rw [← hcanon i 0 h0src]; exact hc)) i
  refine ⟨Kc, Hc, hKc, hHc, ?_⟩
  rw [← hcanon i 0 h0src]
  exact hcl

/-- **The members' non-owning data at every band.** As `nonOwningMemberInputs_of_growth` below the last band and as
`nonOwningMemberInputs_last` at the last band: the cleaned transitions, the growth, the demand of the children and the
side weights are read below the last band only, the positivity of the members and the fit of the room to the
coefficients of the children at the last band only. -/
theorem nonOwningMemberInputs_of_band (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)
    (H : RegularOperation A B) {sign : Bool} {j : Fin m} {μ : Space j.val} {M : ℝ}
    {S : Finset ℝ} (hS : ∀ c ∈ S, c < max 0 M + 1)
    (htr : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions)
    (hcanon : ∀ i ν (hν : ν ∈ sourcePrefixes A sign j.castSucc μ),
      ((Bd i).transition _ (htr ν hν)).truncation.terms =
        (sourcePrefixTruncation (A.core i).tree sign j ν (memberBudget A ⟨sign, j, μ, M⟩)).terms)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zeroDemand : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        (fam.test q).MainDemandAt O sign (PacketLabel.child j ν 0) z)
    (cleaned : j.val + 1 < m → ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨sign, j, 0, memberBudget A ⟨sign, j, μ, M⟩⟩
        (sourcePrefixTruncation (A.core i).tree sign j 0 (memberBudget A ⟨sign, j, μ, M⟩)).terms Kc Hc)
    {L : PacketRequest m n k b} {Kg : ℝ} (G : ∀ i, PacketLabelGrowth fam (E i) L Kg) (hKg : 0 ≤ Kg)
    (wordsL : O.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (demand : j.val + 1 < m → ∀ i q, ∀ α ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
      ∀ z ∈ (fam.test q).admittedRegion Hd sign j .fringe,
        (fam.test q).MainDemandAt L sign (PacketLabel.child j α c) z)
    (side : j.val + 1 < m → ∀ q, 4 * Kg ≤ memberChildRate H S sign j μ M (R'.derivatives.sup List.length) *
      (fam.test q).geometry.sideWeight)
    (positive : j.val + 1 = m → ∀ i, (A.core i).tree.array.IsPositive)
    (fits : j.val + 1 = m → ∀ i, ∀ α ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree sign j α (memberBudget A ⟨sign, j, μ, M⟩)).terms,
      ∀ hc : (PacketLabel.child j α c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient sign ((PacketLabel.child j α c).terminalExponent hc)).domain) :
    NonOwningMemberInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H sign j μ M S := by
  rcases Nat.lt_or_ge (j.val + 1) m with hj | hj
  · exact nonOwningMemberInputs_of_growth fam E Bd h htay H hj hS htr hcanon words
      (nonOwningZero_of_demand fam E Bd sign j zeroDemand) (cleaned hj) G hKg wordsL hHd (demand hj) (side hj)
  · have hj' : j.val + 1 = m := by
      have := j.isLt
      omega
    exact nonOwningMemberInputs_last fam E Bd h htay H hj' hS htr hcanon words (positive hj') zeroDemand (fits hj')

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.weighted_terminal_children_at
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningZero_of_demand
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningMemberInputs_of_growth
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningMemberInputs_terminal
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningMemberInputs_last
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.nonOwningMemberInputs_of_band
