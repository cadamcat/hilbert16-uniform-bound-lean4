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
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberCutData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningCut
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.Retest.FormalArray
/-! # The members' transition data for a list of transitions

The members' transition data for a list of transitions of the output (`PositiveAnalytic.MemberTransitionInputs`): at
every transition of zero prefix the owning data at the canonical cut (`PositiveAnalytic.owningMemberInputs_at_band`), at
every other one the non-owning data at the members' cuts (`PositiveAnalytic.nonOwningMemberInputs_at_band`), on the
weakening of a family on which the members have differentiated bounds at the members' transitions of the list. The rates
of the weighted children are fixed by the trees, the operation, the budget and the longest word, per transition
(`PositiveAnalytic.memberSideRate`), and their least over the list (`PositiveAnalytic.listSideRate`) is one positive
number of the request: one side weight at least four times the growth constant over it pays every transition below the
last band (`PositiveAnalytic.memberTransitionInputs_of_bounds`).
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,494–499,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

theorem foldr_min_one_le {l : List ℝ} {x : ℝ} (hx : x ∈ l) : l.foldr min 1 ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

theorem foldr_min_one_pos {l : List ℝ} (h : ∀ x ∈ l, 0 < x) : 0 < l.foldr min 1 := by
  induction l with
  | nil => exact one_pos
  | cons a l ih =>
    exact lt_min (h a (List.mem_cons.mpr (Or.inl rfl))) (ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))

variable {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

open Classical in
/-- **The rate of the members' children at a transition of the output**: `owningCutRate` at a transition of zero
prefix, `memberChildRate` with the retained children `S` at any other one. -/
def memberSideRate (H : RegularOperation A B) (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ)
    (N : ℕ) (t : TransitionRequest m) : ℝ :=
  if t.prefixValues = 0 then owningCutRate H t.sign t.band t.budget N
  else memberChildRate H (S t.sign t.band t.prefixValues t.budget) t.sign t.band t.prefixValues t.budget N

theorem memberSideRate_pos (H : RegularOperation A B) (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ)
    (N : ℕ) (t : TransitionRequest m) : 0 < memberSideRate H S N t := by
  unfold memberSideRate
  split_ifs
  · exact owningCutRate_pos _ _ _ _ _
  · exact memberChildRate_pos _ _ _ _ _ _ _

theorem memberSideRate_zero (H : RegularOperation A B)
    (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ) (N : ℕ) (sign : Bool) (j : Fin m) (M : ℝ) :
    memberSideRate H S N ⟨sign, j, 0, M⟩ = owningCutRate H sign j M N := by
  unfold memberSideRate
  exact if_pos rfl

theorem memberSideRate_ne (H : RegularOperation A B)
    (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ) (N : ℕ) {sign : Bool} {j : Fin m}
    {μ : Space j.val} (M : ℝ) (h0 : μ ≠ 0) :
    memberSideRate H S N ⟨sign, j, μ, M⟩ = memberChildRate H (S sign j μ M) sign j μ M N := by
  unfold memberSideRate
  exact if_neg h0

/-- **The rate of the members' children for a list of transitions**: the least of `memberSideRate` over the list, and
one for the empty list. -/
def listSideRate (H : RegularOperation A B) (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ)
    (N : ℕ) (T : List (TransitionRequest m)) : ℝ :=
  (T.map (memberSideRate H S N)).foldr min 1

theorem listSideRate_pos (H : RegularOperation A B)
    (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ) (N : ℕ) (T : List (TransitionRequest m)) :
    0 < listSideRate H S N T :=
  foldr_min_one_pos fun x hx => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    exact memberSideRate_pos H S N t

theorem listSideRate_le (H : RegularOperation A B)
    (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ) (N : ℕ) {T : List (TransitionRequest m)}
    {t : TransitionRequest m} (ht : t ∈ T) : listSideRate H S N T ≤ memberSideRate H S N t :=
  foldr_min_one_le (List.mem_map.mpr ⟨t, ht, rfl⟩)

variable {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

variable {R' : PacketRequest m n k b} (h : R'.Refines O) (htay : R'.taylorOrder = O.taylorOrder)

/-- **The members' transition data for a list of transitions.** On the weakening of a family on which every member has
differentiated bounds at every member transition of every transition of a list `T`, at any cuts, with the retained
children `S` of the output below `max 0 M + 1` and every word up to the weakened request's longest: the members'
transition data for `T` hold, given
* the zero children of the member prefixes demanded in the family's request on the owning fringe;
* below the last band: the members' cleaned transitions at their cuts at the zero prefix, label growth at a request `L`
  asking every word of the family's request, the canonical children of the member prefixes demanded in `L` on the
  owning fringe, and side weights at least four times the growth constant over `listSideRate`;
* at the last band: positive members, and the room of the request fitting the coefficients of the canonical children
  of the member prefixes. -/
theorem memberTransitionInputs_of_bounds (H : RegularOperation A B)
    (S : ∀ (sign : Bool) (j : Fin m), Space j.val → ℝ → Finset ℝ) (T : List (TransitionRequest m))
    (hS : ∀ t ∈ T, ∀ c ∈ S t.sign t.band t.prefixValues t.budget, c < max 0 t.budget + 1)
    (htr : ∀ t ∈ T, ∀ t' ∈ memberTransitions A t, t' ∈ O.transitions)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R'.derivatives.sup List.length → w ∈ O.derivatives)
    (zeroDemand : ∀ t ∈ T, ∀ i q, ∀ ν ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold t.sign t.band .fringe,
        (fam.test q).MainDemandAt O t.sign (PacketLabel.child t.band ν 0) z)
    (cleaned : ∀ t (ht : t ∈ T), t.band.val + 1 < m → ∀ i, ∃ (Kc : ℝ) (Hc : RateThreshold m), 0 ≤ Kc ∧
      (∀ e ∈ Hc.comparisons, ∃ u ∈ fam.threshold.comparisons, e.1 = u.1) ∧
      Cleanup.CleanedTransition fam (E i) ⟨t.sign, t.band, 0, memberBudget A t⟩
        ((Bd i).transition _ (htr t ht _ (zero_mem_memberTransitions (A := A) t))).truncation.terms Kc Hc)
    {L : PacketRequest m n k b} {Kg : ℝ} (G : ∀ i, PacketLabelGrowth fam (E i) L Kg) (hKg : 0 ≤ Kg)
    (wordsL : O.derivatives ⊆ L.derivatives) {Hd : RateThreshold m}
    (hHd : ∀ e ∈ Hd.comparisons, ∃ u ∈ fam.threshold.comparisons, e.1 = u.1)
    (demand : ∀ t ∈ T, t.band.val + 1 < m → ∀ i q, ∀ α ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree t.sign t.band α (memberBudget A t)).terms,
      ∀ z ∈ (fam.test q).admittedRegion Hd t.sign t.band .fringe,
        (fam.test q).MainDemandAt L t.sign (PacketLabel.child t.band α c) z)
    (side : ∀ q, 4 * Kg ≤ listSideRate H S (R'.derivatives.sup List.length) T * (fam.test q).geometry.sideWeight)
    (positive : ∀ t ∈ T, t.band.val + 1 = m → ∀ i, (A.core i).tree.array.IsPositive)
    (fits : ∀ t ∈ T, t.band.val + 1 = m → ∀ i, ∀ α ∈ sourcePrefixes A t.sign t.band.castSucc t.prefixValues,
      ∀ c ∈ (sourcePrefixTruncation (A.core i).tree t.sign t.band α (memberBudget A t)).terms,
      ∀ hc : (PacketLabel.child t.band α c).1 = Fin.last m,
        closure O.ordinary.larger ⊆
          ((A.core i).coefficient t.sign ((PacketLabel.child t.band α c).terminalExponent hc)).domain) :
    MemberTransitionInputs (fam.weaken h htay) (fun i q => (E i q).weaken h) H S T := by
  rintro ⟨sign, j, μ, M⟩ ht
  have htrν : ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      (⟨sign, j, ν, memberBudget A ⟨sign, j, μ, M⟩⟩ : TransitionRequest m) ∈ O.transitions :=
    fun ν hν => htr _ ht _ (List.mem_map.mpr ⟨ν, Finset.mem_toList.mpr hν, rfl⟩)
  have hside : ∀ q, 4 * Kg ≤ memberSideRate H S (R'.derivatives.sup List.length) ⟨sign, j, μ, M⟩ *
      (fam.test q).geometry.sideWeight := fun q =>
    (side q).trans (mul_le_mul_of_nonneg_right (listSideRate_le H S _ ht) (fam.test q).geometry.sideWeight_positive.le)
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · change μ = 0 at h0
    subst h0
    have h0src := zero_mem_sourcePrefixes A sign j.castSucc 0
    have hside' : ∀ q, 4 * Kg ≤ owningCutRate H sign j M (R'.derivatives.sup List.length) *
        (fam.test q).geometry.sideWeight := fun q => by
      have hq := hside q
      rw [memberSideRate_zero] at hq
      exact hq
    exact owningMemberInputs_at_band fam E Bd h htay H (htrν 0 h0src) words
      (fun i q z hz => zeroDemand _ ht i q 0 h0src z hz) (cleaned _ ht) G hKg wordsL hHd
      (fun hj i q c hc z hz => demand _ ht hj i q 0 h0src c hc z hz) (fun _ => hside') (positive _ ht)
      (fun hj i c hc => fits _ ht hj i 0 h0src c hc)
  · change μ ≠ 0 at h0
    have hside' : ∀ q, 4 * Kg ≤ memberChildRate H (S sign j μ M) sign j μ M (R'.derivatives.sup List.length) *
        (fam.test q).geometry.sideWeight := fun q => by
      have hq := hside q
      rw [memberSideRate_ne H S _ M h0] at hq
      exact hq
    exact nonOwningMemberInputs_at_band fam E Bd h htay H (hS _ ht) htrν words (zeroDemand _ ht) (cleaned _ ht)
      G hKg wordsL hHd (demand _ ht) (fun _ => hside') (positive _ ht) (fits _ ht)

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.foldr_min_one_le
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.foldr_min_one_pos
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberSideRate_pos
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberSideRate_zero
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberSideRate_ne
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.listSideRate_pos
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.listSideRate_le
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.memberTransitionInputs_of_bounds
