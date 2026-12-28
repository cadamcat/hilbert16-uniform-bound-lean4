import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularIsolationWithRemainder
import Hilbert16.CleanRoom.Calculus.AngularSelectedEarlierTerms
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.OwningSymbols.Pending.JoinCostThreshold
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The fresh seam with selected earlier children

Use the selected older collars for the same-band earlier terms.
The other non-leading terms are controlled by their gap or by an
estimate at an earlier band. Source: 03-separation.tex:959–1115,1335–1427;
04-calculus.tex:504–534.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The non-leading terms left outside the prescribed same-band schedule
and its gap. Their estimate is asked only where the actual reply has the germ. -/
def OtherCollarTerms {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W)
    (p : Fin m) (ell : Space m) (a δ κ : ℝ) (keys : Finset ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in readyFilter S.family,
    S.bounds.threshold.Ready (S.family.test x.1).path x.2 →
    (S.family.test x.1).workingAnchor - W.backstep ≤ x.2 →
    ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → t ≠ a → t ∉ keys →
      t < a + δ → t < max 0 (childBudget a) + 1 →
      ∀ z ∈ ((S.family.test x.1).geometry.room sign p).collar, z.re = x.2 →
        z ∈ (S.evaluation x.1).domain sign (PacketLabel.child p (prefixCoefficients ell p) t) →
        ‖Complex.exp (((a - t : ℝ) : ℂ) * ((S.family.test x.1).geometry.determination sign p).scale p z) *
          ((S.evaluation x.1).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖ ≤
          K * Real.exp (-(min (S.geometry.epsilon p * δ / 16) κ) * (S.family.test x.1).path.joinCost p x.2)

/-- The full demand already names every later term used for the gap estimate. -/
theorem unnamedLaterTermsVanish_of_fullChild {W : PacketRequest m n k b}
    (S : ControlledHistoryFamily D W) (p : Fin m) (ell : Space m) (a δ : ℝ) (δ0 : 0 < δ)
    {R : PacketRequest m n k b} {θ : ℝ} {θ0 : 0 < θ}
    (hrefines : (childRequestAt C R p ell a θ θ0).RefinesExceptAngles W) :
    UnnamedLaterTermsVanish S p ell a δ := by
  classical
  intro q sign t child gap budget absent
  apply False.elim
  apply absent
  apply hrefines.labels
  have after : a < t := (lt_add_of_pos_right _ δ0).trans_le gap
  have named : (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈ laterChildLabels C p ell a sign := by
    refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨?_, after⟩, rfl⟩
    exact (Set.Finite.mem_toFinset (C.tree.children_left_finite sign p (prefixCoefficients ell p)
      (max 0 (childBudget a) + 1))).mpr ⟨child, Set.mem_Iic.mpr budget.le⟩
  refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
  cases sign
  · exact Finset.mem_union.mpr (Or.inr named)
  · exact Finset.mem_union.mpr (Or.inl named)

set_option maxHeartbeats 3200000 in
/-- The same-band upgrades and the earlier-band remainder pay the
fresh join of the actual successor. -/
theorem new_join_error_atNamedContours_of_selectedAndOther
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m) (keys : Finset ℝ)
    (earlier : ∀ c ∈ keys, c < a) (U : ∀ c ∈ keys, WorkingChildUpgrade P c)
    {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAtNamed C P.request p ell a requestAngle requestAnglePos).RefinesExceptAngles W)
    {shift : ℝ} (successor : P.source.Successor shift S) (expressions : ExpressionsKept P.source.family S.family)
    (ε δ κ earlierClock : ℝ) (δ0 : 0 < δ) (κ0 : 0 < κ)
    (epsilon : S.geometry.epsilon p ≤ ε)
    (hsmall : ∀ c (hc : c ∈ keys),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    (advance : ∀ c (hc : c ∈ keys), W.backstep + (U c hc).lead ≤ shift)
    (hκ : ∀ c (hc : c ∈ keys), κ ≤ (5 / 8) * (U c hc).precision)
    (clocks : ∀ c (hc : c ∈ keys), ClockValuesAtMost (U c hc).far earlierClock)
    (boundsClock : ClockValuesAtMost S.bounds.threshold 0)
    (familyClock : ClockValuesAtMost S.family.threshold 0)
    (unnamed : UnnamedLaterTermsVanish S p ell a δ)
    (other : OtherCollarTerms S p ell a δ κ keys) :
    WorkingCutNewJoinError S p ell a hp δ κ (max (max 0 0) earlierClock) := by
  classical
  let H : RateThreshold m := ⟨keys.attach.toList.flatMap fun c => (U c.val c.property).far.comparisons⟩
  have listed : familyGate S.family H := by
    intro d hd
    obtain ⟨c, _, member⟩ := List.mem_flatMap.mp hd
    obtain ⟨old, used, same⟩ := (U c.val c.property).far_gate d member
    obtain ⟨new, known, hsame⟩ := expressions old used
    exact ⟨new, known, same.trans hsame⟩
  have bounded : ClockValuesAtMost H earlierClock := by
    intro d hd clock
    obtain ⟨c, _, member⟩ := List.mem_flatMap.mp hd
    exact clocks c.val c.property d member clock
  have taylor : 2 ≤ W.taylorOrder := (le_max_right P.request.taylorOrder 2).trans hrefines.taylor
  obtain ⟨K, hK, selected⟩ := selected_earlier_child_terms_decay_atWorkingCut P a hp keys earlier U ε hsmall
    S epsilon taylor successor advance κ κ0 hκ
  obtain ⟨M, hM, unlisted⟩ := other
  apply exists_new_join_error_atNamedContours_withRemainder P a hp S requestAnglePos hrefines H listed bounded
    boundsClock familyClock δ κ δ0 κ0
  have hzero : [] ∈ W.derivatives := hrefines.words P.coupling.control.zeroth
  apply WorkingCutRemainder.of_gap_and_other_or_zero S p ell a δ κ hp δ0 hzero _ unnamed
  refine ⟨max K M, hK.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [selected, unlisted] with x selected unlisted
  intro ready bounds forward sign t child different gap budget z collar time domain
  by_cases ht : t ∈ keys
  · have hfar : (U t ht).far.Ready (S.family.test x.1).path x.2 :=
      fun d hd => ready d (List.mem_flatMap.mpr ⟨⟨t, ht⟩, by simp, hd⟩)
    have cost0 : 0 ≤ (S.family.test x.1).path.joinCost p x.2 := by
      rw [← time, FreePath.joinCost, FreePath.scale]
      exact div_nonneg (Real.exp_pos _).le
        ((S.family.test x.1).geometry.rates_positive sign p z.re collar.1.1).le
    have exponent : -κ * (S.family.test x.1).path.joinCost p x.2 ≤
        -(min (S.geometry.epsilon p * δ / 16) κ) * (S.family.test x.1).path.joinCost p x.2 :=
      mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) cost0
    exact (selected t ht hfar sign z collar time domain).trans
      (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr exponent) (Real.exp_pos _).le
        (hK.trans_le (le_max_left _ _)).le)
  · exact (unlisted bounds forward sign t child different ht gap budget z collar time domain).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- Pay the selected seam under a nested request refinement. -/
theorem new_join_error_atWorkingCut_of_selectedAndOther
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m) (keys : Finset ℝ)
    (earlier : ∀ c ∈ keys, c < a) (U : ∀ c ∈ keys, WorkingChildUpgrade P c)
    {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines W)
    {shift : ℝ} (successor : P.source.Successor shift S) (expressions : ExpressionsKept P.source.family S.family)
    (ε δ κ earlierClock : ℝ) (δ0 : 0 < δ) (κ0 : 0 < κ)
    (epsilon : S.geometry.epsilon p ≤ ε)
    (hsmall : ∀ c (hc : c ∈ keys),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    (advance : ∀ c (hc : c ∈ keys), W.backstep + (U c hc).lead ≤ shift)
    (hκ : ∀ c (hc : c ∈ keys), κ ≤ (5 / 8) * (U c hc).precision)
    (clocks : ∀ c (hc : c ∈ keys), ClockValuesAtMost (U c hc).far earlierClock)
    (boundsClock : ClockValuesAtMost S.bounds.threshold 0)
    (familyClock : ClockValuesAtMost S.family.threshold 0)
    (other : OtherCollarTerms S p ell a δ κ keys) :
    WorkingCutNewJoinError S p ell a hp δ κ (max (max 0 0) earlierClock) := by
  exact new_join_error_atNamedContours_of_selectedAndOther P a hp keys earlier U S requestAnglePos
    (childRequestAtNamed_refinesExceptAngles hrefines.exceptAngles)
    successor expressions ε δ κ earlierClock δ0 κ0 epsilon hsmall advance hκ clocks boundsClock familyClock
    (unnamedLaterTermsVanish_of_fullChild S p ell a δ δ0 hrefines.exceptAngles) other

#print axioms new_join_error_atNamedContours_of_selectedAndOther
#print axioms new_join_error_atWorkingCut_of_selectedAndOther

end Hilbert16.CleanRoom
