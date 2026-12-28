import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanupRepliesAt
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularParts
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveCutChildren
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapNegative
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.Retest.FormalArray
/-! # Cleaning the two zero-prefix transitions of each band

Use growth only on the fixed child inventory. The margin for the
strictly positive terms determines a side weight. Once the negative
terms have been paid, the actual response gives adjacent gaps with
all the requested derivatives.
Source: `03-separation.tex:91–147`,
`04-calculus.tex:34–77,494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {U : Set (ComplexSpace n)}
  {ι : Type} {P : PlannedPacketRequest K Q} {A : ControlledPacketTests F b P.working ι}
  {seed : ∀ i, PacketFlagEvaluation K (A.test i)} {O : FlagPacketResponse A seed}
  {price η lead : ℝ}

def GapMargin (K : PacketCore Tag F n b) (R : PacketRequest m n k b) (η : ℝ) : Prop :=
  ∀ t (ht : t ∈ R.transitions) (zero : t.prefixValues = 0),
    ∀ a ∈ (sourceCleanupCut K R t ht zero).terms,
      (0 < a → 4 * η ≤ a) ∧ (t.budget < a → t.budget + 2 * η ≤ a)

set_option maxHeartbeats 1600000 in
theorem GapDomains.cleanupOn {on : ι → ℂ → Prop} (domains : GapDomains K U)
    (inside : closure P.working.ordinary.larger ⊆ U)
    (pay : (gapInventory K R).Refines P.working)
    (small : ∀ t ∈ R.transitions, t.budget ≤ 1) (gaps : GapTransitionsAtBands R)
    (margin : GapMargin K R η) (pos : 0 < η) (side : 2 * (price + 1) / η ≤ P.working.minimumSideWeight)
    (rates : CommonFar A A.threshold) (cuts : PlannedCuts P O)
    (atTargets : ∃ H, CommonFar A H ∧ ResponseAtTargets O H)
    (growth : PacketLabelGrowth O.family O.evaluation (gapInventory K R) price)
    (negative : NegativeChildrenSmallOn P R (fun t => t ∈ R.transitions) O on) :
    ZeroPrefixPresence O ∧ ZeroPrefixGapsOn R O on := by
  let cut := sourceCleanupCut K R
  have transitions : ∀ t ∈ R.transitions, t ∈ P.working.transitions := pay.2.2.2.2.2.2.1
  have inCut (t : TransitionRequest m) (own : t ∈ R.transitions) (ht : t ∈ P.working.transitions)
      (zero : t.prefixValues = 0) : (P.truncation t ht).terms ⊆ (cut t own zero).terms :=
    planned_terms_subset t ht le_rfl
  have fit := domains.fit inside pay small
  have labels := gapInventory_labels pay
  have next := gapInventory_next pay
  have gap (s : Bool) (j : Fin m) : ∃ t, ∃ _ : t ∈ P.working.transitions,
      t ∈ R.transitions ∧ t.sign = s ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget := by
    obtain ⟨t, ht, spec⟩ := gaps s j
    exact ⟨t, transitions t ht, ht, spec⟩
  obtain ⟨H, named, bound⟩ := growth
  have common : CommonFar A H := by
    intro e he
    obtain ⟨v, hv, eq⟩ := named e he
    obtain ⟨u, hu, eq'⟩ := O.family_threshold_expressions v hv
    rw [eq, eq']
    exact rates u hu
  refine ⟨zeroPrefixPresence_of_reply O atTargets labels next, ?_⟩
  obtain ⟨B, G, nonneg, namedG, kept⟩ :=
    keptChildren_bound (asked := R) O atTargets R.transitions (fun t ht zero => (cut t ht zero).terms) fit bound
      ⟨H, common, fun _ _ target => target.2.2⟩ pay.2.2.1 (fun _ hw => hw)
      (fun t ht zero a ha _ _ => gapInventory_child t ht zero a ha) pos side
  refine zeroPrefixGaps_of_plannedOn O pay.2.2.1 atTargets cuts labels next
    (fun s => inside.trans (domains.coefficients s)) (domains.agree.mono inside)
    (fun t => t ∈ R.transitions) gap negative
    ⟨B, 2 * η, G, nonneg, by positivity, namedG, ?_⟩
  intro i t ht own zero w hw z fringe target a ha positive
  have term := inCut t own ht zero ha
  have small := kept i t own zero w hw z fringe target a term positive.le
  have le : -(a - 2 * η) ≤ -(2 * η) := by linarith [(margin t own zero a term).1 positive]
  exact small.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right le
    (packetTestScale_nonneg (O.family.test i) t.sign t.band z fringe.1))) nonneg)

theorem GapDomains.cleanup (domains : GapDomains K U)
    (inside : closure P.working.ordinary.larger ⊆ U)
    (pay : (gapInventory K R).Refines P.working)
    (small : ∀ t ∈ R.transitions, t.budget ≤ 1) (gaps : GapTransitionsAtBands R)
    (margin : GapMargin K R η) (pos : 0 < η) (side : 2 * (price + 1) / η ≤ P.working.minimumSideWeight)
    (rates : CommonFar A A.threshold) (cuts : PlannedCuts P O)
    (atTargets : ∃ H, CommonFar A H ∧ ResponseAtTargets O H)
    (growth : PacketLabelGrowth O.family O.evaluation (gapInventory K R) price)
    (_lead0 : 0 ≤ lead)
    (negative : NegativeChildrenSmallAfter P R (fun t => t ∈ R.transitions) O lead) :
    ZeroPrefixPresence O ∧ ZeroPrefixGapsOn R O (fun i z => lead ≤ familyLead A i z) := by
  exact domains.cleanupOn (on := fun i z => lead ≤ familyLead A i z) inside pay small gaps margin pos side
    rates cuts atTargets growth negative

section Interior

variable {W : PacketRequest m n k b} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation K (A.test i)} {O : FlagPacketResponse A seed}
  {late : ℝ}

theorem angularOfGapInterior (presence : ZeroPrefixPresence O)
    (coeff : closure W.ordinary.larger ⊆ (K.coefficient true 0).domain)
    (gaps : ZeroPrefixGapsOn R O (fun i z => lead ≤ familyLead A i z))
    (pos : 0 ≤ late) (after : lead ≤ late)
    (bound : ZeroPrefixJetBoundsInside R O late)
    (limits : ZeroPrefixJetLimitsInside R O (some late))
    (decay : ZeroPrefixFreeDecayInside R O (some late)) :
    TargetAngularPacketBoundsAfter R late O (some late) := by
  have past (i : ι) (z : ℂ) (h : max 0 late ≤ familyLead A i z) : lead ≤ familyLead A i z :=
    after.trans ((le_max_right _ _).trans h)
  have pastAccuracy (ℓ : AngularAccuracyLead (some late)) (i : ι) (z : ℂ)
      (h : max 0 (AngularAccuracyLead.value (some late) ℓ) ≤ familyLead A i z) :
      lead ≤ familyLead A i z := past i z h
  have jets := zeroPrefixJetBounds_of_insideOn O bound gaps past presence coeff
  have close := zeroPrefixJetLimits_of_insideUsingOn O limits gaps pastAccuracy presence
  have free := zeroPrefixFreeDecay_of_insideUsingOn O decay gaps pastAccuracy presence
  have result := targetAngularPacketBounds_of_partsUsingOn presence jets close free gaps past
  simpa only [Option.map_some, max_eq_right pos] using result

end Interior

#print axioms GapDomains.cleanupOn
#print axioms GapDomains.cleanup
#print axioms angularOfGapInterior

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
