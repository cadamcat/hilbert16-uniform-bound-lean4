import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideAnchorMargins
import Hilbert16.CleanRoom.Tools.JointLawSelectedProfileGrowth
/-! # Raised side contours of a selected forward family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {plan : ∀ Q, PlannedPacketRequest C Q} {V : PacketAvailability C plan} {rate : ℝ}

/-- Every comparison of the filtered family is numerical. The original
clock-free forward certificate therefore supplies all its thresholds.
Source: 03-separation.tex:91–112,1335–1392; 04-calculus.tex:46–77. -/
theorem rateGapInput_uniformForward (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds)
    {H : RateThreshold m} (numerical : CommonFar A H) (growth : OrdinaryRoomGrowth A.test H) :
    (rateGapInput A H numerical growth).UniformForwardThresholds := by
  intro cut names backstep fit
  have rates : CommonFar A cut := by
    intro d held
    obtain ⟨e, paid, equal⟩ := names d held
    rw [equal]
    exact rateGapInput_rates A numerical growth e paid
  exact forward cut rates.clockFree rates.expressions backstep fit

/-- The selected source's ordinary estimates and clock-free ray
certificate give the same common inward contours used for real anchors.
The numerical comparison family has the original tests.
Source: 02-flags.tex:581–630,659–697;
03-separation.tex:91–112,142–147,1335–1354; 04-calculus.tex:46–77. -/
theorem raisedSides_on_selected_family_with_margins (S : SelectedHistoryFamily V rate R)
    (ordinary : RateGapOrdinaryGrowth S.family)
    {w eps backstep : ℝ} (weight : 0 ≤ w) (positive : 0 < eps)
    (angles : ∀ i j, eps ≤ (S.family.test i).geometry.epsilon j)
    (raiseWeight : ∀ i, (S.family.test i).geometry.sideWeight + 1 ≤ w)
    (spare : backstep + 2 ≤ R.backstep) :
    ∃ power : ℕ, max S.family.bufferBound 6 ≤ power ∧ ∃ N : ℕ, ∀ q, N ≤ q →
      (∀ (j : Fin m) u, (S.family.test q).workingAnchor - backstep ≤ u →
        11 ≤ (S.family.test q).path.referenceLog j u ∧
        (S.family.test q).geometry.error.value u ≤ 1 / 100 ∧
        (S.family.test q).path.rate j u ≤
          (S.family.test q).geometry.epsilon j * (1 + (S.family.test q).path.referenceLog j u) ^ power) ∧
      ∀ sign (j : Fin m), j.val + 1 < m →
        Nonempty (RaisedSideContour (S.family.test q).geometry ((S.family.test q).workingAnchor - backstep) w sign j) := by
  obtain ⟨H, numerical, growth⟩ := ordinary
  exact raisedSides_on_anchor_tail_with_margins (rateGapInput S.family H numerical growth)
    (rateGapInput_uniformForward S.family S.forward numerical growth)
    S.anchors_far weight positive angles raiseWeight spare

#print axioms rateGapInput_uniformForward
#print axioms raisedSides_on_selected_family_with_margins

end Hilbert16.CleanRoom.JointGrowth
