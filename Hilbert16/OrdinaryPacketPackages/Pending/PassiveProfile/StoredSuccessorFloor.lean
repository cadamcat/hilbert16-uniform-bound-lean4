import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StartFloorRestriction
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StoredSourceAnchors
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Restricting an actual source successor gives every member a start floor
measured from the synchronized passive working anchor and the same shift.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77. -/
/- Apply passiveProfile_startFloorRestriction_exists to the supplied source
successor B with its actual controls. Its anchors survive the restriction.
Use the source Successor anchor equality and passiveStoredCertified_anchors_eq
to rewrite them as S's anchors plus the original shift. Rewrite the existing
all-member floor with backstep W'.backstep + 2; copy the angular controls. -/
theorem passiveStored_sourceSuccessor_floorRestriction_exists
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (restriction : PacketStartRestrictionStatement P.core)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (state : ∀ h, V.state (e h) = h.state)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V U₀.rateConstant R)
    (W W' : PacketRequest m n k b)
    (S₀ : SelectedHistoryFamily V₀ U₀.rateConstant W)
    (B : SelectedHistoryFamily V₀ U₀.rateConstant W')
    (certified : PassiveStoredCertified P q r V₀ V e U₀ R S)
    (image : S₀.ImageAlong (fun h => (e.symm h).old) S)
    (shift : ℝ) (successor : S₀.Successor shift B) :
    ∃ Q : PacketFamilyStartRestriction B.family B.evaluation B.bounds
      (fun a => max (B.family.test a).geometry.commonStart
        ((B.family.test a).workingAnchor - W'.backstep - 2))
      (fun a => (B.family.test a).workingAnchor),
      (∀ a, (Q.controlled.family.test a).workingAnchor =
        (S.family.test a).workingAnchor + shift) ∧
      (∀ a, (S.family.test a).workingAnchor + shift - (W'.backstep + 2) ≤
        (Q.controlled.family.test a).geometry.commonStart) ∧
      Nonempty (UniformFamilyControls Q.controlled.family) := by
  have hS_eq : ∀ a, (S.family.test a).workingAnchor = (S₀.family.test a).workingAnchor :=
    passiveStoredCertified_anchors_eq P q r V₀ V e state U₀ R S W S₀ certified image
  obtain ⟨Q, hQ_anchor, _, hQ_floor, hQ_ctrl⟩ :=
    passiveProfile_startFloorRestriction_exists restriction B.family B.evaluation B.bounds B.controls
  refine ⟨Q, ?_, ?_, hQ_ctrl⟩
  · intro a
    have h1 := hQ_anchor a
    have h2 := (successor a).2.1
    have h3 := hS_eq a
    linarith
  · intro a
    have h1 := hQ_anchor a
    have h2 := (successor a).2.1
    have h3 := hS_eq a
    have h4 := hQ_floor a
    linarith

end Hilbert16.OrdinaryPacketPackages
