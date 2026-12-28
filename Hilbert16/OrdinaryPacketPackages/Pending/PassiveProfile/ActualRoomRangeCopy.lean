import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomAvailability
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RangeCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ActualRoomSelectedFamily
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A supplied actual room copy keeps the original scalar-profile
certificate and all of its original source and margin witnesses.
Source: 03-separation.tex:91–112;04-calculus.tex:46–77,746–784. -/
/- Apply passiveActualRoom_selectedFamily to the SAME B, O and values.
Store B and its original PassiveStoredRangeCertified proof in the new
certificate with those exact family/evaluation identities and ImageAlong.
Retain the selected-copy helper's conditional Exact result; choose no
new scalar, source family, target, margin or common return threshold. -/
theorem passiveActualRoom_rangeCertifiedCopy
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (B : SelectedHistoryFamily V U₀.rateConstant R)
    (certified : PassiveStoredRangeCertified P q r V₀ V e U₀ R B)
    (O : OrdinaryRoom (n + q) (Fin.append b r))
    (smaller : O.smaller ⊆ R.ordinary.smaller) (larger : O.larger ⊆ R.ordinary.larger)
    (values : ∀ a sign j z, z ∈ ((B.family.test a).geometry.room sign j).domain →
      (B.family.test a).ordinary.value z ∈ O.larger) :
    ∃ S : SelectedHistoryFamily (passiveActualRoomAvailability V) U₀.rateConstant (R.withRoom O),
      PassiveActualRoomRangeCertified P q r V₀ V e U₀ (R.withRoom O) S ∧
      S.family = passiveFamilyWithOrdinaryRoom B.family O values ∧
      HEq S.evaluation (fun a => passiveEvaluationWithOrdinaryRoom O (values a) (B.evaluation a)) ∧
      B.ImageAlong (fun h : PassiveActualRoomHistory V => h.old) S ∧ (B.Exact → S.Exact) := by
  rcases passiveActualRoom_selectedFamily B O smaller larger values with
    ⟨S, hfam, heval, himg, hexact⟩
  refine ⟨S, ⟨R, B, O, values, rfl, smaller, larger, heq_of_eq hfam, heval, himg, certified⟩,
    hfam, heval, himg, hexact⟩

end Hilbert16.OrdinaryPacketPackages
