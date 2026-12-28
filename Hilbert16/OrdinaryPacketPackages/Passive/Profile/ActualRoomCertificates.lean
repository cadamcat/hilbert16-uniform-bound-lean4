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
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.RangeCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- An actual finite room copy retains its original certified profile
family, so the scalar, source histories and passive margin remain measured
at that original family rather than at the substituted room's slack.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:46–77,746–784. -/
def PassiveActualRoomRangeCertified
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily (passiveActualRoomAvailability V) U₀.rateConstant R) : Prop :=
  ∃ (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (B : SelectedHistoryFamily V U₀.rateConstant R₀)
    (O : OrdinaryRoom (n + q) (Fin.append b r))
    (values : ∀ a sign j z, z ∈ ((B.family.test a).geometry.room sign j).domain →
      (B.family.test a).ordinary.value z ∈ O.larger),
    R = R₀.withRoom O ∧ O.smaller ⊆ R₀.ordinary.smaller ∧
    O.larger ⊆ R₀.ordinary.larger ∧
    HEq S.family (passiveFamilyWithOrdinaryRoom B.family O values) ∧
    HEq S.evaluation (fun a => passiveEvaluationWithOrdinaryRoom O (values a) (B.evaluation a)) ∧
    B.ImageAlong (fun h : PassiveActualRoomHistory V => h.old) S ∧
    PassiveStoredRangeCertified P q r V₀ V e U₀ R₀ B

end Hilbert16.OrdinaryPacketPackages
