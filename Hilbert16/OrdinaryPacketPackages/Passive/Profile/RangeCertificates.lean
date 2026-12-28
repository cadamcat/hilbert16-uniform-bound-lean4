import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileCertificates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Retained scalar controls with an actual source family, its outer working
room and a real passive margin measured by that same outer room's slack.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:46–77,775–784. -/
def PassiveStoredRangeCertified
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan)
    (V : PacketAvailability (passiveCore P q r) (passivePlan P r))
    (e : PassiveStoredHistory P q r V₀ ≃ V.History)
    (U₀ : UniformForwardAnchorProduction P.core P.data.plan V₀)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (S : SelectedHistoryFamily V U₀.rateConstant R) : Prop :=
  PassiveStoredControlledCertified P q r V₀ V e U₀ R S ∧
  (∀ a, ∃ h : PassiveProfileHistory P q r V₀,
    e.symm (S.history a) = .profile h) ∧
  ∃ (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b) (S₀ : SelectedHistoryFamily V₀ U₀.rateConstant W),
    R = passiveWorkingRequest r R₀ W ∧
    (passivePushRequest r R₀).Refines W ∧
    S₀.ImageAlong (fun h => (e.symm h).old) S ∧ U₀.certified W S₀ ∧
    ∀ a (u : ℝ), (S.family.test a).geometry.commonStart < u →
      dist (passivePartC ((S.family.test a).ordinary.value (u : ℂ)))
        (fun j => (r j : ℂ)) ≤ R₀.ordinary.slack / 4

end Hilbert16.OrdinaryPacketPackages
