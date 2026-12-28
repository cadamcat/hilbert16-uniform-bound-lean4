import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Histories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileHistories
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.TailStates
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The actual state of a retained passive history has its stored anchor.
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:46–77. -/
/- Split the rational and profile constructors. Each state is its tail's
toState, whose family is the tail's actual lift. The working anchor of that
lift is its prescribed anchor by the tail's lift_anchor field at Unit.unit.
No scalar, domain, request or state representation is changed. -/
theorem passiveStoredHistory_state_anchor
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {V₀ : PacketAvailability P.core P.data.plan}
    (h : PassiveStoredHistory P q r V₀) :
    (h.state.family.test ()).workingAnchor = h.anchor := by
  cases h with
  | rational history =>
    change (history.tail.lift.lift Unit.unit).anchor = history.tail.anchor
    exact history.tail.lift_anchor Unit.unit
  | profile history =>
    change (history.tail.lift.lift Unit.unit).anchor = history.tail.anchor
    exact history.tail.lift_anchor Unit.unit

end Hilbert16.OrdinaryPacketPackages
