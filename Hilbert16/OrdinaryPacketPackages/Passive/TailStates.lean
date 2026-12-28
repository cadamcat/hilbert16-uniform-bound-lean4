import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Differentiated
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Path
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.TailCapabilities
/-! # Later finite states of passive ordinary paths -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An old state restricted on the left and lifted using one fixed passive
datum. The datum, ordinary values and real references survive later requests.
Source: 03-separation.tex:108–112,1211–1287; 04-calculus.tex:34–77,1089–1144. -/
structure PassiveTailState (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (S : PacketPathState P.core)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (d : PassiveDatum n q) where
  /-- The later common angular and ordinary start.
  Source: 03-separation.tex:108–112; 04-calculus.tex:67–77. -/
  cut : ℝ
  /-- The later working anchor.
  Source: 03-separation.tex:1211–1287; 04-calculus.tex:67–77. -/
  anchor : ℝ
  /-- The old angular domain is only shortened on the left.
  Source: 03-separation.tex:108–112. -/
  cut_ge : (S.family.test ()).geometry.commonStart ≤ cut
  /-- The old working anchor can move only to the right.
  Source: 03-separation.tex:1211–1287. -/
  anchor_ge : (S.family.test ()).workingAnchor ≤ anchor
  /-- The finite request's full backstep is retained.
  Source: 04-calculus.tex:46–54,67–77. -/
  backstep : cut = anchor - S.request.backstep
  /-- The fixed pole lies left of the retained half-plane by one unit.
  Source: 04-calculus.tex:40–42,67–77,1089–1144. -/
  pole_before : d.pole + 1 ≤ cut
  /-- The old request refines the push of the new request, for later joins.
  Source: 03-separation.tex:91–112; 04-calculus.tex:34–39,67–77. -/
  request_refines : (passivePushRequest r R).Refines S.request
  /-- Restrict old estimates with every old growth certificate available.
  Source: 03-separation.tex:108–112; 04-calculus.tex:101–127,288–304. -/
  restriction : PacketFamilyStartRestriction S.family S.evaluation S.bounds
    (fun _ => cut) (fun _ => anchor)
  /-- The extended ordinary tests have common finite controls on their domains.
  Source: 04-calculus.tex:46–77,1089–1144. -/
  lift : PassiveFamilyLift r restriction.controlled.family R
  /-- The lifted working anchor is the one prescribed for the restriction.
  Source: 04-calculus.tex:46–54,67–77. -/
  lift_anchor : ∀ u, (lift.lift u).anchor = anchor
  /-- The actual complex ordinary function is retained globally.
  Source: 04-calculus.tex:40–42,93–109,1089–1144. -/
  value : ∀ z, (lift.lift ()).ordinary.value z =
    Fin.append ((S.family.test ()).ordinary.value z)
      (passivePath b r d (S.family.test ()).ordinary.value z)
  /-- The real reference is retained globally.
  Source: 04-calculus.tex:40–42,1089–1144. -/
  reference : ∀ u, (lift.lift ()).ordinary.real_reference u =
    Fin.append ((S.family.test ()).ordinary.real_reference u)
      (passivePathReal b r d (S.family.test ()).ordinary.real_reference u)

/-- The actual lifted state, with the old restricted differentiated estimates.
Source: 03-separation.tex:108–112; 04-calculus.tex:101–127,1089–1144. -/
def PassiveTailState.toState {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {S : PacketPathState P.core}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {d : PassiveDatum n q}
    (T : PassiveTailState P q r S R d) : PacketPathState (passiveCore P q r) where
  request := passiveWorkingRequest r R S.request
  family := T.lift.family
  evaluation := T.lift.evaluation T.restriction.evaluation
  bounds := passiveLiftDifferentiatedBounds T.lift T.restriction.evaluation
    T.restriction.differentiated.bounds

/-- An old request whose ordinary range controls the fixed linear passive
part admits a later lifted state. The rational offset is handled by the cut;
this is a fixed-state result and makes no uniform anchor-family assertion.
Source: 03-separation.tex:108–112; 04-calculus.tex:46–77,1089–1144. -/
def PassiveTailStateStatement (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) : Prop :=
  ∀ (S : PacketPathState P.core)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (d : PassiveDatum n q),
    (passivePushRequest r R).Refines S.request →
    (∀ x ∈ S.request.ordinary.larger,
      ‖fun j : Fin q => ∑ i : Fin n, (d.linear j i : ℂ) * (x i - (b i : ℂ))‖ ≤
        R.ordinary.slack / 4) →
    Nonempty (PassiveTailState P q r S R d)

end Hilbert16.OrdinaryPacketPackages
