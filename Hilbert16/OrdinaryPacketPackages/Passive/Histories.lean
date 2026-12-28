import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Path
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.TailStates
/-! # Histories and successors on a fixed passive path -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The retained data of a passive tail state, including every old growth
constant. Source: 03-separation.tex:106–112,197–204; 04-calculus.tex:288–304. -/
structure PassiveTailStateFacts {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {S : PacketPathState P.core}
    {R : PacketRequest m (n + q) k (Fin.append b r)} {d : PassiveDatum n q}
    (T : PassiveTailState P q r S R d) : Prop where
  /-- The entire old free path is retained. Source: 03-separation.tex:106–112. -/
  path : (T.toState.family.test ()).path = (S.family.test ()).path
  /-- All old inputs agree globally. Source: 04-calculus.tex:93–109,1089–1144. -/
  input : ∀ z, passiveInputProjection (𝕜 := ℂ) n q k
    ((T.toState.family.test ()).input z) = (S.family.test ()).input z
  /-- The old lateral lifts are retained. Source: 03-separation.tex:106–109. -/
  lifts : (T.toState.evaluation ()).lift = (S.evaluation ()).lift
  /-- The working anchor is the certificate's prescribed anchor.
  Source: 04-calculus.tex:46–54,67–77. -/
  anchor : (T.toState.family.test ()).workingAnchor = T.anchor
  /-- Every old room start can only increase. Source: 03-separation.tex:108–112. -/
  starts : ∀ sign j, ((S.family.test ()).geometry.room sign j).start ≤
    ((T.toState.family.test ()).geometry.room sign j).start
  /-- Join precisions are copied. Source: 03-separation.tex:197–204. -/
  epsilon : (T.toState.family.test ()).geometry.epsilon = (S.family.test ()).geometry.epsilon
  /-- The contour functions are copied globally. Source: 03-separation.tex:106–112. -/
  good : ∀ sign j, ((T.toState.family.test ()).geometry.room sign j).good =
    ((S.family.test ()).geometry.room sign j).good
  /-- The collars are the old collars beyond the new start.
  Source: 03-separation.tex:106–112,147–148. -/
  collars : ∀ sign j z, z ∈ ((T.toState.family.test ()).geometry.room sign j).collar ↔
    z ∈ ((S.family.test ()).geometry.room sign j).collar ∧
      ((T.toState.family.test ()).geometry.room sign j).start < z.re
  /-- The same numerical comparisons remain available. Source: 04-calculus.tex:63–70. -/
  threshold : T.toState.family.threshold = S.family.threshold
  /-- Restriction and passive lifting retain every old growth bound.
  Source: 04-calculus.tex:288–304,1089–1144. -/
  growth : ∀ L K, PacketLabelGrowth S.family S.evaluation (passivePushRequest r L) K →
    PacketLabelGrowth T.toState.family T.toState.evaluation L K

/-- Retained-state facts for every selected tail, independent of how it was
selected. Source: 03-separation.tex:106–112; 04-calculus.tex:288–304,1089–1144. -/
def PassiveTailStateFactsStatement (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) : Prop :=
  ∀ (S : PacketPathState P.core)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (d : PassiveDatum n q)
    (T : PassiveTailState P q r S R d), PassiveTailStateFacts T

/-- Raising the working anchor moves the cut forward and keeps the passive datum.
Source: 03-separation.tex:1211–1287; 04-calculus.tex:46–54,67–77. -/
def PassiveTailAnchorRaiseStatement (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q) : Prop :=
  ∀ (S : PacketPathState P.core)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (d : PassiveDatum n q)
    (T : PassiveTailState P q r S R d) (a : ℝ), T.anchor ≤ a →
    ∃ T' : PassiveTailState P q r S R d, T.cut ≤ T'.cut ∧ T'.anchor = a

/-- A small old ordinary ball controls a fixed linear passive part. The doubled
radius is the larger ball used in a join request.
Source: 04-calculus.tex:34–42,67–77,1089–1144. -/
def PassiveLinearControlStatement (n q : ℕ) : Prop :=
  ∀ (b : Space n) (d : PassiveDatum n q) (δ : ℝ), 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ComplexSpace n,
      x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * ε) →
        ‖fun j : Fin q => ∑ i : Fin n, (d.linear j i : ℂ) * (x i - (b i : ℂ))‖ ≤ δ

/-- The pushed smaller growth request extends to the actual old join request.
Source: 03-separation.tex:91–112; 04-calculus.tex:288–304. -/
def PassiveJoinGrowthStatement {q : ℕ} (r : Space q) : Prop :=
  ∀ (W : PacketRequest m n k b)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (ε : ℝ) (hε : 0 < ε)
    (L : PacketRequest m (n + q) k (Fin.append b r)),
    L.GrowthExtension R →
      (passivePushRequest r L).GrowthExtension (passiveJoinRequest r W R ε hε)

/-- One old history and one fixed passive formula. Initial anchor families may
supply the tail at the original anchor; later states may move their left cut.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,1089–1144. -/
structure PassiveHistory (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan) where
  /-- The exact old history. Source: 03-separation.tex:106–112. -/
  old : V₀.History
  /-- The new request for which the state was selected. Source: 04-calculus.tex:34–39. -/
  request : PacketRequest m (n + q) k (Fin.append b r)
  /-- The passive formula retained by every successor. Source: 04-calculus.tex:40–42,1089–1144. -/
  datum : PassiveDatum n q
  /-- Its full old restriction and controlled passive lift. Source: 04-calculus.tex:46–77. -/
  tail : PassiveTailState P q r (V₀.state old) request datum

/-- Read the lifted state of a passive history.
Source: 03-separation.tex:108–112; 04-calculus.tex:101–127,1089–1144. -/
def PassiveHistory.state {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {V₀ : PacketAvailability P.core P.data.plan} (h : PassiveHistory P q r V₀) :
    PacketPathState (passiveCore P q r) := h.tail.toState

/-- A successor chooses the exact old successor at its join request and retains
the same passive datum. All continuing growth estimates use that old state.
Source: 03-separation.tex:106–112,1211–1287; 04-calculus.tex:34–77,288–304. -/
structure PassiveHistorySuccessor {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {V₀ : PacketAvailability P.core P.data.plan} (h : PassiveHistory P q r V₀)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (hr : LaterRequestExtension h.state.request R') where
  /-- A radius selected before the old successor. Source: 04-calculus.tex:34–39,67–77. -/
  radius : ℝ
  /-- The selected ball is a neighborhood. Source: 04-calculus.tex:67–77. -/
  radius_positive : 0 < radius
  /-- The exact join request extends the old state. Source: 03-separation.tex:108–112. -/
  old_extension : LaterRequestExtension (V₀.state h.old).request
    (passiveJoinRequest r (V₀.state h.old).request R' radius radius_positive)
  old_held : HeldDemandsKept (V₀.state h.old).request
    (passiveJoinRequest r (V₀.state h.old).request R' radius radius_positive)
  /-- The exact old successor is lifted with the original passive datum.
  Source: 03-separation.tex:106–112; 04-calculus.tex:40–42,1089–1144. -/
  tail : PassiveTailState P q r
    (V₀.state (V₀.next h.old
      (passiveJoinRequest r (V₀.state h.old).request R' radius radius_positive) old_extension old_held))
    R' h.datum
  /-- The later request is fully realized. Source: 04-calculus.tex:34–39,67–77. -/
  requested : R'.Refines tail.toState.request
  /-- All earlier controls remain compatible. Source: 03-separation.tex:106–112. -/
  compatible : LaterRequestExtension h.state.request tail.toState.request
  /-- No additional retained join is introduced. Source: 03-separation.tex:197–204. -/
  extension_joins : tail.toState.request.retainedJoins = R'.retainedJoins
  /-- All free and ordinary value functions are unchanged globally.
  Source: 03-separation.tex:106–112; 04-calculus.tex:40–42. -/
  same_path : SamePacketPath (h.state.family.test ()) (tail.toState.family.test ())
  /-- The working anchor never retreats. Source: 03-separation.tex:1211–1287. -/
  anchor : (h.state.family.test ()).workingAnchor ≤ (tail.toState.family.test ()).workingAnchor
  /-- Lateral determinations are retained. Source: 03-separation.tex:106–109. -/
  lifts : (tail.toState.evaluation ()).lift = (h.state.evaluation ()).lift
  /-- Retained join precisions and contours agree on their common forward ray.
  Source: 03-separation.tex:106–112,197–204. -/
  joins : ∀ sign j, j ∈ h.state.request.retainedJoins →
    (tail.toState.family.test ()).geometry.epsilon j =
      (h.state.family.test ()).geometry.epsilon j ∧
    ∀ u, ((tail.toState.family.test ()).geometry.room sign j).start < u →
      ((h.state.family.test ()).geometry.room sign j).start < u →
        ((tail.toState.family.test ()).geometry.room sign j).good u =
          ((h.state.family.test ()).geometry.room sign j).good u
  /-- Retained collars beyond the old start lie in the old collars.
  Source: 03-separation.tex:106–112,147–148,203–204. -/
  join_collars : ∀ sign j, j ∈ h.state.request.retainedJoins → j.val + 1 < m →
    ∀ z ∈ ((tail.toState.family.test ()).geometry.room sign j).collar,
      ((h.state.family.test ()).geometry.room sign j).start < z.re →
        z ∈ ((h.state.family.test ()).geometry.room sign j).collar
  /-- The requested entering-collar window is kept. Source: 03-separation.tex:159–172. -/
  collar_window : R'.collarWindowConstant ≤ tail.toState.request.collarWindowConstant
  /-- Every smaller request is eligible for old successor growth.
  Source: 03-separation.tex:91–112; 04-calculus.tex:288–304. -/
  growth_requests : ∀ L, L.GrowthExtension R' →
    (passivePushRequest r L).GrowthExtension
      (passiveJoinRequest r (V₀.state h.old).request R' radius radius_positive)
  /-- Every old successor constant is retained by restriction and lifting.
  Source: 04-calculus.tex:288–304,1089–1144. -/
  growth : ∀ L K,
    PacketLabelGrowth
      (V₀.state (V₀.next h.old
        (passiveJoinRequest r (V₀.state h.old).request R' radius radius_positive) old_extension old_held)).family
      (V₀.state (V₀.next h.old
        (passiveJoinRequest r (V₀.state h.old).request R' radius radius_positive) old_extension old_held)).evaluation
      (passivePushRequest r L) K →
    PacketLabelGrowth tail.toState.family tail.toState.evaluation L K

/-- The continuing history uses the exact old successor and the same datum.
Source: 03-separation.tex:106–112; 04-calculus.tex:40–42,1089–1144. -/
def PassiveHistorySuccessor.toHistory {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {V₀ : PacketAvailability P.core P.data.plan} {h : PassiveHistory P q r V₀}
    {R' : PacketRequest m (n + q) k (Fin.append b r)}
    {hr : LaterRequestExtension h.state.request R'} (N : PassiveHistorySuccessor h R' hr) :
    PassiveHistory P q r V₀ where
  old := V₀.next h.old
    (passiveJoinRequest r (V₀.state h.old).request R' N.radius N.radius_positive) N.old_extension N.old_held
  request := R'
  datum := h.datum
  tail := N.tail

/-- Every later finite request has a successor on the fixed passive path.
Source: 03-separation.tex:108–112,1211–1287; 04-calculus.tex:34–77,1089–1144. -/
def PassiveSuccessorStatement (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (V₀ : PacketAvailability P.core P.data.plan) : Prop :=
  ∀ (h : PassiveHistory P q r V₀)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (hr : LaterRequestExtension h.state.request R'), HeldDemandsKept h.state.request R' → Nonempty (PassiveHistorySuccessor h R' hr)

end Hilbert16.OrdinaryPacketPackages
