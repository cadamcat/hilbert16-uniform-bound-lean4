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
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.TailStates
/-! # Later finite states of scalar-profiled passive paths -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A scalar profile lifted over one retained old state, with the actual
finite controls of the extended ordinary function. The ordinary domain is
retained separately from the later angular cut.
Source: 03-separation.tex:108–112,1211–1287; 04-calculus.tex:46–77,704–790. -/
structure PassiveProfileTailState (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (S : PacketPathState P.core)
    (R : PacketRequest m (n + q) k (Fin.append b r))
    (target : Space (n + q)) (scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder) where
  /-- The later common angular start. Source: 03-separation.tex:108–112. -/
  cut : ℝ
  /-- The later working anchor. Source: 03-separation.tex:1211–1287. -/
  anchor : ℝ
  /-- The angular cut only advances. Source: 03-separation.tex:108–112. -/
  cut_ge : (S.family.test ()).geometry.commonStart ≤ cut
  /-- The working anchor only advances. Source: 03-separation.tex:1211–1287. -/
  anchor_ge : (S.family.test ()).workingAnchor ≤ anchor
  /-- The old backstep fits before the new anchor.
  Source: 04-calculus.tex:46–54,67–77. -/
  backstep : cut = anchor - S.request.backstep
  /-- The old request retains the pushed finite controls.
  Source: 03-separation.tex:91–112; 04-calculus.tex:34–39,67–77. -/
  request_refines : (passivePushRequest r R).Refines S.request
  /-- Angular restriction keeps all old estimates and growth constants.
  Source: 03-separation.tex:108–112; 04-calculus.tex:101–127,288–304. -/
  restriction : PacketFamilyStartRestriction S.family S.evaluation S.bounds
    (fun _ => cut) (fun _ => anchor)
  /-- The chosen lift has actual controls at every real point of its ordinary
  domain. Source: 04-calculus.tex:46–77,746–784. -/
  lift : PassiveFamilyLift r restriction.controlled.family R
  /-- The lifted anchor is the prescribed anchor.
  Source: 04-calculus.tex:46–54,67–77. -/
  lift_anchor : ∀ u, (lift.lift u).anchor = anchor
  /-- One scalar supplies the whole ordinary displacement globally.
  Source: 04-calculus.tex:725–729,743–744,777–779. -/
  value : ∀ z, (lift.lift ()).ordinary.value z =
    profiledOrdinaryValue (Fin.append b r) target (scalar.value z 0)
  /-- The real reference uses the same scalar and target.
  Source: 04-calculus.tex:725–729,746–784. -/
  reference : ∀ u j, (lift.lift ()).ordinary.real_reference u j =
    Fin.append b r j + scalar.real_reference u 0 * (target j - Fin.append b r j)
  /-- The ordinary domain retains the scalar and old ordinary domains, without
  imposing the angular cut. Source: 04-calculus.tex:746–754,768–784. -/
  domain : (lift.lift ()).ordinary.domain = scalar.domain ∩ (S.family.test ()).ordinary.domain
  /-- The old logarithm functions are retained pointwise.
  Source: 03-separation.tex:106–109; 04-calculus.tex:1111–1112. -/
  logarithm : ∀ sign j l z,
    (((lift.lift ()).test).geometry.determination sign j).logarithm l z =
      ((S.family.test ()).geometry.determination sign j).logarithm l z

/-- The state obtained from an actual controlled profile lift, using the old
restricted differentiated bounds.
Source: 03-separation.tex:108–112; 04-calculus.tex:101–127,704–790. -/
def PassiveProfileTailState.toState {P : RealPacketField Tag F n b} {q : ℕ} {r : Space q}
    {S : PacketPathState P.core}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    {target : Space (n + q)} {scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder}
    (T : PassiveProfileTailState P q r S R target scalar) :
    PacketPathState (passiveCore P q r) where
  request := passiveWorkingRequest r R S.request
  family := T.lift.family
  evaluation := T.lift.evaluation T.restriction.evaluation
  bounds := passiveLiftDifferentiatedBounds T.lift T.restriction.evaluation
    T.restriction.differentiated.bounds

end Hilbert16.OrdinaryPacketPackages
