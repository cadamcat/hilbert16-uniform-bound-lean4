import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.Differentiated
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveInitialTailState
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledRoomGrowth
/-! # Initial scalar-profile tails over actual old histories -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private packetTest_fixed_start passiveExtendTest_congr from
  Hilbert16.OrdinaryPacketPackages.Pending.PassiveInitialTailState

/- Copy passiveInitialTailState_exists using its private fixed-start and
extended-test congruence lemmas. Copy the supplied lift at member a, its jets,
returns, strip, width and drift. Recompute growth from the explicit scalar
room derivative and fixed target norm: old singleton and supplied family
thresholds need not agree. Profile value/reference/domain are the supplied
identities; the fixed-start geometry gives the logarithm identity. -/
/-- A supplied full-domain profile lift gives an initial tail over the exact
old history, at the unchanged start and anchor.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,93–127,746–784. -/
theorem passiveInitialProfileTailState_exists {Tag : Type} {m n k q : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F b W ι) (a : ι) (S : PacketPathState P.core)
    (request : S.request = W) (test : HEq (S.family.test ()) (A.test a))
    (target : Space (n + q)) (scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder)
    (L : PassiveFamilyLift r A R)
    (anchor : (L.lift a).anchor = (A.test a).workingAnchor)
    (value : ∀ z, (L.lift a).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) target (scalar.value z 0))
    (reference : ∀ u j, (L.lift a).ordinary.real_reference u j =
      Fin.append b r j + scalar.real_reference u 0 * (target j - Fin.append b r j))
    (domain : (L.lift a).ordinary.domain = scalar.domain ∩ (A.test a).ordinary.domain)
    (scalar_deriv : ∃ D : ℝ, ∀ sign j z,
      z ∈ ((A.test a).geometry.room sign j).domain → ‖deriv scalar.value z‖ ≤ D)
    (restriction : PacketStartRestrictionStatement P.core) :
    ∃ T : PassiveProfileTailState P q r S R target scalar,
      T.cut = (A.test a).geometry.commonStart ∧
      T.anchor = (A.test a).workingAnchor ∧
      HEq (T.toState.family.test ()) (L.family.test a) ∧
      (T.toState.evaluation ()).lift = (S.evaluation ()).lift := by
  classical
  cases S with
  | mk Sreq Sfam Seval Sbounds =>
    have hreq : Sreq = W := request
    subst hreq
    let Sold := Sfam.test ()
    have htest : Sold = A.test a := eq_of_heq test
    have hLanchor : (L.lift a).anchor = (A.test a).workingAnchor := anchor
    have hvalue := value
    have hreference := reference
    have hdomain := domain
    let cut0 := Sold.geometry.commonStart
    let anchor0 := Sold.workingAnchor
    have hback : cut0 = anchor0 - Sreq.backstep := Sold.geometry_backstep
    obtain ⟨Q⟩ := restriction Sreq Unit Sfam Seval Sbounds (fun _ => cut0) (fun _ => anchor0)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => hback)
    have hfixed : Q.controlled.family.test () = Sold :=
      packetTest_fixed_start (Q.controlled.tests ()) rfl rfl
    let base := Q.controlled.family.test ()
    let O := (L.lift a).ordinary
    let V (w : ℝ) : VanishingModulus := {
      value := fun u => (Q.controlled.family.smallJets w).value u + (L.modulus w).value u
      nonnegative := fun u =>
        add_nonneg ((Q.controlled.family.smallJets w).nonnegative u) ((L.modulus w).nonnegative u)
      tends_zero := by
        simpa only [add_zero] using
          ((Q.controlled.family.smallJets w).tends_zero.add (L.modulus w).tends_zero) }
    let oneLift : PassiveLift r base R := {
      ordinary := O
      anchor := anchor0
      anchor_eq := (Q.controlled.tests ()).anchor
      range := by
        intro sign j z hz
        have hdom : (base.geometry.room sign j).domain =
            ((A.test a).geometry.room sign j).domain :=
          congrArg (fun T => (T.geometry.room sign j).domain) (hfixed.trans htest)
        exact (L.lift a).range sign j z (hdom ▸ hz)
      start_le := by
        rw [show anchor0 = (L.lift a).anchor by
          rw [hLanchor]; exact congrArg PacketTest.workingAnchor htest]
        exact (L.lift a).start_le
      value_eq := by
        intro z
        rw [(L.lift a).value_eq z]
        exact congrArg (fun T => T.ordinary.value z) (hfixed.trans htest).symm }
    have hbase : base = A.test a := hfixed.trans htest
    have hroomEq (sign : Bool) (j : Fin m) :
        ((oneLift.test).geometry.room sign j).domain =
          ((A.test a).geometry.room sign j).domain := by
      dsimp [PassiveLift.test, passiveExtendTest]
      exact congrArg (fun T => (T.geometry.room sign j).domain) hbase
    have hExt : oneLift.test = (L.lift a).test :=
      passiveExtendTest_congr hbase rfl
        (by rw [hLanchor]; exact congrArg PacketTest.workingAnchor htest)
        oneLift.anchor_eq (L.lift a).anchor_eq oneLift.range (L.lift a).range
        oneLift.start_le (L.lift a).start_le
    let familyLift : PassiveFamilyLift r Q.controlled.family R := {
      lift := fun _ => oneLift
      bound := max Q.controlled.family.commonBound L.bound
      bound_ge := le_max_left _ _
      modulus := V
      modulus_ge := fun w u => by
        dsimp [V]
        exact le_add_of_nonneg_right ((L.modulus w).nonnegative u)
      jet_bound := by
        intro i j aa ha u hu hf
        cases i
        rw [hfixed, htest] at hf
        exact (L.jet_bound a j aa ha u hu hf).trans (le_max_right _ _)
      jet_small := by
        intro w i j aa hpos ha u hu hf hw
        cases i
        rw [hfixed, htest] at hf hw
        exact (L.jet_small w a j aa hpos ha u hu hf hw).trans
          (le_add_of_nonneg_left ((Q.controlled.family.smallJets w).nonnegative u))
      returns := fun ball hball hmem _ => L.returns ball hball hmem a
      words_le := L.words_le
      forward_strip := by
        intro i z hz hw
        cases i
        have hs : (Q.controlled.family.test ()).geometry.commonStart =
            (A.test a).geometry.commonStart :=
          congrArg (fun T => T.geometry.commonStart) hbase
        rw [hs] at hz
        exact L.forward_strip a z hz hw
      room_width := by
        intro i sign j z hz
        cases i
        have hdom : ((Q.controlled.family.test ()).geometry.room sign j).domain =
            ((A.test a).geometry.room sign j).domain :=
          congrArg (fun T => (T.geometry.room sign j).domain) hbase
        rw [hdom] at hz
        exact L.room_width a sign j z hz
      -- The restricted singleton keeps the old family's threshold, which need
      -- not be the supplied family's. The scalar derivative and the fixed
      -- target norm give growth for this threshold directly.
      growth :=
        OrdinaryRoomGrowth.of_profiled (fun _ => oneLift.test)
          Q.controlled.family.threshold Q.controlled.family.bufferBound
          (by
            intro i
            cases i
            simpa [PassiveLift.test, passiveExtendTest] using
              Q.controlled.family.buffer_bound ())
          (fun _ => scalar.value) (fun _ => target) ‖target - Fin.append b r‖
          (norm_nonneg _) (fun _ => le_rfl)
          (fun _ z => by
            dsimp [PassiveLift.test, passiveExtendTest]
            exact hvalue z)
          (fun _ sign j z hz => by
            rw [hroomEq sign j] at hz
            have hzO : z ∈ O.domain := ((L.lift a).range sign j z hz).1
            have hzS : z ∈ scalar.domain := by
              rw [hdomain] at hzO
              exact hzO.1
            exact (scalar.holomorphic z hzS).differentiableAt)
          (by
            obtain ⟨D, hD⟩ := scalar_deriv
            exact ⟨D, fun _ sign j z hz => by
              rw [hroomEq sign j] at hz
              exact hD sign j z hz⟩)
      drift := by
        obtain ⟨C, hC⟩ := L.drift
        refine ⟨C, fun i sign j z hz hf him => ?_⟩
        cases i
        dsimp at hz hf ⊢
        rw [hExt] at hz hf ⊢
        exact hC a sign j z hz hf him
      ordinaryTaylor := L.ordinaryTaylor.restrict (fun _ : Unit => a)
        (fun _ => rfl) (fun _ => rfl) (fun i sign j z hz => by
          cases i
          change z ∈ (base.geometry.room sign j).domain at hz
          rwa [hbase] at hz) le_rfl }
    let tail : PassiveProfileTailState P q r
        { request := Sreq, family := Sfam, evaluation := Seval, bounds := Sbounds }
        R target scalar := {
      cut := cut0
      anchor := anchor0
      cut_ge := le_rfl
      anchor_ge := le_rfl
      backstep := hback
      request_refines := hW
      restriction := Q
      lift := familyLift
      lift_anchor := fun _ => rfl
      value := fun z => by
        dsimp [PassiveFamilyLift.lift]
        exact hvalue z
      reference := fun u j => by
        dsimp [PassiveFamilyLift.lift]
        exact hreference u j
      domain := by
        dsimp [PassiveFamilyLift.lift]
        rw [hdomain]
        exact congrArg (fun t => scalar.domain ∩ t.ordinary.domain) htest.symm
      logarithm := by
        intro sign j l z
        dsimp [PassiveFamilyLift.lift, PassiveLift.test, passiveExtendTest]
        rw [hfixed] }
    refine ⟨tail, congrArg (fun T => T.geometry.commonStart) htest,
      congrArg PacketTest.workingAnchor htest, ?_, ?_⟩
    · apply heq_of_eq
      dsimp only [PassiveProfileTailState.toState, PassiveFamilyLift.family,
        passiveExtendControlled]
      exact hExt
    · simpa [PassiveProfileTailState.toState, PassiveFamilyLift.evaluation,
        PassiveLift.evaluation, passiveLiftEvaluation] using (Q.agreement ()).lifts

end Hilbert16.OrdinaryPacketPackages
