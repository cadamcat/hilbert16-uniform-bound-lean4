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
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveInitialTailState
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.InitialTailState
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StartRestrictionIdentity
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledRoomGrowth
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Filter
open scoped Topology
open private passiveExtendTest_congr from
  Hilbert16.OrdinaryPacketPackages.Pending.PassiveInitialTailState

/-- A start restriction keeps the free path, so heterogeneously equal
determinations have the same logarithm functions.
Source: 03-separation.tex:106–109. -/
private theorem determination_logarithm_eq {m k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} {G : AngularGeometry P} {G' : AngularGeometry Q}
    (hPQ : P = Q) (hd : HEq G.determination G'.determination)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G.determination sign j).logarithm l z = (G'.determination sign j).logarithm l z := by
  cases hPQ
  have h : G.determination = G'.determination := eq_of_heq hd
  rw [h]

/- Restrict the exact old singleton at the prescribed cut and anchor.
Compare its new test with the supplied restricted family using restriction
uniqueness. Copy the supplied profile lift as in passiveInitialProfileTailState_exists,
recomputing singleton growth from the fixed target norm and supplied current
room scalar derivative. Retain the original ordinary domain and logarithms,
then return the exact cut, anchor, test and old evaluation lift identities. -/
/-- A profile lift on later angular rooms is realized over the exact old
state with the prescribed start and anchor, retaining its global scalar.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–127. -/
theorem passiveRestrictedProfileTailState_exists
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F b W ι) (i : ι) (S : PacketPathState P.core)
    (request : S.request = W) (test : HEq (S.family.test ()) (A.test i))
    (cut anchor : ι → ℝ)
    (cut_ge : ∀ a, (A.test a).geometry.commonStart ≤ cut a)
    (anchor_ge : ∀ a, (A.test a).workingAnchor ≤ anchor a)
    (backstep : ∀ a, cut a = anchor a - W.backstep)
    (Q : ControlledPacketStartRestriction A cut anchor)
    (target : Space (n + q)) (scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder)
    (L : PassiveFamilyLift r Q.family R)
    (lift_anchor : (L.lift i).anchor = anchor i)
    (value : ∀ z, (L.lift i).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) target (scalar.value z 0))
    (reference : ∀ u j, (L.lift i).ordinary.real_reference u j =
      Fin.append b r j + scalar.real_reference u 0 * (target j - Fin.append b r j))
    (domain : (L.lift i).ordinary.domain = scalar.domain ∩ (A.test i).ordinary.domain)
    (scalar_deriv : ∃ D : ℝ, ∀ sign j z,
      z ∈ ((Q.family.test i).geometry.room sign j).domain → ‖deriv scalar.value z‖ ≤ D)
    (restriction : PacketStartRestrictionStatement P.core) :
    ∃ T : PassiveProfileTailState P q r S R target scalar,
      T.cut = cut i ∧ T.anchor = anchor i ∧
      HEq (T.toState.family.test ()) (L.family.test i) ∧
      (T.toState.evaluation ()).lift = (S.evaluation ()).lift := by
  classical
  cases S with
  | mk Sreq Sfam Seval Sbounds =>
    have hreq : Sreq = W := request
    subst hreq
    let Sold := Sfam.test ()
    have htest : Sold = A.test i := eq_of_heq test
    have hLanchor : (L.lift i).anchor = anchor i := lift_anchor
    have hvalue := value
    have hreference := reference
    have hdomain := domain
    have hcut_ge : Sold.geometry.commonStart ≤ cut i := by
      rw [htest]
      exact cut_ge i
    have hanchor_ge : Sold.workingAnchor ≤ anchor i := by
      rw [htest]
      exact anchor_ge i
    have hback : cut i = anchor i - Sreq.backstep := backstep i
    obtain ⟨Qs⟩ := restriction Sreq Unit Sfam Seval Sbounds (fun _ => cut i) (fun _ => anchor i)
      (fun _ => hcut_ge) (fun _ => hanchor_ge) (fun _ => hback)
    have hleft : PacketTestStartRestriction Sold (Qs.controlled.family.test ()) (cut i) (anchor i) :=
      Qs.controlled.tests ()
    have hright : PacketTestStartRestriction Sold (Q.family.test i) (cut i) (anchor i) := by
      rw [htest]
      exact Q.tests i
    have hident : Qs.controlled.family.test () = Q.family.test i :=
      passiveProfile_startRestriction_eq Sold _ _ (cut i) (anchor i) hleft hright
    let base := Qs.controlled.family.test ()
    let O := (L.lift i).ordinary
    let V (w : ℝ) : VanishingModulus := {
      value := fun u => (Qs.controlled.family.smallJets w).value u + (L.modulus w).value u
      nonnegative := fun u =>
        add_nonneg ((Qs.controlled.family.smallJets w).nonnegative u) ((L.modulus w).nonnegative u)
      tends_zero := by
        simpa only [add_zero] using
          ((Qs.controlled.family.smallJets w).tends_zero.add (L.modulus w).tends_zero) }
    let oneLift : PassiveLift r base R := {
      ordinary := O
      anchor := anchor i
      anchor_eq := by
        have hwa : base.workingAnchor = (Q.family.test i).workingAnchor :=
          congrArg PacketTest.workingAnchor hident
        exact hwa.trans ((L.lift i).anchor_eq.trans hLanchor)
      range := by
        intro sign j z hz
        have hdom : (base.geometry.room sign j).domain =
            ((Q.family.test i).geometry.room sign j).domain :=
          congrArg (fun T => (T.geometry.room sign j).domain) hident
        exact (L.lift i).range sign j z (hdom ▸ hz)
      start_le := by
        rw [hLanchor.symm]
        exact (L.lift i).start_le
      value_eq := by
        intro z
        rw [(L.lift i).value_eq z]
        exact congrArg (fun T => T.ordinary.value z) hident.symm }
    have hroomEq (sign : Bool) (j : Fin m) :
        ((oneLift.test).geometry.room sign j).domain =
          ((Q.family.test i).geometry.room sign j).domain := by
      dsimp [PassiveLift.test, passiveExtendTest]
      exact congrArg (fun T => (T.geometry.room sign j).domain) hident
    have hExt : oneLift.test = (L.lift i).test :=
      passiveExtendTest_congr hident rfl hLanchor.symm
        oneLift.anchor_eq (L.lift i).anchor_eq oneLift.range (L.lift i).range
        oneLift.start_le (L.lift i).start_le
    let familyLift : PassiveFamilyLift r Qs.controlled.family R := {
      lift := fun _ => oneLift
      bound := max Qs.controlled.family.commonBound L.bound
      bound_ge := le_max_left _ _
      modulus := V
      modulus_ge := fun w u => by
        dsimp [V]
        exact le_add_of_nonneg_right ((L.modulus w).nonnegative u)
      jet_bound := by
        intro v j aa ha u hu hf
        cases v
        rw [hident] at hf
        exact (L.jet_bound i j aa ha u hu hf).trans (le_max_right _ _)
      jet_small := by
        intro w v j aa hpos ha u hu hf hw
        cases v
        rw [hident] at hf hw
        exact (L.jet_small w i j aa hpos ha u hu hf hw).trans
          (le_add_of_nonneg_left ((Qs.controlled.family.smallJets w).nonnegative u))
      returns := fun ball hball hmem _ => L.returns ball hball hmem i
      words_le := L.words_le
      forward_strip := by
        intro u z hz hw
        cases u
        have hs : (Qs.controlled.family.test ()).geometry.commonStart =
            (Q.family.test i).geometry.commonStart :=
          congrArg (fun T => T.geometry.commonStart) hident
        rw [hs] at hz
        exact L.forward_strip i z hz hw
      room_width := by
        intro u sign j z hz
        cases u
        have hdom : ((Qs.controlled.family.test ()).geometry.room sign j).domain =
            ((Q.family.test i).geometry.room sign j).domain :=
          congrArg (fun T => (T.geometry.room sign j).domain) hident
        rw [hdom] at hz
        exact L.room_width i sign j z hz
      -- The restricted singleton keeps the old family's threshold, which need
      -- not equal the supplied family's. The scalar derivative on the current
      -- restricted rooms and the fixed target norm give growth for this threshold.
      growth :=
        OrdinaryRoomGrowth.of_profiled (fun _ => oneLift.test)
          Qs.controlled.family.threshold Qs.controlled.family.bufferBound
          (by
            intro u
            cases u
            simpa [PassiveLift.test, passiveExtendTest] using
              Qs.controlled.family.buffer_bound ())
          (fun _ => scalar.value) (fun _ => target) ‖target - Fin.append b r‖
          (norm_nonneg _) (fun _ => le_rfl)
          (fun _ z => by
            dsimp [PassiveLift.test, passiveExtendTest]
            exact hvalue z)
          (fun _ sign j z hz => by
            rw [hroomEq sign j] at hz
            have hzO : z ∈ O.domain := ((L.lift i).range sign j z hz).1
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
        refine ⟨C, fun u sign j z hz hf him => ?_⟩
        cases u
        dsimp at hz hf ⊢
        rw [hExt] at hz hf ⊢
        exact hC i sign j z hz hf him
      ordinaryTaylor := L.ordinaryTaylor.restrict (fun _ : Unit => i)
        (fun _ => rfl) (fun _ => rfl) (fun u sign j z hz => by
          cases u
          rwa [hident] at hz) le_rfl }
    let tail : PassiveProfileTailState P q r
        { request := Sreq, family := Sfam, evaluation := Seval, bounds := Sbounds }
        R target scalar := {
      cut := cut i
      anchor := anchor i
      cut_ge := hcut_ge
      anchor_ge := hanchor_ge
      backstep := hback
      request_refines := hW
      restriction := Qs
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
        exact determination_logarithm_eq (Qs.controlled.tests ()).path
          (Qs.controlled.tests ()).determination sign j l z }
    refine ⟨tail, rfl, rfl, ?_, ?_⟩
    · apply heq_of_eq
      dsimp only [PassiveProfileTailState.toState, PassiveFamilyLift.family,
        passiveExtendControlled]
      exact hExt
    · simpa [PassiveProfileTailState.toState, PassiveFamilyLift.evaluation,
        PassiveLift.evaluation, passiveLiftEvaluation] using (Qs.agreement ()).lifts

end Hilbert16.OrdinaryPacketPackages
