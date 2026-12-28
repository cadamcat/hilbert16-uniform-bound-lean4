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
import Hilbert16.OrdinaryPacketPackages.Passive.Histories
import Hilbert16.OrdinaryPacketPackages.Passive.Lift
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Path
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.TailStates
import Hilbert16.OrdinaryPacketPackages.Passive.UniformRational
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePathDrift
import Hilbert16.OrdinaryPacketPackages.Pending.PassivePathGrowth
/-! # Passive initial states at the original start and anchor -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Rooms with the same start and the same contour data are the same room. -/
private theorem bandRoom_of_data {sign : Bool} {B C : BandRoom sign}
    (hstart : B.start = C.start) (hlower : B.lower = C.lower) (hgood : B.good = C.good)
    (hside : B.side = C.side) (hupper : B.upper = C.upper)
    (hcw : B.collarWidth = C.collarWidth) (hsw : B.sideWidth = C.sideWidth) : B = C := by
  cases B; cases C; cases hstart; cases hlower; cases hgood; cases hside
  cases hupper; cases hcw; cases hsw; rfl

/-- Geometries with the same rooms and the same retained data are equal. -/
private theorem angularGeometry_of_data {P : FreePath F} {G H : AngularGeometry P}
    (hroom : H.room = G.room) (hstart : H.commonStart = G.commonStart)
    (hdet : H.determination = G.determination) (hsideW : H.sideWeight = G.sideWeight)
    (hsideP : H.sidePower = G.sidePower) (heps : H.epsilon = G.epsilon)
    (hconst : H.constant = G.constant) (herr : H.error = G.error)
    (hjet : H.jetOrder = G.jetOrder) (hpoly : H.polylogPower = G.polylogPower)
    (hbuf : H.bufferPower = G.bufferPower) (hsideD : H.sideDefining = G.sideDefining) :
    H = G := by
  cases H; cases G; cases hroom; cases hstart; cases hdet; cases hsideW; cases hsideP
  cases heps; cases hconst; cases herr; cases hjet; cases hpoly; cases hbuf; cases hsideD; rfl

/-- Restricting a test at its own common start and working anchor returns that test. -/
private theorem packetTest_fixed_start {R : PacketRequest m n k b}
    {T U : PacketTest F n b R} {s a : ℝ} (h : PacketTestStartRestriction T U s a)
    (hs : s = T.geometry.commonStart) (ha : a = T.workingAnchor) : U = T := by
  have hpath : U.path = T.path := h.path
  have hord : U.ordinary = T.ordinary := h.ordinary
  have hanchor : U.workingAnchor = T.workingAnchor := h.anchor.trans ha
  have hstart : U.geometry.commonStart = T.geometry.commonStart := h.start.trans hs
  have hsideW : U.geometry.sideWeight = T.geometry.sideWeight := h.sideWeight
  have hsideP : U.geometry.sidePower = T.geometry.sidePower := h.sidePower
  have heps : U.geometry.epsilon = T.geometry.epsilon := h.epsilon
  have hconst : U.geometry.constant = T.geometry.constant := h.constant
  have herr : U.geometry.error = T.geometry.error := h.error
  have hjet : U.geometry.jetOrder = T.geometry.jetOrder := h.jetOrder
  have hpoly : U.geometry.polylogPower = T.geometry.polylogPower := h.polylogPower
  have hbuf : U.geometry.bufferPower = T.geometry.bufferPower := h.bufferPower
  have hsideD : U.geometry.sideDefining = T.geometry.sideDefining := h.sideDefining
  have hroom : U.geometry.room = T.geometry.room := by
    funext sign j
    apply bandRoom_of_data
    · calc (U.geometry.room sign j).start = U.geometry.commonStart :=
          U.geometry.common_start sign j
        _ = T.geometry.commonStart := h.start.trans hs
        _ = (T.geometry.room sign j).start := (T.geometry.common_start sign j).symm
    · exact (h.rooms sign j).1
    · exact (h.rooms sign j).2.1
    · exact (h.rooms sign j).2.2.1
    · exact (h.rooms sign j).2.2.2.1
    · exact (h.rooms sign j).2.2.2.2.1
    · exact (h.rooms sign j).2.2.2.2.2
  cases T with
  | mk path ordinary workingAnchor _ geometry _ _ _ _ _ _ _ =>
    cases U with
    | mk path' ordinary' workingAnchor' _ geometry' _ _ _ _ _ _ _ =>
      cases hpath; cases hord; cases hanchor
      have hgeom : geometry' = geometry :=
        angularGeometry_of_data hroom hstart (eq_of_heq h.determination) hsideW hsideP heps
          hconst herr hjet hpoly hbuf hsideD
      cases hgeom; rfl

/-- The extended test depends only on the old test, the ordinary test and the anchor. -/
private theorem passiveExtendTest_congr {q : ℕ} {r : Space q} {W : PacketRequest m n k b}
    {Rreq : PacketRequest m (n + q) k (Fin.append b r)}
    {U₁ U₂ : PacketTest F n b W}
    {O₁ O₂ : OrdinaryTest (n + q) (Fin.append b r) W.jetOrder} {wa₁ wa₂ : ℝ}
    (hU : U₁ = U₂) (hO : O₁ = O₂) (hwa : wa₁ = wa₂)
    (hwa₁ : U₁.workingAnchor = wa₁) (hwa₂ : U₂.workingAnchor = wa₂)
    (hr₁ : ∀ sign j z, z ∈ (U₁.geometry.room sign j).domain →
      z ∈ O₁.domain ∧ O₁.value z ∈ (passiveWorkingRequest r Rreq W).ordinary.larger)
    (hr₂ : ∀ sign j z, z ∈ (U₂.geometry.room sign j).domain →
      z ∈ O₂.domain ∧ O₂.value z ∈ (passiveWorkingRequest r Rreq W).ordinary.larger)
    (hs₁ : O₁.start ≤ wa₁ - W.backstep) (hs₂ : O₂.start ≤ wa₂ - W.backstep) :
    passiveExtendTest U₁ Rreq O₁ wa₁ hwa₁ hr₁ hs₁ =
      passiveExtendTest U₂ Rreq O₂ wa₂ hwa₂ hr₂ hs₂ := by
  cases hU; cases hO; cases hwa; rfl

/-- Restrict the supplied old singleton at its existing start and anchor.
A restriction at these same values has the same test: compare all room data,
geometry data, path, ordinary test and anchor. Use the supplied lifted ordinary
test for the singleton lift; take the max of the two common bounds and the
sum of the two small-jet moduli. The restricted evaluation keeps its old lifts.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,93–127,1089–1144. -/
theorem passiveInitialTailState_exists (P : RealPacketField Tag F n b) (q : ℕ) (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F b W ι) (a : ι) (S : PacketPathState P.core)
    (request : S.request = W) (test : HEq (S.family.test ()) (A.test a))
    (d : PassiveDatum n q) (pole : d.pole + 1 ≤ (A.test a).geometry.commonStart)
    (L : PassiveFamilyLift r A R)
    (anchor : (L.lift a).anchor = (A.test a).workingAnchor)
    (value : ∀ z, (L.lift a).ordinary.value z =
      Fin.append ((A.test a).ordinary.value z)
        (passivePath b r d (A.test a).ordinary.value z))
    (reference : ∀ u, (L.lift a).ordinary.real_reference u =
      Fin.append ((A.test a).ordinary.real_reference u)
        (passivePathReal b r d (A.test a).ordinary.real_reference u))
    (restriction : PacketStartRestrictionStatement P.core) :
    ∃ T : PassiveTailState P q r S R d,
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
    have hpoleBase : d.pole + 1 ≤ base.geometry.commonStart := by
      rw [show base.geometry.commonStart = (A.test a).geometry.commonStart from
        congrArg (fun T => T.geometry.commonStart) (hfixed.trans htest)]
      exact pole
    have hvalueBase : ∀ z, O.value z =
        Fin.append (base.ordinary.value z) (passivePath b r d base.ordinary.value z) := by
      rw [show base.ordinary.value = (A.test a).ordinary.value from
        congrArg (fun T => T.ordinary.value) (hfixed.trans htest)]
      exact hvalue
    have hreferenceBase : ∀ u, O.real_reference u =
        Fin.append (base.ordinary.real_reference u)
          (passivePathReal b r d base.ordinary.real_reference u) := by
      rw [show base.ordinary.real_reference = (A.test a).ordinary.real_reference from
        congrArg (fun T => T.ordinary.real_reference) (hfixed.trans htest)]
      exact hreference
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
          congrArg (fun T => T.geometry.commonStart) (hfixed.trans htest)
        rw [hs] at hz
        exact L.forward_strip a z hz hw
      room_width := by
        intro i sign j z hz
        cases i
        have hdom : ((Q.controlled.family.test ()).geometry.room sign j).domain =
            ((A.test a).geometry.room sign j).domain :=
          congrArg (fun T => (T.geometry.room sign j).domain) (hfixed.trans htest)
        rw [hdom] at hz
        exact L.room_width a sign j z hz
      growth :=
        OrdinaryRoomGrowth.of_passivePath Q.controlled.family.ordinary_room_growth
          Q.controlled.family.bufferBound Q.controlled.family.buffer_bound _ (fun _ => d)
          (fun _ => rfl) (fun _ => HEq.rfl) (fun _ z => hvalueBase z) (fun _ => hpoleBase)
          (d.anchor - d.pole) ‖d.linear‖ ‖d.offset‖ (sub_nonneg.2 d.pole_lt.le)
          (fun _ => le_mul_of_one_le_right (sub_nonneg.2 d.pole_lt.le) (by linarith [hpoleBase]))
          (fun _ => le_rfl) (fun _ => le_rfl)
          (fun i => sub_le_sub_right (Q.controlled.tests i).anchor.le _)
      drift :=
        OrdinaryRoomDrift.of_passivePath Q.controlled.family.ordinary_room_drift _ (fun _ => d)
          (fun _ => rfl) (fun _ => HEq.rfl) (fun _ z => hvalueBase z) (fun _ u => hreferenceBase u)
          (fun _ => hpoleBase) (d.anchor - d.pole) ‖d.linear‖ ‖d.offset‖ (sub_nonneg.2 d.pole_lt.le)
          (fun _ => le_mul_of_one_le_right (sub_nonneg.2 d.pole_lt.le) (by linarith [hpoleBase]))
          (fun _ => le_rfl) (fun _ => le_rfl)
          (fun i => sub_le_sub_right (Q.controlled.tests i).anchor.le _)
      ordinaryTaylor := L.ordinaryTaylor.restrict (fun _ : Unit => a)
        (fun _ => rfl) (fun _ => rfl) (fun i sign j z hz => by
          cases i
          have hdom : ((Q.controlled.family.test ()).geometry.room sign j).domain =
              ((A.test a).geometry.room sign j).domain :=
            congrArg (fun T => (T.geometry.room sign j).domain) (hfixed.trans htest)
          rwa [hdom] at hz) le_rfl }
    let tail : PassiveTailState P q r
        { request := Sreq, family := Sfam, evaluation := Seval, bounds := Sbounds } R d := {
      cut := cut0
      anchor := anchor0
      cut_ge := le_rfl
      anchor_ge := le_rfl
      backstep := hback
      pole_before := le_of_le_of_eq pole
        (congrArg (fun T => T.geometry.commonStart) htest).symm
      request_refines := hW
      restriction := Q
      lift := familyLift
      lift_anchor := fun _ => rfl
      value := fun z => by
        rw [hvalue z, congrArg (fun T => T.ordinary) htest.symm]
      reference := fun u => by
        rw [hreference u, congrArg (fun T => T.ordinary) htest.symm] }
    refine ⟨tail, congrArg (fun T => T.geometry.commonStart) htest,
      congrArg PacketTest.workingAnchor htest, ?_, ?_⟩
    · apply heq_of_eq
      dsimp only [PassiveTailState.toState, PassiveFamilyLift.family, passiveExtendControlled]
      exact passiveExtendTest_congr (hfixed.trans htest) rfl
        (by rw [hLanchor]; exact congrArg PacketTest.workingAnchor htest)
        oneLift.anchor_eq (L.lift a).anchor_eq oneLift.range (L.lift a).range
        oneLift.start_le (L.lift a).start_le
    · simpa [PassiveTailState.toState, PassiveFamilyLift.evaluation, PassiveLift.evaluation,
        passiveLiftEvaluation] using (Q.agreement ()).lifts

end Hilbert16.OrdinaryPacketPackages
