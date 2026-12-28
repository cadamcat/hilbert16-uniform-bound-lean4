import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.DifferentiatedBoundsStartRestriction
import Hilbert16.Blueprint.Pending.LabelGrowthStartRestriction
import Hilbert16.Blueprint.Pending.PacketStartRestriction
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StartEvaluationIdentity
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.StartRestrictionAlignment
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem bandRoom_of_data {sign : Bool} {B C : BandRoom sign}
    (hstart : B.start = C.start) (hlower : B.lower = C.lower) (hgood : B.good = C.good)
    (hside : B.side = C.side) (hupper : B.upper = C.upper)
    (hcw : B.collarWidth = C.collarWidth) (hsw : B.sideWidth = C.sideWidth) : B = C := by
  cases B; cases C; cases hstart; cases hlower; cases hgood; cases hside
  cases hupper; cases hcw; cases hsw; rfl

private theorem angularGeometry_of_data {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {G H : AngularGeometry P}
    (hroom : H.room = G.room) (hstart : H.commonStart = G.commonStart)
    (hdet : H.determination = G.determination) (hsideW : H.sideWeight = G.sideWeight)
    (hsideP : H.sidePower = G.sidePower) (heps : H.epsilon = G.epsilon)
    (hconst : H.constant = G.constant) (herr : H.error = G.error)
    (hjet : H.jetOrder = G.jetOrder) (hpoly : H.polylogPower = G.polylogPower)
    (hbuf : H.bufferPower = G.bufferPower) (hsideD : H.sideDefining = G.sideDefining) :
    H = G := by
  cases H; cases G; cases hroom; cases hstart; cases hdet; cases hsideW; cases hsideP
  cases heps; cases hconst; cases herr; cases hjet; cases hpoly; cases hbuf; cases hsideD; rfl

private theorem passiveProfile_startRestriction_eq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T U V : PacketTest F n b R) (s a : ℝ)
    (left : PacketTestStartRestriction T U s a)
    (right : PacketTestStartRestriction T V s a) : U = V := by
  have hpath : U.path = V.path := left.path.trans right.path.symm
  have hord : U.ordinary = V.ordinary := left.ordinary.trans right.ordinary.symm
  have hanchor : U.workingAnchor = V.workingAnchor := left.anchor.trans right.anchor.symm
  have hstart : U.geometry.commonStart = V.geometry.commonStart :=
    left.start.trans right.start.symm
  have hsideW : U.geometry.sideWeight = V.geometry.sideWeight :=
    left.sideWeight.trans right.sideWeight.symm
  have hsideP : U.geometry.sidePower = V.geometry.sidePower :=
    left.sidePower.trans right.sidePower.symm
  have heps : U.geometry.epsilon = V.geometry.epsilon :=
    left.epsilon.trans right.epsilon.symm
  have hconst : U.geometry.constant = V.geometry.constant :=
    left.constant.trans right.constant.symm
  have herr : U.geometry.error = V.geometry.error := left.error.trans right.error.symm
  have hjet : U.geometry.jetOrder = V.geometry.jetOrder :=
    left.jetOrder.trans right.jetOrder.symm
  have hpoly : U.geometry.polylogPower = V.geometry.polylogPower :=
    left.polylogPower.trans right.polylogPower.symm
  have hbuf : U.geometry.bufferPower = V.geometry.bufferPower :=
    left.bufferPower.trans right.bufferPower.symm
  have hsideD : U.geometry.sideDefining = V.geometry.sideDefining :=
    left.sideDefining.trans right.sideDefining.symm
  have hroom : U.geometry.room = V.geometry.room := by
    funext sign j
    apply bandRoom_of_data
    · calc (U.geometry.room sign j).start = U.geometry.commonStart :=
          U.geometry.common_start sign j
      _ = s := left.start
      _ = V.geometry.commonStart := right.start.symm
      _ = (V.geometry.room sign j).start := (V.geometry.common_start sign j).symm
    · exact (left.rooms sign j).1.trans (right.rooms sign j).1.symm
    · exact (left.rooms sign j).2.1.trans (right.rooms sign j).2.1.symm
    · exact (left.rooms sign j).2.2.1.trans (right.rooms sign j).2.2.1.symm
    · exact (left.rooms sign j).2.2.2.1.trans (right.rooms sign j).2.2.2.1.symm
    · exact (left.rooms sign j).2.2.2.2.1.trans (right.rooms sign j).2.2.2.2.1.symm
    · exact (left.rooms sign j).2.2.2.2.2.trans (right.rooms sign j).2.2.2.2.2.symm
  cases U with
  | mk path ordinary workingAnchor _ geometry _ _ _ _ _ _ _ =>
    cases V with
    | mk path' ordinary' workingAnchor' _ geometry' _ _ _ _ _ _ _ =>
      cases hpath
      cases hord
      cases hanchor
      have hgeom : geometry = geometry' :=
        angularGeometry_of_data hroom hstart
          (eq_of_heq (left.determination.trans right.determination.symm))
          hsideW hsideP heps hconst herr hjet hpoly hbuf hsideD
      cases hgeom
      rfl

private theorem determination_logarithm_eq {m k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} {G : AngularGeometry P} {G' : AngularGeometry Q}
    (hPQ : P = Q) (hd : HEq G.determination G'.determination)
    (sign : Bool) (j l : Fin m) (z : ℂ) :
    (G.determination sign j).logarithm l z = (G'.determination sign j).logarithm l z := by
  cases hPQ
  have h : G.determination = G'.determination := eq_of_heq hd
  rw [h]

private def controlledStartRestriction_reindex
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι κ : Type}
    {A : ControlledPacketTests F b R ι} {s a : ι → ℝ}
    (D : ControlledPacketStartRestriction A s a) (index : κ → ι) :
    ControlledPacketStartRestriction (A.reindex index) (fun j => s (index j)) (fun j => a (index j)) where
  family := D.family.reindex index
  tests := fun j => D.tests (index j)
  commonBound := D.commonBound
  smallJets := D.smallJets
  threshold := D.threshold
  backgrounds := by
    funext j
    exact congrFun D.backgrounds (index j)
  geometry_error := D.geometry_error

private def passiveFamilyLift_reindex
    {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} (r : Space q)
    {W : PacketRequest m n k b} {ι κ : Type}
    {B : ControlledPacketTests F b W ι} {R : PacketRequest m (n + q) k (Fin.append b r)}
    (L : PassiveFamilyLift r B R) (index : κ → ι) :
    PassiveFamilyLift r (B.reindex index) R where
  lift := fun j => L.lift (index j)
  bound := L.bound
  bound_ge := L.bound_ge
  modulus := L.modulus
  modulus_ge := L.modulus_ge
  jet_bound := fun j => L.jet_bound (index j)
  jet_small := fun w j => L.jet_small w (index j)
  returns := fun U hU hmem j => L.returns U hU hmem (index j)
  words_le := L.words_le
  forward_strip := fun j => L.forward_strip (index j)
  room_width := fun j => L.room_width (index j)
  growth := by
    obtain ⟨K, hK⟩ := L.growth
    exact ⟨K, fun j => hK (index j)⟩
  drift := by
    obtain ⟨C, hC⟩ := L.drift
    exact ⟨C, fun j => hC (index j)⟩
  ordinaryTaylor := L.ordinaryTaylor.restrict index (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => Set.Subset.rfl) le_rfl

/-- A profile lift over a common start restriction is realized on an exact
old member state, retaining the complete reindexed family and evaluation.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,93–127. -/
/- Restrict the exact old singleton using its own differentiated bounds.
Reindex Q.controlled to that singleton and keep the given restricted evaluation of the
member, restricting the singleton's bounds and growth to it.
Reindex L with its exact bound, modulus and growth data, then form the tail.
The full controlled-family metadata and evaluation identities give the state equality. -/
theorem passiveExactRestrictedProfileTailState_exists
    {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (r : Space q)
    (R : PacketRequest m (n + q) k (Fin.append b r)) (W : PacketRequest m n k b)
    (hW : (passivePushRequest r R).Refines W) {ι : Type}
    (A : ControlledPacketTests F b W ι)
    (E : ∀ a, PacketEvaluation P.core (A.test a))
    (B : DifferentiatedPacketBounds A E) (i : ι)
    (memberBounds : DifferentiatedPacketBounds (A.reindex (fun _ : Unit => i))
      (fun _ => E i))
    (cut anchor : ι → ℝ)
    (cut_ge : ∀ a, (A.test a).geometry.commonStart ≤ cut a)
    (anchor_ge : ∀ a, (A.test a).workingAnchor ≤ anchor a)
    (backstep : ∀ a, cut a = anchor a - W.backstep)
    (Q : PacketFamilyStartRestriction A E B cut anchor)
    (target : Space (n + q)) (scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder)
    (L : PassiveFamilyLift r Q.controlled.family R)
    (lift_anchor : (L.lift i).anchor = anchor i)
    (value : ∀ z, (L.lift i).ordinary.value z =
      profiledOrdinaryValue (Fin.append b r) target (scalar.value z 0))
    (reference : ∀ u j, (L.lift i).ordinary.real_reference u j =
      Fin.append b r j + scalar.real_reference u 0 * (target j - Fin.append b r j))
    (domain : (L.lift i).ordinary.domain = scalar.domain ∩ (A.test i).ordinary.domain)
    (restriction : PacketStartRestrictionStatement P.core) :
    ∃ T : PassiveProfileTailState P q r
        { request := W, family := A.reindex (fun _ : Unit => i),
          evaluation := fun _ => E i, bounds := memberBounds } R target scalar,
      T.cut = cut i ∧ T.anchor = anchor i ∧
      ∃ bounds : DifferentiatedPacketBounds (L.family.reindex (fun _ : Unit => i))
          (fun _ => L.evaluation Q.evaluation i),
        T.toState =
          { request := passiveWorkingRequest r R W,
            family := L.family.reindex (fun _ : Unit => i),
            evaluation := fun _ => L.evaluation Q.evaluation i, bounds := bounds } := by
  classical
  let S_old : PacketPathState P.core :=
    { request := W, family := A.reindex (fun _ : Unit => i),
      evaluation := fun _ => E i, bounds := memberBounds }
  have hcut_ge : ∀ u : Unit, (S_old.family.test u).geometry.commonStart ≤ cut i := fun _ => cut_ge i
  have hanchor_ge : ∀ u : Unit, (S_old.family.test u).workingAnchor ≤ anchor i := fun _ => anchor_ge i
  have hback : ∀ u : Unit, cut i = anchor i - W.backstep := fun _ => backstep i
  obtain ⟨Q_raw⟩ := restriction W Unit S_old.family S_old.evaluation S_old.bounds
    (fun _ => cut i) (fun _ => anchor i) hcut_ge hanchor_ge hback
  let D_reindex := controlledStartRestriction_reindex Q.controlled (fun _ : Unit => i)
  let Q'_eval : ∀ u : Unit, PacketEvaluation P.core (D_reindex.family.test u) :=
    fun _ => Q.evaluation i
  have Q'_agr : ∀ u : Unit, PacketStartEvaluationAgreement (S_old.evaluation u) (Q'_eval u) :=
    fun _ => Q.agreement i
  obtain ⟨Q'_unif⟩ := uniformBounds_startRestriction_exists D_reindex hcut_ge hanchor_ge Q'_eval
    Q'_agr S_old.bounds.toUniformPacketBounds
  obtain ⟨Q'_diff⟩ := differentiatedBounds_startRestriction_exists hanchor_ge Q'_agr
    S_old.bounds Q'_unif
  let Q'_new : PacketFamilyStartRestriction S_old.family S_old.evaluation S_old.bounds
      (fun _ => cut i) (fun _ => anchor i) :=
    ⟨D_reindex, Q'_eval, Q'_agr, Q'_unif, Q'_diff,
      fun L K h => labelGrowth_startRestriction D_reindex hanchor_ge Q'_agr L K h⟩
  let L_unit := passiveFamilyLift_reindex r L (fun _ : Unit => i)
  have h_log : ∀ sign j l z,
      (((L_unit.lift ()).test).geometry.determination sign j).logarithm l z =
        ((S_old.family.test ()).geometry.determination sign j).logarithm l z := by
    intro sign j l z
    dsimp [L_unit, passiveFamilyLift_reindex, PassiveFamilyLift.lift, PassiveLift.test, passiveExtendTest]
    exact determination_logarithm_eq (Q.controlled.tests i).path
      (Q.controlled.tests i).determination sign j l z
  let T : PassiveProfileTailState P q r S_old R target scalar :=
    { cut := cut i
      anchor := anchor i
      cut_ge := cut_ge i
      anchor_ge := anchor_ge i
      backstep := backstep i
      request_refines := hW
      restriction := Q'_new
      lift := L_unit
      lift_anchor := fun _ => lift_anchor
      value := fun z => value z
      reference := fun u j => reference u j
      domain := domain
      logarithm := h_log }
  refine ⟨T, rfl, rfl, ?_⟩
  have heval_Q : ∀ u : Unit, Q'_eval u = Q.evaluation i := fun _ => rfl
  have heval : (L_unit.evaluation Q'_eval) = (fun _ => L.evaluation Q.evaluation i) := by
    funext u
    dsimp [L_unit, passiveFamilyLift_reindex, PassiveFamilyLift.evaluation, PassiveLift.evaluation]
    exact congrArg (fun Ev => (L.lift i).evaluation Ev) (heval_Q u)
  have hP : ∃ bounds : DifferentiatedPacketBounds (L.family.reindex (fun _ : Unit => i)) (L_unit.evaluation Q'_eval),
      T.toState =
        { request := passiveWorkingRequest r R W
          family := L.family.reindex (fun _ : Unit => i)
          evaluation := L_unit.evaluation Q'_eval
          bounds := bounds } := ⟨T.toState.bounds, rfl⟩
  rw [heval] at hP
  exact hP

end Hilbert16.OrdinaryPacketPackages
