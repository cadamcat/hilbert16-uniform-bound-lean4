import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
import Hilbert16.RequestRooms.AngularRooms
/-! # Source room preparation at the previous path state’s retained joins -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S : PacketRequest m n k b}

private theorem geometry_value {P Q : FreePath F} {G : AngularGeometry P} {D : AngularGeometry Q}
    {Z : Type} (path : P = Q) (same : HEq G D) (value : ∀ {path : FreePath F}, AngularGeometry path → Z) : value G = value D := by
  subst Q
  rw [eq_of_heq same]

private def alignedInputEvaluation {d : ℕ} {g : LiftedFunction Tag d} {D E : Set ℂ}
    {input output : ℂ → ComplexSpace d} (same : input = output)
    (value : LiftedEvaluation g D input) (inside : E ⊆ D) : LiftedEvaluation g E output :=
  same ▸ value.restrict inside

private theorem alignedInputEvaluation_lift {d : ℕ} {g : LiftedFunction Tag d} {D E : Set ℂ}
    {input output : ℂ → ComplexSpace d} (same : input = output)
    (value : LiftedEvaluation g D input) (inside : E ⊆ D) :
    (alignedInputEvaluation same value inside).lift = value.lift := by
  subst output
  rfl

private theorem alignedInputEvaluation_jet {d : ℕ} {g : LiftedFunction Tag d} {D E : Set ℂ}
    {input output : ℂ → ComplexSpace d} (same : input = output)
    (value : LiftedEvaluation g D input) (inside : E ⊆ D) :
    (alignedInputEvaluation same value inside).jet = value.jet := by
  subst output
  rfl

/-- Read the original flag evaluation on smaller rooms with the same input
and the same retained determination values. All cutoff data are copied.
Source: 03-separation.tex:106–109,146–147; 04-calculus.tex:95–109. -/
def PacketFlagEvaluation.onRetainedSubroomsWithValues {T : PacketTest F n b R} {U : PacketTest F n b S}
    (E : PacketFlagEvaluation C T) (input : T.input = U.input)
    (rooms : ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain)
    (background : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (T.geometry.determination sign j).background z l = (U.geometry.determination sign j).background z l)
    (log : ∀ sign j l z, z ∈ (U.geometry.room sign j).domain →
      (T.geometry.determination sign j).logarithm l z = (U.geometry.determination sign j).logarithm l z) :
    PacketFlagEvaluation C U where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := alignedInputEvaluation input (E.background sign j l) (rooms sign j)
  logarithm sign j l := alignedInputEvaluation input (E.logarithm sign j l) (rooms sign j)
  background_lift sign j l := (alignedInputEvaluation_lift input _ _).trans (E.background_lift sign j l)
  logarithm_lift sign j l := (alignedInputEvaluation_lift input _ _).trans (E.logarithm_lift sign j l)
  background_identity sign j l z hz := by
    rw [alignedInputEvaluation_jet]
    exact (E.background_identity sign j l z (rooms sign j hz)).trans (background sign j l z hz)
  logarithm_identity sign j l z hz := by
    rw [alignedInputEvaluation_jet]
    exact (E.logarithm_identity sign j l z (rooms sign j hz)).trans (log sign j l z hz)
  cutoffDomain := E.cutoffDomain
  cutoff c := alignedInputEvaluation input (E.cutoff c) Set.Subset.rfl

/-- The same readback when the determination functions are literally
copied, including their values off the selected rooms.
Source: 03-separation.tex:106–109,146–147; 04-calculus.tex:95–109. -/
def PacketFlagEvaluation.onRetainedSubrooms {T : PacketTest F n b R} {U : PacketTest F n b S}
    (E : PacketFlagEvaluation C T) (input : T.input = U.input)
    (rooms : ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain)
    (background : ∀ sign j l z,
      (T.geometry.determination sign j).background z l = (U.geometry.determination sign j).background z l)
    (log : ∀ sign j l z,
      (T.geometry.determination sign j).logarithm l z = (U.geometry.determination sign j).logarithm l z) :
    PacketFlagEvaluation C U :=
  PacketFlagEvaluation.onRetainedSubroomsWithValues E input rooms
    (fun s j l z _ => background s j l z) (fun s j l z _ => log s j l z)

/-- Fit a selected later context test inside the retained collars of the
previous path state while keeping its current side, tests and flags. The
following room's lower boundary is raised to the narrowed collar edge.
Source: 03-separation.tex:106–112,146–147,1211–1287; 04-calculus.tex:34–77,95–109. -/
theorem prepareRetainedSourceRooms_with_power (old : PacketTest F n b R)
    (A : ControlledPacketTests F b S Unit) (angular : A.InAngularRooms)
    (seed : PacketFlagEvaluation C (A.test ()))
    (same : SamePacketPath old (A.test ()))
    (later : old.geometry.commonStart ≤ (A.test ()).geometry.commonStart)
    (constant : old.geometry.constant ≤ (A.test ()).geometry.constant)
    (angle : ∀ j ∈ R.retainedJoins, (A.test ()).geometry.epsilon j = old.geometry.epsilon j)
    (contours : ∀ sign j, j ∈ R.retainedJoins → ∀ u, (A.test ()).geometry.commonStart < u →
      ((A.test ()).geometry.room sign j).good u = (old.geometry.room sign j).good u) :
    ∃ (B : ControlledPacketTests F b S Unit) (given : PacketFlagEvaluation C (B.test ())),
      B.InAngularRooms ∧ SamePacketPath (A.test ()) (B.test ()) ∧
      (B.test ()).workingAnchor = (A.test ()).workingAnchor ∧ given.lift = seed.lift ∧
      (∀ j, (B.test ()).geometry.epsilon j = (A.test ()).geometry.epsilon j) ∧
      (∀ sign j, ((B.test ()).geometry.room sign j).good = ((A.test ()).geometry.room sign j).good) ∧
      (∀ sign j, j ∈ R.retainedJoins → ((B.test ()).geometry.room sign j).collar ⊆
        (old.geometry.room sign j).collar) ∧
      (∀ M, OrdinaryTaylorControl A M → Nonempty (OrdinaryTaylorControl B M)) ∧
      (B.test ()).geometry.sidePower = (A.test ()).geometry.sidePower := by
  let T := A.test ()
  have realRates : old.path.rate = T.path.rate := by
    unfold FreePath.rate
    rw [same.2.1]
  obtain ⟨G, start, det, bound, side, power, epsilon, error, order, logPower, buffer, rooms, starts,
    root, _, width, domains⟩ :=
    AngularGeometry.exists_retainedCollars_of_same_rate T.geometry old.geometry realRates R.retainedJoins
      T.geometry.commonStart le_rfl later constant angle contours
  let G' (i : Unit) : AngularGeometry (A.test i).path := by cases i; exact G
  have domain (i : Unit) (sign : Bool) (j : Fin m) :
      ((G' i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := by
    cases i
    exact domains sign j
  obtain ⟨B, tests, _, _, taylor⟩ := ControlledPacketTests.onSubgeometry A G'
    (fun i => by cases i; exact start.ge) domain
    (fun i => by cases i; exact det) (fun i => by cases i; exact side) (fun i => by cases i; exact epsilon)
    (fun i => by cases i; exact order) (fun i => by cases i; exact error) (fun i => by cases i; exact logPower)
    A.commonBound (fun i => by cases i; exact (bound.le.trans (A.geometry_bound ())).trans (le_max_left _ _))
    A.bufferBound (fun i => by cases i; exact buffer.le.trans (A.buffer_bound ()))
  have path : (B.test ()).path = T.path := (tests ()).1
  have ordinary : (B.test ()).ordinary = T.ordinary := (tests ()).2.1
  have geometry : HEq (B.test ()).geometry G := (tests ()).2.2.1
  have sameInputs : SamePacketPath T (B.test ()) := by
    unfold SamePacketPath
    rw [path, ordinary]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have inputs : T.input = (B.test ()).input := by
    exact funext fun z => PacketTest.SameInputs.input_eq sameInputs z
  have inside (sign : Bool) (j : Fin m) : ((B.test ()).geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain := by
    rw [geometry_value path geometry (fun D => (D.room sign j).domain)]
    exact domains sign j
  let given := PacketFlagEvaluation.onRetainedSubrooms seed inputs inside
    (fun sign j l z => by rw [geometry_value path geometry (fun D => (D.determination sign j).background z l), det])
    (fun sign j l z => by rw [geometry_value path geometry (fun D => (D.determination sign j).logarithm l z), det])
  have anchor : (B.test ()).workingAnchor = T.workingAnchor := by
    rw [(tests ()).2.2.2, show (G' ()).commonStart = T.geometry.commonStart from start, T.geometry_backstep]
    ring
  have keepEpsilon (j : Fin m) : (B.test ()).geometry.epsilon j = T.geometry.epsilon j :=
    (geometry_value path geometry (fun D => D.epsilon j)).trans (congrFun epsilon j)
  have keepGood (sign : Bool) (j : Fin m) : ((B.test ()).geometry.room sign j).good = (T.geometry.room sign j).good :=
    (geometry_value path geometry (fun D => (D.room sign j).good)).trans (rooms sign j).1
  refine ⟨B, given, ?_, sameInputs, anchor, rfl, keepEpsilon, keepGood, ?_, taylor,
    (geometry_value path geometry (fun D => D.sidePower)).trans power⟩
  · obtain ⟨p, weight, h⟩ := angular
    refine ⟨p, weight, fun i => ?_⟩
    cases i
    have original := h ()
    refine ⟨fun j => (keepEpsilon j).trans (original.1 j), ?_, ?_, ?_, ?_⟩
    · rw [geometry_value path geometry (fun D => D.sideWeight), side]
      exact original.2.1
    · intro sign j u past
      rw [geometry_value path geometry (fun D => (D.room sign j).start), starts, ← T.geometry.common_start sign j] at past
      have limits := original.2.2.1 sign j u past
      have geomRoom := geometry_value path geometry (fun D => D.room sign j)
      rw [geomRoom, (rooms sign j).2.1, (rooms sign j).2.2.1, (rooms sign j).2.2.2,
        geometry_value path geometry (fun D => D.constant), geometry_value path geometry (fun D => D.bufferPower),
        bound, buffer, path]
      exact limits
    · rw [geometry_value path geometry (fun D => D.sidePower), geometry_value path geometry (fun D => D.bufferPower), power, buffer]
      exact original.2.2.2.1
    · intro sign j zero u past
      rw [geometry_value path geometry (fun D => (D.room sign j).start), starts, ← T.geometry.common_start sign j] at past
      rw [geometry_value path geometry (fun D => (D.room sign j).lower), root sign j zero, path]
      exact original.2.2.2.2 sign j zero u past
  · intro sign j retained z hz
    rw [geometry_value path geometry (fun D => (D.room sign j).collar)] at hz
    have past : T.geometry.commonStart < z.re := by
      have h := hz.1.1
      rw [starts] at h
      exact h
    have oldPast : (old.geometry.room sign j).start < z.re := by
      rw [old.geometry.common_start]
      exact later.trans_lt past
    have insideWidth : |signedHeight sign z - (old.geometry.room sign j).good z.re| <
        (old.geometry.room sign j).collarWidth z.re := by
      rw [← contours sign j retained z.re past, ← (rooms sign j).1]
      exact hz.2.trans_le (width sign j retained z.re)
    have heights := abs_lt.mp insideWidth
    have order := (old.geometry.room sign j).ordered z.re oldPast
    have side := (old.geometry.room sign j).side_positive z.re oldPast
    exact ⟨⟨oldPast, by linarith [order.1, heights.1], by linarith [order.2.1, order.2.2, heights.2]⟩, insideWidth⟩

#print axioms PacketFlagEvaluation.onRetainedSubrooms
end Hilbert16.CleanRoom
