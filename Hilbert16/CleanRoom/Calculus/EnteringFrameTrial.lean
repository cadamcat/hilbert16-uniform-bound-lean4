import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringCollarPlacement
import Hilbert16.CleanRoom.Calculus.EnteringFreePhase
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringTrialWindow
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # The rejoined frame trial at the entering point

At an active entering window with a free predecessor, the prescribed
angle and the common free phase place the target in the old trial's
canonical collar. Agreement at the two real columns keeps the entering
inequalities. This uses the rejoined trial and the original reference.
Source: `03-separation.tex:115–124,149–172`;
`04-calculus.tex:101–127,795–812,1077–1086`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {near : Set (ComplexSpace n)} {order : ℕ} {X : FrameTrials C near order A}

/-- The real backgrounds of the trial agree with the reference at the
abscissa of its complex target, by the zero-th matched jet. -/
theorem FrameServing.referenceBackground_at_trial (S : FrameServing C mark power W X) (i : ι) :
    (S.actual.test i).path.referenceBackground (X.point i).re =
      (A.test i).path.referenceBackground (X.point i).re := by
  let v := (X.point i).re
  have past := (S.actual.test i).geometry_backstep ▸ S.before i
  have law := (S.references i v past).2
  have realInput : packetRealSourcePath (S.actual.test i) v =
      freePathInput (A.test i).path (X.tests.reference i) v := by
    change Fin.append ((S.actual.test i).ordinary.real_reference v)
      (fun j => (Complex.exp ((S.actual.test i).path.freeLog v j)).re) =
        Fin.append (X.tests.reference i v) (fun j => (Complex.exp ((A.test i).path.freeLog v j)).re)
    rw [S.free_log, S.ordinary, X.tests.test_reference]
  rw [realInput] at law
  funext l
  have matched := X.background_jets i l 0 (Nat.zero_le _)
  simp only [realJet, Function.iterate_zero, id_eq] at matched
  exact (congrFun law l).trans (Complex.ofReal_injective matched)

/-- An exact-phase rejoin places the original complex point in its
entering collar and carries the two-column logarithmic window. -/
theorem rejoined_entering_of_matched_columns {P Q : FreePath F}
    (T : AngularGeometry P) (U : AngularGeometry Q) {sign : Bool} (j : Fin m) (positive : 0 < j.val)
    {z : ℂ} {u Cw Cw' : ℝ} (free : (⟨j.val - 1, by omega⟩ : Fin m) ∈ Set.range F.freeNode)
    (sourceU : T.commonStart < u) (trialU : U.commonStart < u) (trialV : U.commonStart < z.re)
    (same : Q.freeLog = P.freeLog)
    (angle : U.epsilon ⟨j.val - 1, by omega⟩ = T.epsilon ⟨j.val - 1, by omega⟩)
    (rate : Q.rate ⟨j.val - 1, by omega⟩ z.re = P.rate ⟨j.val - 1, by omega⟩ z.re)
    (width : T.epsilon ⟨j.val - 1, by omega⟩ / (4 * (P.rate ⟨j.val - 1, by omega⟩ z.re) ^ 2) ≤
      (U.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re)
    (error : T.error.value z.re < 1) (trialError : U.error.value z.re < 1)
    (side : T.sidePower ≤ U.sidePower) (windowConstant : Cw ≤ Cw')
    (column : Q.referenceBackground u = P.referenceBackground u)
    (target : Q.referenceBackground z.re = P.referenceBackground z.re)
    (cap : Q.uncappedAnchor ⟨j.val - 1, by omega⟩ = P.uncappedAnchor ⟨j.val - 1, by omega⟩)
    (collar : z ∈ (T.room sign ⟨j.val - 1, by omega⟩).collar)
    (active : P.scale j u / Real.rpow (P.referenceLog j u) (T.sidePower + 3) < P.enteringExceptional j)
    (window :
      |P.referenceLog ⟨j.val - 1, by omega⟩ z.re - P.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
        Cw * Real.log (2 + P.enteringExceptional j)) :
    z ∈ (U.room sign ⟨j.val - 1, by omega⟩).collar ∧ z ∈ (U.room sign j).domain ∧
      Q.scale j u / Real.rpow (Q.referenceLog j u) (U.sidePower + 3) < Q.enteringExceptional j ∧
      |Q.referenceLog ⟨j.val - 1, by omega⟩ z.re - Q.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
        Cw' * Real.log (2 + Q.enteringExceptional j) := by
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have past : T.commonStart < z.re := (T.common_start sign p).symm.trans_lt collar.1.1
  have good := free_good_contour_eq_of_common_path T U sign free past trialV same.symm angle.symm rate.symm error trialError
  have wider : (T.room sign p).collarWidth z.re ≤ (U.room sign p).collarWidth z.re :=
    (T.collar_width_quarter sign p z.re collar.1.1).trans width
  have inCollar := entering_trial_of_same_good T U j positive trialV good wider collar
  obtain ⟨active', window'⟩ := entering_trial_window_of_matched_columns T U j positive sourceU
    (U.path_start.trans_lt trialU) (T.path_start.trans_lt past) (U.path_start.trans_lt trialV)
    same column target cap side windowConstant active window
  exact ⟨inCollar.1, inCollar.2, active', window'⟩

/-- The trial supports an entering read at its exact old target. The
window constant may have been increased when choosing the old request. -/
theorem FrameServing.rejoined_entering (S : FrameServing C mark power W X) (D : RejoinedTrialData S.actual)
    (i : ι) (positive : 0 < (X.band i).val) {u : ℝ}
    (free : (⟨(X.band i).val - 1, by omega⟩ : Fin m) ∈ Set.range F.freeNode)
    (startU : (A.test i).geometry.commonStart < u) (trialU : (D.geometry i).commonStart < u)
    (trialV : (D.geometry i).commonStart < (X.point i).re)
    (oldAngle : (D.geometry i).epsilon ⟨(X.band i).val - 1, by omega⟩ =
      (A.test i).geometry.epsilon ⟨(X.band i).val - 1, by omega⟩)
    (width : (A.test i).geometry.epsilon ⟨(X.band i).val - 1, by omega⟩ /
      (4 * ((A.test i).path.rate ⟨(X.band i).val - 1, by omega⟩ (X.point i).re) ^ 2) ≤
      ((D.geometry i).room (X.sign i) ⟨(X.band i).val - 1, by omega⟩).collarWidth (X.point i).re)
    (error : (A.test i).geometry.error.value (X.point i).re < 1)
    (trialError : (D.geometry i).error.value (X.point i).re < 1)
    (side : (A.test i).geometry.sidePower ≤ power) (windowConstant : R.collarWindowConstant ≤ W.collarWindowConstant)
    (column : (S.actual.test i).path.referenceBackground u = (A.test i).path.referenceBackground u)
    (collar : X.point i ∈ ((A.test i).geometry.room (X.sign i) ⟨(X.band i).val - 1, by omega⟩).collar)
    (active : (A.test i).path.scale (X.band i) u /
      Real.rpow ((A.test i).path.referenceLog (X.band i) u) ((A.test i).geometry.sidePower + 3) <
        (A.test i).path.enteringExceptional (X.band i))
    (window :
      |(A.test i).path.referenceLog ⟨(X.band i).val - 1, by omega⟩ (X.point i).re -
        (A.test i).path.referenceLog ⟨(X.band i).val - 1, by omega⟩ u| ≤
          R.collarWindowConstant * Real.log (2 + (A.test i).path.enteringExceptional (X.band i))) :
    X.point i ∈ ((D.geometry i).room (X.sign i) ⟨(X.band i).val - 1, by omega⟩).collar ∧
      X.point i ∈ ((D.geometry i).room (X.sign i) (X.band i)).domain ∧
      (S.actual.test i).path.scale (X.band i) u /
        Real.rpow ((S.actual.test i).path.referenceLog (X.band i) u) ((D.geometry i).sidePower + 3) <
          (S.actual.test i).path.enteringExceptional (X.band i) ∧
      |(S.actual.test i).path.referenceLog ⟨(X.band i).val - 1, by omega⟩ (X.point i).re -
        (S.actual.test i).path.referenceLog ⟨(X.band i).val - 1, by omega⟩ u| ≤
          W.collarWindowConstant * Real.log (2 + (S.actual.test i).path.enteringExceptional (X.band i)) := by
  let T := A.test i
  let j := X.band i
  let p : Fin m := ⟨j.val - 1, by omega⟩
  let H := D.geometry i
  have cap : (S.actual.test i).path.uncappedAnchor p = T.path.uncappedAnchor p := by
    rw [S.marks, freeMarks, ite_eq_left free]
  have powers : T.geometry.sidePower ≤ H.sidePower := by
    rw [D.power, S.side_power]
    exact side
  exact rejoined_entering_of_matched_columns T.geometry H j positive free startU trialU trialV (S.free_log i)
    oldAngle (S.rate_eq i p) width error trialError powers windowConstant column
    (S.referenceBackground_at_trial i) cap collar active window

#print axioms rejoined_entering_of_matched_columns
#print axioms FrameServing.referenceBackground_at_trial
#print axioms FrameServing.rejoined_entering

end Hilbert16.CleanRoom
