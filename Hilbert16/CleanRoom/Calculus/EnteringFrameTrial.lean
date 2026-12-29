import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.EnteringCollarPlacement
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedFamily
import Hilbert16.CleanRoom.Calculus.EnteringTrialWindow
import Hilbert16.CleanRoom.Calculus.EnteringFreePhase
/-! # The rejoined frame trial at the entering point

At an active entering window with a free predecessor, the prescribed
angle and the common free phase place the target in the old trial's
canonical collar. Agreement at the two real columns keeps the entering
inequalities. This uses the rejoined trial and the original reference.
Source: `03-separation.tex:115–124,149–172`;
`04-calculus.tex:101–127,795–812,1077–1086`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {near : Set (ComplexSpace n)} {order : ℕ} {X : FrameTrials C near order A}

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

end Hilbert16.CleanRoom
