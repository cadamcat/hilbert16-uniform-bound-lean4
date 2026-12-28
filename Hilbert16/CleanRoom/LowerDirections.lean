import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Independent variations of the lower block and the fresh parameter

Hold the extra inputs fixed. The two derivatives of the source
insertion are the lower inclusion and the fresh coordinate vector.
Deleting the fresh coordinate kills exactly the second variation.
Source: `05-elimination.tex:334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

def lowerIn : Space Y.n →L[ℝ] Space (X.n + e) :=
  ContinuousLinearMap.pi fun i => Fin.addCases
    (fun j => Fin.lastCases 0 (fun l => ContinuousLinearMap.proj l) (Fin.cast R.center.1 j))
    (fun _ => 0) i

def unitParameter : Space (X.n + e) := R.withParameter 0 1 0

def lowerOut : Space (X.n + e) →L[ℝ] Space Y.n :=
  coordinateSelector (𝕜 := ℝ)
    (fun j => Fin.castAdd e (Fin.cast R.center.1.symm j.castSucc))

theorem lowerIn_apply (y : Space Y.n) : R.lowerIn y = R.withParameter y 0 0 := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨j, rfl⟩ := (finCongr R.center.1.symm).surjective i
    induction j using Fin.lastCases <;> simp [lowerIn, withParameter]
  | right i => simp [lowerIn, withParameter]

theorem lowerOut_withParameter (y : Space Y.n) (u : ℝ) (z : Space e) :
    R.lowerOut (R.withParameter y u z) = y := by
  funext j
  change R.withParameter y u z (Fin.castAdd e (Fin.cast R.center.1.symm j.castSucc)) = _
  simp [withParameter]

theorem drop_withParameter (y : Space Y.n) (u : ℝ) (z : Space e) :
    R.dropParameter (R.withParameter y u z) = Fin.append y z := by
  rw [R.dropParameter_apply]
  have h : R.lowerVariables (R.withParameter y u z) = y := R.lowerOut_withParameter y u z
  have g : unknownBlock (R.withParameter y u z) = z := by
    funext j
    simp only [unknownBlock, withParameter, Fin.append_right]
  rw [h, g]

theorem drop_unitParameter : R.dropParameter R.unitParameter = 0 := by
  rw [unitParameter, R.drop_withParameter]
  funext j
  induction j using Fin.addCases <;> simp

theorem withParameter_split (y : Space Y.n) (u : ℝ) (z : Space e) :
    R.withParameter y u z = R.withParameter 0 0 z + R.lowerIn y + u • R.unitParameter := by
  rw [R.lowerIn_apply, unitParameter]
  funext i
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨j, rfl⟩ := (finCongr R.center.1.symm).surjective i
    induction j using Fin.lastCases <;> simp [withParameter]
  | right i => simp [withParameter]

theorem norm_withParameter (y : Space Y.n) (u : ℝ) (z : Space e)
    {B : ℝ} (hy : ‖y‖ ≤ B) (hu : |u| ≤ B) (hz : ‖z‖ ≤ B) :
    ‖R.withParameter y u z‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg y).trans hy)).mpr fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨j, rfl⟩ := (finCongr R.center.1.symm).surjective i
    induction j using Fin.lastCases with
    | last => simpa [withParameter, Real.norm_eq_abs] using hu
    | cast j => simpa [withParameter] using (norm_le_pi_norm y j).trans hy
  | right i => simpa [withParameter] using (norm_le_pi_norm z i).trans hz

theorem norm_lowerIn (y : Space Y.n) : ‖R.lowerIn y‖ ≤ ‖y‖ := by
  rw [R.lowerIn_apply]
  exact R.norm_withParameter _ _ _ le_rfl (by simp) (by simp)

theorem norm_unitParameter : ‖R.unitParameter‖ ≤ 1 :=
  R.norm_withParameter _ _ _ (by simp) (by simp) (by simp)

theorem norm_drop_lowerIn (y : Space Y.n) : ‖y‖ ≤ ‖R.dropParameter (R.lowerIn y)‖ := by
  rw [R.lowerIn_apply, R.drop_withParameter]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simpa only [Fin.append_left] using
    norm_le_pi_norm (Fin.append y (0 : Space e)) (Fin.castAdd e j)

theorem lowerIn_derivative (y : Space Y.n) (u : ℝ) (z : Space e) :
    HasFDerivAt (fun q => R.withParameter q u z) R.lowerIn y := by
  rw [funext fun q => R.withParameter_split q u z]
  exact (R.lowerIn.hasFDerivAt.const_add _).add_const _

theorem parameter_derivative (y : Space Y.n) (u : ℝ) (z : Space e) :
    HasDerivAt (fun v => R.withParameter y v z) R.unitParameter u := by
  rw [funext fun v => R.withParameter_split y v z]
  simpa using ((hasDerivAt_id' u).smul_const R.unitParameter).const_add
    (R.withParameter 0 0 z + R.lowerIn y)

#print axioms lowerIn_derivative
#print axioms parameter_derivative
#print axioms norm_drop_lowerIn

end Hilbert16.CleanRoom.LiftRequest
