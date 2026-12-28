import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRayReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTrialReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowOfBandReads
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The analytic window from positive-height trials

At a real point the trial estimates pass to the limit at the chart mark.
Below the ray the root raw and its opposite sign have the same germ.
Source: `03-separation.tex:115–130,276–277`; `04-calculus.tex:197–205,540–605,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R : PacketRequest m n k b} {ι : Type}

/-- Joint trial reads of the admitted points strictly above the real ray suffice for the whole zero-prefix window. -/
theorem zeroPrefixWindow_of_trialReads (H : RegularOperation A B)
    (fam : ControlledPacketTests F b O ι) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
    (Hw : RateThreshold m) (r : ℕ) {M : ℝ} (marks : ι → Bool → Fin m → Tag)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ R.derivatives)
    (ordinary : ∀ i sign j z, (fam.test i).InWindow Hw z.re → z ∈ ((fam.test i).geometry.room sign j).domain →
      dist ((fam.test i).ordinary.value z) (fun j => (b j : ℂ)) ≤ admissionRadius H)
    (germs : ∀ i (e : Fin s) sign (j : Fin m) z, (fam.test i).InWindow Hw z.re →
      z ∈ ((fam.test i).geometry.room sign j).domain →
      SameGermAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) ((Em i e).lift sign j) (marks i sign j) ((fam.test i).input z))
    (rootMark : ∀ i sign (j : Fin m), j.val = 0 → marks i (!sign) j = marks i sign j)
    (positiveRead : ∀ i (e : Fin s) sign (j : Fin m) z, (fam.test i).InWindow Hw z.re →
      0 < signedHeight sign z → z ∈ ((fam.test i).geometry.room sign j).belowSide →
      WindowBandRead H (fam.test i) R e M (marks i) sign j z) :
    ∃ W : ZeroPrefixWindow H fam Em Hw r,
      W.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ W.radius = admissionBall H := by
  refine zeroPrefixWindow_of_bandReads H fam Em Hw r (M := M) marks words ordinary germs ?_
  intro i e sign j z win below domain
  refine windowBandRead_of_upward_and_ray H e (Em i e) below domain (rootMark i sign j)
    (germs i e sign j z win below.1) (fun σ => positiveRead i e σ j z win) ?_
  intro real
  have point : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [real])
  have noFringe : z ∉ ((fam.test i).geometry.room sign j).fringe := by
    intro hz
    have collar := ((fam.test i).geometry.room sign j).collar_small z.re below.1.1
    have high := hz.2.1
    simp only [signedHeight, real, mul_zero] at high
    linarith [collar.1, collar.2]
  obtain ⟨actual, _⟩ := ((Em i e).raw sign ⟨j.castSucc, 0⟩).representative_at
    (domain.resolve_right noFringe) ((Em i e).raw_lift sign j 0) rfl
  obtain ⟨rep, _⟩ := germs i e sign j z win below.1 actual
  have rayRoom : (z.re : ℂ) ∈ ((fam.test i).geometry.room sign j).domain := by
    rw [point]
    exact below.1
  have coefficient : (fam.test i).ordinary.value (z.re : ℂ) ∈ ((A.core e).coefficient true 0).domain := by
    rw [point]
    exact (admission_spec H).2.2.2.1 e true (mem_closedBall.mpr (ordinary i sign j z win below.1))
  have rayRep : RepresentativeAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) (marks i sign j)
      ((fam.test i).input (z.re : ℂ)) := by
    rw [point]
    exact rep
  have readRay : WindowBandRead H (fam.test i) R e M (marks i) sign j (z.re : ℂ) := by
    refine windowRead_on_ray H e (fam.test i) rayRoom coefficient rayRep ?_
    intro y realPart upward inRoom
    exact positiveRead i e sign j y (by simpa only [realPart] using win) upward inRoom
  simpa only [point] using readRay

#print axioms zeroPrefixWindow_of_trialReads

end Hilbert16.CleanRoom.PositiveAnalytic
