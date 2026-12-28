import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowReads
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
/-! # Band and seam reads through the original input

The joint trial read for the arguments is used at the original independent input.
At weight zero the seam estimate is bounded by the same accuracy as the band read.
Source: `04-calculus.tex:95–109,494–537,540–605,623–640,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R Q : PacketRequest m n k b}

/-- A signed trial read with the same input and tag as the original test pays that test's analytic window.
The owning fringe at the original test lies strictly above the lower edge of the trial reference's good collar. -/
theorem windowBandRead_of_trial (H : RegularOperation A B) (e : Fin s)
    (T : PacketTest F n b O) (U : PacketTest F n b Q)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    {sign : Bool} {j : Fin m} {z : ℂ} {M : ℝ} {Y : ComplexSpace (n + k)}
    (input : Y = T.input z) (free : U.path.freeLog = T.path.freeLog)
    (fringe : z ∈ (T.geometry.room sign j).fringe →
      (U.geometry.room sign j).good z.re - (U.geometry.room sign j).collarWidth z.re < signedHeight sign z)
    (read : ∃ r : RepresentativeAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) (mark U.path.freeLog sign j) Y,
      BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1) (fun l => U.path.referenceLog (F.freeNode l) z.re) r ∧
      ((U.geometry.room sign j).good z.re - (U.geometry.room sign j).collarWidth z.re < signedHeight sign z →
        BandSeam (A.core e) R ((min (admissionBall H / 8) 1) *
          Real.exp (-(0 : ℝ) * U.path.referenceLog j z.re)) (mark U.path.freeLog) r)) :
    WindowBandRead H T R e M (mark T.path.freeLog) sign j z := by
  rw [input, free] at read
  obtain ⟨r, band, seam⟩ := read
  refine ⟨r, ⟨band.ordinary, band.close, fun w hw q arrives later => ?_⟩, fun h => ?_⟩
  · simpa only [zero_mul, Real.exp_zero, one_mul] using band.free w hw q arrives later
  · simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using seam (fringe h)

#print axioms windowBandRead_of_trial

/-- Positive-height reads and reads on the real axis cover the usable band. Below the first ray, read the
other sign and use agreement at the common root mark. -/
theorem windowBandRead_of_upward_and_ray (H : RegularOperation A B) (e : Fin s)
    {T : PacketTest F n b O} (E : PacketEvaluation (A.core e) T)
    {mark : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℂ} {M : ℝ}
    (below : z ∈ (T.geometry.room sign j).belowSide)
    (domain : z ∈ E.domain sign ⟨j.castSucc, 0⟩ ∨ z ∈ (T.geometry.room sign j).fringe)
    (rootMark : j.val = 0 → mark (!sign) j = mark sign j)
    (germ : SameGermAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) (E.lift sign j) (mark sign j) (T.input z))
    (up : ∀ σ, 0 < signedHeight σ z → z ∈ (T.geometry.room σ j).belowSide →
      WindowBandRead H T R e M mark σ j z)
    (ray : z.im = 0 → WindowBandRead H T R e M mark sign j z) :
    WindowBandRead H T R e M mark sign j z := by
  rcases lt_trichotomy 0 (signedHeight sign z) with positive | real | negative
  · exact up sign positive below
  · apply ray
    cases sign <;> simpa [signedHeight, lateralSign] using real.symm
  · have start := (T.geometry.common_start sign j).symm.trans_lt below.1.1
    have first : j.val = 0 := by
      by_contra later
      have h := Nat.pos_of_ne_zero later
      let p : Fin m := ⟨j.val - 1, by omega⟩
      have collar := (T.geometry.room sign p).collar_small z.re
        ((T.geometry.common_start sign p).trans_lt start)
      have lower := below.1.2.1
      rw [T.geometry.entering_boundary sign j h z.re start] at lower
      change (T.geometry.room sign p).good z.re - (T.geometry.room sign p).collarWidth z.re < signedHeight sign z at lower
      linarith [collar.1, collar.2]
    have noFringe : z ∉ (T.geometry.room sign j).fringe := by
      intro hz
      have collar := (T.geometry.room sign j).collar_small z.re below.1.1
      linarith [collar.1, collar.2, hz.2.1]
    have positive : 0 < signedHeight (!sign) z := by
      have height : signedHeight (!sign) z = -signedHeight sign z := by
        cases sign <;> simp [signedHeight, lateralSign]
      rw [height]
      exact neg_pos.mpr negative
    have opposite := up (!sign) positive (belowSide_other_sign first below.1 negative.le)
    obtain ⟨source, band, _⟩ := opposite
    have readAtMark : ∃ r : RepresentativeAt ((A.core e).raw (!sign) ⟨j.castSucc, 0⟩)
        (mark sign j) (T.input z),
        BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1)
          (fun q => T.path.referenceLog (F.freeNode q) z.re) r := by
      rw [← rootMark first]
      exact ⟨source, band⟩
    obtain ⟨source, reading⟩ := readAtMark
    obtain ⟨actual, _⟩ := (E.raw sign ⟨j.castSucc, 0⟩).representative_at
      (domain.resolve_right noFringe) (E.raw_lift sign j 0) rfl
    obtain ⟨rep, _⟩ := germ actual
    exact ⟨rep, firstBandRead_of_otherSign first source rep reading, fun hz => (noFringe hz).elim⟩

#print axioms windowBandRead_of_upward_and_ray

end Hilbert16.CleanRoom.PositiveAnalytic
