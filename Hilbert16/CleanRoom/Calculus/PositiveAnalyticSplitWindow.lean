import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowOfBandReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
/-! # The complete real-column range of an analytic window

A controlled family supplies the band reads after a fixed lead. Reads on the initial fixed window about
the working anchor fill the earlier points, using the same chart marks and owning seams.
Source: `04-calculus.tex:40–77,197–205,540–605,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R : PacketRequest m n k b}

/-- One read on an analytic window, including the seam wherever the point belongs to the owning fringe. -/
abbrev WindowBandRead (H : RegularOperation A B) (T : PacketTest F n b O) (R : PacketRequest m n k b)
    (e : Fin s) (M : ℝ) (marks : Bool → Fin m → Tag) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  ∃ rep : RepresentativeAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) (marks sign j) (T.input z),
    BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1) (fun q => T.path.referenceLog (F.freeNode q) z.re) rep ∧
    (z ∈ (T.geometry.room sign j).fringe → BandSeam (A.core e) R (min (admissionBall H / 8) 1) marks rep)

private theorem WindowBandRead.mono {H : RegularOperation A B} {T : PacketTest F n b O}
    {e : Fin s} {M M' : ℝ} {marks : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : WindowBandRead H T R e M marks sign j z) (le : M ≤ M') :
    WindowBandRead H T R e M' marks sign j z := by
  obtain ⟨rep, band, seam⟩ := h
  exact ⟨rep, ⟨fun w hw ord => (band.ordinary w hw ord).trans le, band.close, band.free⟩, seam⟩

/-- Combine reads on the fixed initial window and the remaining forward range. All three thresholds retain the
family's rate and gap expressions, so their conjunction serves the original family at the original cut. -/
theorem zeroPrefixWindow_of_splitReads (H : RegularOperation A B) {ι : Type}
    (fam : ControlledPacketTests F b O ι) (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i))
    (marks : ι → Bool → Fin m → Tag) (r : ℕ) (lead : ℝ) {M₁ M₂ : ℝ}
    (base nearCut forward : RateThreshold m)
    (named : ∀ threshold ∈ [base, nearCut, forward], ∀ x ∈ threshold.comparisons,
      ∃ y ∈ fam.threshold.comparisons, x.1 = y.1)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ r → w ∈ R.derivatives)
    (ordinary : ∀ i sign j z, (fam.test i).InWindow base z.re → z ∈ ((fam.test i).geometry.room sign j).domain →
      dist ((fam.test i).ordinary.value z) (fun j => (b j : ℂ)) ≤ admissionRadius H)
    (germs : ∀ i (e : Fin s) sign (j : Fin m) z, (fam.test i).InWindow base z.re →
      z ∈ ((fam.test i).geometry.room sign j).domain →
      SameGermAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) ((Em i e).lift sign j) (marks i sign j) ((fam.test i).input z))
    (nearRead : ∀ i (e : Fin s) sign (j : Fin m) z, (fam.test i).InWindow nearCut z.re →
      z.re ≤ (fam.test i).workingAnchor - O.backstep + lead →
      z ∈ ((fam.test i).geometry.room sign j).belowSide →
      (z ∈ (Em i e).domain sign ⟨j.castSucc, 0⟩ ∨ z ∈ ((fam.test i).geometry.room sign j).fringe) →
      WindowBandRead H (fam.test i) R e M₁ (marks i) sign j z)
    (farRead : ∀ i (e : Fin s) sign (j : Fin m) z, (fam.test i).InWindow forward z.re →
      (fam.test i).workingAnchor - O.backstep + lead < z.re →
      z ∈ ((fam.test i).geometry.room sign j).belowSide →
      (z ∈ (Em i e).domain sign ⟨j.castSucc, 0⟩ ∨ z ∈ ((fam.test i).geometry.room sign j).fringe) →
      WindowBandRead H (fam.test i) R e M₂ (marks i) sign j z) :
    ∃ (Hc : RateThreshold m) (W : ZeroPrefixWindow H fam Em Hc r),
      (∀ x ∈ Hc.comparisons, ∃ y ∈ fam.threshold.comparisons, x.1 = y.1) ∧
      W.center = ordinaryLimitTuple B (fun j => (b j : ℂ)) ∧ W.radius = admissionBall H := by
  let early : RateThreshold m := ⟨base.comparisons ++ nearCut.comparisons⟩
  let all : RateThreshold m := ⟨early.comparisons ++ forward.comparisons⟩
  have split (i : ι) (u : ℝ) (win : (fam.test i).InWindow all u) :
      (fam.test i).InWindow base u ∧ (fam.test i).InWindow nearCut u ∧ (fam.test i).InWindow forward u := by
    obtain ⟨first, last⟩ := (RateThreshold.ready_append early forward).mp win.2
    obtain ⟨first, middle⟩ := (RateThreshold.ready_append base nearCut).mp first
    exact ⟨⟨win.1, first⟩, ⟨win.1, middle⟩, ⟨win.1, last⟩⟩
  obtain ⟨W, center, radius⟩ := zeroPrefixWindow_of_bandReads H fam Em all r (M := max M₁ M₂) marks words
    (fun i sign j z win => ordinary i sign j z (split i z.re win).1)
    (fun i e sign j z win => germs i e sign j z (split i z.re win).1) (by
      intro i e sign j z win below domain
      rcases le_or_gt z.re ((fam.test i).workingAnchor - O.backstep + lead) with near | far
      · exact (nearRead i e sign j z (split i z.re win).2.1 near below domain).mono (le_max_left _ _)
      · exact (farRead i e sign j z (split i z.re win).2.2 far below domain).mono (le_max_right _ _))
  refine ⟨all, W, ?_, center, radius⟩
  intro x hx
  rcases List.mem_append.mp hx with first | last
  · rcases List.mem_append.mp first with left | right
    · exact named base (by simp) x left
    · exact named nearCut (by simp) x right
  · exact named forward (by simp) x last

#print axioms zeroPrefixWindow_of_splitReads

end Hilbert16.CleanRoom.PositiveAnalytic
