import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.BandEstimates
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnGeometry
import Hilbert16.CleanRoom.Calculus.ColumnPointReads
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.SetupNesting
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The angular geometry of determinations close to a regular one on the bands

Determinations given on the bands of a geometry, close to a regular determination of the plane, have an angular
geometry with the constants of the contour settings, whose rooms lie in the bands. A point is usable in it, and above
the collars of the passed bands, when every determination of the plane which agrees with the regular one off a band
and is closer to it than the given one on that band reads the point.
Source: `02-flags.tex:352–407,581–774`; `03-separation.tex:114–147,276–277`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

/-- A determination of the plane which agrees with a regular one off a region and before a node, and is closer to it
than a given one on the region from the node on. -/
def CloseOff {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (D₀ S : BandDetermination P) (U : Set ℂ) (j : Fin m)
    (D : BandDetermination P) : Prop :=
  D.domain = univ ∧ ∀ x, D.background x = D₀.background x ∨ x ∈ U ∧
    (∀ i, j ≤ i → ‖D.background x i - D₀.background x i‖ ≤ ‖S.background x i - D₀.background x i‖) ∧
    ∀ i, i < j → D.background x i = D₀.background x i

/-- A determination close to a regular one off a region is as close to it as the given one bounds on the region.
Source: `02-flags.tex:352–364`. -/
theorem CloseOff.background_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {D₀ S D : BandDetermination P}
    {U : Set ℂ} {j : Fin m} (h : CloseOff D₀ S U j D) {f : ℂ → ℝ} (f0 : ∀ x, 0 ≤ f x)
    (small : ∀ x ∈ U, ∀ i, j ≤ i → ‖S.background x i - D₀.background x i‖ ≤ f x) (x : ℂ) (i : Fin m) :
    ‖D.background x i - D₀.background x i‖ ≤ f x := by
  rcases h.2 x with same | ⟨hx, later, earlier⟩
  · rw [same, sub_self, norm_zero]
    exact f0 x
  · by_cases ji : j ≤ i
    · exact (later i ji).trans (small x hx i ji)
    · rw [earlier i (not_le.mp ji), sub_self, norm_zero]
      exact f0 x

/-- A determination close to a regular one off a region is close to every determination near the regular one.
Source: `02-flags.tex:352–364`. -/
theorem CloseOff.background_close {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {D₀ S D : BandDetermination P}
    {U : Set ℂ} {j : Fin m} (h : CloseOff D₀ S U j D) {f : ℂ → ℝ} (f0 : ∀ x, 0 ≤ f x)
    (small : ∀ x ∈ U, ∀ i, j ≤ i → ‖S.background x i - D₀.background x i‖ ≤ f x) {E : ℂ → ComplexSpace m}
    {x : ℂ} {i : Fin m} {g : ℝ} (near : ‖D₀.background x i - E x i‖ ≤ g) :
    ‖D.background x i - E x i‖ ≤ f x + g := by
  calc ‖D.background x i - E x i‖ ≤ ‖D.background x i - D₀.background x i‖ + ‖D₀.background x i - E x i‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ f x + g := add_le_add (h.background_le f0 small x i) near

/-- Determinations close to a regular one on the bands of a geometry have an angular geometry with the constants of
the contour settings, whose rooms lie in the bands, and which reads a point as the close determinations of the plane
do. Source: `02-flags.tex:352–407,581–774`; `03-separation.tex:114–147,276–277`. -/
theorem exists_solvedGeometry : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {c : ContourSettings m} {D₀ : BandDetermination P} {N : ℕ} {start e M width : ℝ}
    (X : RegularColumns c P D₀ N start e M width) {G G₂ : AngularGeometry P} {S : Bool → Fin m → BandDetermination P}
    {low : Bool → Fin m → ℝ → ℝ} {floor : Bool → ℝ → ℝ} (B : CloseBands c D₀ start G G₂ S low floor), κ ≤ e →
    ∀ {s : ℝ}, start < s →
    (∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight) →
    (∀ sign j, ∃ b U : ℝ, ∀ z : ℂ, s < z.re → z ∈ heightRegion (low sign j) (G.room sign j).side start sign →
      U < z.re → |fderiv ℝ (fun w => ((S sign j).logarithm j w).im) z 1| ≤ Real.exp (b * P.referenceLog j z.re)) →
    ∃ G' : AngularGeometry P, G'.commonStart = s ∧
      G'.determination = (fun sign j => BandDetermination.cutTo (S sign j)
        (heightRegion_open (B.low_continuous sign j) (G.room sign j).continuous_side start sign)) ∧
      G'.sideWeight = c.weight ∧ G'.sidePower = c.power ∧ G'.epsilon = c.join ∧ G'.constant = c.constant + 104 ∧
      G'.bufferPower = 8 ∧ G'.error = X.contourError ∧ G'.jetOrder = N ∧ G'.polylogPower = c.polylog ∧
      (∀ sign j, (G'.room sign j).domain ⊆ (S sign j).domain ∩ heightRegion (low sign j) (G.room sign j).side start sign) ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, s < u → (G'.room sign j).lower u ≤ -min (1 / P.rate j u / 4) (floor sign u)) ∧
      ∀ (sign : Bool) (j : Fin m) (z : ℂ) (passed : Set (Fin m)) (join : Fin m → ℝ), s < z.re →
        0 ≤ signedHeight sign z → (∀ i, join i ≤ c.join i) →
        (∀ p, (p = j ∨ p ∈ passed) → ∀ D : BandDetermination P,
          CloseOff D₀ (S sign p) (heightRegion (low sign p) (G.room sign p).side start sign) p D →
          TrialReads D c.weight c.power join sign j z passed) →
        (z ∈ (G'.room sign j).domain ∧ signedHeight sign z ≤ (G'.room sign j).side z.re) ∧
          ∀ p ∈ passed, (G'.room sign p).good z.re + (G'.room sign p).collarWidth z.re < signedHeight sign z := by
  obtain ⟨κ, κ1, closed⟩ := exists_closedColumns
  refine ⟨κ, κ1, fun {m k F P c D₀ N start e M width} X {G G₂ S low floor} B κe {s} late dominance horizontal => ?_⟩
  obtain ⟨Y, error, near, whole, close⟩ := closed X B κe
  have inRegion {sign : Bool} {j : Fin m} {z : ℂ} (past : start < z.re)
      (height : signedHeight sign z ∈ Y.room floor sign j z.re) :
      z ∈ (S sign j).domain ∩ heightRegion (low sign j) (G.room sign j).side start sign := by
    have h := ((near z.re past).self_of_nhds sign j _ height).1
    rwa [atHeight_signedHeight] at h
  obtain ⟨G', commonStart, determination, weight, power, join, constant, buffer, errorG, jet, polylog, rooms⟩ :=
    near.exists_geometry B.floor_pos B.floor_continuous late B.pathStart dominance (fun sign j => by
      obtain ⟨b, U, bound⟩ := horizontal sign j
      exact ⟨b, U, fun z past height far => bound z past (inRegion (late.trans past) height).2 far⟩)
  refine ⟨G', commonStart, determination, weight, power, join, constant, buffer, errorG.trans error, jet, polylog,
    fun sign j z hz => ?_, fun sign j hj u hu => ?_, fun sign j z passed join' past upward joins reads => ?_⟩
  · obtain ⟨started, low', high'⟩ := hz
    have past : s < z.re := by rw [(G'.common_start sign j), commonStart] at started; exact started
    obtain ⟨lo, -, -, hi, -, -⟩ := rooms sign j z.re past
    rw [lo] at low'
    rw [hi] at high'
    exact inRegion (late.trans past) ⟨low', high'⟩
  · obtain ⟨lo, -⟩ := rooms sign j u hu
    rw [lo]
    exact Y.roomLow_first_le hj (late.trans hu)
  · have started : start < z.re := late.trans past
    have small : Y.error.value z.re ≤ 1 / 2 := by
      rw [error]
      have h := X.small z.re started
      change X.contourError.value z.re ≤ 1 / 100 at h
      linarith
    exact Y.reads_point G' late.le commonStart B.pathStart B.floor_pos dominance
      (fun sign j u hu => by
        obtain ⟨lo, good, side, hi, collar, -⟩ := rooms sign j u hu
        exact ⟨lo, good, side, hi, collar⟩)
      past upward small joins
      (reads j (Or.inl rfl) _ ⟨whole z.re sign j, close z.re sign j⟩)
      (fun p hp => reads p (Or.inr hp) _ ⟨whole z.re sign p, close z.re sign p⟩)

#print axioms CloseOff.background_close
#print axioms exists_solvedGeometry

end Hilbert16.CleanRoom
