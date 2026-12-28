import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedContourRegime
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Contour
import Hilbert16.PackageProofs.RetainedContours.Construction.FirstLower
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Compatibility and chart membership of a native contour -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.PackageProofs.RetainedContours

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : BandDetermination P} {N : ℕ} {start : ℝ}
  {H : PathEstimates P (fun _ _ => D) N 4 start}

/-- With one determination of the prepared native logarithms, the
handoff between bands uses the identical phase. Its remaining margin
is the positive real rate gap. Source: `02-flags.tex:581–619,659–697`. -/
theorem preparedNative_bandCompatible (H : PathEstimates P (fun _ _ => D) N 4 start)
    {S₀ : ℝ} (ready : start ≤ S₀) : H.BandCompatible S₀ := by
  intro sign j next u later t positive _
  have gap := H.rate_order j ⟨j.val + 1, next⟩ u (Fin.lt_def.mpr (by simp)) (ready.trans_lt later)
  apply le_add_of_nonneg_right
  exact div_nonneg (mul_nonneg positive (sub_nonneg.mpr gap.le)) (by norm_num)

/-- A contour constructed at the explicit native start lies in the
chart logarithm region on both laterals. Its first lower boundary is
one quarter of the good height, and the good point is within the
width-four angular range. Source: `02-flags.tex:581–634,656–657`;
`03-separation.tex:114–120`. -/
theorem preparedNative_contour_logRegion (T : Setup H) {S : ℝ} (past : T.S0 < S)
    (pathStart : P.start ≤ S)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (control : ErrorControl T E) (A : ℝ) (weight : A ≤ T.w)
    (ceiling : Fin m → ℝ) (bound : ∀ j, T.ε j ≤ ceiling j)
    (same : ∀ j, ceiling j ≤ 1 / 2 → T.ε j = ceiling j)
    (error : ∀ u, S < u → E.value u < 1 / 4) (speed : ∀ u, S < u → ∀ j, 4 ≤ P.rate j u) :
    let B := T.contour (preparedNative_bandCompatible H T.hS0) past pathStart dominance E control A weight
      ceiling bound same
    ∀ sign j z, z ∈ (B.geometry.room sign j).domain → Hilbert16.OneRateLayers.PathSupply.ChartLogRegion P j z := by
  intro B
  have firstLower (sign : Bool) (j : Fin m) (first : j.val = 0) (u : ℝ) (later : S < u) :
      -(1 / P.rate j u) ≤ (B.geometry.room sign j).lower u := by
    let room := B.geometry.room sign j
    have hstart : room.start < u := later
    let z := atHeight sign u (room.good u)
    have realPart : z.re = u := by simp [z, atHeight]
    have imagPart : z.im = lateralSign sign * room.good u := by simp [z, atHeight]
    have height : signedHeight sign z = room.good u := by
      rw [signedHeight, imagPart]
      cases sign <;> simp [lateralSign]
    have hit : z ∈ room.domain := by
      have ordered := room.ordered u hstart
      have collar := room.collar_positive u hstart
      have side := room.side_positive u hstart
      refine ⟨by simpa only [realPart] using hstart, ?_, ?_⟩
      · change room.lower z.re < signedHeight sign z
        rw [realPart, height]
        linarith only [ordered.1, collar]
      · change signedHeight sign z < room.upper z.re
        rw [realPart, height]
        linarith only [ordered.2.1, ordered.2.2, collar, side]
    have angular := (B.broad_range sign j hit).2
    have good : room.good u ≤ 4 / P.rate j u := by
      change |z.im| < 4 / P.rate j z.re at angular
      have unit : |lateralSign sign| = 1 := by cases sign <;> norm_num [lateralSign]
      rw [realPart, imagPart, abs_mul, unit, one_mul, abs_of_pos (room.collar_small u hstart).1] at angular
      exact angular.le
    change -(1 / P.rate j u) ≤ frz (T.lowerF sign j) S u
    rw [frz, max_eq_left later.le, Setup.lowerF, dif_pos first]
    have eq : room.good u = T.good sign j u := by
      change frz (T.good sign j) S u = T.good sign j u
      rw [frz, max_eq_left later.le]
    rw [← eq]
    calc
      -(1 / P.rate j u) = -(4 / P.rate j u / 4) := by ring
      _ ≤ -(room.good u / 4) := by linarith only [good]
  have bounded := Hilbert16.OneRateLayers.PathSupply.chartRooms_logRegion_of B.geometry
    (D₀ := D) B.determination firstLower S (fun u later => ⟨⟨error u later, speed u later⟩, later⟩)
  intro sign j z hit
  exact bounded sign j z hit hit.1

#print axioms preparedNative_bandCompatible
#print axioms preparedNative_contour_logRegion

end Hilbert16.CleanRoom
