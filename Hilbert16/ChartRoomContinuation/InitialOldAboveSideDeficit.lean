import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialOldBarrierSlope
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
/-! # The barrier deficit just beyond an original chart side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Separation (atHeight_mem_band_iff)

/-- At a height above the original side the loss in the barrier is bounded
by the vertical displacement times a derivative bound and the original
side approximation error. Source `02-flags.tex:602–630,659–697` and
`04-calculus.tex:795–812`. -/
theorem initialOldRoom_barrier_re_ge_of_displacement
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (above : (T.geometry.room sign j).side z.re ≤ signedHeight sign z)
    {speed : ℝ}
    (derivativeBound : ∀ t, atHeight sign z.re t ∈ (T.geometry.room sign j).domain →
      ∃ d, HasDerivAt
        (fun s => ((T.geometry.determination sign j).barrier j T.geometry.sideWeight
          T.geometry.sidePower (atHeight sign z.re s)).re) d t ∧ |d| ≤ speed) :
    -(T.geometry.error.value z.re +
      (signedHeight sign z - (T.geometry.room sign j).side z.re) * speed) ≤
      ((T.geometry.determination sign j).barrier j T.geometry.sideWeight T.geometry.sidePower z).re := by
  let G := T.geometry
  let u := z.re
  let B := G.room sign j
  let a := B.side u
  let v := signedHeight sign z
  let f := fun t => ((G.determination sign j).barrier j G.sideWeight G.sidePower (atHeight sign u t)).re
  have late : B.start < u := inside.1
  have sideRoom : B.lower u < a := by
    obtain ⟨low, middle, _⟩ := B.ordered u late
    have collar := B.collar_positive u late
    have width := B.side_positive u late
    change B.lower u < B.side u
    linarith only [low, middle, collar, width]
  have zUpper : v < B.upper u := inside.2.2
  have segment (t : ℝ) (ht : t ∈ Icc a v) : atHeight sign u t ∈ B.domain :=
    (atHeight_mem_band_iff B u t).mpr ⟨late, sideRoom.trans_le ht.1, ht.2.trans_lt zUpper⟩
  have localBound (t : ℝ) (ht : t ∈ Icc a v) :
      ∃ d, HasDerivAt f d t ∧ |d| ≤ speed :=
    derivativeBound t (segment t ht)
  have diff (t : ℝ) (ht : t ∈ Icc a v) : HasDerivWithinAt f (deriv f t) (Icc a v) t := by
    obtain ⟨d, hd, _⟩ := localBound t ht
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  have normBound (t : ℝ) (ht : t ∈ Icc a v) : ‖deriv f t‖ ≤ speed := by
    obtain ⟨d, hd, bound⟩ := localBound t ht
    rw [hd.deriv, Real.norm_eq_abs]
    exact bound
  have var := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    diff normBound
    (convex_Icc a v) (left_mem_Icc.mpr above) (right_mem_Icc.mpr above)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr above)] at var
  have sideInside := segment a (left_mem_Icc.mpr above)
  have oldValue : (G.sideDefining sign j (atHeight sign u a)).re = 0 :=
    G.side_equation sign j u late
  have approximation := (Complex.abs_re_le_norm _).trans (G.side_approximation sign j _ sideInside)
  rw [Complex.sub_re, atHeight_re, oldValue, zero_sub, abs_neg] at approximation
  have small : |f a| ≤ G.error.value u := approximation
  change -(G.error.value u + (v - a) * speed) ≤
    ((G.determination sign j).barrier j G.sideWeight G.sidePower z).re
  have same : f v = ((G.determination sign j).barrier j G.sideWeight G.sidePower z).re := by
    dsimp only [f, u, v]
    rw [atHeight_signedHeight]
  rw [← same]
  have h := (abs_le.mp var).1
  have h' := (abs_le.mp small).1
  linarith only [h, h']

/-- Above the original side, the barrier can lose at most the side
approximation error plus two side widths times its vertical speed.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialOldRoom_barrier_re_ge_aboveSide
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (above : (T.geometry.room sign j).side z.re ≤ signedHeight sign z)
    (error : T.geometry.error.value z.re ≤ 1 / 100) (refLarge : 5 ≤ T.path.referenceLog j z.re)
    (referenceOrder : ∀ i, j ≤ i → T.path.referenceLog i z.re ≤ T.path.referenceLog j z.re) :
    -(T.geometry.error.value z.re + 2 * (T.geometry.room sign j).sideWidth z.re *
      ((3 + T.geometry.sideWeight * (m : ℝ)) *
        (Real.exp (T.path.referenceLog j z.re + T.geometry.error.value z.re) *
          ((1 + 2 * T.geometry.error.value z.re) * T.path.rate j z.re)))) ≤
      ((T.geometry.determination sign j).barrier j T.geometry.sideWeight T.geometry.sidePower z).re := by
  let G := T.geometry
  let B := G.room sign j
  let u := z.re
  let speed := (3 + G.sideWeight * (m : ℝ)) *
    (Real.exp (T.path.referenceLog j u + G.error.value u) *
      ((1 + 2 * G.error.value u) * T.path.rate j u))
  have raw := initialOldRoom_barrier_re_ge_of_displacement T inside above
    (speed := speed) (fun _ h => initialOldRoom_barrier_derivative_bound G h error refLarge referenceOrder)
  have slack : signedHeight sign z - B.side u ≤ 2 * B.sideWidth u := by
    have cap := (rooms.2.1 sign j u inside.1).1
    have top : signedHeight sign z < B.upper u := inside.2.2
    change B.upper u ≤ B.side u + 2 * B.sideWidth u at cap
    linarith only [cap, top]
  have speedNonnegative : 0 ≤ speed := by
    have rate := G.rates_positive sign j u inside.1
    have w := G.sideWeight_positive
    have err := G.error.nonnegative u
    dsimp only [speed]
    positivity
  exact (neg_le_neg (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right slack speedNonnegative))).trans raw

#print axioms initialOldRoom_barrier_re_ge_of_displacement
#print axioms initialOldRoom_barrier_re_ge_aboveSide

end Hilbert16.FramePolynomial.ChartRoomAssembly
