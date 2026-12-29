import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Separation.GoodPhase
import Hilbert16.ChartRoomContinuation.InitialOldBarrierSlope
/-! # The barrier deficit just beyond an original chart side -/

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

end Hilbert16.FramePolynomial.ChartRoomAssembly
