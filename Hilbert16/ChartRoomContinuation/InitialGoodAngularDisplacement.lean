import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Good-contour displacement on the broad angular range -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Matching rates put both good heights in the broad angular interval.
The new phase's lower speed then converts the deficit at the old good point
to a bound on the increase in height. The broad range is enough even when
the new owning-room boundaries are still being compared.
Source: `02-flags.tex:355–364,581–619`, `04-calculus.tex:795–812`. -/
theorem initialBand_good_height_le_on_angular_range
    {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}
    {D : Bool → Fin m → BandDetermination P'} {N : ℕ} {width start : ℝ}
    (G : AngularGeometry P) (H : AngularGeometry P') (estimates : PathEstimates P' D N width start)
    (determination : ∀ sign j, H.determination sign j = D sign j) (widthLarge : 4 ≤ width)
    (sign : Bool) (j : Fin m) {u allowance : ℝ} (pathLate : start < u)
    (oldLate : G.commonStart < u) (newLate : H.commonStart < u)
    (angle : G.epsilon j = H.epsilon j) (rate : P.rate j u = P'.rate j u)
    (oldError : G.error.value u ≤ 1 / 2) (newError : H.error.value u ≤ 1 / 2)
    (pathError : estimates.error.value u ≤ 1 / 2) (nonnegative : 0 ≤ allowance)
    (deficit : th (G.determination sign j) sign j u ((G.room sign j).good u) -
        th (D sign j) sign j u ((G.room sign j).good u) ≤ P'.rate j u / 2 * allowance) :
    (H.room sign j).good u ≤ (G.room sign j).good u + allowance := by
  let a := (G.room sign j).good u
  let b := (H.room sign j).good u
  let f := th (D sign j) sign j u
  let limit := width / P'.rate j u
  let slice := Ioo (-limit) limit
  have ratePositive := rate_pos estimates j pathLate
  obtain ⟨aPositive, aBound, oldPhasePositive, oldPhaseBound, oldCos⟩ :=
    good_contour_facts G (D := G.determination) (fun _ _ => rfl) sign j oldLate oldError
  obtain ⟨bPositive, bBound, newPhasePositive, newPhaseBound, newCos⟩ :=
    good_contour_facts H determination sign j newLate newError
  have abovePi : Real.pi / P'.rate j u < limit :=
    div_lt_div_of_pos_right (by linarith [Real.pi_lt_four]) ratePositive
  have limitPositive : 0 < limit := div_pos (by linarith) ratePositive
  have aMem : a ∈ slice :=
    ⟨(neg_lt_zero.mpr limitPositive).trans aPositive, (rate ▸ aBound).trans abovePi⟩
  have bMem : b ∈ slice := ⟨(neg_lt_zero.mpr limitPositive).trans bPositive, bBound.trans abovePi⟩
  have goodPhase : th (G.determination sign j) sign j u a = f b := by
    apply Real.injOn_cos
    · exact ⟨oldPhasePositive.le, oldPhaseBound.le.trans (by linarith [Real.pi_pos])⟩
    · exact ⟨newPhasePositive.le, newPhaseBound.le.trans (by linarith [Real.pi_pos])⟩
    · change Real.cos (th (G.determination sign j) sign j u a) = Real.cos (th (D sign j) sign j u b)
      rw [oldCos, newCos, angle, rate]
  have derivative (v : ℝ) (hv : v ∈ slice) := th_speed estimates sign (le_refl j) pathLate (abs_lt.mpr hv)
  have continuous : ContinuousOn f slice := by
    intro v hv
    obtain ⟨d, hd, _⟩ := derivative v hv
    exact hd.continuousAt.continuousWithinAt
  have differentiable : DifferentiableOn ℝ f (interior slice) := by
    intro v hv
    obtain ⟨d, hd, _⟩ := derivative v (interior_subset hv)
    exact hd.differentiableAt.differentiableWithinAt
  have speed (v : ℝ) (hv : v ∈ interior slice) : P'.rate j u / 2 ≤ deriv f v := by
    obtain ⟨d, hd, close⟩ := derivative v (interior_subset hv)
    rw [hd.deriv]
    linarith only [(abs_le.mp close).1, mul_le_mul_of_nonneg_right pathError ratePositive.le]
  by_cases rises : a ≤ b
  · have gain : P'.rate j u / 2 * (b - a) ≤ f b - f a :=
      (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv continuous differentiable speed a aMem b bMem rises
    have phaseBound : f b - f a ≤ P'.rate j u / 2 * allowance := by
      rw [← goodPhase]
      exact deficit
    have height := (mul_le_mul_iff_right₀ (half_pos ratePositive)).mp (gain.trans phaseBound)
    exact sub_le_iff_le_add'.mp height
  · exact (le_of_not_ge rises).trans (le_add_of_nonneg_right nonnegative)

#print axioms initialBand_good_height_le_on_angular_range

end Hilbert16.FramePolynomial.ChartRoomAssembly
