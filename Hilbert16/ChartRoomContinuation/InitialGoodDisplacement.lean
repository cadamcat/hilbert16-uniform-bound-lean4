import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.GoodPhase
/-! # The upward displacement of an entering good contour -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.Separation

private theorem matched_good_phase {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}
    (G : AngularGeometry P) (H : AngularGeometry P') (sign : Bool) (j : Fin m) {u : ℝ}
    (oldStart : (G.room sign j).start < u) (newStart : (H.room sign j).start < u)
    (angle : G.epsilon j = H.epsilon j) (rate : P.rate j u = P'.rate j u) :
    signedPhase G sign j j u ((G.room sign j).good u) =
      signedPhase H sign j j u ((H.room sign j).good u) := by
  have oldPhase := G.good_phase sign j u oldStart
  have newPhase := H.good_phase sign j u newStart
  have oldCos : Real.cos (signedPhase G sign j j u ((G.room sign j).good u)) =
      G.epsilon j / P.rate j u := by
    cases sign <;> simpa [signedPhase, lateralSign, Real.cos_neg] using G.good_equation _ j u oldStart
  have newCos : Real.cos (signedPhase H sign j j u ((H.room sign j).good u)) =
      H.epsilon j / P'.rate j u := by
    cases sign <;> simpa [signedPhase, lateralSign, Real.cos_neg] using H.good_equation _ j u newStart
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨oldPhase.1.le, oldPhase.2.le.trans (by linarith [Real.pi_pos])⟩
  · exact ⟨newPhase.1.le, newPhase.2.le.trans (by linarith [Real.pi_pos])⟩
  · rw [oldCos, newCos, angle, rate]

/-- At matching rate and join angle the good phase is unchanged. An upper
bound for the phase deficit at the old good point bounds the increase in the
good height by division by the lower vertical speed.
Source: `02-flags.tex:355–360,581–619`, `04-calculus.tex:795–812`. -/
theorem initialBand_good_height_le_of_phase_deficit
    {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}
    (G : AngularGeometry P) (H : AngularGeometry P') (sign : Bool) (j : Fin m) {u allowance : ℝ}
    (oldStart : (G.room sign j).start < u) (newStart : (H.room sign j).start < u)
    (angle : G.epsilon j = H.epsilon j) (rate : P.rate j u = P'.rate j u)
    (error : H.error.value u ≤ 1 / 2) (nonnegative : 0 ≤ allowance)
    (oldInside : atHeight sign u ((G.room sign j).good u) ∈ (H.room sign j).domain)
    (deficit : signedPhase G sign j j u ((G.room sign j).good u) -
        signedPhase H sign j j u ((G.room sign j).good u) ≤ P'.rate j u / 2 * allowance) :
    (H.room sign j).good u ≤ (G.room sign j).good u + allowance := by
  let a := (G.room sign j).good u
  let b := (H.room sign j).good u
  let f := signedPhase H sign j j u
  let slice := Ioo ((H.room sign j).lower u) ((H.room sign j).upper u)
  have ratePositive := H.rates_positive sign j u newStart
  have aMem : a ∈ slice := ((atHeight_mem_band_iff _ _ _).mp oldInside).2
  have bMem : b ∈ slice :=
    ((atHeight_mem_band_iff _ _ _).mp (good_height_mem_band (H.room sign j) newStart)).2
  have pointInRoom (v : ℝ) (hv : v ∈ slice) : atHeight sign u v ∈ (H.room sign j).domain :=
    (atHeight_mem_band_iff _ _ _).mpr ⟨newStart, hv⟩
  have derivative (v : ℝ) (hv : v ∈ slice) := hasDerivAt_signedPhase H (l := j) (pointInRoom v hv)
  have speed (v : ℝ) (hv : v ∈ interior slice) : P'.rate j u / 2 ≤ deriv f v := by
    have hv' := interior_subset hv
    change P'.rate j u / 2 ≤ deriv (signedPhase H sign j j u) v
    rw [(derivative v hv').deriv]
    have angular := H.angular_speed sign j j (atHeight sign u v) le_rfl (pointInRoom v hv')
    rw [atHeight_re] at angular
    have low := (abs_le.mp angular).1
    linarith only [low, mul_le_mul_of_nonneg_right error ratePositive.le]
  by_cases rises : a ≤ b
  · have gain : P'.rate j u / 2 * (b - a) ≤ f b - f a :=
      (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv
        (fun v hv => (derivative v hv).continuousAt.continuousWithinAt)
        (fun v hv => (derivative v (interior_subset hv)).differentiableAt.differentiableWithinAt)
        speed a aMem b bMem rises
    have phase : signedPhase G sign j j u a = f b := matched_good_phase G H sign j oldStart newStart angle rate
    have phaseBound : f b - f a ≤ P'.rate j u / 2 * allowance := by
      rw [← phase]
      exact deficit
    have height := (mul_le_mul_iff_right₀ (half_pos ratePositive)).mp (gain.trans phaseBound)
    exact sub_le_iff_le_add'.mp height
  · exact (le_of_not_ge rises).trans (le_add_of_nonneg_right nonnegative)

#print axioms initialBand_good_height_le_of_phase_deficit

end Hilbert16.FramePolynomial.ChartRoomAssembly
