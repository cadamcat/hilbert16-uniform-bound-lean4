import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositivePointPlacement
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # Above a collar, read at the side of a given geometry

At the side of a band of a given geometry the phase lies in `[0, π / 2)`, and far out the rate times its cosine is
small. A second geometry with the same band logarithm at that side point sees the same phase there; when the rate
times its cosine is at most half the angle of the second geometry, its own phase, monotone along its own vertical
line, puts the side point strictly above its good contour plus collar. Only the values at the side point are compared,
and no ratio between the two angles is used: the angle of the second geometry may be any positive number fixed before
the points go far out. Source: `03-separation.tex:44–50,106–112,244–251`; `02-flags.tex:581–634`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k}

private theorem cos_th_eq_side {P : FreePath F} (L : BandDetermination P) (sign : Bool) (j : Fin m) (u v : ℝ) :
    Real.cos (FlagContours.th L sign j u v) = Real.cos ((L.logarithm j (atHeight sign u v)).im) := by
  unfold FlagContours.th FlagContours.lg
  cases sign <;> simp [lateralSign, Real.cos_neg]

/-- The side point of a band of a given geometry lies strictly above the good contour plus collar of that band of a
second geometry with the same band logarithm at the side point, when the rate times the cosine of the phase of the
given geometry there is at most half the angle of the second geometry. Source: `03-separation.tex:44–50,106–112`;
`02-flags.tex:581–634`. -/
theorem above_collar_of_side {P P' : FreePath F} (O : AngularGeometry P) (S : AngularGeometry P') (sign : Bool)
    (j : Fin m) {u : ℝ} (hstO : (O.room sign j).start < u)
    (hzS : atHeight sign u ((O.room sign j).side u) ∈ (S.room sign j).domain)
    (same : (O.determination sign j).logarithm j (atHeight sign u ((O.room sign j).side u)) =
      (S.determination sign j).logarithm j (atHeight sign u ((O.room sign j).side u)))
    (hrate : P'.rate j u = P.rate j u) (herrO : O.error.value u < 1) (herrS : S.error.value u ≤ 1 / 10)
    (hcos : P.rate j u * Real.cos (lateralSign sign *
      ((O.determination sign j).logarithm j (atHeight sign u ((O.room sign j).side u))).im) ≤ S.epsilon j / 2) :
    (S.room sign j).good u + (S.room sign j).collarWidth u < (O.room sign j).side u := by
  set h := (O.room sign j).side u with hh
  have hmemO : atHeight sign u h ∈ (O.room sign j).domain := ec_side_height_mem_band (O.room sign j) hstO
  have hgoodO := (O.room sign j).collar_small u hstO
  have hordO := (O.room sign j).ordered u hstO
  have hcwO := (O.room sign j).collar_positive u hstO
  have hswO := (O.room sign j).side_positive u hstO
  have hhpos : 0 ≤ h := by linarith [hgoodO.1, hordO.2.1]
  have h0 : 0 ≤ ecPhase O sign j j u h := ec_phase_nonneg O hmemO le_rfl hhpos herrO.le
  have h1 : ecPhase O sign j j u h < Real.pi / 2 := ec_phase_lt_pi_div_two O hmemO le_rfl herrO
  have hthS : FlagContours.th (S.determination sign j) sign j u h = ecPhase O sign j j u h := by
    unfold FlagContours.th FlagContours.lg ecPhase
    rw [same]
  have hΛ : 0 < P.rate j u := O.rates_positive sign j u hstO
  have hcos' : P.rate j u * Real.cos (ecPhase O sign j j u h) ≤ S.epsilon j / 2 := hcos
  have hchS : Real.cos (FlagContours.th (S.determination sign j) sign j u h) ≤ S.epsilon j / P'.rate j u / 2 := by
    rw [hthS, hrate, div_div, le_div_iff₀ (by positivity)]
    calc Real.cos (ecPhase O sign j j u h) * (P.rate j u * 2) =
          2 * (P.rate j u * Real.cos (ecPhase O sign j j u h)) := by ring
      _ ≤ 2 * (S.epsilon j / 2) := by linarith
      _ = S.epsilon j := by ring
  -- the second geometry along its own vertical line
  have hstS : (S.room sign j).start < u := by simpa only [FlagContours.atHeight_re] using hzS.1
  have hhS : h ∈ Ioo ((S.room sign j).lower u) ((S.room sign j).upper u) :=
    ⟨by simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hzS.2.1,
      by simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hzS.2.2⟩
  have hmemS : ∀ v ∈ Ioo ((S.room sign j).lower u) ((S.room sign j).upper u),
      atHeight sign u v ∈ (S.room sign j).domain := fun v hv =>
    ⟨by rw [FlagContours.atHeight_re]; exact hstS,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.1,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2⟩
  have hordS := (S.room sign j).ordered u hstS
  have hcwS := (S.room sign j).collar_positive u hstS
  have hswS := (S.room sign j).side_positive u hstS
  have hgS : (S.room sign j).good u ∈ Ioo ((S.room sign j).lower u) ((S.room sign j).upper u) :=
    ⟨by linarith [hordS.1], by linarith [hordS.2.1, hordS.2.2]⟩
  have hΛS : 0 < P'.rate j u := S.rates_positive sign j u hstS
  have hcosS : Real.cos (FlagContours.th (S.determination sign j) sign j u ((S.room sign j).good u)) =
      S.epsilon j / P'.rate j u := by
    rw [cos_th_eq_side]
    exact S.good_equation sign j u hstS
  have hphaseS := S.good_phase sign j u hstS
  have hεS : 0 < S.epsilon j := S.epsilon_positive j
  have hwS : (S.room sign j).collarWidth u ≤ S.epsilon j / (4 * P'.rate j u ^ 2) :=
    S.collar_width_quarter sign j u hstS
  exact above_collar_of_cos (φ := FlagContours.th (S.determination sign j) sign j u)
    (f' := fun v => fderiv ℝ (fun w => ((S.determination sign j).logarithm j w).im) (atHeight sign u v)
      Complex.I)
    (fun v hv => FlagContours.th_hasDerivAt _ sign j (S.domain_inside sign j (hmemS v hv)))
    (fun v hv => by
      have := S.angular_speed sign j j (atHeight sign u v) le_rfl (hmemS v hv)
      rw [FlagContours.atHeight_re] at this
      exact this)
    hΛS (S.error.nonnegative u) herrS hεS hgS hhS hcosS hphaseS
    ⟨by rw [hthS]; exact h0, by rw [hthS]; linarith [Real.pi_pos]⟩ hchS hwS

#print axioms above_collar_of_side

end Hilbert16.CleanRoom
