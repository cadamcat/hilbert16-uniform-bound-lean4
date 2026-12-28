import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.BarrierVertical
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.CleanRoom.Calculus.KeptRoomPoints
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # A point of the inner part on the fringe of a later geometry above its collar

A point `z` of the room of band `p` of a geometry `S`, at a nonnegative height and far out, where the band phase of `S`
has cosine at most `θ` over the rate and the barrier of `S` at a weight `A₁` and the power `2` is at least `-1`, lies on
the fringe of band `p` of a later geometry `X` strictly above its collar, when `X` keeps `S` at the band (its room
inside that of `S`, with the band logarithms of `S` there and the rates of `S`), its angle is at least `2 θ`, and `A₁`
exceeds its side weight by enough against the later real scales. Above the collar: the good contour of `X` is a level
set of the phase of `S` (`KeptRoomPoints.good_add_collar_lt_of_wider`). Below the side: along the vertical line in the
room of `S`, the barrier of `S` at the weight and the power of `X` decreases from the side point of `X`, where it is
the barrier of `X` and so at most the error, while at `z` it exceeds the error.
Source: `02-flags.tex:581–634,672–690`; `03-separation.tex:50–56,1065–1102`; `04-calculus.tex:505–532`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k} {P P' : FreePath F}

/-- **The barrier at another weight and power on the inner part.** At a point of the room of a band at a nonnegative
height, far out, where the barrier at the weight `A₁` and the power `2` is at least `-1`, the barrier at a weight `A`
and a power `K` between `2` and `4` is at least `A₁ - A` times the later real scales, minus one. -/
theorem barrier_re_ge_weight (O : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hz : atHeight sign u v ∈ (O.room sign j).domain) (h0 : 0 ≤ v) (herr : O.error.value u ≤ 1 / 10)
    (hlog : 11 ≤ P.referenceLog j u) {A₁ : ℝ}
    (inner : -1 ≤ ((O.determination sign j).barrier j A₁ 2 (atHeight sign u v)).re) (A K : ℝ) (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4) :
    (A₁ - A) * ∑ i ∈ Finset.univ.filter (j < ·), ((O.determination sign j).scale i (atHeight sign u v)).re - 1 ≤
      ((O.determination sign j).barrier j A K (atHeight sign u v)).re := by
  obtain ⟨hre, him⟩ := band_logarithm_bounds O hz h0 herr hlog
  have hpow := re_power_term_le_two ((O.determination sign j).logarithm j (atHeight sign u v)) hK2 hK4 hre him
  unfold BandDetermination.barrier at inner ⊢
  unfold BandDetermination.scale at inner ⊢
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] at inner
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  linarith

/-- **A point of the inner part on the fringe of a later geometry, above its collar.** Let `z = atHeight sign u h` be a
point of the room of band `p` of `S` at a nonnegative height, with error at most `1 / 10` and reference logarithm at
least `11` there, where the band phase of `S` has cosine at most `θ` over the rate and the barrier of `S` at `A₁` and
the power `2` is at least `-1`. Let `X` be a geometry past its start at `u` whose room of band `p` lies in that of `S`
with the band logarithms of `S` on it and the rate of `S` at `u`, with angle at least `2 θ`, error at most `1 / 10`,
rate at least twice its angle, the gap condition at its side weight, and `A₁` minus its side weight times the later
real scales of `S` at `z` above its error plus one. Then `z` lies on the fringe of band `p` of `X`, strictly above its
collar. -/
theorem mem_fringe_above_collar_of_inner (S : AngularGeometry P) (X : AngularGeometry P') {sign : Bool} {p : Fin m}
    {u h θ A₁ : ℝ}
    (hzS : atHeight sign u h ∈ (S.room sign p).domain) (h0 : 0 ≤ h)
    (errS : S.error.value u ≤ 1 / 10) (logS : 11 ≤ P.referenceLog p u)
    (gapS : ∀ i, p < i →
      4 * m * X.sideWeight * Real.exp (P.referenceLog i u - P.referenceLog p u + 1 / 5) ≤ 1)
    (cosZ : Real.cos (((S.determination sign p).logarithm p (atHeight sign u h)).im) ≤ θ / P.rate p u)
    (inner : -1 ≤ ((S.determination sign p).barrier p A₁ 2 (atHeight sign u h)).re)
    (hstX : X.commonStart < u)
    (rooms : (X.room sign p).domain ⊆ (S.room sign p).domain)
    (logs : ∀ l, ∀ w ∈ (X.room sign p).domain,
      (X.determination sign p).logarithm l w = (S.determination sign p).logarithm l w)
    (rate : P'.rate p u = P.rate p u) (angle : θ ≤ X.epsilon p / 2)
    (errX : X.error.value u ≤ 1 / 10) (rateX : 2 * X.epsilon p ≤ P'.rate p u)
    (large : X.error.value u + 1 < (A₁ - X.sideWeight) * ∑ i ∈ Finset.univ.filter (p < ·),
        ((S.determination sign p).scale i (atHeight sign u h)).re) :
    atHeight sign u h ∈ (X.room sign p).fringe ∧
      (X.room sign p).good u + (X.room sign p).collarWidth u < h := by
  have hstXp : (X.room sign p).start < u := by rw [X.common_start]; exact hstX
  have hstS : (S.room sign p).start < u := by simpa only [ec_atHeight_re] using hzS.1
  have hΛ : 0 < P.rate p u := S.rates_positive sign p u hstS
  have hgoodX := ec_good_height_mem_band (X.room sign p) (sign := sign) hstXp
  have habove : (X.room sign p).good u + (X.room sign p).collarWidth u < h := by
    refine KeptRoomPoints.good_add_collar_lt_of_wider S X sign p hzS h0 hstXp (rooms hgoodX)
      (logs p _ hgoodX) rate ?_ errS
    rw [ec_cos_phase]
    have h1 := mul_le_mul_of_nonneg_left cosZ hΛ.le
    have h2 : P.rate p u * (θ / P.rate p u) = θ := by field_simp
    linarith
  have hgs := ec_good_lt_side (X.room sign p) hstXp
  have hgood0 := ((X.room sign p).collar_small u hstXp).1
  have hbelow : h ≤ (X.room sign p).side u := by
    by_contra hnot
    have hlt := not_le.mp hnot
    have hwX := ec_side_height_mem_band (X.room sign p) (sign := sign) hstXp
    have hwS := rooms hwX
    have hl : ∀ l, (X.determination sign p).logarithm l (atHeight sign u ((X.room sign p).side u)) =
        (S.determination sign p).logarithm l (atHeight sign u ((X.room sign p).side u)) :=
      fun l => logs l _ hwX
    have hsinS : 4 / 5 ≤ Real.sin (ecPhase S sign p p u ((X.room sign p).side u)) := by
      have heq : ecPhase S sign p p u ((X.room sign p).side u) = ecPhase X sign p p u ((X.room sign p).side u) := by
        unfold ecPhase
        rw [hl p]
      rw [heq]
      exact sin_phase_ge_of_above_good X hwX hgs.le errX rateX
    have hanti := barrier_re_strictAntiOn_of S X.sideWeight X.sidePower X.sideWeight_positive.le
      X.sidePower_lower X.sidePower_upper hwS hzS (by linarith) hsinS errS logS gapS
    have hdec : ((S.determination sign p).barrier p X.sideWeight X.sidePower (atHeight sign u h)).re <
        ((S.determination sign p).barrier p X.sideWeight X.sidePower
          (atHeight sign u ((X.room sign p).side u))).re :=
      hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    have hbarw : (S.determination sign p).barrier p X.sideWeight X.sidePower
        (atHeight sign u ((X.room sign p).side u)) =
        (X.determination sign p).barrier p X.sideWeight X.sidePower
          (atHeight sign u ((X.room sign p).side u)) := by
      unfold BandDetermination.barrier BandDetermination.scale
      simp only [hl]
    rw [hbarw] at hdec
    have hside := X.side_equation sign p u hstXp
    have happ := X.side_approximation sign p _ hwX
    rw [ec_atHeight_re] at happ
    have hre := (Complex.abs_re_le_norm _).trans happ
    rw [Complex.sub_re, hside] at hre
    have h1 := (abs_le.mp hre).1
    have hlow := barrier_re_ge_weight S hzS h0 errS logS inner X.sideWeight X.sidePower X.sidePower_lower
      X.sidePower_upper
    linarith
  have hord := (X.room sign p).ordered u hstXp
  have hc := (X.room sign p).collar_positive u hstXp
  have hsw := (X.room sign p).side_positive u hstXp
  have hdomX : atHeight sign u h ∈ (X.room sign p).domain :=
    (ec_atHeight_mem_band_iff (X.room sign p) u h).mpr
      ⟨hstXp, by linarith [hord.1], by linarith [hord.2.1, hord.2.2]⟩
  have hf1 : (X.room sign p).good (atHeight sign u h).re - (X.room sign p).collarWidth (atHeight sign u h).re <
      signedHeight sign (atHeight sign u h) := by
    rw [ec_signedHeight_atHeight, ec_atHeight_re]
    linarith
  have hf2 : signedHeight sign (atHeight sign u h) ≤ (X.room sign p).side (atHeight sign u h).re := by
    rw [ec_signedHeight_atHeight, ec_atHeight_re]
    exact hbelow
  exact ⟨⟨hdomX, hf1, hf2⟩, habove⟩

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.barrier_re_ge_weight
#print axioms Hilbert16.CleanRoom.Cleanup.mem_fringe_above_collar_of_inner
