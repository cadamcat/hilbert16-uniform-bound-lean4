import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveCollarsBelow
import Hilbert16.CleanRoom.Calculus.PositivePointPlacement
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # Collars of a second geometry below points above the side of a given one

Along the vertical line of a point of a band of a given geometry the phase increases, so above the side its cosine is
at most the cosine at the side (`cos_phase_le_side`). A point of the room with the same band logarithm in a second
geometry and a rate times cosine at most half the second angle lies above the second good contour plus collar
(`above_collar_of_point`); so does every point above the side when the side cosine is small
(`above_collar_above_side`). For a point of band `j` of a test `T`, above the side of band `i = j - 1` of the given
geometry: the point lies above the lower edge of a third room of band `i` by the sides of `T` before it; above the given room of
band `i` the side point there lies in `T`'s room and the point is compared along `T`'s vertical line from it, and
inside the given room the point itself is compared along the given vertical line (`collar_below_point_above_side`). A point of band `j` of `T` lies above the collar of band
`j - 2` of the third geometry when `T`'s side cosines are small (`collar_two_below_point`).
Source: `03-separation.tex:44–50,106–112,244–251,1288–1299`; `02-flags.tex:581–634`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k}

private theorem cos_th_eq_point {P : FreePath F} (L : BandDetermination P) (sign : Bool) (j : Fin m) (u v : ℝ) :
    Real.cos (FlagContours.th L sign j u v) = Real.cos ((L.logarithm j (atHeight sign u v)).im) := by
  unfold FlagContours.th FlagContours.lg
  cases sign <;> simp [lateralSign, Real.cos_neg]

/-- Along the vertical line of a band, in its room, from a nonnegative height up, the cosine of the own phase does not
increase. -/
theorem cos_phase_antitone {P : FreePath F} (O : AngularGeometry P) (sign : Bool) (j : Fin m) {u v₁ v₂ : ℝ}
    (hm₁ : atHeight sign u v₁ ∈ (O.room sign j).domain) (hm₂ : atHeight sign u v₂ ∈ (O.room sign j).domain)
    (hv : v₁ ≤ v₂) (hv0 : 0 ≤ v₁) (herr : O.error.value u < 1) :
    Real.cos (ecPhase O sign j j u v₂) ≤ Real.cos (ecPhase O sign j j u v₁) := by
  obtain ⟨hst, h₁⟩ := (ec_atHeight_mem_band_iff _ _ _).mp hm₁
  obtain ⟨-, h₂⟩ := (ec_atHeight_mem_band_iff _ _ _).mp hm₂
  have mono := ec_phase_strictMonoOn O hst le_rfl herr
  have hle : ecPhase O sign j j u v₁ ≤ ecPhase O sign j j u v₂ := (mono.le_iff_le h₁ h₂).mpr hv
  have h0 := ec_phase_nonneg O hm₁ le_rfl hv0 herr.le
  have h1 := ec_phase_lt_pi_div_two O hm₂ le_rfl herr
  exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hle

/-- Above the side of a band, in its room, the cosine of the own phase is at most the cosine at the side. -/
theorem cos_phase_le_side {P : FreePath F} (O : AngularGeometry P) (sign : Bool) (j : Fin m) {u h : ℝ}
    (hmem : atHeight sign u h ∈ (O.room sign j).domain) (hside : (O.room sign j).side u ≤ h)
    (herr : O.error.value u < 1) :
    Real.cos (ecPhase O sign j j u h) ≤ Real.cos (ecPhase O sign j j u ((O.room sign j).side u)) := by
  have hst := ((ec_atHeight_mem_band_iff _ _ _).mp hmem).1
  have hgood := (O.room sign j).collar_small u hst
  have hord := (O.room sign j).ordered u hst
  have hcw := (O.room sign j).collar_positive u hst
  have hsw := (O.room sign j).side_positive u hst
  have hs0 : 0 ≤ (O.room sign j).side u := by linarith [hgood.1, hord.2.1]
  exact cos_phase_antitone O sign j (ec_side_height_mem_band (O.room sign j) hst) hmem hside hs0 herr

/-- A point of a band of a given geometry at a nonnegative height lies strictly above the good contour plus collar of
that band of a second geometry with the same band logarithm there, when the rate times the cosine of the given phase
there is at most half the angle of the second geometry. -/
theorem above_collar_of_point {P P' : FreePath F} (O : AngularGeometry P) (S : AngularGeometry P') (sign : Bool)
    (j : Fin m) {u h : ℝ} (hmemO : atHeight sign u h ∈ (O.room sign j).domain) (hh0 : 0 ≤ h)
    (hzS : atHeight sign u h ∈ (S.room sign j).domain)
    (same : (O.determination sign j).logarithm j (atHeight sign u h) =
      (S.determination sign j).logarithm j (atHeight sign u h))
    (hrate : P'.rate j u = P.rate j u) (herrO : O.error.value u < 1) (herrS : S.error.value u ≤ 1 / 10)
    (hcos : P.rate j u * Real.cos (ecPhase O sign j j u h) ≤ S.epsilon j / 2) :
    (S.room sign j).good u + (S.room sign j).collarWidth u < h := by
  have hstO : (O.room sign j).start < u := ((ec_atHeight_mem_band_iff _ _ _).mp hmemO).1
  have h0 : 0 ≤ ecPhase O sign j j u h := ec_phase_nonneg O hmemO le_rfl hh0 herrO.le
  have h1 : ecPhase O sign j j u h < Real.pi / 2 := ec_phase_lt_pi_div_two O hmemO le_rfl herrO
  have hthS : FlagContours.th (S.determination sign j) sign j u h = ecPhase O sign j j u h := by
    unfold FlagContours.th FlagContours.lg ecPhase
    rw [same]
  have hΛ : 0 < P.rate j u := O.rates_positive sign j u hstO
  have hchS : Real.cos (FlagContours.th (S.determination sign j) sign j u h) ≤ S.epsilon j / P'.rate j u / 2 := by
    rw [hthS, hrate, div_div, le_div_iff₀ (by positivity)]
    calc Real.cos (ecPhase O sign j j u h) * (P.rate j u * 2) =
          2 * (P.rate j u * Real.cos (ecPhase O sign j j u h)) := by ring
      _ ≤ 2 * (S.epsilon j / 2) := by linarith
      _ = S.epsilon j := by ring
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
    rw [cos_th_eq_point]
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

/-- A point of a band of a given geometry at or above its side lies strictly above the good contour plus collar of
that band of a second geometry with the same band logarithm at the point, when the rate times the cosine of the given
phase at the side is at most half the angle of the second geometry. -/
theorem above_collar_above_side {P P' : FreePath F} (O : AngularGeometry P) (S : AngularGeometry P') (sign : Bool)
    (j : Fin m) {u h : ℝ} (hmemO : atHeight sign u h ∈ (O.room sign j).domain) (hside : (O.room sign j).side u ≤ h)
    (hzS : atHeight sign u h ∈ (S.room sign j).domain)
    (same : (O.determination sign j).logarithm j (atHeight sign u h) =
      (S.determination sign j).logarithm j (atHeight sign u h))
    (hrate : P'.rate j u = P.rate j u) (herrO : O.error.value u < 1) (herrS : S.error.value u ≤ 1 / 10)
    (hcos : P.rate j u * Real.cos (lateralSign sign *
      ((O.determination sign j).logarithm j (atHeight sign u ((O.room sign j).side u))).im) ≤ S.epsilon j / 2) :
    (S.room sign j).good u + (S.room sign j).collarWidth u < h := by
  have hst : (O.room sign j).start < u := ((ec_atHeight_mem_band_iff _ _ _).mp hmemO).1
  have hgood := (O.room sign j).collar_small u hst
  have hord := (O.room sign j).ordered u hst
  have hcw := (O.room sign j).collar_positive u hst
  have hsw := (O.room sign j).side_positive u hst
  have hh0 : 0 ≤ h := by linarith [hgood.1, hord.2.1]
  have hΛ : 0 < P.rate j u := O.rates_positive sign j u hst
  have hle := cos_phase_le_side O sign j hmemO hside herrO
  refine above_collar_of_point O S sign j hmemO hh0 hzS same hrate herrO herrS ?_
  calc P.rate j u * Real.cos (ecPhase O sign j j u h) ≤
        P.rate j u * Real.cos (ecPhase O sign j j u ((O.room sign j).side u)) :=
        mul_le_mul_of_nonneg_left hle hΛ.le
    _ ≤ S.epsilon j / 2 := hcos

/-- A point of band `j = i + 1` of a test `T`, in the room of band `j` of a geometry `O` above its side of band `i`,
lies above the good contour plus collar of band `i` of a third geometry `X` whose rooms of band `i` lie in `T`'s, with
one band logarithm for `T` and `X` in their common rooms and for `O` and `T` at the point, when, above the room of band
`i` of `O`, the side point there is above the lower edge of `T`'s room with one band logarithm there; with the rates
agreeing on the vertical line, small errors, and the rates times the cosines at the sides of `O` at band `i` and of `T`
up to band `i` at most half the angles of `X`. -/
theorem collar_below_point_above_side {P P₁ P₂ : FreePath F} (O : AngularGeometry P) (T : AngularGeometry P₁)
    (X : AngularGeometry P₂) (sign : Bool) {i j : Fin m} (hij : i.val + 1 = j.val) {z : ℂ}
    (hzO : z ∈ (O.room sign j).domain) (hzT : z ∈ (T.room sign j).domain) (hstX : X.commonStart < z.re)
    (above : (O.room sign i).side z.re < signedHeight sign z)
    (logsTX : ∀ (l : Fin m) (v : ℂ), v ∈ (T.room sign l).domain → v ∈ (X.room sign l).domain →
      (T.determination sign l).logarithm l v = (X.determination sign l).logarithm l v)
    (roomX : ∀ h : ℝ, atHeight sign z.re h ∈ (X.room sign i).domain → atHeight sign z.re h ∈ (T.room sign i).domain)
    (logsOz : z ∈ (O.room sign i).domain → z ∈ (T.room sign i).domain →
      (O.determination sign i).logarithm i z = (T.determination sign i).logarithm i z)
    (sideClause : (O.room sign i).upper z.re ≤ signedHeight sign z →
      (T.room sign i).lower z.re < (O.room sign i).side z.re ∧
      (atHeight sign z.re ((O.room sign i).side z.re) ∈ (T.room sign i).domain →
        (O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re)) =
          (T.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re))))
    (rateT : ∀ l : Fin m, P₁.rate l z.re = P.rate l z.re) (rateX : ∀ l : Fin m, P₂.rate l z.re = P₁.rate l z.re)
    (errO : O.error.value z.re < 1) (errT : T.error.value z.re ≤ 1 / 10) (errX : X.error.value z.re ≤ 1 / 10)
    (cosO : P.rate i z.re * Real.cos (lateralSign sign *
      ((O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re))).im) ≤
        X.epsilon i / 2)
    (cosT : ∀ l : Fin m, l ≤ i → P₁.rate l z.re * Real.cos (lateralSign sign *
      ((T.determination sign l).logarithm l (atHeight sign z.re ((T.room sign l).side z.re))).im) ≤
        X.epsilon l / 2) :
    (X.room sign i).good z.re + (X.room sign i).collarWidth z.re < signedHeight sign z := by
  have hz : atHeight sign z.re (signedHeight sign z) = z := FlagContours.atHeight_signedHeight sign z
  have hstO : O.commonStart < z.re := O.commonStart_lt_of_mem_room hzO
  have hstT : T.commonStart < z.re := T.commonStart_lt_of_mem_room hzT
  have hj0 : 0 < j.val := by omega
  have hidx : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by show j.val - 1 = i.val; omega)
  have henterO := O.entering_boundary sign j hj0 z.re hstO
  have henterT := T.entering_boundary sign j hj0 z.re hstT
  simp only [hidx] at henterO henterT
  have hstOi : (O.room sign i).start < z.re := by rw [O.common_start]; exact hstO
  have hstXi : (X.room sign i).start < z.re := by rw [X.common_start]; exact hstX
  have ordO := (O.room sign i).ordered z.re hstOi
  have ordX := (X.room sign i).ordered z.re hstXi
  have cwO := (O.room sign i).collar_positive z.re hstOi
  have swO := (O.room sign i).side_positive z.re hstOi
  have cwX := (X.room sign i).collar_positive z.re hstXi
  have swX := (X.room sign i).side_positive z.re hstXi
  have csO := (O.room sign i).collar_small z.re hstOi
  have lowJ : (O.room sign j).lower z.re < signedHeight sign z := hzO.2.1
  have hstTi : (T.room sign i).start < z.re := by rw [T.common_start]; exact hstT
  have hlowX : (X.room sign i).lower z.re < signedHeight sign z := by
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · have hray := X.root_ray i h0 sign z.re hstXi
      have hlow0 : (X.room sign i).lower z.re < 0 := by
        have h' := hray.2.1
        simpa [signedHeight] using h'
      linarith [csO.1, ordO.2.1]
    · have him := i.isLt
      obtain ⟨i', hi'v⟩ : ∃ i' : Fin m, i'.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
      have henterX := X.entering_boundary sign i hpos z.re hstX
      have hidx' : (⟨i.val - 1, by omega⟩ : Fin m) = i' := Fin.ext (by show i.val - 1 = i'.val; omega)
      simp only [hidx'] at henterX
      have hnext : i'.val + 1 < m := by omega
      have hnest := T.contours_nested sign i' hnext z.re hstT
      have hidx2 : (⟨i'.val + 1, hnext⟩ : Fin m) = i := Fin.ext (by show i'.val + 1 = i.val; omega)
      simp only [hidx2] at hnest
      have hprev := collars_below_sides T X sign hstT hstX logsTX rateX (by linarith) errX (j := i')
        (fun l hl => cosT l (hl.trans (Fin.le_def.mpr (by omega)))) i' le_rfl
      have hstXi' : (X.room sign i').start < z.re := by rw [X.common_start]; exact hstX
      have hstTi' : (T.room sign i').start < z.re := by rw [T.common_start]; exact hstT
      have cwX' := (X.room sign i').collar_positive z.re hstXi'
      have swT' := (T.room sign i').side_positive z.re hstTi'
      have lowTj : (T.room sign j).lower z.re < signedHeight sign z := hzT.2.1
      rw [henterX]
      linarith
  by_cases hXup : (X.room sign i).upper z.re ≤ signedHeight sign z
  · linarith [ordX.2.1, ordX.2.2]
  push_neg at hXup
  have hzXi : z ∈ (X.room sign i).domain := ⟨hstXi, hlowX, hXup⟩
  have hzXi' : atHeight sign z.re (signedHeight sign z) ∈ (X.room sign i).domain := by rw [hz]; exact hzXi
  have hzTi' : atHeight sign z.re (signedHeight sign z) ∈ (T.room sign i).domain := roomX _ hzXi'
  have hzTi : z ∈ (T.room sign i).domain := by rw [← hz]; exact hzTi'
  have hh0 : 0 ≤ signedHeight sign z := by linarith [csO.1, ordO.2.1]
  by_cases hup : (O.room sign i).upper z.re ≤ signedHeight sign z
  · -- above the given room: through the side point, in `T`'s room, along `T`'s vertical line
    obtain ⟨lowT, logsOT⟩ := sideClause hup
    by_cases hTup : (T.room sign i).upper z.re ≤ (O.room sign i).side z.re
    · have := hzTi.2.2
      linarith
    push_neg at hTup
    have hw : atHeight sign z.re ((O.room sign i).side z.re) ∈ (T.room sign i).domain :=
      ⟨by rw [FlagContours.atHeight_re]; exact hstTi,
        by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact lowT,
        by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hTup⟩
    have sameW := logsOT hw
    have hsO0 : 0 ≤ (O.room sign i).side z.re := by linarith [csO.1, ordO.2.1]
    have hcosle := cos_phase_antitone T sign i hw hzTi' above.le hsO0 (by linarith)
    have hΛT : 0 < P₁.rate i z.re := T.rates_positive sign i z.re hstTi
    have eqW : ecPhase T sign i i z.re ((O.room sign i).side z.re) = lateralSign sign *
        ((O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re))).im := by
      unfold ecPhase
      rw [sameW]
    have sameTX : (T.determination sign i).logarithm i (atHeight sign z.re (signedHeight sign z)) =
        (X.determination sign i).logarithm i (atHeight sign z.re (signedHeight sign z)) := by
      rw [hz]; exact logsTX i z hzTi hzXi
    refine above_collar_of_point T X sign i hzTi' hh0 hzXi' sameTX (rateX i) (by linarith) errX ?_
    calc P₁.rate i z.re * Real.cos (ecPhase T sign i i z.re (signedHeight sign z)) ≤
          P₁.rate i z.re * Real.cos (ecPhase T sign i i z.re ((O.room sign i).side z.re)) :=
          mul_le_mul_of_nonneg_left hcosle hΛT.le
      _ = P.rate i z.re * Real.cos (lateralSign sign *
          ((O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re))).im) := by
          rw [eqW, rateT i]
      _ ≤ X.epsilon i / 2 := cosO
  push_neg at hup
  -- inside the given room of band `i`: the point itself, along the given vertical line
  have hzOi : z ∈ (O.room sign i).domain := ⟨hstOi, by linarith [ordO.1], hup⟩
  have same : (O.determination sign i).logarithm i z = (X.determination sign i).logarithm i z :=
    (logsOz hzOi hzTi).trans (logsTX i z hzTi hzXi)
  have hzOi' : atHeight sign z.re (signedHeight sign z) ∈ (O.room sign i).domain := by rw [hz]; exact hzOi
  have same' : (O.determination sign i).logarithm i (atHeight sign z.re (signedHeight sign z)) =
      (X.determination sign i).logarithm i (atHeight sign z.re (signedHeight sign z)) := by rw [hz]; exact same
  exact above_collar_above_side O X sign i hzOi' above.le hzXi' same' ((rateX i).trans (rateT i)) errO errX cosO

/-- A point of band `j = i + 2` of a test `T` lies above the good contour plus collar of band `i` of a second geometry
with one band logarithm in their common rooms and the rates of `T` on the vertical line, when the rates times the
cosines at the sides of `T` up to band `i` are at most half the second angles. -/
theorem collar_two_below_point {P₁ P₂ : FreePath F} (T : AngularGeometry P₁) (X : AngularGeometry P₂) (sign : Bool)
    {i j : Fin m} (hij : i.val + 2 = j.val) {z : ℂ} (hzT : z ∈ (T.room sign j).domain)
    (hstX : X.commonStart < z.re)
    (logsTX : ∀ (l : Fin m) (v : ℂ), v ∈ (T.room sign l).domain → v ∈ (X.room sign l).domain →
      (T.determination sign l).logarithm l v = (X.determination sign l).logarithm l v)
    (rateX : ∀ l : Fin m, P₂.rate l z.re = P₁.rate l z.re)
    (errT : T.error.value z.re ≤ 1 / 10) (errX : X.error.value z.re ≤ 1 / 10)
    (cosT : ∀ l : Fin m, l ≤ i → P₁.rate l z.re * Real.cos (lateralSign sign *
      ((T.determination sign l).logarithm l (atHeight sign z.re ((T.room sign l).side z.re))).im) ≤
        X.epsilon l / 2) :
    (X.room sign i).good z.re + (X.room sign i).collarWidth z.re < signedHeight sign z := by
  have hstT : T.commonStart < z.re := T.commonStart_lt_of_mem_room hzT
  have below := collars_below_sides T X sign hstT hstX logsTX rateX (by linarith) errX cosT i le_rfl
  exact above_collar_two_below T X sign hij hzT below

#print axioms cos_phase_antitone
#print axioms cos_phase_le_side
#print axioms above_collar_of_point
#print axioms above_collar_above_side
#print axioms collar_below_point_above_side
#print axioms collar_two_below_point

end Hilbert16.CleanRoom
