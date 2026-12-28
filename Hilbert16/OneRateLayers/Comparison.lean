import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.NormalResidual
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ApproxDeriv
import Hilbert16.OneRateLayers.Pending.ClockSmall
import Hilbert16.OneRateLayers.Pending.FlowLipschitz
import Hilbert16.OneRateLayers.Pending.GronwallApprox
import Hilbert16.OneRateLayers.Pending.PolygonArgsContinuous
import Hilbert16.OneRateLayers.Pending.PolygonFieldContinuous
import Hilbert16.OneRateLayers.Pending.PolygonProfileBound
import Hilbert16.OneRateLayers.Pending.PolygonProfileIntegral
import Hilbert16.OneRateLayers.Pending.PolygonRe
import Hilbert16.OneRateLayers.Pending.PolygonTime
import Hilbert16.OneRateLayers.Pending.PolygonVelocity
import Hilbert16.OneRateLayers.Pending.ProfileEndpoints
import Hilbert16.OneRateLayers.Pending.RectFieldLipschitz
import Hilbert16.OneRateLayers.Pending.ReducedTrajectory
import Hilbert16.OneRateLayers.Pending.TransformSmall
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Comparison of the reduced system with the actual passage

Along the polygon the transformed reduced solution solves the rectified
equation up to the normalization residual. The Lipschitz integral of the
rectified field along the polygon is bounded, so the integral inequality
compares the two solutions at the cost of the polygon length. At the endpoints
the transformed reduced solution is the input of the reduced system and the
argument of the reduced output.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}

theorem polygonPoint_junctions (q : ℂ) :
    polygonPoint q 0 0 = 0 ∧ polygonPoint q 1 0 = polygonPoint q 0 1 ∧
      polygonPoint q 2 0 = polygonPoint q 1 1 ∧ polygonPoint q 2 1 = q := by
  simp only [polygonPoint, polygonStart, polygonVelocity, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_zero,
    Complex.ofReal_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem hasDerivAt_polygonPoint (q : ℂ) (j : Fin 3) (σ : ℝ) :
    HasDerivAt (fun τ : ℝ => polygonPoint q j τ) (polygonVelocity q j) σ := by
  have h := ((hasDerivAt_id σ).ofReal_comp).mul_const (polygonVelocity q j)
  have h2 := h.const_add (polygonStart q j)
  simpa [polygonPoint] using h2

theorem one_half_pow_le_exp {prop x : ℝ} {J : ℕ} (hJ : prop * x ≤ 2 * (J : ℝ)) :
    (1 / 2 : ℝ) ^ J ≤ Real.exp (-(2 * (Real.log 2 * prop / 4) * x)) := by
  have h2 : (1 / 2 : ℝ) ^ J = Real.exp (-((J : ℝ) * Real.log 2)) := by
    rw [show -((J : ℝ) * Real.log 2) = (J : ℝ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; ring]
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2]
  apply Real.exp_le_exp.mpr
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

theorem mul_exp_neg_two_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-(2 * a * x)) ≤ (1 + 1 / a) * Real.exp (-(a * x)) := by
  have h1 : Real.exp (-(2 * a * x)) = Real.exp (-(a * x)) * Real.exp (-(a * x)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : a * x + 1 ≤ Real.exp (a * x) := Real.add_one_le_exp _
  have h3 : x * Real.exp (-(a * x)) ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    have : Real.exp (a * x) * Real.exp (-(a * x)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(a * x))]
  have h4 : Real.exp (-(a * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he := Real.exp_pos (-(a * x))
  rw [h1]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- Comparison with the actual passage: along the polygon the transformed
reduced solution solves the rectified equation up to the normalization defect,
which is exponentially small after optimal truncation on the retained monomials
and of the next charge on the ideal by the mixed-monomial bound; the
Lipschitz integral of the rectified field along the polygon is bounded, and the
balanced drift along the polygon equals the drift on the slow interval.
Source: `07-regular.tex:290–303,334–397`. -/
theorem LayerReducedSystem.comparison (Y : LayerReducedSystem Φ) (K : ℕ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ threshold slope decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q ∈ clockSector threshold slope,
      ∀ w ∈ layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius,
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖Φ.output q w - Y.value K J (Complex.exp (-q), q * Complex.exp (-q), q⁻¹) w‖ ≤
          constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
            Real.exp (-(decay * ‖q‖))) := by
  have hB := Φ.amplitude_small
  obtain ⟨δU, hδU, hU⟩ := Y.exists_trajectory K
  obtain ⟨δT, TT, hδT, hT⟩ := chargeTransform_profile_small B hB K
  obtain ⟨δR, TR, CR, hδR, hR⟩ := layerNormalResidual_bound B hB K
  obtain ⟨Lf, hLf0, hLf⟩ := rectFlow_lipschitz R
  have hdummy := Y.dummy_positive K
  have hradius := Y.radius_positive K
  set δ := min (min δU δT) (min δR (Y.dummy K)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδU hδT) (lt_min hδR hdummy)
  refine ⟨δ / 4, by positivity, ?_⟩
  intro prop hprop hprop₀
  obtain ⟨T1, hT1, hT1t⟩ := exists_polygonThreshold N.time_positive
  set ε0 := min (min δU (Y.radius K)) (δ / 4) with hε0def
  have hε0 : 0 < ε0 := lt_min (lt_min hδU hradius) (by positivity)
  obtain ⟨T2, hT2, hT2s⟩ := clockSector_small hε0
  -- constants of the comparison
  set c0 : ℝ := 8 * R.bound / (R.fastRadius * R.stateRadius) with hc0def
  have hc0 : 0 ≤ c0 := by
    have := R.bound_positive; have := R.fast_positive; have := R.state_positive
    positivity
  set Λ : ℝ := c0 * (3 * B.amplitude) with hΛdef
  have hΛ0 : 0 ≤ Λ := by have := B.amplitude_positive; positivity
  set CR' : ℝ := max CR 0 with hCR'def
  set A0 : ℝ := 3 * Lf * CR' * Real.exp (3 * Λ) with hA0def
  have hA0 : 0 ≤ A0 := by positivity
  set a : ℝ := Real.log 2 * prop / 4 with hadef
  have ha : 0 < a := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  refine ⟨max (max T1 T2) (max (max TT TR) Φ.sectorThreshold), max 3 Φ.sectorSlope, a,
    max 1 (10 * A0 * (1 + 1 / a)), ha, by positivity, ?_⟩
  intro q hq w hw J hJ1 hJ2
  -- the clock lies in every sector used below
  have hqre : max (max T1 T2) (max (max TT TR) Φ.sectorThreshold) < q.re := hq.1
  have hT1q : T1 < q.re := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hqre
  have hT2q : T2 < q.re := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hqre
  have hTTq : TT < q.re := lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hqre
  have hTRq : TR < q.re := lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hqre
  have hTΦq : Φ.sectorThreshold < q.re :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hqre
  have hqnorm : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hq5 : 5 < q.re := lt_of_le_of_lt hT1 hT1q
  have hlog : 0 ≤ Real.log ‖q‖ := Real.log_nonneg (by linarith)
  have hslope : max 3 Φ.sectorSlope * Real.log ‖q‖ < q.re := hq.2
  have hq1 : q ∈ clockSector T1 3 :=
    ⟨hT1q, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hslope⟩
  have hq2 : q ∈ clockSector T2 3 :=
    ⟨hT2q, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hslope⟩
  have hqΦ : q ∈ clockSector Φ.sectorThreshold Φ.sectorSlope :=
    ⟨hTΦq, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hslope⟩
  obtain ⟨hqP, hP, hqbig⟩ := hT2s q hq2
  have hq0 : q ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hq5; linarith
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hinv : ‖q‖⁻¹ < ε0 := by
    rw [inv_lt_comm₀ hqpos hε0, ← one_div]; exact hqbig
  have hδU' : δ ≤ δU := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδT' : δ ≤ δT := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδR' : δ ≤ δR := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδd' : δ ≤ Y.dummy K := le_trans (min_le_right _ _) (min_le_right _ _)
  have hε0r : ε0 ≤ Y.radius K := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε0U : ε0 ≤ δU := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε0δ : ε0 ≤ δ / 4 := min_le_right _ _
  have hJh : ‖q⁻¹‖ * ((J : ℝ) + 1) ≤ δ / 2 := by
    rw [norm_inv]
    have h1 : ‖q‖⁻¹ * (J : ℝ) ≤ prop := by
      rw [inv_mul_le_iff₀ hqpos]; linarith
    have e1 : ‖q‖⁻¹ * ((J : ℝ) + 1) = ‖q‖⁻¹ * J + ‖q‖⁻¹ := by ring
    rw [e1]; linarith
  set P := Complex.exp (-q) with hPdef
  have hPle : ‖P‖ ≤ 1 := by
    rw [hPdef, Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (by simp; linarith)
  set p : ℂ × ℂ × ℂ := (P, q * P, q⁻¹) with hpdef
  have hqPn : ‖q * P‖ < ε0 := by rw [norm_mul]; exact hqP
  have hp : p ∈ reducedPolydisc (Y.radius K) (Y.dummy K) J := by
    refine ⟨by show ‖P‖ < _; linarith, by show ‖q * P‖ < _; linarith, ?_⟩
    show ‖q⁻¹‖ < Y.dummy K / ((J : ℝ) + 1)
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hw2 : w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius)
      (2 * B.parameterRadius) := by
    obtain ⟨h1, h2, h3, h4⟩ := hw
    have := B.amplitude_positive; have := B.input_positive; have := B.parameter_positive
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨U, hUd, hUpath⟩ := hU J p w hp hw2 hPle (by show ‖q * P‖ < δU; linarith)
    (by show ‖q⁻¹‖ * ((J : ℝ) + 1) ≤ δU; linarith)
  -- rooms
  have hamp := B.amplitude_room
  have hampR : 16 * B.amplitude < R.fastRadius :=
    lt_of_lt_of_le hamp (le_trans (min_le_right _ _) (min_le_left _ _))
  have hampN : 16 * B.amplitude < N.fastRadius :=
    lt_of_lt_of_le hamp (le_trans (min_le_right _ _) (min_le_right _ _))
  have hpar := B.parameter_room
  have hparR : 16 * B.parameterRadius < R.parameterRadius :=
    lt_of_lt_of_le hpar (le_trans (min_le_right _ _) (min_le_left _ _))
  have hparN : 16 * B.parameterRadius < N.parameterRadius :=
    lt_of_lt_of_le hpar (le_trans (min_le_right _ _) (min_le_right _ _))
  have hη : ‖w.2.2.2 - complexify S.base.parameterCenter‖ < B.parameterRadius := hw.2.2.2
  have hNs := N.state_inside
  have hNt := N.time_inside
  have hBa := B.amplitude_positive
  have hBp := B.parameter_positive
  have hNsp := N.state_positive
  have hNtp := N.time_positive
  have hNpp := N.parameter_positive
  have hRsp := R.state_positive
  set ε1 : ℝ := CR' * (‖P‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) with hε1def
  have hCR' : 0 ≤ CR' := le_max_right _ _
  have hε1 : 0 ≤ ε1 := by positivity
  -- pointwise facts along the polygon
  have hpt : ∀ (j : Fin 3) (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 →
      (∃ t ∈ Icc (0 : ℝ) 1, ‖polygonPoint q j σ / q - (t : ℂ)‖ < N.timeRadius) ∧
      ‖layerFastProfile S q (polygonPoint q j σ) w‖ < B.amplitude ∧
      HasDerivAt (reducedApprox N K J U q w)
        (R.field ((polygonPoint q j σ / q, reducedApprox N K J U q w (polygonPoint q j σ),
            w.2.2.2), layerFastProfile S q (polygonPoint q j σ) w) -
          layerNormalResidual N K J (polygonPoint q j σ / q, U (polygonPoint q j σ / q), w.2.2.2)
            (layerFastProfile S q (polygonPoint q j σ) w) q⁻¹) (polygonPoint q j σ) ∧
      ‖layerNormalResidual N K J (polygonPoint q j σ / q, U (polygonPoint q j σ / q), w.2.2.2)
          (layerFastProfile S q (polygonPoint q j σ) w) q⁻¹‖ ≤ ε1 ∧
      ‖reducedApprox N K J U q w (polygonPoint q j σ) - (S.base.stateCenter : ℂ)‖ <
        R.stateRadius / 2 := by
    intro j σ hσ
    have htime := hT1t q hq1 j σ hσ
    obtain ⟨hre0, hre1⟩ := polygonPoint_re_mem hT1 hq1 j hσ
    have hE : ‖layerFastProfile S q (polygonPoint q j σ) w‖ < B.amplitude :=
      lt_of_le_of_lt (layerFastProfile_norm_le S hT1 hq1 j hσ w) (max_lt hw.1 hw.2.1)
    obtain ⟨hUD, hUs⟩ := hUd (polygonPoint q j σ / q) htime
    obtain ⟨t, ht, htd⟩ := htime
    have hx2 : (polygonPoint q j σ / q, U (polygonPoint q j σ / q), w.2.2.2) ∈
        oneRateBox S.base.stateCenter S.base.parameterCenter
          (2 * N.timeRadius) (2 * N.stateRadius) (2 * N.parameterRadius) :=
      ⟨⟨t, ht, by linarith⟩, hUs, by linarith⟩
    have hx4 : (polygonPoint q j σ / q, U (polygonPoint q j σ / q), w.2.2.2) ∈
        oneRateBox S.base.stateCenter S.base.parameterCenter
          (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius) :=
      ⟨⟨t, ht, by linarith⟩, by linarith, by linarith⟩
    have hres := hR q (polygonPoint q j σ) hTRq hre0 hre1 w hw _ hx2 J (by linarith)
    have hres' : ‖layerNormalResidual N K J (polygonPoint q j σ / q,
        U (polygonPoint q j σ / q), w.2.2.2) (layerFastProfile S q (polygonPoint q j σ) w) q⁻¹‖ ≤
        ε1 := le_trans hres (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have htr := hT q (polygonPoint q j σ) hTTq hre0 hre1 w hw _ hx4 J (by linarith)
    have hder := reducedApprox_hasDerivAt N K J hq0 hUD hx4 (by linarith)
    refine ⟨⟨t, ht, htd⟩, hE, hder, hres', ?_⟩
    have e : reducedApprox N K J U q w (polygonPoint q j σ) - (S.base.stateCenter : ℂ) =
        (U (polygonPoint q j σ / q) - (S.base.stateCenter : ℂ)) +
          chargeTransform N K J (polygonPoint q j σ / q, U (polygonPoint q j σ / q), w.2.2.2)
            (layerFastProfile S q (polygonPoint q j σ) w) q⁻¹ := by
      simp only [reducedApprox]; ring
    rw [e]
    calc _ ≤ ‖U (polygonPoint q j σ / q) - (S.base.stateCenter : ℂ)‖ +
          ‖chargeTransform N K J (polygonPoint q j σ / q, U (polygonPoint q j σ / q), w.2.2.2)
            (layerFastProfile S q (polygonPoint q j σ) w) q⁻¹‖ := norm_add_le _ _
      _ < R.stateRadius / 2 := by linarith
  -- the integral inequality along each segment
  have hpΦ : (q, w) ∈ clockSector Φ.sectorThreshold Φ.sectorSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) :=
    ⟨hqΦ, hw2⟩
  have seg : ∀ j : Fin 3,
      ‖Φ.segment j (q, w) 1 - reducedApprox N K J U q w (polygonPoint q j 1)‖ ≤
        (‖Φ.segment j (q, w) 0 - reducedApprox N K J U q w (polygonPoint q j 0)‖ +
          ‖polygonVelocity q j‖ * ε1) * Real.exp Λ := by
    intro j
    have hsegc : ContinuousOn (Φ.segment j (q, w)) (Icc 0 1) :=
      (Φ.segment_continuous j).comp (s := Icc (0 : ℝ) 1) (f := fun σ : ℝ => ((q, w), σ))
        (continuous_const.prodMk continuous_id).continuousOn (fun σ hσ => ⟨hpΦ, hσ⟩)
    have hsegs := Φ.segment_states j (q, w) hpΦ
    refine volterra_gronwall_approx (G := fun σ y => layerPolygonField R j (q, w) σ y)
      (y := Φ.segment j (q, w)) (z := fun σ => reducedApprox N K J U q w (polygonPoint q j σ))
      (F := fun σ => polygonVelocity q j * layerNormalResidual N K J (polygonPoint q j σ / q,
        U (polygonPoint q j σ / q), w.2.2.2) (layerFastProfile S q (polygonPoint q j σ) w) q⁻¹)
      (L := fun σ => c0 * ‖layerFastProfile S q (polygonPoint q j σ) w‖ * ‖polygonVelocity q j‖)
      (Φ.segment_equation j (q, w) hpΦ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine continuousOn_layerPolygonField_along R j (by linarith) (fun σ hσ => ?_)
        (fun σ hσ => ?_) (by linarith) hsegc (fun σ hσ => by linarith [hsegs σ hσ])
      · obtain ⟨⟨t, ht, htd⟩, -⟩ := hpt j σ hσ
        exact ⟨t, ht, by linarith⟩
      · obtain ⟨-, hE, -⟩ := hpt j σ hσ
        linarith
    · intro σ hσ
      obtain ⟨-, -, hder, -⟩ := hpt j σ hσ
      refine (hder.comp σ (hasDerivAt_polygonPoint q j σ)).congr_deriv ?_
      simp only [layerPolygonField]
      ring
    · intro σ hσ
      obtain ⟨-, -, -, hres, -⟩ := hpt j σ hσ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hres (norm_nonneg _)
    · intro σ hσ
      obtain ⟨⟨t, ht, htd⟩, hE, -, -, hz⟩ := hpt j σ hσ
      have hl := rectField_lipschitz R (y := Φ.segment j (q, w) σ) ⟨t, ht, by linarith⟩
        (by linarith) (by linarith [hsegs σ hσ]) hz (by linarith)
      simp only [layerPolygonField]
      rw [← mul_sub, norm_mul]
      calc _ ≤ ‖polygonVelocity q j‖ * (8 * R.bound / (R.fastRadius * R.stateRadius) *
            ‖layerFastProfile S q (polygonPoint q j σ) w‖ *
              ‖Φ.segment j (q, w) σ - reducedApprox N K J U q w (polygonPoint q j σ)‖) :=
          mul_le_mul_of_nonneg_left hl (norm_nonneg _)
        _ = _ := by ring
    · have h := (continuousOn_polygonArguments S j).comp (s := Icc (0 : ℝ) 1)
        (f := fun σ : ℝ => ((q, w), σ)) (continuous_const.prodMk continuous_id).continuousOn
        (fun σ _ => (show 0 < q.re by linarith))
      have h3 := continuous_norm.comp_continuousOn
        (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn h))
      exact (continuousOn_const.mul h3).mul continuousOn_const
    · intro σ _
      positivity
    · have hint := layerFastProfile_integral_le S hT1 hq1 j w
      have e : (fun σ : ℝ => c0 * ‖layerFastProfile S q (polygonPoint q j σ) w‖ *
          ‖polygonVelocity q j‖) = fun σ : ℝ => c0 * (‖layerFastProfile S q (polygonPoint q j σ) w‖ *
            ‖polygonVelocity q j‖) := by
        funext σ; ring
      rw [e, intervalIntegral.integral_const_mul]
      have hmax : max ‖w.1‖ ‖w.2.1‖ ≤ B.amplitude := le_of_lt (max_lt hw.1 hw.2.1)
      calc _ ≤ c0 * (3 * max ‖w.1‖ ‖w.2.1‖) := mul_le_mul_of_nonneg_left hint hc0
        _ ≤ Λ := mul_le_mul_of_nonneg_left (by linarith) hc0
  -- endpoints
  obtain ⟨hj0, hj1, hj2, hj3⟩ := polygonPoint_junctions q
  obtain ⟨hs0, hs1, hs2⟩ := Φ.segment_start (q, w) hpΦ
  have hstart : reducedApprox N K J U q w (polygonPoint q 0 0) = Φ.segment 0 (q, w) 0 := by
    rw [hj0, hs0]
    have hU0 : U 0 = Y.input K J p w := by
      have h := hUpath 0 ⟨le_refl _, zero_le_one⟩
      rw [Complex.ofReal_zero] at h
      rw [h, Y.path_equation K J p w hp hw2 0 ⟨le_refl _, zero_le_one⟩,
        intervalIntegral.integral_same, add_zero]
    simp only [reducedApprox, zero_div]
    rw [hU0, (layerFastProfile_endpoints S q w).1]
    exact (Y.input_equation K J p w hp hw2).symm
  have hend : Y.value K J p w =
      R.flow ((1 : ℂ), reducedApprox N K J U q w (polygonPoint q 2 1), w.2.2.2) := by
    rw [hj3]
    have hU1 : U 1 = Y.path K J p w 1 := by
      have h := hUpath 1 ⟨zero_le_one, le_refl _⟩
      rwa [Complex.ofReal_one] at h
    simp only [reducedApprox, div_self hq0, LayerReducedSystem.value]
    rw [hU1, (layerFastProfile_endpoints S q w).2]
  -- chaining the three segments
  set V : ℝ := 3 * ‖q‖ + 2 * Real.pi with hVdef
  have hV : ∀ j, ‖polygonVelocity q j‖ ≤ V := fun j => polygonVelocity_norm_le hT1 hq1 j
  have hV0 : 0 ≤ V := by positivity
  have heΛ : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ0
  have hVε : ∀ j, ‖polygonVelocity q j‖ * ε1 ≤ V * ε1 :=
    fun j => mul_le_mul_of_nonneg_right (hV j) hε1
  have e0 := seg 0
  rw [hstart, sub_self, norm_zero, zero_add] at e0
  have e1 := seg 1
  rw [hj1, hs1] at e1
  have e2 := seg 2
  rw [hj2, hs2] at e2
  have hchain : ‖Φ.segment 2 (q, w) 1 - reducedApprox N K J U q w (polygonPoint q 2 1)‖ ≤
      3 * (V * ε1) * Real.exp (3 * Λ) := by
    have hx : Real.exp (3 * Λ) = Real.exp Λ * Real.exp Λ * Real.exp Λ := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hVε0 := hVε 0
    have hVε1 := hVε 1
    have hVε2 := hVε 2
    have hpos : 0 ≤ V * ε1 := mul_nonneg hV0 hε1
    have a0 : ‖Φ.segment 0 (q, w) 1 - reducedApprox N K J U q w (polygonPoint q 0 1)‖ ≤
        V * ε1 * Real.exp Λ :=
      le_trans e0 (mul_le_mul_of_nonneg_right hVε0 (by positivity))
    have a1 : ‖Φ.segment 1 (q, w) 1 - reducedApprox N K J U q w (polygonPoint q 1 1)‖ ≤
        (V * ε1 * Real.exp Λ + V * ε1) * Real.exp Λ :=
      le_trans e1 (mul_le_mul_of_nonneg_right (add_le_add a0 hVε1) (by positivity))
    have a2 := le_trans e2 (mul_le_mul_of_nonneg_right (add_le_add a1 hVε2) (by positivity))
    rw [hx]
    refine le_trans a2 ?_
    have hE2 : Real.exp Λ ≤ Real.exp Λ * Real.exp Λ := le_mul_of_one_le_left (by positivity) heΛ
    have hE3 : Real.exp Λ * Real.exp Λ ≤ Real.exp Λ * Real.exp Λ * Real.exp Λ :=
      le_mul_of_one_le_right (by positivity) heΛ
    have k1 : V * ε1 * Real.exp Λ ≤ V * ε1 * (Real.exp Λ * Real.exp Λ * Real.exp Λ) :=
      mul_le_mul_of_nonneg_left (le_trans hE2 hE3) hpos
    have k2 : V * ε1 * (Real.exp Λ * Real.exp Λ) ≤
        V * ε1 * (Real.exp Λ * Real.exp Λ * Real.exp Λ) := mul_le_mul_of_nonneg_left hE3 hpos
    calc ((V * ε1 * Real.exp Λ + V * ε1) * Real.exp Λ + V * ε1) * Real.exp Λ =
        V * ε1 * (Real.exp Λ * Real.exp Λ * Real.exp Λ) + V * ε1 * (Real.exp Λ * Real.exp Λ) +
          V * ε1 * Real.exp Λ := by ring
      _ ≤ 3 * (V * ε1) * (Real.exp Λ * Real.exp Λ * Real.exp Λ) := by linarith
  -- the endpoint operation
  have hy2 := Φ.segment_states 2 (q, w) hpΦ 1 ⟨zero_le_one, le_refl _⟩
  obtain ⟨-, -, -, -, hz2⟩ := hpt 2 1 ⟨zero_le_one, le_refl _⟩
  have hflow := hLf w.2.2.2 (by linarith) (Φ.segment 2 (q, w) 1)
    (reducedApprox N K J U q w (polygonPoint q 2 1)) (by linarith) (le_of_lt hz2)
  rw [Φ.output_eq q w, hend]
  have hmain : ‖R.flow ((1 : ℂ), Φ.segment 2 (q, w) 1, w.2.2.2) -
      R.flow ((1 : ℂ), reducedApprox N K J U q w (polygonPoint q 2 1), w.2.2.2)‖ ≤
      A0 * V * (‖P‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) := by
    refine le_trans hflow (le_trans (mul_le_mul_of_nonneg_left hchain hLf0) (le_of_eq ?_))
    simp only [hA0def, hε1def]; ring
  refine le_trans hmain ?_
  -- final bookkeeping
  have hVq : V ≤ 10 * (1 + ‖q‖) := by
    have := Real.pi_le_four; simp only [hVdef]; nlinarith [norm_nonneg q]
  have hhalf := one_half_pow_le_exp (x := ‖q‖) hJ1
  have hdecay := mul_exp_neg_two_le ha (norm_nonneg q)
  set Cn : ℝ := max 1 (10 * A0 * (1 + 1 / a)) with hCndef
  have hCn1 : 1 ≤ Cn := le_max_left _ _
  have hCn2 : 10 * A0 * (1 + 1 / a) ≤ Cn := le_max_right _ _
  have hia : 0 ≤ 1 / a := by positivity
  have hCn3 : 10 * A0 ≤ Cn := le_trans (by nlinarith) hCn2
  have hrpow : 1 + ‖q‖ ≤ (1 + ‖q‖) ^ Cn := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg q] : (1 : ℝ) ≤ 1 + ‖q‖)
      hCn1
    rwa [Real.rpow_one] at h
  have hPK : 0 ≤ ‖P‖ ^ (K + 1) := by positivity
  have hhalf0 : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hq1' : 0 ≤ 1 + ‖q‖ := by positivity
  have t1 : A0 * V * ‖P‖ ^ (K + 1) ≤ Cn * ((1 + ‖q‖) ^ Cn * ‖P‖ ^ (K + 1)) := by
    calc A0 * V * ‖P‖ ^ (K + 1) ≤ A0 * (10 * (1 + ‖q‖)) * ‖P‖ ^ (K + 1) := by gcongr
      _ = 10 * A0 * ((1 + ‖q‖) * ‖P‖ ^ (K + 1)) := by ring
      _ ≤ Cn * ((1 + ‖q‖) ^ Cn * ‖P‖ ^ (K + 1)) := by
        apply mul_le_mul hCn3 (mul_le_mul_of_nonneg_right hrpow hPK) (by positivity) (by linarith)
  have t2 : A0 * V * (1 / 2 : ℝ) ^ J ≤ Cn * Real.exp (-(a * ‖q‖)) := by
    calc A0 * V * (1 / 2 : ℝ) ^ J ≤ A0 * (10 * (1 + ‖q‖)) * (1 / 2 : ℝ) ^ J := by gcongr
      _ ≤ A0 * (10 * (1 + ‖q‖)) * Real.exp (-(2 * a * ‖q‖)) := by gcongr
      _ = 10 * A0 * ((1 + ‖q‖) * Real.exp (-(2 * a * ‖q‖))) := by ring
      _ ≤ 10 * A0 * ((1 + 1 / a) * Real.exp (-(a * ‖q‖))) := by gcongr
      _ = 10 * A0 * (1 + 1 / a) * Real.exp (-(a * ‖q‖)) := by ring
      _ ≤ Cn * Real.exp (-(a * ‖q‖)) := by gcongr
  calc A0 * V * (‖P‖ ^ (K + 1) + (1 / 2 : ℝ) ^ J) =
      A0 * V * ‖P‖ ^ (K + 1) + A0 * V * (1 / 2 : ℝ) ^ J := by ring
    _ ≤ Cn * ((1 + ‖q‖) ^ Cn * ‖P‖ ^ (K + 1)) + Cn * Real.exp (-(a * ‖q‖)) := add_le_add t1 t2
    _ = _ := by ring

end Hilbert16.OneRateLayers
