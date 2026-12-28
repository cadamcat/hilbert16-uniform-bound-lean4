import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallArguments
import Hilbert16.AdditiveA.Pending.PrefixBallCauchy
import Hilbert16.AdditiveA.Pending.PrefixBallPointMotion
import Hilbert16.AdditiveA.Pending.PrefixBallRoomStable
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Parameterized extractions of the geometric presentation on small complex balls
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. As `layerPrefixLate_ball` (`OneRateLayers/LayerPrefixLate.lean`). Write
`P := additiveGeomPresentation hmodel X G`, `E := additiveChartExtension G`; take `C₀` from
`additiveGeom_point_motion`, `c₁ κ₁` from `additiveGeom_argument_motion … j`, `η₀` from
`additiveGeom_room_stability`, `M_f c_f` from `hf_bd`, `Lg` from `hg_mot`, and let
`N := max over β ∈ matchingFinset P j hj α of ∑ t, β t` (a finite set, `matchingFinset`).
Set `c := 4 c₁ + (c_f + N) (c₁ + 1) + 3 c₁ N + 1` and `ε₀ := min 1 (η₀ / (4 κ₁^4)) / (1 + (m + 1) Lg) / 4`.
For `x` in the ball of radius `ε₀ e^{-c s} / (C₀ W)^{m+1}` about `x₀` apply the motion lemma with
`ε := ε₀ e^{-c s}`: the ordinary part of `x` is in `ball (3ρ/2)` and the scales from `j` on and the
factors move by `≤ ε`; the argument lemma gives `‖(P.pointAt j x₀).1‖ ≤ Y := κ₁ e^{c₁ s}` and a
motion `≤ Y ε`. With the polydisc radius `δ := η₀ / (2 Y^3)` in the early slots (`P.Early j`), every
`((P.pointAt j x).1 + v, ord x)` with early-supported `‖v‖ ≤ δ` is within `η₀ / Y^3` of
`P.pointAt j x₀ ∈ additiveGeomRoom` (`x₀ ∈ P.extractDomain j`), hence in the middle room
(`additiveGeom_room_stability`), and `g x ∈ ball (g x₀) (1/2) ⊆ Qbd` (`hg_mot`, `‖g x - g x₀‖ ≤ Lg (m + 1) ε`).
So `f` is analytic there (`hf_an`, middle room ⊆ `additiveGeomWideRoom`, `Qbd ⊆ Qan`) and bounded by
`M_f (2 + Y)^{c_f}`; `norm_smallTaylorCoeffParam_le` bounds each coefficient by
`M_f (2 + Y)^{c_f} (N + 1)^N / δ^N`, and `‖∏ t, P.shifted j t x ^ β t‖ ≤ Y^N` (argument lemma at `x`).
Summing over the finite matching set gives `M e^{c s}`. Analyticity on the ball: `analyticAt_paramExtract`
(`PrefixShifts.lean`) with `U := {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧ y.2.1 ∈ Qan}`,
`hg_an`, and the membership at `v = 0`. Source: `07-regular.tex:459–509,528–557`. -/
/-- A parameterized extraction at band `j` of an inner function that is analytic on the wide room
and of polynomial growth on the middle room is, on complex balls of radius
`ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about points of the extraction domain with ordinary part in the
ordinary ball, scales from node `j` on bounded by `W` and real parts by `s`, holomorphic and bounded
by `M exp (c s)`, provided the parameter function moves boundedly and stays at distance `1/2` inside
its bound set at the centre. Source: `07-regular.tex:459–509,528–557`. -/
theorem additiveParamExtract_ball (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (f : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ) (g : ComplexSpace (n + k) → ℂ)
    (Qan Qbd : Set ℂ) (hQ : Qbd ⊆ Qan)
    (hf_an : AnalyticOnNhd ℂ f
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧ y.2.1 ∈ Qan})
    (hf_bd : ∃ M c : ℝ, 0 ≤ M ∧ 0 ≤ c ∧ ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G → y.2.1 ∈ Qbd →
        ‖f y‖ ≤ M * (1 + ‖y.1‖) ^ c)
    (hg_an : ∀ x : ComplexSpace (n + k), complexOrdinaryPart x ∈ additiveGeomOrdDomain X G →
      AnalyticAt ℂ g x)
    (hg_mot : ∃ Lg : ℝ, 0 ≤ Lg ∧ ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖g x - g x₀‖ ≤ Lg * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
        ∑ l : Fin m, if j ≤ l.val then ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0)) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
        Metric.ball (g x₀) (1 / 2) ⊆ Qbd →
        AnalyticOnNhd ℂ (paramExtract (additiveGeomPresentation hmodel X G) f g j hj α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖paramExtract (additiveGeomPresentation hmodel X G) f g j hj α x‖ ≤
            M * Real.exp (c * s) := by
  classical
  obtain ⟨C₀, hC₀, hmot⟩ := additiveGeom_point_motion hmodel X G
  obtain ⟨c₁, κ₁, hc₁, hκ₁, harg⟩ := additiveGeom_argument_motion hmodel X G j
  obtain ⟨η₀, hη₀, hstab⟩ := additiveGeom_room_stability hmodel X G
  obtain ⟨Mb, cf, hMb, hcf, hfb⟩ := hf_bd
  obtain ⟨Lg, hLg, hgm⟩ := hg_mot
  set P := additiveGeomPresentation hmodel X G with hP
  have hρ : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  have hXr : 0 < X.radius := X.radius_positive
  have hκpos : 0 < κ₁ := lt_of_lt_of_le one_pos hκ₁
  have hLg' : 0 ≤ ((m : ℝ) + 1) * Lg := mul_nonneg (by positivity) hLg
  obtain ⟨η, hη, hη1, hηη₀⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ η₀ :=
    ⟨min η₀ 1, lt_min hη₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨ε₀, hε₀, hε₀1, hε₀η, hε₀L⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      2 * κ₁ ^ 4 * ε₀ ≤ η ∧ ((m : ℝ) + 1) * Lg * ε₀ ≤ 1 / 4 := by
    have h4 : 0 < 4 * κ₁ ^ 4 := by have := pow_pos hκpos 4; linarith
    obtain ⟨q, hq, hq1, hqη⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ 4 * κ₁ ^ 4 * q ≤ η :=
      ⟨min 1 (η / (4 * κ₁ ^ 4)), lt_min one_pos (div_pos hη h4), min_le_left _ _,
        by have h := min_le_right 1 (η / (4 * κ₁ ^ 4)); rwa [le_div_iff₀ h4, mul_comm] at h⟩
    have hL1 : (1 : ℝ) ≤ 1 + ((m : ℝ) + 1) * Lg := by linarith
    have hL4 : (0 : ℝ) < 4 * (1 + ((m : ℝ) + 1) * Lg) := by linarith
    obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 ≤ e ∧ e * (4 * (1 + ((m : ℝ) + 1) * Lg)) = q :=
      ⟨q / (4 * (1 + ((m : ℝ) + 1) * Lg)), div_nonneg hq.le hL4.le,
        div_mul_cancel₀ q hL4.ne'⟩
    have he4 : 4 * e ≤ q := by linarith [mul_nonneg he0 (sub_nonneg.mpr hL1)]
    refine ⟨e, ?_, by linarith, ?_, ?_⟩
    · by_contra hcon
      have hez : e = 0 := le_antisymm (not_lt.mp hcon) he0
      rw [hez] at he
      linarith
    · linarith [mul_le_mul_of_nonneg_left he4 (pow_nonneg hκpos.le 4)]
    · linarith [mul_nonneg he0 hLg]
  obtain ⟨Kb, hKb1, hKb⟩ : ∃ Kb : ℝ, 1 ≤ Kb ∧ 2 / η ≤ Kb :=
    ⟨max 1 (2 / η), le_max_left _ _, le_max_right _ _⟩
  have hKb0 : 0 ≤ Kb := by linarith
  obtain ⟨nC, hnC⟩ : ∃ nC : ℕ, cf ≤ (nC : ℝ) := ⟨⌈cf⌉₊, Nat.le_ceil cf⟩
  set S := matchingFinset P j hj α with hS
  obtain ⟨Nn, hNn⟩ : ∃ Nn : ℕ, ∀ β ∈ S, ∑ t, β t ≤ Nn :=
    ⟨∑ β ∈ S, ∑ t, β t, fun β hβ =>
      Finset.single_le_sum (f := fun β : Fin P.count → ℕ => ∑ t, β t) (fun _ _ => Nat.zero_le _) hβ⟩
  obtain ⟨c, hc0, hc4, hcP⟩ : ∃ c : ℝ, 0 ≤ c ∧ 4 * c₁ ≤ c ∧
      c₁ * ((nC : ℝ) + 4 * (Nn : ℝ)) ≤ c :=
    ⟨c₁ * ((nC : ℝ) + 4 * (Nn : ℝ) + 4), mul_nonneg hc₁ (by positivity), by
      linarith [mul_nonneg hc₁ (by positivity : (0 : ℝ) ≤ (nC : ℝ) + 4 * (Nn : ℝ))],
      by linarith [mul_nonneg hc₁ (by positivity : (0 : ℝ) ≤ (nC : ℝ) + 4 * (Nn : ℝ))]⟩
  obtain ⟨Cterm, hCterm⟩ : ∃ C : ℝ,
      C = Mb * 4 ^ nC * ((Nn : ℝ) + 1) ^ Nn * Kb ^ Nn * κ₁ ^ (nC + 4 * Nn) := ⟨_, rfl⟩
  have hCterm0 : 0 ≤ Cterm := by
    rw [hCterm]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMb (by positivity))
      (by positivity)) (pow_nonneg hKb0 _)) (pow_nonneg hκpos.le _)
  refine ⟨C₀, ε₀, (S.card : ℝ) * Cterm, c, hC₀, hε₀,
    mul_nonneg (Nat.cast_nonneg _) hCterm0, hc0, ?_⟩
  intro W s hW hs x₀ hx₀ hx₀ord hWx hsx hgQ
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = ε₀ * Real.exp (-(c * s)) := ⟨_, rfl⟩
  rw [← hεdef]
  have hexp0 : 0 < Real.exp (-(c * s)) := Real.exp_pos _
  have hexp1 : Real.exp (-(c * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hc0 hs])
  have hεpos : 0 < ε := by rw [hεdef]; exact mul_pos hε₀ hexp0
  have hεε₀ : ε ≤ ε₀ := by rw [hεdef]; exact mul_le_of_le_one_right hε₀.le hexp1
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = κ₁ * Real.exp (c₁ * s) := ⟨_, rfl⟩
  have hexpc : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp (mul_nonneg hc₁ hs)
  have hY1 : 1 ≤ Y := by rw [hYdef]; exact one_le_mul_of_one_le_of_one_le hκ₁ hexpc
  have hYpos : 0 < Y := by linarith
  have hYne : Y ≠ 0 := hYpos.ne'
  have hY3pos : 0 < Y ^ 3 := pow_pos hYpos 3
  have hY3 : 0 < 2 * Y ^ 3 := by linarith
  obtain ⟨rr, hrr⟩ : ∃ rr : ℝ, rr = η / (2 * Y ^ 3) := ⟨_, rfl⟩
  have hrrpos : 0 < rr := by rw [hrr]; exact div_pos hη hY3
  have hkey : Y * ε * (2 * Y ^ 3) ≤ η := by
    have hE : Real.exp (c₁ * s) ^ 4 * Real.exp (-(c * s)) ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      push_cast
      linarith [mul_nonneg (sub_nonneg.mpr hc4) hs]
    have hId : Y * ε * (2 * Y ^ 3) =
        (2 * κ₁ ^ 4 * ε₀) * (Real.exp (c₁ * s) ^ 4 * Real.exp (-(c * s))) := by
      rw [hYdef, hεdef]; ring
    have h0 : 0 ≤ 2 * κ₁ ^ 4 * ε₀ := mul_nonneg (by positivity) hε₀.le
    rw [hId]
    linarith [mul_le_mul_of_nonneg_left hE h0]
  have hYrr : Y * ε ≤ rr := by
    rw [hrr, le_div_iff₀ hY3]
    linarith [hkey]
  have hεrr : ε ≤ rr := le_trans (le_mul_of_one_le_left hεpos.le hY1) hYrr
  have e2 : 2 * rr = η / Y ^ 3 := by
    rw [hrr]; field_simp
  have h2rr : 2 * rr ≤ η₀ / Y ^ 3 := by
    rw [e2]; exact div_le_div_of_nonneg_right hηη₀ hY3pos.le
  have h2rr1 : 2 * rr ≤ 1 := by
    rw [e2, div_le_one hY3pos]
    have : (1 : ℝ) ≤ Y ^ 3 := one_le_pow₀ hY1
    linarith
  have hpowc : ∀ z : ℝ, 0 ≤ z → z ≤ 4 * Y → z ^ cf ≤ (4 * Y) ^ nC := by
    intro z hz0 hz
    calc z ^ cf ≤ (4 * Y) ^ cf := Real.rpow_le_rpow hz0 hz hcf
      _ ≤ (4 * Y) ^ (nC : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hnC
      _ = (4 * Y) ^ nC := Real.rpow_natCast _ _
  have hx₀ρ : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hx₀ord
  have hroom0 : ((P.pointAt j x₀).1, complexOrdinaryPart x₀) ∈ additiveGeomRoom hmodel X G :=
    hx₀.2
  have hpt0 : ‖(P.pointAt j x₀).1‖ ≤ Y := by
    obtain ⟨h0, -, -⟩ := harg s ε x₀ x₀ hs hεpos.le hε1 hx₀ρ hx₀ρ hsx
      (fun l _ => by simp [hεpos.le]) (fun t => by simp [hεpos.le])
    rw [hYdef]; exact h0
  have hfacts : ∀ x ∈ Metric.ball x₀ (ε / (C₀ * W) ^ (m + 1)),
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
      ‖(P.pointAt j x).1 - (P.pointAt j x₀).1‖ ≤ Y * ε ∧
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ε ∧
      (∀ t, ‖P.shifted j t x‖ ≤ Y) ∧ ‖g x - g x₀‖ ≤ 1 / 4 := by
    intro x hx
    have hd : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
      rwa [Metric.mem_ball, dist_eq_norm] at hx
    obtain ⟨hordx, hdord, hdsc, hdfac⟩ := hmot j W ε hW hεpos hε1 x₀ x hx₀ord hWx hd
    obtain ⟨-, hmv, hsh⟩ := harg s ε x₀ x hs hεpos.le hε1 hx₀ρ hordx hsx hdsc hdfac
    have hsum : ∑ l : Fin m, (if j ≤ l.val then
        ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
        else 0) ≤ (m : ℝ) * ε := by
      calc _ ≤ ∑ _l : Fin m, ε := Finset.sum_le_sum fun l _ => by
            split_ifs with h
            · exact hdsc l h
            · exact hεpos.le
        _ = (m : ℝ) * ε := by simp
    have hg1 : ‖g x - g x₀‖ ≤ ((m : ℝ) + 1) * Lg * ε := by
      have hgd := hgm x₀ x hx₀ρ hordx
      calc ‖g x - g x₀‖ ≤ Lg * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
            ∑ l : Fin m, (if j ≤ l.val then
              ‖flagScales (additiveChartExtension G) x l -
                flagScales (additiveChartExtension G) x₀ l‖ else 0)) := hgd
        _ ≤ Lg * (ε + (m : ℝ) * ε) := mul_le_mul_of_nonneg_left (add_le_add hdord hsum) hLg
        _ = ((m : ℝ) + 1) * Lg * ε := by ring
    refine ⟨hordx, ?_, hdord, fun t => ?_, ?_⟩
    · rw [hYdef]; exact hmv
    · rw [hYdef]; exact hsh t
    · have hm : ((m : ℝ) + 1) * Lg * ε ≤ ((m : ℝ) + 1) * Lg * ε₀ :=
        mul_le_mul_of_nonneg_left hεε₀ hLg'
      linarith
  have hmidv : ∀ x ∈ Metric.ball x₀ (ε / (C₀ * W) ^ (m + 1)), ∀ v : Fin (5 + 6 * m) → ℂ,
      ‖v‖ ≤ rr → ((P.pointAt j x).1 + v, complexOrdinaryPart x) ∈ additiveGeomMidRoom hmodel X G := by
    intro x hx v hv
    obtain ⟨hordx, hmv, hdord, -, -⟩ := hfacts x hx
    have hnorm1 : ‖((P.pointAt j x).1 + v) - (P.pointAt j x₀).1‖ ≤ η₀ / Y ^ 3 := by
      have e : (P.pointAt j x).1 + v - (P.pointAt j x₀).1 =
          ((P.pointAt j x).1 - (P.pointAt j x₀).1) + v := by abel
      rw [e]
      have := norm_add_le ((P.pointAt j x).1 - (P.pointAt j x₀).1) v
      linarith [hYrr, hmv, hv, h2rr]
    have hnorm2 : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ η₀ / Y ^ 3 := by
      linarith [hdord, hεrr, h2rr]
    exact hstab Y hY1 ((P.pointAt j x₀).1, complexOrdinaryPart x₀)
      ((P.pointAt j x).1 + v, complexOrdinaryPart x) hroom0 hpt0 hordx hnorm1 hnorm2
  have hptx : ∀ x ∈ Metric.ball x₀ (ε / (C₀ * W) ^ (m + 1)), ‖(P.pointAt j x).1‖ ≤ Y + 1 := by
    intro x hx
    obtain ⟨-, hmv, -, -, -⟩ := hfacts x hx
    have := norm_sub_norm_le (P.pointAt j x).1 (P.pointAt j x₀).1
    linarith [hYrr, h2rr1, hpt0]
  have hgX : ∀ x ∈ Metric.ball x₀ (ε / (C₀ * W) ^ (m + 1)), g x ∈ Qbd := by
    intro x hx
    obtain ⟨-, -, -, -, hg⟩ := hfacts x hx
    exact hgQ (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have hQan : ∀ x ∈ Metric.ball x₀ (ε / (C₀ * W) ^ (m + 1)), g x ∈ Qan :=
    fun x hx => hQ (hgX x hx)
  have hmid_wide : ∀ y ∈ additiveGeomMidRoom hmodel X G, y ∈ additiveGeomWideRoom hmodel X G := by
    intro y hy
    simp only [additiveGeomMidRoom, additiveGeomWideRoom, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hy
    refine ⟨Metric.ball_subset_ball (by linarith) h1, by linarith, by linarith, ?_⟩
    rw [mem_ball_zero_iff]
    linarith
  have hYP : Y ^ (nC + 4 * Nn) ≤ κ₁ ^ (nC + 4 * Nn) * Real.exp (c * s) := by
    rw [hYdef, mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hκpos.le _)
    apply Real.exp_le_exp.mpr
    push_cast
    linarith [mul_nonneg (sub_nonneg.mpr hcP) hs]
  have hterm : ∀ x ∈ Metric.ball x₀ (ε / (C₀ * W) ^ (m + 1)), ∀ β ∈ S,
      ‖smallTaylorCoeffParam f ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) β *
        ∏ t, P.shifted j t x ^ β t‖ ≤ Cterm * Real.exp (c * s) := by
    intro x hx β hβ
    have hβ0 : ∀ t, ¬ P.Early j t → β t = 0 :=
      ((mem_matchingFinset_iff P j hj α (by show 0 < 5 + 6 * m; omega) β).mp hβ).1
    have hfan : ∀ v : Fin P.count → ℂ, (∀ t, ¬ P.Early j t → v t = 0) → ‖v‖ ≤ rr →
        AnalyticAt ℂ f ((P.pointAt j x).1 + v, (g x, complexOrdinaryPart x)) := by
      intro v _ hv
      exact hf_an ((P.pointAt j x).1 + v, (g x, complexOrdinaryPart x))
        ⟨hmid_wide _ (hmidv x hx v hv), hQan x hx⟩
    have hfbd : ∀ v : Fin P.count → ℂ, (∀ t, ¬ P.Early j t → v t = 0) → ‖v‖ ≤ rr →
        ‖f ((P.pointAt j x).1 + v, (g x, complexOrdinaryPart x))‖ ≤ Mb * (4 * Y) ^ nC := by
      intro v _ hv
      have hm := hfb ((P.pointAt j x).1 + v, (g x, complexOrdinaryPart x))
        (hmidv x hx v hv) (hgX x hx)
      have hz : 1 + ‖(P.pointAt j x).1 + v‖ ≤ 4 * Y := by
        have := norm_add_le (P.pointAt j x).1 v
        linarith [hptx x hx, hv, h2rr1, hY1]
      exact hm.trans (mul_le_mul_of_nonneg_left (hpowc _ (by positivity) hz) hMb)
    obtain ⟨-, -, -, hsh, -⟩ := hfacts x hx
    have hc := norm_smallTaylorCoeffParam_le f ((P.pointAt j x).1, (g x, complexOrdinaryPart x))
      (P.Early j) hrrpos hfan hfbd β hβ0
    have hprod : ‖∏ t, P.shifted j t x ^ β t‖ ≤ Y ^ (∑ t, β t) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
    have hNβ := hNn β hβ
    have hkR : (∑ t, (β t : ℝ)) = ((∑ t, β t : ℕ) : ℝ) := by simp [Nat.cast_sum]
    rw [hkR] at hc
    generalize ∑ t, β t = k at hc hprod hNβ
    have hk1 : ((k : ℝ) + 1) ^ k ≤ ((Nn : ℝ) + 1) ^ Nn := by
      have hkN : (k : ℝ) + 1 ≤ (Nn : ℝ) + 1 := by
        have : (k : ℝ) ≤ Nn := by exact_mod_cast hNβ
        linarith
      exact (pow_le_pow_left₀ (by positivity) hkN k).trans
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Nn : (0 : ℝ) ≤ Nn)]) hNβ)
    have hYr : Y / rr = (2 / η) * Y ^ 4 := by
      have hηne : η ≠ 0 := hη.ne'
      rw [hrr]; field_simp
    have hbase1 : 1 ≤ Kb * Y ^ 4 := one_le_mul_of_one_le_of_one_le hKb1 (one_le_pow₀ hY1)
    have hYrr' : Y / rr ≤ Kb * Y ^ 4 := by
      rw [hYr]; exact mul_le_mul_of_nonneg_right hKb (by positivity)
    have hpow : (Y / rr) ^ k ≤ (Kb * Y ^ 4) ^ Nn :=
      (pow_le_pow_left₀ (div_nonneg hYpos.le hrrpos.le) hYrr' k).trans
        (pow_le_pow_right₀ hbase1 hNβ)
    have hA : 0 ≤ Mb * (4 * Y) ^ nC := mul_nonneg hMb (by positivity)
    have hfinal : ‖smallTaylorCoeffParam f ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) β *
        ∏ t, P.shifted j t x ^ β t‖ ≤
        Mb * (4 * Y) ^ nC * ((Nn : ℝ) + 1) ^ Nn * (Kb * Y ^ 4) ^ Nn := by
      rw [norm_mul]
      calc _ ≤ (Mb * (4 * Y) ^ nC * ((Nn : ℝ) + 1) ^ Nn / rr ^ k) * Y ^ k := by
            refine mul_le_mul ?_ hprod (norm_nonneg _)
              (div_nonneg (mul_nonneg hA (by positivity)) (pow_nonneg hrrpos.le _))
            exact hc.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk1 hA) (pow_nonneg hrrpos.le _))
        _ = Mb * (4 * Y) ^ nC * ((Nn : ℝ) + 1) ^ Nn * (Y / rr) ^ k := by
            rw [div_pow]; ring
        _ ≤ Mb * (4 * Y) ^ nC * ((Nn : ℝ) + 1) ^ Nn * (Kb * Y ^ 4) ^ Nn :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hA (by positivity))
    calc _ ≤ Mb * (4 * Y) ^ nC * ((Nn : ℝ) + 1) ^ Nn * (Kb * Y ^ 4) ^ Nn := hfinal
      _ = Mb * 4 ^ nC * ((Nn : ℝ) + 1) ^ Nn * Kb ^ Nn * Y ^ (nC + 4 * Nn) := by ring
      _ ≤ Mb * 4 ^ nC * ((Nn : ℝ) + 1) ^ Nn * Kb ^ Nn *
            (κ₁ ^ (nC + 4 * Nn) * Real.exp (c * s)) :=
          mul_le_mul_of_nonneg_left hYP
            (mul_nonneg (mul_nonneg (mul_nonneg hMb (by positivity)) (by positivity))
              (pow_nonneg hKb0 _))
      _ = Cterm * Real.exp (c * s) := by rw [hCterm]; ring
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hO : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) (hfacts x hx).1
    have hmem : ((P.pointAt j x).1, (g x, complexOrdinaryPart x)) ∈
        {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
          (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧ y.2.1 ∈ Qan} := by
      refine ⟨?_, hQan x hx⟩
      have h0 := hmid_wide _ (hmidv x hx 0 (by simp [hrrpos.le]))
      simpa using h0
    exact analyticAt_paramExtract P hf_an j hj α hO (hg_an x hO) hmem
  · rw [paramExtract]
    refine (norm_sum_le_of_le _ (fun β hβ => hterm x hx β hβ)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)

end Hilbert16.AdditiveA
