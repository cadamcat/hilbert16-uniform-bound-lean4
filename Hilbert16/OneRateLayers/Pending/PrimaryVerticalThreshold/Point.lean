import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.PrimaryVerticalThreshold.Derivative
import Hilbert16.OneRateLayers.Pending.PrimaryVerticalThreshold.Margin
/-!
# The vertical derivative at one controlled room point

Far along one room, the first positive term of a dependent row dominates the
later terms and the background derivative.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Finset Hilbert16.Blueprint
open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The reference-log gap `L_a - L_b`. -/
def primaryGap {m : ℕ} (a b : Fin m) : RateExpression m :=
  .add (.logarithm a) (.mul (.constant (-1)) (.logarithm b))

theorem primaryGap_eval {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (a b : Fin m) (u : ℝ) :
    (primaryGap a b).eval P u = P.referenceLog a u - P.referenceLog b u := by
  simp [primaryGap, RateExpression.eval]
  ring

/-- Gap comparisons for every node strictly after `σ`. -/
def laterGapList {m : ℕ} (σ : Fin m) (G : ℝ) : List (RateExpression m × ℝ) :=
  ((Finset.univ.filter (fun l : Fin m => σ < l)).sort (· ≤ ·)).map
    fun l => (primaryGap σ l, G)

theorem mem_laterGapList {m : ℕ} {σ l : Fin m} {G : ℝ} (h : σ < l) :
    (primaryGap σ l, G) ∈ laterGapList σ G := by
  refine List.mem_map.mpr ⟨l, ?_, rfl⟩
  rw [Finset.mem_sort]
  simp [h]

/-- Total absolute mass of the coefficients strictly after `σ`. -/
def laterCoefficientMass {m : ℕ} (σ : Fin m) (coeff : Fin m → ℝ) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t => σ < t), |coeff t|

theorem laterCoefficientMass_nonneg {m : ℕ} (σ : Fin m) (coeff : Fin m → ℝ) :
    0 ≤ laterCoefficientMass σ coeff :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- On one room point where the floors hold, the vertical derivative is nonzero. -/
theorem primary_vertical_nonzero (T : ControlledPacketTests F b R ι)
    (hTaylor : 1 ≤ R.taylorOrder) (r σ : Fin m) (hdep : r ∉ Set.range F.freeNode)
    (hpositive : 0 < F.coefficient r σ)
    (hbefore : ∀ l : Fin m, l < σ → F.coefficient r l = 0)
    (i : ι) (sign : Bool) (j : Fin m) (hjσ : j ≤ σ) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hf : (T.test i).workingAnchor - R.backstep ≤ z.re)
    (herr : (T.test i).geometry.error.value z.re ≤ 1 / 4)
    (hSpeed : max T.commonBound 1 ≤ (T.test i).path.rate σ z.re)
    (hLog : primaryLogFloor ((R.taylorOrder + 2 : ℝ) * T.commonBound)
        (F.coefficient r σ) ≤ (T.test i).path.referenceLog σ z.re)
    (hGap : ∀ l : Fin m, σ < l →
      primaryGapFloor (laterCoefficientMass σ (F.coefficient r)) (F.coefficient r σ) ≤
        (T.test i).path.referenceLog σ z.re - (T.test i).path.referenceLog l z.re) :
    fderiv ℝ (((T.test i).geometry.determination sign j).logarithm r) z Complex.I ≠ 0 := by
  let G := (T.test i).geometry
  let P := (T.test i).path
  let D := G.determination sign j
  let err : ℝ := G.error.value z.re
  let c : ℝ := F.coefficient r σ
  let Bnd : ℝ := (R.taylorOrder + 2 : ℝ) * T.commonBound
  let M : ℝ := laterCoefficientMass σ (F.coefficient r)
  let L₀ : ℝ := primaryLogFloor Bnd c
  let Gfloor : ℝ := primaryGapFloor M c
  let refσ : ℝ := P.referenceLog σ z.re
  let Λ : ℝ := P.rate σ z.re
  have hc : 0 < c := hpositive
  have hBnd : 0 < Bnd := by
    have hN : (0 : ℝ) < (R.taylorOrder + 2 : ℝ) := by
      exact_mod_cast (show 0 < R.taylorOrder + 2 by omega)
    exact mul_pos hN T.commonBound_positive
  have hM : 0 ≤ M := laterCoefficientMass_nonneg σ (F.coefficient r)
  have herr0 : 0 ≤ err := G.error.nonnegative z.re
  have hΛpos : 0 < Λ := by
    have hstart : (G.room sign σ).start < z.re := by
      rw [G.common_start sign σ, ← G.common_start sign j]
      exact hz.1
    simpa [Λ] using G.rates_positive sign σ z.re hstart
  have hΛ1 : (1 : ℝ) ≤ Λ := by
    simpa [Λ] using (le_max_right T.commonBound 1).trans hSpeed
  have hLog' : L₀ ≤ refσ := by simpa [L₀, Bnd, c, refσ] using hLog
  have him : |z.im| ≤ 1 := by
    have hband : Λ ≤ P.rate j z.re := by
      rcases eq_or_lt_of_le hjσ with rfl | hlt
      · simp [Λ]
      · exact (G.real_rate_order sign j j σ z.re hz.1 hlt).le
    have hconst : G.constant ≤ P.rate j z.re :=
      (T.geometry_bound i).trans
        (((le_max_left T.commonBound 1).trans hSpeed).trans hband)
    have hposj : 0 < P.rate j z.re := G.rates_positive sign j z.re hz.1
    exact (G.angular_width sign j z hz).trans ((div_le_one hposj).mpr hconst)
  let term : Fin m → ℂ := fun l =>
    (F.coefficient r l : ℂ) * Complex.exp (D.logarithm l z) *
      fderiv ℝ (D.logarithm l) z Complex.I
  have hterm0 : ∀ l : Fin m, l < σ → term l = 0 := by
    intro l hl
    unfold term
    rw [hbefore l hl]
    simp
  have hzD : z ∈ D.domain := G.domain_inside sign j hz
  have hid := dependent_vertical_fderiv D hzD hdep
  have hsplit := sum_leading_and_later term hterm0
  let rest : ℂ := ∑ l ∈ Finset.univ.filter (fun l => σ < l), term l
  let bg : ℂ := fderiv ℝ (fun w => D.background w r) z Complex.I
  have hderiv : fderiv ℝ (D.logarithm r) z Complex.I = term σ + rest + bg := by
    rw [hid, hsplit]
  have hlead_norm : ‖term σ‖ = |c| * Real.exp (D.logarithm σ z).re *
      ‖fderiv ℝ (D.logarithm σ) z Complex.I‖ := by
    simpa [term, c] using norm_coeff_exp_deriv c (D.logarithm σ z)
      (fderiv ℝ (D.logarithm σ) z Complex.I)
  have hre_ge : Real.exp (refσ - err) ≤ Real.exp (D.logarithm σ z).re := by
    have h := (exp_norm_between G hjσ hz).1
    simpa [refσ, err, Complex.norm_exp] using h
  have hδ_ge : (1 - err) * Λ ≤ ‖fderiv ℝ (D.logarithm σ) z Complex.I‖ := by
    simpa [err, Λ] using norm_vertical_log_ge G hjσ hz
  have habs : |c| = c := abs_of_pos hc
  let leadLower : ℝ := c * Real.exp (refσ - err) * (1 - err) * Λ
  have hlower : leadLower ≤ ‖term σ‖ := by
    calc leadLower
        = |c| * Real.exp (refσ - err) * ((1 - err) * Λ) := by rw [habs]; ring
      _ ≤ |c| * Real.exp (D.logarithm σ z).re *
            ‖fderiv ℝ (D.logarithm σ) z Complex.I‖ := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hre_ge (abs_nonneg _)
          · exact hδ_ge
          · exact mul_nonneg (by linarith) hΛpos.le
          · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      _ = ‖term σ‖ := hlead_norm.symm
  have hfloor : 2 * Real.exp 1 * Bnd ≤ ‖term σ‖ := by
    have hId := primary_floor_identity Bnd c L₀ hBnd hc rfl
    have hthree : (3 / 4 : ℝ) ≤ (1 - err) * Λ := by
      have h1e : (3 / 4 : ℝ) ≤ 1 - err := by linarith
      calc (3 / 4 : ℝ)
          = (3 / 4) * 1 := by ring
        _ ≤ (1 - err) * Λ := mul_le_mul h1e hΛ1 (by norm_num) (by linarith)
    have hbase : c * Real.exp (L₀ - 1 / 4) * (3 / 4) ≤ leadLower := by
      have hexp : Real.exp (L₀ - 1 / 4) ≤ Real.exp (refσ - err) :=
        Real.exp_le_exp.mpr (by linarith)
      calc c * Real.exp (L₀ - 1 / 4) * (3 / 4)
          ≤ c * Real.exp (refσ - err) * (3 / 4) := by
            gcongr
        _ ≤ c * Real.exp (refσ - err) * ((1 - err) * Λ) := by
            gcongr
        _ = leadLower := by ring
    linarith
  have hterm_le : ∀ l ∈ Finset.univ.filter (fun l => σ < l),
      ‖term l‖ ≤ |F.coefficient r l| * Real.exp (refσ - Gfloor + err) *
        (1 + 2 * err) * Λ := by
    intro l hl
    have hlt : σ < l := by simpa using hl
    have hjl : j ≤ l := hjσ.trans hlt.le
    have hδ := norm_vertical_log_le G hjl hz
    have hexp := (exp_norm_between G hjl hz).2
    have hrate : P.rate l z.re ≤ Λ := (G.real_rate_order sign j σ l z.re hz.1 hlt).le
    have hrate0 : 0 ≤ P.rate l z.re := by
      have hstartl : (G.room sign l).start < z.re := by
        rw [G.common_start sign l, ← G.common_start sign j]
        exact hz.1
      exact (G.rates_positive sign l z.re hstartl).le
    have href : P.referenceLog l z.re + err ≤ refσ - Gfloor + err := by
      have hgap := hGap l hlt
      have : Gfloor ≤ refσ - P.referenceLog l z.re := by
        simpa [Gfloor, M, c, refσ] using hgap
      linarith
    have hnorm : ‖term l‖ = |F.coefficient r l| * Real.exp (D.logarithm l z).re *
        ‖fderiv ℝ (D.logarithm l) z Complex.I‖ := by
      simpa [term] using norm_coeff_exp_deriv (F.coefficient r l) (D.logarithm l z)
        (fderiv ℝ (D.logarithm l) z Complex.I)
    calc ‖term l‖
        = |F.coefficient r l| * Real.exp (D.logarithm l z).re *
            ‖fderiv ℝ (D.logarithm l) z Complex.I‖ := hnorm
      _ ≤ |F.coefficient r l| * Real.exp (P.referenceLog l z.re + err) *
            ((1 + 2 * err) * P.rate l z.re) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (by simpa [err, Complex.norm_exp] using hexp)
              (abs_nonneg _)
          · simpa [err] using hδ
          · positivity
          · positivity
      _ ≤ |F.coefficient r l| * Real.exp (refσ - Gfloor + err) * ((1 + 2 * err) * Λ) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr href) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_left hrate (by linarith)
          · exact mul_nonneg (by linarith) hrate0
          · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      _ = |F.coefficient r l| * Real.exp (refσ - Gfloor + err) * (1 + 2 * err) * Λ := by ring
  let K : ℝ := Real.exp (refσ - Gfloor + err) * (1 + 2 * err) * Λ
  have hrest : ‖rest‖ ≤ M * K := by
    have h1 : ‖rest‖ ≤ ∑ l ∈ Finset.univ.filter (fun l => σ < l), ‖term l‖ := by
      simpa [rest] using norm_sum_le (Finset.univ.filter (fun l => σ < l)) term
    have h2 : ∑ l ∈ Finset.univ.filter (fun l => σ < l), ‖term l‖ ≤
        ∑ l ∈ Finset.univ.filter (fun l => σ < l), |F.coefficient r l| * K := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hle := hterm_le l hl
      calc ‖term l‖
          ≤ |F.coefficient r l| * Real.exp (refσ - Gfloor + err) * (1 + 2 * err) * Λ := hle
        _ = |F.coefficient r l| * K := by simp [K]; ring
    have h3 : ∑ l ∈ Finset.univ.filter (fun l => σ < l), |F.coefficient r l| * K =
        M * K := by
      rw [← Finset.sum_mul]
      simp [M, laterCoefficientMass]
    linarith
  have hK : M * K = M * Real.exp (refσ - Gfloor + err) * (1 + 2 * err) * Λ := by
    simp [K]
    ring
  have hrest_lead : ‖rest‖ ≤ (Real.exp (-1) / 2) * leadLower := by
    have hscaled := later_scaled_le c M refσ Gfloor err Λ leadLower hc hM herr0 herr hΛpos rfl rfl
    linarith
  have hbg : ‖bg‖ ≤ Bnd := by
    simpa [bg, D] using background_vertical_norm_le T hTaylor i sign j r hz hf him
  have hrest_norm : ‖rest‖ ≤ (Real.exp (-1) / 2) * ‖term σ‖ := by
    exact hrest_lead.trans (mul_le_mul_of_nonneg_left hlower (by positivity))
  have hcoef : 0 < 1 - Real.exp (-1) / 2 := by
    have : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hmargin := primary_margin_pos Bnd hBnd
  have hdiff : 0 < ‖term σ‖ - ‖rest‖ - ‖bg‖ := by
    have hmul := mul_le_mul_of_nonneg_right hfloor hcoef.le
    have hsub := sub_le_sub_right hmul Bnd
    have hclear : ‖term σ‖ * (1 - Real.exp (-1) / 2) - Bnd ≤ ‖term σ‖ - ‖rest‖ - ‖bg‖ := by
      linarith
    exact lt_of_lt_of_le hmargin (hsub.trans hclear)
  have htri : ‖term σ‖ - ‖rest‖ - ‖bg‖ ≤ ‖term σ + rest + bg‖ := by
    have hcancel : (term σ + rest + bg) + -(rest + bg) = term σ := by ring
    have hupper : ‖term σ‖ ≤ ‖term σ + rest + bg‖ + ‖rest‖ + ‖bg‖ := by
      calc ‖term σ‖
          = ‖(term σ + rest + bg) + -(rest + bg)‖ := by rw [hcancel]
        _ ≤ ‖term σ + rest + bg‖ + ‖-(rest + bg)‖ := norm_add_le _ _
        _ = ‖term σ + rest + bg‖ + ‖rest + bg‖ := by rw [norm_neg]
        _ ≤ ‖term σ + rest + bg‖ + (‖rest‖ + ‖bg‖) := by
            gcongr
            exact norm_add_le _ _
        _ = ‖term σ + rest + bg‖ + ‖rest‖ + ‖bg‖ := by ring
    linarith
  rw [hderiv]
  exact norm_pos_iff.mp (lt_of_lt_of_le hdiff htri)

end Hilbert16.OneRateLayers
