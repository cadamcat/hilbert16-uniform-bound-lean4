import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.SourceRatios.FringeComparisons
import Hilbert16.PackageProofs.SourceRatios.InnerSourceCosines
/-!
# Later cosines and relative rate gaps

Source: 03-separation.tex:718–728.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- An earlier retained phase exceeds a later one by the height times the
rate gap. -/
theorem signedPhase_sub_bounds (geometry : AngularGeometry P) {sign : Bool}
    {j i l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hji : j ≤ i) (hil : i < l) (hvpos : 0 ≤ v) :
    v * (P.rate i u - P.rate l u) * (1 - geometry.error.value u) ≤
        Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j i u v - Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v ∧
      Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j i u v - Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v ≤
        v * (P.rate i u - P.rate l u) * (1 + geometry.error.value u) := by
  have hgap := geometry.angular_gap sign j i l (atHeight sign u v) hji hil hv
  have hstart : (geometry.room sign j).start < u := by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] using hv.1
  have hrate := geometry.real_rate_order sign j i l u hstart hil
  rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_im] at hgap
  cases sign <;>
    simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, Complex.sub_im,
      one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hgap <;>
    simp only [Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    have hle := (abs_le.mp hgap).1 <;> have hge := (abs_le.mp hgap).2 <;>
    constructor <;> nlinarith

/-- Near a right angle a cosine gains linearly: on `[0, π/2)`, shrinking the
angle by the fraction `e ≤ 1` raises its cosine to at least
`(2/π)(cos θ + θ e)`. -/
theorem cos_mul_one_sub_ge {θ e : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) :
    2 / Real.pi * (Real.cos θ + θ * e) ≤ Real.cos (θ * (1 - e)) := by
  have hpi := Real.pi_pos
  have harg0 : 0 ≤ Real.pi / 2 - θ * (1 - e) := by nlinarith
  have harg1 : Real.pi / 2 - θ * (1 - e) ≤ Real.pi / 2 := by nlinarith
  have hsin := Real.mul_le_sin harg0 harg1
  rw [Real.sin_pi_div_two_sub] at hsin
  have hcos : Real.cos θ ≤ Real.pi / 2 - θ := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hcos (div_pos (by norm_num : (0 : ℝ) < 2) hpi).le
  have heq : 2 / Real.pi * (Real.pi / 2 - θ * (1 - e)) =
      2 / Real.pi * (Real.pi / 2 - θ) + 2 / Real.pi * (θ * e) := by ring
  nlinarith

/-- A later cosine is at least a fixed fraction of the earlier cosine plus
the relative rate gap `(Λ_i - Λ_l)/Λ_i`, capped at one. -/
theorem cos_later_ge_min_rate_gap (geometry : AngularGeometry P) {sign : Bool}
    {j i l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hji : j ≤ i) (hil : i < l) (hvpos : 0 ≤ v) (herror : geometry.error.value u ≤ 1 / 2) :
    min 1 (Real.cos (Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j i u v) +
        (P.rate i u - P.rate l u) / P.rate i u) / 6 ≤
      Real.cos (Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v) := by
  have hpi := Real.pi_pos
  have hstart : (geometry.room sign j).start < u := by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] using hv.1
  have hstarti : (geometry.room sign i).start < u := by
    rwa [geometry.common_start] at hstart ⊢
  have hΛi := geometry.rates_positive sign i u hstarti
  have hstartl : (geometry.room sign l).start < u := by
    rwa [geometry.common_start] at hstart ⊢
  have hΛl := geometry.rates_positive sign l u hstartl
  have horder := geometry.real_rate_order sign j i l u hstart hil
  set Θi := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j i u v with hΘi
  set Θl := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v with hΘl
  set d := (P.rate i u - P.rate l u) / P.rate i u with hd
  have hd0 : 0 ≤ d := div_nonneg (by linarith) hΛi.le
  have hd1 : d ≤ 1 := by rw [hd, div_le_one hΛi]; linarith
  have herr1 : geometry.error.value u ≤ 1 := herror.trans (by norm_num)
  have herr0 := geometry.error.nonnegative u
  have hΘl0 : 0 ≤ Θl := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_nonnegative geometry hv (hji.trans hil.le) hvpos herr1
  have hΘi0 : 0 ≤ Θi := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_nonnegative geometry hv hji hvpos herr1
  have hΘipi : Θi < Real.pi / 2 :=
    signedPhase_lt_pi_div_two geometry hv hji (lt_of_le_of_lt herror (by norm_num))
  have hupper := (signedPhase_bounds geometry hv hji hvpos).2
  have hgap := (signedPhase_sub_bounds geometry hv hji hil hvpos).1
  -- the later phase is smaller by a third of the relative gap
  have hshift : Θl ≤ Θi * (1 - d / 3) := by
    have hvΛ : 0 ≤ v * P.rate i u := mul_nonneg hvpos hΛi.le
    have hvgap : 0 ≤ v * (P.rate i u - P.rate l u) := mul_nonneg hvpos (by linarith)
    have h1 : Θi ≤ 3 / 2 * (v * P.rate i u) := by
      have := mul_le_mul_of_nonneg_left (show 1 + geometry.error.value u ≤ 3 / 2 by linarith) hvΛ
      linarith
    have h2 : v * (P.rate i u - P.rate l u) / 2 ≤ Θi - Θl := by
      have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - geometry.error.value u by linarith) hvgap
      linarith
    have h3 : Θi * d / 3 ≤ v * (P.rate i u - P.rate l u) / 2 := by
      have hdv : Θi * d = Θi * (P.rate i u - P.rate l u) / P.rate i u := by rw [hd]; ring
      rw [hdv, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ P.rate i u - P.rate l u)
      nlinarith
    nlinarith
  have hcosi0 : 0 ≤ Real.cos Θi :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hΘipi.le
  have hmono : Real.cos (Θi * (1 - d / 3)) ≤ Real.cos Θl :=
    Real.cos_le_cos_of_nonneg_of_le_pi hΘl0 (by nlinarith) hshift
  have hgain := cos_mul_one_sub_ge hΘi0 hΘipi.le (by linarith : 0 ≤ d / 3) (by linarith)
  have hmin1 : min 1 (Real.cos Θi + d) / 6 ≤ 1 / 6 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hmin2 : min 1 (Real.cos Θi + d) / 6 ≤ (Real.cos Θi + d) / 6 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  by_cases hbig : Real.pi / 4 ≤ Θi
  · -- a phase past a half right angle gains the relative gap
    have hπ12 : Real.pi / 12 ≤ 1 := by linarith [Real.pi_lt_four]
    have h1 : Real.pi / 12 * d ≤ Θi * (d / 3) := by nlinarith
    have h2 : Real.pi / 12 * (Real.cos Θi + d) ≤ Real.cos Θi + Θi * (d / 3) := by nlinarith
    have h3 : 2 / Real.pi * (Real.pi / 12 * (Real.cos Θi + d)) = (Real.cos Θi + d) / 6 := by
      field_simp; ring
    have h4 := mul_le_mul_of_nonneg_left h2 (div_pos (by norm_num : (0 : ℝ) < 2) hpi).le
    linarith
  · -- a small phase keeps its cosine above one half
    have hsmall : Θi < Real.pi / 4 := lt_of_not_ge hbig
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos Θi :=
      Real.cos_le_cos_of_nonneg_of_le_pi hΘi0 (by linarith) hsmall.le
    rw [Real.cos_pi_div_four] at hcos
    have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt 2 / 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith
    have hl : Real.cos Θi ≤ Real.cos Θl :=
      Real.cos_le_cos_of_nonneg_of_le_pi hΘl0 (by linarith) (by nlinarith)
    linarith

end Hilbert16.PackageProofs.SourceRatios
