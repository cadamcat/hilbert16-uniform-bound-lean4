import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageFlow
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.DomainOpen
import Hilbert16.AdditiveA.Pending.SlopePrimitive
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Existence of the continued damped additive passage

The output is the conjugacy formula at the frozen moduli `‖q‖` and `2 ‖Q‖`
with a canonical slope primitive, on the upper determination where its passage
room holds and on the lower one otherwise. By the congruence of the formula it
agrees near every point with the formula at frozen moduli of that point, which
is analytic; it stays in half the state disk; on real arguments it is the real transfer.

Source: `06-additive.tex:129–170,1065–1072`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {S : AdditiveASpec}

/-- The fraction of the common rooms admitted by the continued passage. -/
def passageFraction (D : AdditiveARoomData) : ℝ :=
  min (1 / 2000) (min (16 / (|passageProfileFactor D.slow| + 1))
    (2 / (|D.boundRatio| * |slowPathConstant D.slow| + 1)))

theorem passageFraction_pos (D : AdditiveARoomData) : 0 < passageFraction D := by
  unfold passageFraction
  refine lt_min (by norm_num) (lt_min ?_ ?_) <;> positivity

/-- A canonical analytic slope primitive of one lateral construction. -/
def canonicalPrimitive (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ) :
    AdditiveLateralPoint S → ℂ := by
  classical
  exact if h : L.geometry.threshold < q ∧ 4 * q < R then
    Classical.choose (exists_slope_primitive L upper h.1 h.2) else fun _ => 0

theorem canonicalPrimitive_spec (L : AdditiveALateralLinearization S) (upper : Bool) {q R : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R) :
    AnalyticOnNhd ℂ (canonicalPrimitive L upper q R) (lateralPolygonDomain L upper q R) ∧
      IsSlopePrimitive L upper q R (canonicalPrimitive L upper q R) := by
  classical
  unfold canonicalPrimitive
  rw [dif_pos ⟨hq, hR⟩]
  exact Classical.choose_spec (exists_slope_primitive L upper hq hR)

/-- The moduli `‖q‖` and `2 ‖Q‖` fit a clock pair beyond the lateral threshold. -/
theorem goodModuli_canonical (L : AdditiveALateralLinearization S) {q Q : ℂ}
    (hq : max 1 L.geometry.threshold < ‖q‖) (hQ : 0 < ‖Q‖) :
    GoodModuli L q Q ‖q‖ (2 * ‖Q‖) := by
  have h1 : 1 < ‖q‖ := lt_of_le_of_lt (le_max_left _ _) hq
  exact ⟨hq, by linarith, by linarith, by linarith, by linarith⟩

/-- Fitting frozen moduli keep fitting nearby clock pairs. -/
theorem goodModuli_eventually (L : AdditiveALateralLinearization S)
    {p₀ : ℂ × ℂ × AdditiveABoundedPoint S} {q' R : ℝ} (h : GoodModuli L p₀.1 p₀.2.1 q' R) :
    ∀ᶠ p in 𝓝 p₀, GoodModuli L p.1 p.2.1 q' R := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have c1 : Continuous fun p : ℂ × ℂ × AdditiveABoundedPoint S => ‖p.1‖ :=
    continuous_norm.comp continuous_fst
  have c2 : Continuous fun p : ℂ × ℂ × AdditiveABoundedPoint S => ‖p.2.1‖ :=
    continuous_norm.comp (continuous_fst.comp continuous_snd)
  have e1 : ∀ᶠ p in 𝓝 p₀, 4 * ‖p.1‖ < 5 * q' :=
    ((continuous_const.mul c1).continuousAt).eventually_lt continuousAt_const h1
  have e2 : ∀ᶠ p in 𝓝 p₀, 4 * q' < 5 * ‖p.1‖ :=
    continuousAt_const.eventually_lt ((continuous_const.mul c1).continuousAt) h2
  have e3 : ∀ᶠ p in 𝓝 p₀, 5 * ‖p.2.1‖ < 3 * R :=
    ((continuous_const.mul c2).continuousAt).eventually_lt continuousAt_const h3
  have e4 : ∀ᶠ p in 𝓝 p₀, 2 * R < 5 * ‖p.2.1‖ :=
    continuousAt_const.eventually_lt ((continuous_const.mul c2).continuousAt) h4
  filter_upwards [e1, e2, e3, e4] with p a1 a2 a3 a4
  exact ⟨h0, a1, a2, a3, a4⟩

/-- The continued output: the conjugacy formula at the frozen moduli of the
point, on the upper determination where its passage room holds. -/
def passageOutput (L : AdditiveALateralLinearization S) (θ s ε κ : ℝ)
    (p : ℂ × ℂ × AdditiveABoundedPoint S) : ℂ := by
  classical
  exact if PassageRoom L θ s ε κ true p then
    framedPassage L true ‖p.1‖ (2 * ‖p.2.1‖) (canonicalPrimitive L true ‖p.1‖ (2 * ‖p.2.1‖)) p
  else framedPassage L false ‖p.1‖ (2 * ‖p.2.1‖) (canonicalPrimitive L false ‖p.1‖ (2 * ‖p.2.1‖)) p

/-- On a passage room the output is the conjugacy formula of every fitting
lateral datum. -/
theorem passageOutput_eq (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ}
    (hθ : max 1 L.geometry.threshold < θ) {upper : Bool} {p : ℂ × ℂ × AdditiveABoundedPoint S}
    (h : PassageRoom L θ s ε κ upper p) {q' R : ℝ} (hg : GoodModuli L p.1 p.2.1 q' R)
    {Λ : AdditiveLateralPoint S → ℂ} (hΛ : IsSlopePrimitive L upper q' R Λ) :
    passageOutput L θ s ε κ p = framedPassage L upper q' R Λ p := by
  classical
  have hq : max 1 L.geometry.threshold < ‖p.1‖ :=
    lt_of_lt_of_le hθ ((le_of_lt h.clocks.1).trans (Complex.re_le_norm p.1))
  have hq1 : 1 < ‖p.1‖ := lt_of_le_of_lt (le_max_left _ _) hq
  have hR : 4 * ‖p.1‖ < 2 * ‖p.2.1‖ := by
    have := h.clocks.2.1
    linarith
  have hQ : 0 < ‖p.2.1‖ := by linarith
  have hqL : L.geometry.threshold < ‖p.1‖ := lt_of_le_of_lt (le_max_right _ _) hq
  have hgc := goodModuli_canonical L (Q := p.2.1) hq hQ
  unfold passageOutput
  split_ifs with ht
  · exact framedPassage_congr L ht h hgc hg (canonicalPrimitive_spec L true hqL hR).2 hΛ
  · cases upper
    · exact framedPassage_congr L h h hgc hg (canonicalPrimitive_spec L false hqL hR).2 hΛ
    · exact absurd h ht

/-- A point of a lateral domain with fraction below the passage fraction lies in
its passage room. -/
theorem passageRoom_of_mem {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) {c θ : ℝ}
    (hc : 0 < c) (hcf : c ≤ passageFraction (additiveARoomData S)) (hθ : 1 ≤ θ) {upper : Bool}
    {p : ℂ × ℂ × AdditiveABoundedPoint S}
    (hp : p ∈ additiveALateralDomain S θ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000)
      (2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt)
      (2 * c * P.parameterRadius) upper) :
    PassageRoom L θ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000) upper p := by
  obtain ⟨hclock, ⟨hδ, hχ, hv, hη⟩, him⟩ := hp
  have ht := L.geometry.tilt_positive
  have hc2000 : c ≤ 1 / 2000 := hcf.trans (min_le_left _ _)
  have hmono : 2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤
      2 * c * min P.profileRadius A.formal.fiberRadius :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have htilt : 2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤
      L.geometry.tilt / 1000 := by
    have h1 : 2 * c * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤
        2 * c * L.geometry.tilt :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h2 : 2 * c * L.geometry.tilt ≤ L.geometry.tilt / 1000 := by nlinarith
    linarith
  have hδt : ‖p.2.2.1‖ ≤ L.geometry.tilt / 1000 := (lt_of_lt_of_le hδ htilt).le
  replace hδ := lt_of_lt_of_le hδ hmono
  replace hχ := lt_of_lt_of_le hχ hmono
  replace hv := lt_of_lt_of_le hv hmono
  have hPL : 64 * P.profileRadius < L.profileRadius := by
    have := P.profile_inside; have := A.formal.profileRoom; linarith
  have hPpos := P.profileRadius_positive
  have hLS := L.profileRadius_small
  have hLS1 : L.profileRadius < S.profileRadius := lt_of_lt_of_le hLS (min_le_left _ _)
  have hLS2 : L.profileRadius < 1 / 4 := lt_of_lt_of_le hLS (min_le_right _ _)
  have hFpos := A.formal.fiberRadius_positive
  have hFL := A.formal.fiberRadius_smaller
  have hPar : 64 * P.parameterRadius < L.parameterRadius := by
    have := P.parameter_inside; have := A.formal.parameterRoom; linarith
  have hc8 : c ≤ 1 / 8 := (hcf.trans (min_le_left _ _)).trans (by norm_num)
  have hρP : min P.profileRadius A.formal.fiberRadius ≤ P.profileRadius := min_le_left _ _
  have hρF : min P.profileRadius A.formal.fiberRadius ≤ A.formal.fiberRadius := min_le_right _ _
  have hρpos : 0 < min P.profileRadius A.formal.fiberRadius := lt_min hPpos hFpos
  have hsmall : 2 * c * min P.profileRadius A.formal.fiberRadius ≤
      min P.profileRadius A.formal.fiberRadius / 4 := by nlinarith
  refine
    { one_le := hθ
      slope_nonneg := zero_le_one
      angle_pos := by positivity
      angle_le := le_refl _
      deviation_le := le_refl _
      clocks := hclock
      correction := ?_
      correction_im := him
      correction_tilt := hδt
      amplitudes := ?_
      damping := ?_
      state := ?_
      parameters := ?_ }
  · refine lt_min ?_ ?_ <;> nlinarith
  · have hF0 : 0 ≤ passageProfileFactor S.slow := by
      unfold passageProfileFactor
      exact Finset.sum_nonneg fun j _ => by positivity
    have hc16 : c * passageProfileFactor S.slow ≤ 16 := by
      have h16 : c ≤ 16 / (|passageProfileFactor S.slow| + 1) :=
        hcf.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [abs_of_nonneg hF0] at h16
      rw [le_div_iff₀ (by positivity)] at h16
      nlinarith
    have : ‖p.2.2.2.1‖ * passageProfileFactor S.slow ≤
        2 * c * min P.profileRadius A.formal.fiberRadius * passageProfileFactor S.slow :=
      mul_le_mul_of_nonneg_right hχ.le hF0
    rw [min_eq_left hLS1.le]
    nlinarith
  · have hB := S.field.bound_positive
    have hs := S.stateRadius_positive
    have hpr := S.profileRadius_positive
    set K := 4 * S.field.bound / (S.profileRadius * S.stateRadius) with hK
    have hK0 : 0 ≤ K := by positivity
    have hbr : (additiveARoomData S).boundRatio = S.field.bound / S.stateRadius := rfl
    have hslow : (additiveARoomData S).slow = S.slow := rfl
    have hc2 : c * (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow|) < 2 := by
      have h2 : c ≤ 2 / (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow| + 1) := by
        have := hcf.trans ((min_le_right _ _).trans (min_le_right _ _))
        rwa [hbr, hslow] at this
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    have hχK : ‖p.2.2.2.1‖ * K ≤ 2 * c * S.profileRadius / 64 * K := by
      apply mul_le_mul_of_nonneg_right _ hK0
      nlinarith
    have hKval : 2 * c * S.profileRadius / 64 * K = c * (S.field.bound / S.stateRadius) / 8 := by
      rw [hK]; field_simp; ring
    calc ‖p.2.2.2.1‖ * K * slowPathConstant S.slow
        ≤ ‖p.2.2.2.1‖ * K * |slowPathConstant S.slow| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ 2 * c * S.profileRadius / 64 * K * |slowPathConstant S.slow| :=
          mul_le_mul_of_nonneg_right hχK (abs_nonneg _)
      _ = c * (|S.field.bound / S.stateRadius| * |slowPathConstant S.slow|) / 8 := by
          rw [hKval, abs_of_pos (div_pos hB hs)]; ring
      _ < 1 / 4 := by linarith
  · nlinarith
  · have : 2 * c * P.parameterRadius ≤ P.parameterRadius / 4 := by
      have := P.parameterRadius_positive; nlinarith
    linarith [P.parameterRadius_positive]

theorem norm_complexify_passage {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

/-- The admitted bounds of a real kernel argument. -/
theorem certificate_bounds {a : ℕ} {K : ScalarKernel a} (C : AdditiveACertificate K S)
    {x : Space a} (hx : x ∈ K.domain) :
    C.threshold < (C.layout x).1 ∧ 4 * (C.layout x).1 < (C.layout x).2.1 ∧
      |(C.layout x).2.2.1| < C.amplitude ∧ ‖(C.layout x).2.2.2.1‖ < C.amplitude ∧
      |(C.layout x).2.2.2.2.1| < C.amplitude ∧
      ‖(C.layout x).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := by
  exact (C.admitted x).1 hx

/-- The actual damped additive passage continues holomorphically: for inputs
below any fraction of the common rooms up to a fixed one (depending only on
the room data) and thresholds beyond one fixed by the model there is a complex
passage. Source: `06-additive.tex:129–170,1065–1072`. -/
theorem exists_additiveA_complexPassage : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
      {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (c' : ℝ),
      0 < c' → c' ≤ c (additiveARoomData S) →
      ∃ θ : ℝ, max 1 L.geometry.threshold < θ ∧ Nonempty (AdditiveAComplexPassage P c' θ) := by
  refine ⟨passageFraction, passageFraction_pos, fun {S} {L} {A} P c hc hcf => ?_⟩
  set θ₀ : ℝ := max 1 L.geometry.threshold + 1 with hθ₀
  have hθ₀1 : 1 ≤ θ₀ := by have := le_max_left 1 L.geometry.threshold; linarith
  have hθL : max 1 L.geometry.threshold < θ₀ := by linarith
  have ht := L.geometry.tilt_positive
  have ht8 := L.geometry.tilt_small
  have hε8 : L.geometry.tilt / 64 ≤ 1 / 8 := by linarith
  set ρ := min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt with hρ
  have hPL : 64 * P.profileRadius < L.profileRadius := by
    have := P.profile_inside; have := A.formal.profileRoom; linarith
  have hLS2 : L.profileRadius < 1 / 4 := lt_of_lt_of_le L.profileRadius_small (min_le_right _ _)
  have hρP : ρ ≤ P.profileRadius := (min_le_left _ _).trans (min_le_left _ _)
  have hρpos : 0 < ρ :=
    lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive) L.geometry.tilt_positive
  have hc8 : c ≤ 1 / 8 := (hcf.trans (min_le_left _ _)).trans (by norm_num)
  have hδsmall : 2 * c * ρ < 1 / 64 := by nlinarith
  have hroomOf : ∀ upper p, p ∈ additiveALateralDomain S θ₀ 1 (L.geometry.tilt / 64)
      (L.geometry.tilt / 1000) (2 * c * ρ) (2 * c * P.parameterRadius) upper →
      PassageRoom L θ₀ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000) upper p :=
    fun upper p hp => passageRoom_of_mem P hc hcf hθ₀1 hp
  have hcanon : ∀ upper (p : ℂ × ℂ × AdditiveABoundedPoint S),
      PassageRoom L θ₀ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000) upper p →
      GoodModuli L p.1 p.2.1 ‖p.1‖ (2 * ‖p.2.1‖) ∧
        AnalyticOnNhd ℂ (canonicalPrimitive L upper ‖p.1‖ (2 * ‖p.2.1‖))
          (lateralPolygonDomain L upper ‖p.1‖ (2 * ‖p.2.1‖)) ∧
        IsSlopePrimitive L upper ‖p.1‖ (2 * ‖p.2.1‖)
          (canonicalPrimitive L upper ‖p.1‖ (2 * ‖p.2.1‖)) := by
    intro upper p h
    have hq : max 1 L.geometry.threshold < ‖p.1‖ :=
      lt_of_lt_of_le hθL ((le_of_lt h.clocks.1).trans (Complex.re_le_norm p.1))
    have hq1 : 1 < ‖p.1‖ := lt_of_le_of_lt (le_max_left _ _) hq
    have hR : 4 * ‖p.1‖ < 2 * ‖p.2.1‖ := by have := h.clocks.2.1; linarith
    have hqL : L.geometry.threshold < ‖p.1‖ := lt_of_le_of_lt (le_max_right _ _) hq
    exact ⟨goodModuli_canonical L hq (by linarith), canonicalPrimitive_spec L upper hqL hR⟩
  have hreal : ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), θ₀ + 1 ≤ C.threshold →
      C.amplitude ≤ c * ρ → C.parameterSlack ≤ c * P.parameterRadius → ∀ x ∈ K.domain,
      ∀ upper, additiveARealPoint C x ∈ additiveALateralDomain S θ₀ 1 (L.geometry.tilt / 64)
        (L.geometry.tilt / 1000) (2 * c * ρ) (2 * c * P.parameterRadius) upper := by
    intro a K C hθC ha hpar x hx upper
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := certificate_bounds C hx
    have hq : θ₀ + 1 < (C.layout x).1 := lt_of_le_of_lt hθC h1
    have hqpos : 0 < (C.layout x).1 := by linarith
    have hQpos : 0 < (C.layout x).2.1 := by linarith
    have hcρ : 0 < c * ρ := mul_pos hc hρpos
    have hamp : C.amplitude < 2 * c * ρ := by linarith
    have hlog : Real.log (C.layout x).2.1 < (C.layout x).2.1 - (C.layout x).1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < (C.layout x).2.1 / 2 by positivity)
      rw [Real.log_div hQpos.ne' two_ne_zero] at this
      have hl2 : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
        linarith
      linarith
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · show θ₀ < ((C.layout x).1 : ℂ).re
      rw [Complex.ofReal_re]; linarith
    · show 3 * ‖((C.layout x).1 : ℂ)‖ < ‖((C.layout x).2.1 : ℂ)‖
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hqpos.le,
        Real.norm_of_nonneg hQpos.le]
      linarith
    · show 1 * Real.log ‖((C.layout x).2.1 : ℂ)‖ < (((C.layout x).2.1 : ℂ) - (C.layout x).1).re
      rw [Complex.norm_real, Real.norm_of_nonneg hQpos.le, ← Complex.ofReal_sub,
        Complex.ofReal_re, one_mul]
      exact hlog
    · show -(L.geometry.tilt / 64 * ((C.layout x).1 : ℂ).re) <
        (if upper then ((C.layout x).1 : ℂ).im else -((C.layout x).1 : ℂ).im)
      rw [Complex.ofReal_re, Complex.ofReal_im]
      cases upper <;> simp <;> positivity
    · show -(L.geometry.tilt / 64 * ((C.layout x).2.1 : ℂ).re) <
        (if upper then ((C.layout x).2.1 : ℂ).im else -((C.layout x).2.1 : ℂ).im)
      rw [Complex.ofReal_re, Complex.ofReal_im]
      cases upper <;> simp <;> positivity
    · show ‖((C.layout x).2.2.1 : ℂ)‖ < 2 * c * ρ
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    · show ‖complexify (C.layout x).2.2.2.1‖ < 2 * c * ρ
      rw [norm_complexify_passage]; linarith
    · show ‖((C.layout x).2.2.2.2.1 : ℂ)‖ < 2 * c * ρ
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    · show ‖complexify (C.layout x).2.2.2.2.2 - complexify S.parameterCenter‖ < 2 * c * P.parameterRadius
      have : complexify (C.layout x).2.2.2.2.2 - complexify S.parameterCenter =
          complexify ((C.layout x).2.2.2.2.2 - S.parameterCenter) := by
        funext j; simp [complexify]
      rw [this, norm_complexify_passage]
      have := P.parameterRadius_positive
      nlinarith
    · show |(((C.layout x).2.2.1 : ℂ)).im| < L.geometry.tilt / 1000
      rw [Complex.ofReal_im, abs_zero]; positivity
  refine ⟨θ₀ + 1, by linarith, ⟨
    { threshold := θ₀
      threshold_large := hθL
      threshold_lt := by linarith
      slope := 1
      slope_positive := one_pos
      angle := L.geometry.tilt / 64
      angle_positive := by positivity
      deviation := L.geometry.tilt / 1000
      deviation_positive := by positivity
      output := fun q Q y => passageOutput L θ₀ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000)
        (q, Q, y)
      analytic := ?_
      output_bound := ?_
      endpoint := fun q δ Q => inverseAction (q, δ, Q)
      endpoint_analytic := ?_
      endpoint_action := ?_
      real_domain := ?_
      real_endpoint := ?_
      real_identity := ?_
      lateral := ?_ }⟩⟩
  · have key : ∀ upper (p : ℂ × ℂ × AdditiveABoundedPoint S),
        p ∈ additiveALateralDomain S θ₀ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000)
          (2 * c * ρ) (2 * c * P.parameterRadius) upper →
        AnalyticAt ℂ (passageOutput L θ₀ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000)) p := by
      intro upper p hp
      have hroom := hroomOf upper p hp
      obtain ⟨hg, hΛa, hΛ⟩ := hcanon upper p hroom
      have hev := (isOpen_additiveALateralDomain (S := S) θ₀ 1 (L.geometry.tilt / 64)
        (L.geometry.tilt / 1000) (2 * c * ρ) (2 * c * P.parameterRadius) upper).2.mem_nhds hp
      have heq : passageOutput L θ₀ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000) =ᶠ[𝓝 p]
          framedPassage L upper ‖p.1‖ (2 * ‖p.2.1‖)
            (canonicalPrimitive L upper ‖p.1‖ (2 * ‖p.2.1‖)) := by
        filter_upwards [hev, goodModuli_eventually L hg] with p' h1 h2
        exact passageOutput_eq L hθL (hroomOf upper p' h1) h2 hΛ
      exact (analyticAt_framedPassage L hroom hg hΛa hΛ).congr heq.symm
    intro p hp
    rcases hp with hp | hp
    · exact key true p hp
    · exact key false p hp
  · have key : ∀ upper (p : ℂ × ℂ × AdditiveABoundedPoint S),
        p ∈ additiveALateralDomain S θ₀ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000)
          (2 * c * ρ) (2 * c * P.parameterRadius) upper →
        ‖passageOutput L θ₀ 1 (L.geometry.tilt / 64) (L.geometry.tilt / 1000) p‖ ≤
          S.stateRadius / 2 := by
      intro upper p hp
      have hroom := hroomOf upper p hp
      obtain ⟨hg, -, hΛ⟩ := hcanon upper p hroom
      obtain ⟨V, -, hV1, hV⟩ := passage_curve L hroom hg hΛ
      rw [passageOutput_eq L hθL hroom hg hΛ, ← hV1]
      exact (hV 1 ⟨zero_le_one, le_refl 1⟩).1
    intro p hp
    rcases hp with hp | hp
    · exact key true p hp
    · exact key false p hp
  · intro p hp
    obtain ⟨hclock, hδ, -⟩ := hp
    have hmem : (p.1, p.2.1, p.2.2) ∈ inverseActionRoom := by
      rcases hclock with h | h
      · exact clockRoom_mem_inverseActionRoom hθ₀1 zero_le_one (by positivity) hε8 h
          (lt_trans hδ hδsmall)
      · exact clockRoom_mem_inverseActionRoom hθ₀1 zero_le_one (by positivity) hε8 h
          (lt_trans hδ hδsmall)
    exact inverseAction_spec.1 _ hmem
  · intro q δ Q hqQ hδ _
    have hmem : (q, δ, Q) ∈ inverseActionRoom := by
      rcases hqQ with h | h
      · exact clockRoom_mem_inverseActionRoom hθ₀1 zero_le_one (by positivity) hε8 h
          (lt_trans hδ hδsmall)
      · exact clockRoom_mem_inverseActionRoom hθ₀1 zero_le_one (by positivity) hε8 h
          (lt_trans hδ hδsmall)
    exact (inverseAction_spec.2 _ hmem).1
  · intro a K C hθC ha hpar x hx
    exact ⟨hreal a K C hθC ha hpar x hx true, hreal a K C hθC ha hpar x hx false⟩
  · intro a K C hθC ha hpar x hx
    have hroom := hroomOf true _ (hreal a K C hθC ha hpar x hx true)
    obtain ⟨hg, -, hΛ⟩ := hcanon true _ hroom
    exact (framedPassage_real L C hx hroom hg hΛ).1
  · intro a K C hθC ha hpar x hx
    have hroom := hroomOf true _ (hreal a K C hθC ha hpar x hx true)
    obtain ⟨hg, -, hΛ⟩ := hcanon true _ hroom
    rw [(framedPassage_real L C hx hroom hg hΛ).2]
    exact (passageOutput_eq L hθL hroom hg hΛ).symm
  · intro upper p hp Λ hΛ
    have hroom := hroomOf upper p hp
    exact passageOutput_eq L hθL hroom (hcanon upper p hroom).1 hΛ

end Hilbert16.AdditiveA
