import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassageFlow
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The exact charge series of the conjugacy formula

A slope primitive is the damped action `σ (w + δ q log w)` plus a slow
primitive. Along the passage the action increment is exactly `-(Q - q)`, so the
exponential of the increment of the slope primitive is the transfer charge
`P = exp (-(Q - q))` times the exponential of the increment of the slow
primitive. Expanding the output transformation in its linear coordinate then
writes the conjugacy formula as a convergent series in the charge whose
`m`-th term is the `m`-th fiber coefficient at the output endpoint times the
`m`-th power of the transported linear coordinate.

Source: `06-additive.tex:1065–1078`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- The slow part of a slope primitive: the primitive minus the damped action
`σ (w + δ q log w)` at the correction `δ` and inner clock `q`. -/
def slowPrimitivePart (S : AdditiveASpec) (Λ : AdditiveLateralPoint S → ℂ) (δ q : ℂ)
    (x : AdditiveLateralPoint S) : ℂ :=
  Λ x - (S.sign : ℂ) * (x.2.1 + δ * q * Complex.log x.2.1)

/-- The transported linear coordinate of the passage: the input state
linearized at the input endpoint, times the exponential of the increment of
the slow part of the slope primitive. -/
def passageLinearInput (L : AdditiveALateralLinearization S) (upper : Bool) (q' R : ℝ)
    (Λ : AdditiveLateralPoint S → ℂ) (p : ℂ × ℂ × AdditiveABoundedPoint S) : ℂ :=
  let W := inverseAction (p.1, p.2.2.1, p.2.1)
  Complex.exp (slowPrimitivePart S Λ p.2.2.1 p.1 (passagePoint S p (passageOut S p.1 W)) -
      slowPrimitivePart S Λ p.2.2.1 p.1 (passagePoint S p (passageIn S p.1 W))) *
    L.inverse upper q' R (passagePoint S p (passageIn S p.1 W)) p.2.2.2.2.1

/-- On a point of the passage room with fitting frozen moduli, the conjugacy
formula is the convergent charge series `∑ₘ tₘ(w_out) (P U)^m` with the fiber
coefficients `tₘ` at the output endpoint, the transfer charge
`P = exp (-(Q - q))` and the transported linear coordinate `U`, which is
smaller than the state radius of the lateral construction.
Source: `06-additive.tex:1065–1078`. -/
theorem framedPassage_chargeSeries (L : AdditiveALateralLinearization S) {θ s ε κ : ℝ}
    {upper : Bool} {p : ℂ × ℂ × AdditiveABoundedPoint S} (h : PassageRoom L θ s ε κ upper p)
    {q' R : ℝ} (hgood : GoodModuli L p.1 p.2.1 q' R) {Λ : AdditiveLateralPoint S → ℂ}
    (hΛ : IsSlopePrimitive L upper q' R Λ) :
    ‖Complex.exp (-(p.2.1 - p.1)) * passageLinearInput L upper q' R Λ p‖ < L.stateRadius ∧
      HasSum (fun m => L.coefficient upper q' R
          (passagePoint S p (passageOut S p.1 (inverseAction (p.1, p.2.2.1, p.2.1)))) m *
          (Complex.exp (-(p.2.1 - p.1)) * passageLinearInput L upper q' R Λ p) ^ m)
        (framedPassage L upper q' R Λ p) := by
  set z := p.1 with hz
  set Q := p.2.1 with hQ
  set δ := p.2.2.1 with hδdef
  set W := inverseAction (z, δ, Q) with hW
  have hδ : ‖δ‖ < 1 / 1024 := lt_of_lt_of_le h.correction (min_le_left _ _)
  have hθL : L.geometry.threshold < q' := lt_of_le_of_lt (le_max_right _ _) hgood.1
  have hR : 4 * q' < R := by
    obtain ⟨-, h1, h2, h3, h4⟩ := hgood
    have := h.clocks.2.1
    linarith
  have hq0 : z ≠ 0 := by
    intro h0
    have := h.clocks.1
    rw [← hz, h0, Complex.zero_re] at this
    linarith [h.one_le]
  have hqn : 0 < ‖z‖ := norm_pos_iff.mpr hq0
  have hroom0 : (z, δ, z) ∈ inverseActionRoom := by
    refine ⟨by linarith, by linarith, ?_⟩
    show -(‖z‖ * ‖z‖ / 2) < (z * starRingEnd ℂ z).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    nlinarith
  have hroom1 : (z, δ, Q) ∈ inverseActionRoom :=
    clockRoom_mem_inverseActionRoom h.one_le h.slope_nonneg h.angle_pos
      (h.angle_le.trans (by linarith [L.geometry.tilt_small])) h.clocks (by linarith)
  have hγ0 := passagePath_zero (S := S) hroom0 hroom1
  have hγ1 := passagePath_one (S := S) (Q := Q) hroom0
  -- the logarithm of the outer endpoint relative to the inner clock
  have hgeo1 := passagePath_geometry (S := S) L h.one_le h.slope_nonneg h.angle_pos h.angle_le
    h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood ⟨zero_le_one, le_refl 1⟩
  have hgeo0 := passagePath_geometry (S := S) L h.one_le h.slope_nonneg h.angle_pos h.angle_le
    h.deviation_le h.clocks hδ h.correction_im h.correction_tilt hgood ⟨le_refl 0, zero_le_one⟩
  have hlogW : Complex.log (W / z) = Complex.log W - Complex.log z := by
    by_cases hs : S.sign = -1
    · have := hgeo1.2.2.2.2.2
      rw [hγ1] at this
      simpa [passageOut, hs] using this
    · have := hgeo0.2.2.2.2.2
      rw [hγ0] at this
      simpa [passageIn, hs] using this
  have hact : W + δ * z * Complex.log (W / z) = Q := (inverseAction_spec.2 _ hroom1).1
  -- the increment of the slope primitive
  set a := passageParameters S Q δ p.2.2.2.1 p.2.2.2.2.2 with ha
  have hincr : Λ (passagePoint S p (passageOut S z W)) - Λ (passagePoint S p (passageIn S z W)) =
      -(Q - z) + (slowPrimitivePart S Λ δ z (passagePoint S p (passageOut S z W)) -
        slowPrimitivePart S Λ δ z (passagePoint S p (passageIn S z W))) := by
    unfold slowPrimitivePart passagePoint passageOut passageIn
    rcases S.sign_choice with hs | hs
    · simp only [hs, if_true]
      push_cast
      linear_combination -hact + δ * z * hlogW
    · have hs' : ¬ (1 : ℝ) = -1 := by norm_num
      simp only [hs, hs', if_false]
      push_cast
      linear_combination -hact + δ * z * hlogW
  -- the transported coordinate stays in the state disk
  obtain ⟨hmem0, -⟩ := passage_damping L h hgood hΛ ⟨le_refl 0, zero_le_one⟩
  obtain ⟨hmem1, hexp1⟩ := passage_damping L h hgood hΛ ⟨zero_le_one, le_refl 1⟩
  have hγ0' : passagePath S z δ Q 0 = passageIn S z W := hγ0
  have hγ1' : passagePath S z δ Q 1 = passageOut S z W := hγ1
  rw [hγ0'] at hmem0 hexp1
  rw [hγ1'] at hmem1 hexp1
  have hpar : ∀ x ∈ lateralPolygonDomain L upper q' R,
      x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q' R :=
    fun x hx => ⟨hx.1, Or.inl (Or.inl hx.2.1), hx.2.2⟩
  have hib := L.inverse_room upper q' R _ _ hθL hR (hpar _ hmem0) h.state
  have hU : Complex.exp (-(Q - z)) * passageLinearInput L upper q' R Λ p =
      Complex.exp (Λ (passagePoint S p (passageOut S z W)) -
        Λ (passagePoint S p (passageIn S z W))) *
        L.inverse upper q' R (passagePoint S p (passageIn S z W)) p.2.2.2.2.1 := by
    rw [hincr, Complex.exp_add]
    unfold passageLinearInput
    ring
  have hUb : ‖Complex.exp (-(Q - z)) * passageLinearInput L upper q' R Λ p‖ < L.stateRadius := by
    rw [hU, norm_mul]
    have hL := L.stateRadius_positive
    calc _ ≤ 3 / 2 * ‖L.inverse upper q' R (passagePoint S p (passageIn S z W)) p.2.2.2.2.1‖ :=
          mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
      _ < L.stateRadius := by
          nlinarith [norm_nonneg (L.inverse upper q' R (passagePoint S p (passageIn S z W))
            p.2.2.2.2.1)]
  refine ⟨hUb, ?_⟩
  have hconv := L.converges upper q' R _ _ hθL hR (hpar _ hmem1) hUb
  have hval : framedPassage L upper q' R Λ p = L.transform upper q' R
      (passagePoint S p (passageOut S z W))
      (Complex.exp (-(Q - z)) * passageLinearInput L upper q' R Λ p) := by
    rw [hU]
    rfl
  rw [hval]
  exact hconv

end Hilbert16.AdditiveA
