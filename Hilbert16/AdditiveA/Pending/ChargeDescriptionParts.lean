import Hilbert16.AdditiveA.ChargeBaseDefs
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The charge description of the continued damped passage from its parts
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveB (AdditiveChargeDescription)
open scoped BigOperators

/- Proof sketch (the damped analogue of `exists_additiveB_slow_charge_description`,
AdditiveB/Pending/ChargeBase.lean:24–135; follow it line by line). Destructure `hslow` (unfold
`AdditiveASlowChargeParts`) into `prefactors, fringe, formal, infinite, boundedPrefactors,
boundedFormal` and the twelve properties; every field of the description except
`fringe_remainder` is one of them verbatim (spread `2`: `2 * R`, `4 * 2 * R`, the remainder read at
`‖q‖ < 2 * R`), and the anchor
stability is the third property. `fringe_remainder upper K`: take `proportion₀` of the truncation
property; for `proportion`, obtain `T_trunc, decay, C_trunc`, and `constant` from `hexp upper K`.
Put `T = T_trunc`, `C_all = max constant C_trunc` (positive). By the triangle inequality through the
truncated charge sum `∑_{n ≤ K} e^{-n(Q-q)} additiveAChargeCoefficient …`:
`‖F - fringeSum‖ ≤ constant ‖P‖^{K+1} + C_trunc ((1 + ‖Q‖)^{C_trunc} ‖P‖^{K+1} + e^{-decay ‖Q‖})`,
and `constant ≤ C_all (1 + ‖Q‖)^{C_all}`, `(1 + ‖Q‖)^{C_trunc} ≤ (1 + ‖Q‖)^{C_all}`
(`Real.rpow_le_rpow_of_exponent_le`, `1 ≤ 1 + ‖Q‖`, `Real.one_le_rpow`), so the sum is at most
`2 C_all ((1 + ‖Q‖)^{C_all} ‖P‖^{K+1} + e^{-decay ‖Q‖})`; take the record constant `2 C_all`.
Source: `06-additive.tex:1065–1089,1173–1208`. -/
private lemma charge_remainder_of_truncation {nq c₁ c₂ C e g : ℝ}
    (hC : 0 < C) (h₁ : c₁ ≤ C) (h₂ : c₂ ≤ C) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hq : 1 ≤ 1 + nq) :
    c₁ * e + c₂ * ((1 + nq) ^ c₂ * e + g) ≤
      (2 * C) * ((1 + nq) ^ (2 * C) * e + g) := by
  have hq' : (0 : ℝ) ≤ 1 + nq := le_trans zero_le_one hq
  have hP₁ : 1 ≤ (1 + nq) ^ C := Real.one_le_rpow hq hC.le
  have hP₂ : (1 + nq) ^ c₂ ≤ (1 + nq) ^ C := Real.rpow_le_rpow_of_exponent_le hq h₂
  have hP₃ : (1 + nq) ^ C ≤ (1 + nq) ^ (2 * C) :=
    Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have heP : e ≤ (1 + nq) ^ C * e := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hP₁ he
  have h₁' : c₁ * e ≤ C * ((1 + nq) ^ C * e) :=
    le_trans (mul_le_mul_of_nonneg_right h₁ he) (mul_le_mul_of_nonneg_left heP hC.le)
  have h₂' : c₂ * (1 + nq) ^ c₂ * e ≤ C * ((1 + nq) ^ C * e) := by
    have hmul : c₂ * (1 + nq) ^ c₂ ≤ C * (1 + nq) ^ C :=
      mul_le_mul h₂ hP₂ (Real.rpow_nonneg hq' _) hC.le
    refine le_trans (mul_le_mul_of_nonneg_right hmul he) (le_of_eq ?_)
    ring
  have h₃' : c₂ * g ≤ C * g := mul_le_mul_of_nonneg_right h₂ hg
  have hmain : c₁ * e + c₂ * ((1 + nq) ^ c₂ * e + g) ≤
      C * ((1 + nq) ^ C * e) + C * ((1 + nq) ^ C * e) + C * g := by
    have hexpand : c₂ * ((1 + nq) ^ c₂ * e + g) =
        c₂ * (1 + nq) ^ c₂ * e + c₂ * g := by ring
    rw [hexpand]
    linarith
  refine le_trans hmain ?_
  have h₄' : (1 + nq) ^ C * e ≤ (1 + nq) ^ (2 * C) * e :=
    mul_le_mul_of_nonneg_right hP₃ he
  have hstep : (2 * C) * ((1 + nq) ^ C * e) ≤ (2 * C) * ((1 + nq) ^ (2 * C) * e) :=
    mul_le_mul_of_nonneg_left h₄' (by linarith)
  have hstep' : C * g ≤ (2 * C) * g := mul_le_mul_of_nonneg_right (by linarith) hg
  calc C * ((1 + nq) ^ C * e) + C * ((1 + nq) ^ C * e) + C * g
      = (2 * C) * ((1 + nq) ^ C * e) + C * g := by ring
    _ ≤ (2 * C) * ((1 + nq) ^ (2 * C) * e) + (2 * C) * g := by linarith
    _ = (2 * C) * ((1 + nq) ^ (2 * C) * e + g) := by ring

/-- The charge description of the continued damped passage from the charge expansion `hexp`
(`additiveA_charge_expansion`, `Pending/ChargeExpansion.lean`) and the slow primitive
decomposition of the charge coefficients `hslow` (`exists_additiveA_slow_primitives_of_charge_coeffs`,
`Pending/ChargeBaseSlow.lean`): a charge description on the wide clock rooms with spread `2` and
radius `2 r` on the charge room of fraction `7/4`, stable under neighbouring finite anchors.
Source: `06-additive.tex:780–781,1065–1089,1173–1208,1279–1434`. -/
theorem additiveA_charge_description_of_parts {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    {P : AdditiveACommonPrimitives A} {c' θ : ℝ} (Φ : AdditiveAComplexPassage P c' θ)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveACertificate K S) {θ₀ s₀ α₀ : ℝ}
    (hexp : ∀ (upper : Bool) (K_budget : ℕ), ∃ constant : ℝ, 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper →
        ∀ w ∈ additiveAChargeRoom C (3 / 4 * Φ.deviation)
            (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
            (7 / 4 * (c' * P.parameterRadius)),
          ‖additiveAChargeBase Φ C q Q w -
              ∑ n ∈ Finset.range (K_budget + 1),
                Complex.exp (-(n : ℂ) * (Q - q)) *
                  additiveAChargeCoefficient L upper n q Q (additiveAComplexBoundedCLM C w)‖ ≤
            constant * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1))
    (hslow : AdditiveASlowChargeParts P c' θ₀ s₀ α₀ (3 / 4 * Φ.deviation) C) :
    ∃ B : AdditiveChargeDescription (additiveASlowDenominator S)
      (2 * additiveAChargeRadius (additiveASlowDenominator S))
      (additiveWideClockRoom θ₀ s₀ α₀) (additiveInnerRoom θ₀ α₀)
      (additiveAChargeRoom C (3 / 4 * Φ.deviation)
        (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
        (7 / 4 * (c' * P.parameterRadius))) 2 128
      (additiveAChargeBase Φ C), B.FringeAnchorStable := by
  classical
  obtain ⟨prefactors, fringe, formal, infinite, boundedPrefactors, boundedFormal,
    hfringe_an, hfringe_gev, hanchor, hfringe_trunc, hformal_an, hformal_bd, hinner_formal,
    hinfinite_an, hinfinite_anchor, hinfinite_formal, hbounded_an, hbounded_trans⟩ := hslow
  refine ⟨{
    prefactors := prefactors
    fringe := fringe
    fringe_analytic := hfringe_an
    fringe_gevrey := hfringe_gev
    fringe_remainder := ?_
    formal := formal
    formal_analytic := hformal_an
    formal_bound := hformal_bd
    inner_formal := hinner_formal
    infinite := infinite
    infinite_analytic := hinfinite_an
    infinite_anchor := hinfinite_anchor
    infinite_formal := hinfinite_formal
    boundedPrefactors := boundedPrefactors
    boundedFormal := boundedFormal
    boundedFormal_analytic := hbounded_an
    bounded_transition := hbounded_trans
  }, hanchor⟩
  intro upper K_budget
  obtain ⟨proportion₀, hprop₀, htrunc⟩ := hfringe_trunc upper K_budget
  refine ⟨proportion₀, hprop₀, ?_⟩
  intro proportion hprop_pos hprop_le
  obtain ⟨T_trunc, decay, C_trunc, hdecay, hC_trunc, htrunc_bd⟩ :=
    htrunc proportion hprop_pos hprop_le
  obtain ⟨C_exp, hC_exp, hexp_bd⟩ := hexp upper K_budget
  let C_all : ℝ := max C_exp C_trunc
  have hC_all : 0 < C_all := lt_of_lt_of_le hC_exp (le_max_left _ _)
  have hC_exp_le : C_exp ≤ C_all := le_max_left _ _
  have hC_trunc_le : C_trunc ≤ C_all := le_max_right _ _
  refine ⟨T_trunc, decay, 2 * C_all, hdecay, by linarith, ?_⟩
  intro q Q hqQ hQ w hw R hR1 hR2 hqR J hJ1 hJ2
  have hpart₁ := hexp_bd q Q hqQ w hw
  have hpart₂ := htrunc_bd q Q hqQ hQ w hw R hR1 hR2 hqR J hJ1 hJ2
  have h1Q : 1 ≤ 1 + ‖Q‖ := by linarith [norm_nonneg Q]
  calc ‖additiveAChargeBase Φ C q Q w -
        chargeFringeSum (additiveASlowDenominator S) (prefactors upper) (fringe upper)
          K_budget J R q Q w‖
      ≤ ‖additiveAChargeBase Φ C q Q w -
          ∑ n ∈ Finset.range (K_budget + 1),
            Complex.exp (-(n : ℂ) * (Q - q)) *
              additiveAChargeCoefficient L upper n q Q (additiveAComplexBoundedCLM C w)‖ +
        ‖(∑ n ∈ Finset.range (K_budget + 1),
            Complex.exp (-(n : ℂ) * (Q - q)) *
              additiveAChargeCoefficient L upper n q Q (additiveAComplexBoundedCLM C w)) -
          chargeFringeSum (additiveASlowDenominator S) (prefactors upper) (fringe upper)
            K_budget J R q Q w‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C_exp * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) +
        C_trunc * ((1 + ‖Q‖) ^ C_trunc *
          ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) + Real.exp (-(decay * ‖Q‖))) :=
        add_le_add hpart₁ hpart₂
    _ ≤ (2 * C_all) * ((1 + ‖Q‖) ^ (2 * C_all) *
          ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) + Real.exp (-(decay * ‖Q‖))) :=
        charge_remainder_of_truncation hC_all hC_exp_le hC_trunc_le
          (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le h1Q

end Hilbert16.AdditiveA
