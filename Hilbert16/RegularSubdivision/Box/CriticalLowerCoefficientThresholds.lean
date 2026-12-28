import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.RegularSubdivision.Box.ResonanceMargins
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Positive lower coefficient radii from actual lower-jet thresholds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a n : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}

namespace RegularCriticalBranch

theorem exists_leadingCoefficient_scale_margin_reg (C : RegularCriticalBranch P B n θ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ P.region,
      clockBasePoint P x ∈ C.center.base →
      μ * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
        |C.coefficient (n + 1) (clockBasePoint P x)| := by
  let K := boxJetSumConstant B
  let f : ℝ := (n + 1).factorial
  have hK : 0 < K := boxJetSumConstant_positive B
  have hf : 0 < f := by
    dsimp only [f]
    exact_mod_cast Nat.factorial_pos (n + 1)
  refine ⟨θ / (K * f), div_pos C.margin_positive (mul_pos hK hf), ?_⟩
  intro x hx hq
  have hscale := (scalarBoxScale_comparison P B hx).2
  have hjet := C.jet_margin hq
  simp only [clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last] at hjet
  have hb : θ * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 ≤
      K * |C.jet (n + 1) (clockBasePoint P x)| := by
    calc
      _ ≤ θ * (K * scalarBoxScale P B (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1) :=
        mul_le_mul_of_nonneg_left hscale C.margin_positive.le
      _ = K * (θ * scalarBoxScale P B (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1) := by ring
      _ ≤ _ := by
        simpa only [clockBasePoint_eq] using mul_le_mul_of_nonneg_left hjet hK.le
  rw [coefficient, if_neg (Nat.succ_ne_zero n), abs_div,
    abs_of_pos (show 0 < ((n + 1).factorial : ℝ) from hf)]
  change θ / (K * f) * _ ≤ _ / f
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hK hf) hf]
  nlinarith [mul_le_mul_of_nonneg_right hb hf.le]

/-- All positive lower Taylor coefficients become small relative to the
leading coefficient after uniformly small actual lower jets and center
displacement. The constant coefficient, including center drift, is free.
Source: 09-subdivision.tex:420–431,454–465. -/
theorem positive_balanceRadius_thresholds_reg (C : RegularCriticalBranch P B n θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ x ∈ P.region,
      clockBasePoint P x ∈ C.center.base →
      |C.center.center (clockBasePoint P x) - (P.coordinate x).2| < η →
      (∀ j : Fin (n + 1), j ≠ 0 →
        ‖iteratedDeriv j.val (B.extension (fun k => x (Fin.castAdd 2 k))
          (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
            δ * B.scale (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1) →
      ∀ j : Fin (n + 1), j ≠ 0 → coefficientBalanceRadius
        (C.coefficient (n + 1) (clockBasePoint P x))
        (fun k : Fin (n + 1) => C.coefficient k.val (clockBasePoint P x)) j < ε := by
  classical
  obtain ⟨μ, hμ, hlead⟩ := C.exists_leadingCoefficient_scale_margin_reg
  obtain ⟨ν, hν, hνbound⟩ := finite_positive_floor_reg
    (fun j : Fin (n + 1) => ε ^ (n + 1 - j.val)) (fun _ => pow_pos hε _)
  let K := 1 + ∑ j : Fin (n + 1), boxJetVariationConstant B j.val
  have hsum : 0 ≤ ∑ j : Fin (n + 1), boxJetVariationConstant B j.val :=
    Finset.sum_nonneg (fun j _ => (boxJetVariationConstant_positive B j.val).le)
  have hK : 0 < K := by dsimp only [K]; linarith
  have hKj (j : Fin (n + 1)) : boxJetVariationConstant B j.val ≤ K := by
    have h := Finset.single_le_sum
      (fun k (_ : k ∈ (Finset.univ : Finset (Fin (n + 1)))) =>
        (boxJetVariationConstant_positive B k.val).le) (Finset.mem_univ j)
    dsimp only [K]
    linarith
  let η := μ * ν / (4 * K)
  let δ := μ * ν / 4
  have hη : 0 < η := div_pos (mul_pos hμ hν) (by positivity)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hbudget : δ + K * η < μ * ν := by
    dsimp only [δ, η]
    have heq : K * (μ * ν / (4 * K)) = μ * ν / 4 := by
      field_simp
    rw [heq]
    nlinarith [mul_pos hμ hν]
  refine ⟨η, δ, hη, hδ, ?_⟩
  intro x hx hq hnear hsmall j hj
  let L := B.scale (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1
  have hL : 0 < L := B.scale_positive x hx
  have hcroom : |C.center.center (clockBasePoint P x)| ≤ 3 * B.radius / 2 := by
    linarith [C.center_room _ hq, B.radius_positive]
  have huroom : |(P.coordinate x).2| ≤ 3 * B.radius / 2 := by
    linarith [(B.estimates x hx).1, B.radius_positive]
  have hvar := boxRealJet_variation B hx j.val hcroom huroom
  have hactual := boxRealJet_abs_eq_norm B hx j.val
    (show |(P.coordinate x).2| < 2 * B.radius by linarith [(B.estimates x hx).1, B.radius_positive])
  have htri : |C.jet j.val (clockBasePoint P x)| ≤
      |C.jet j.val (clockBasePoint P x) -
        boxRealJet B j.val (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1 (P.coordinate x).2| +
      |boxRealJet B j.val (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1 (P.coordinate x).2| := by
    simpa only [sub_add_cancel] using abs_add_le
      (C.jet j.val (clockBasePoint P x) -
        boxRealJet B j.val (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1 (P.coordinate x).2)
      (boxRealJet B j.val (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1 (P.coordinate x).2)
  have hjet : C.jet j.val (clockBasePoint P x) =
      boxRealJet B j.val (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1
        (C.center.center (clockBasePoint P x)) := by
    simp only [jet, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last]
  rw [← hjet] at hvar
  have hvariation : boxJetVariationConstant B j.val * L *
      |C.center.center (clockBasePoint P x) - (P.coordinate x).2| < K * L * η :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hKj j) hL.le)
      (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hnear (mul_pos hK hL))
  have hjval : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
  have hcoef : |C.coefficient j.val (clockBasePoint P x)| ≤ |C.jet j.val (clockBasePoint P x)| := by
    rw [coefficient, if_neg hjval, abs_div,
      abs_of_nonneg (show 0 ≤ (j.val.factorial : ℝ) from Nat.cast_nonneg _)]
    exact div_le_self (abs_nonneg _)
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j.val))
  have hcoefficient : |C.coefficient j.val (clockBasePoint P x)| <
      ν * |C.coefficient (n + 1) (clockBasePoint P x)| := by
    have hsmallj := hsmall j hj
    rw [hactual] at htri
    have hbudgetL := mul_lt_mul_of_pos_right hbudget hL
    have hleadν := mul_le_mul_of_nonneg_left (hlead x hx hq) hν.le
    calc
      _ ≤ _ := hcoef
      _ ≤ _ := htri
      _ ≤ _ := add_le_add hvar (le_refl _)
      _ < K * L * η + δ * L := add_lt_add hvariation hsmallj
      _ = (δ + K * η) * L := by ring
      _ < (μ * ν) * L := hbudgetL
      _ = ν * (μ * L) := by ring
      _ ≤ _ := hleadν
  have hratio : |C.coefficient j.val (clockBasePoint P x) /
      C.coefficient (n + 1) (clockBasePoint P x)| < ν := by
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr (C.coefficient_leading_ne_zero hq))]
    exact hcoefficient
  by_contra hnot
  have hpow := pow_le_pow_left₀ hε.le (le_of_not_gt hnot) (n + 1 - j.val)
  rw [coefficientBalanceRadius_pow] at hpow
  exact (not_le_of_gt (hratio.trans_le (hνbound j))) hpow

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_leadingCoefficient_scale_margin_reg
#print axioms RegularCriticalBranch.positive_balanceRadius_thresholds_reg

end Hilbert16.ScalarSubdivision
