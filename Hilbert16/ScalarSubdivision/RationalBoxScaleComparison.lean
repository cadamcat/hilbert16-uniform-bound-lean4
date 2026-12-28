import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ActualRationalBoxJets
import Hilbert16.ScalarSubdivision.BoxHigherJetBounds
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Comparison of coefficient normalization and actual scalar box scales -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A normalized finite rational jet margin bounds the actual box scale
below by a fixed positive multiple of the coefficient scale.
Source: 09-subdivision.tex:326–340,355–363. -/
theorem ScaledRationalScalarData.boxScale_lower_bound
    (R : ScaledRationalScalarData P M q) (B : UniformBoxForm P)
    {c : ℝ} (hc : 0 < c)
    (hmargin : ∀ x ∈ P.region, c ≤ ∑ k ∈ Finset.range (M + 1),
      |iteratedDeriv k (fun t : ℝ => (R.numerator (clockBasePoint P x)).eval t /
        (R.denominator (clockBasePoint P x)).eval t) (P.coordinate x).2|) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ P.region,
      κ * R.scale (clockBasePoint P x) ≤
        B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
  let K := boxHigherJetConstant B M
  have hK : 0 < K := boxHigherJetConstant_positive B M
  refine ⟨c / K, div_pos hc hK, fun x hx => ?_⟩
  have heq : (∑ k ∈ Finset.range (M + 1),
      ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖) =
      R.scale (clockBasePoint P x) * ∑ k ∈ Finset.range (M + 1),
        |iteratedDeriv k (fun t : ℝ => (R.numerator (clockBasePoint P x)).eval t /
          (R.denominator (clockBasePoint P x)).eval t) (P.coordinate x).2| := by
    simp_rw [R.box_jet_norm_eq B hx]
    rw [Finset.mul_sum]
  have hlow : R.scale (clockBasePoint P x) * c ≤
      K * B.scale (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmargin x hx) (R.scale_positive x hx).le
      _ = _ := heq.symm
      _ ≤ _ := boxHigherJetSum_bound B M hx
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  nlinarith [hlow]

/-- If the box selects order at most one, its lower bound and the scale
comparison give a normalized first-jet margin, independently of the
numerator degree. Source: 09-subdivision.tex:355–401. -/
theorem ScaledRationalScalarData.firstJet_lower_bound_of_order_le_one
    (R : ScaledRationalScalarData P M q) (B : UniformBoxForm P) (horder : B.order ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hmargin : ∀ x ∈ P.region, c ≤ ∑ k ∈ Finset.range (M + 1),
      |iteratedDeriv k (fun t : ℝ => (R.numerator (clockBasePoint P x)).eval t /
        (R.denominator (clockBasePoint P x)).eval t) (P.coordinate x).2|) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ P.region,
      κ ≤ |R.rationalValue x| + |R.rationalStateDerivative x| := by
  obtain ⟨κ, hκ, hscale⟩ := R.boxScale_lower_bound B hc hmargin
  refine ⟨κ, hκ, fun x hx => ?_⟩
  have hsub : (∑ k ∈ Finset.range (B.order + 1),
      ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖) ≤
      ∑ k ∈ Finset.range (1 + 1),
        ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
          (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro k _ _
    exact norm_nonneg _
  have heq : (∑ k ∈ Finset.range (1 + 1),
      ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖) =
      (|R.rationalValue x| + |R.rationalStateDerivative x|) * R.scale (clockBasePoint P x) := by
    simp only [R.box_jet_norm_eq B hx, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedDeriv_zero, iteratedDeriv_one,
      ScaledRationalScalarData.rationalValue, ScaledRationalScalarData.rationalStateDerivative]
    ring
  apply (mul_le_mul_iff_left₀ (R.scale_positive x hx)).mp
  calc
    _ ≤ _ := hscale x hx
    _ ≤ _ := (B.estimates x hx).2.2
    _ ≤ _ := hsub
    _ = _ := heq

#print axioms ScaledRationalScalarData.boxScale_lower_bound
#print axioms ScaledRationalScalarData.firstJet_lower_bound_of_order_le_one

end Hilbert16.ScalarSubdivision
