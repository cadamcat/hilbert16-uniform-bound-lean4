import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.DerivativeBudgets
import Hilbert16.PackageProofs.SourceRatios.LeadingRates
/-!
# Pointwise leading rate and derivative budget

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Pointwise leading-child rate comparison for a dependent node, from a large
leading logarithm and speed and large gaps after the leading child. -/
theorem dependent_leading_rate_point {i : ι} {r child : Fin m} {u δ : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hr : r ∉ Set.range F.freeNode)
    (hpositive : 0 < F.coefficient r child) (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (hδ : 0 < δ) (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (hlog : 1 ≤ (A.test i).path.referenceLog child u)
    (hspeed : 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
      (A.test i).path.rate child u)
    (hgap : ∀ l, child < l → -Real.log δ ≤
      (A.test i).path.referenceLog child u - (A.test i).path.referenceLog l u) :
    F.coefficient r child / 4 *
        ((A.test i).path.scale child u * (A.test i).path.rate child u) ≤
      (A.test i).path.rate r u ∧
    (A.test i).path.rate r u ≤ 2 * F.coefficient r child *
      ((A.test i).path.scale child u * (A.test i).path.rate child u) := by
  classical
  let K : ℝ := 1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|
  have hinv : (F.coefficient r child)⁻¹ ≤ K := by
    have hsingle := Finset.single_le_sum
      (fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) => abs_nonneg ((F.coefficient r l)⁻¹))
      (Finset.mem_univ child)
    have hrow : (∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
        ∑ t : Fin m, ∑ l : Fin m, |(F.coefficient t l)⁻¹| := Finset.single_le_sum
      (fun t (_ : t ∈ (Finset.univ : Finset (Fin m))) =>
        Finset.sum_nonneg (fun l _ => abs_nonneg ((F.coefficient t l)⁻¹))) (Finset.mem_univ r)
    rw [abs_of_pos (inv_pos.mpr hpositive)] at hsingle
    dsimp only [K]
    linarith
  have hcoeffK : 1 ≤ F.coefficient r child * K := by
    have h := mul_le_mul_of_nonneg_left hinv hpositive.le
    rwa [mul_inv_cancel₀ hpositive.ne'] at h
  have hpayRate : 4 * A.commonBound ≤ F.coefficient r child * (A.test i).path.rate child u := by
    have h₁ := mul_le_mul_of_nonneg_left hcoeffK
      (show (0 : ℝ) ≤ 4 * A.commonBound from
        mul_nonneg (by norm_num) A.commonBound_positive.le)
    have h₂ := mul_le_mul_of_nonneg_left hspeed hpositive.le
    nlinarith only [h₁, h₂]
  have hscale : 1 ≤ (A.test i).path.scale child u := by
    exact Real.one_le_exp (zero_le_one.trans hlog)
  let X := (A.test i).path.scale child u * (A.test i).path.rate child u
  have hrate := (A.test i).geometry.rates_positive true child u
    (by rwa [(A.test i).geometry.common_start])
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hpay : A.commonBound ≤ F.coefficient r child / 4 * X := by
    have h := mul_le_mul_of_nonneg_right hscale (mul_nonneg hpositive.le hrate.le)
    dsimp only [X]
    nlinarith only [h, hpayRate]
  have htail := mul_le_mul_of_nonneg_right (hcoeff r child hpositive) hX
  have herror := abs_path_rate_sub_leading_le hu hr hδ hbefore hgap
  change |(A.test i).path.rate r u - F.coefficient r child * X| ≤ _ at herror
  obtain ⟨hlower, hupper⟩ := abs_le.mp herror
  constructor <;> nlinarith only [hlower, hupper, htail, hpay,
    mul_nonneg hpositive.le hX]

/-- Pointwise first-derivative budget for a dependent node. -/
theorem dependent_derivative_budget_point {i : ι} {r : Fin m} {u δ : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hr : r ∉ Set.range F.freeNode)
    (hδ : 0 < δ) (hcoeff : ∀ r child, 0 < F.coefficient r child →
      δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (hlog : ∀ l, 1 ≤ (A.test i).path.referenceLog l u)
    (hspeed : ∀ l, 4 * A.commonBound * (1 + ∑ r : Fin m, ∑ l : Fin m, |(F.coefficient r l)⁻¹|) ≤
      (A.test i).path.rate l u)
    (hgap : ∀ c l : Fin m, c < l → -Real.log δ ≤
      (A.test i).path.referenceLog c u - (A.test i).path.referenceLog l u) :
    (∑ l, |F.coefficient r l| * (A.test i).path.scale l u * (A.test i).path.rate l u) ≤
      6 * (A.test i).path.rate r u := by
  obtain ⟨child, _, hpositive, hbefore⟩ := F.leading r hr
  have htotal := abs_coefficient_scale_rate_sum_le_leading hu hδ hpositive hbefore
    (hcoeff r child hpositive) (hgap child)
  have hlower := (dependent_leading_rate_point hu hr hpositive hbefore hδ hcoeff (hlog child)
    (hspeed child) (hgap child)).1
  nlinarith only [htotal, hlower]


end Hilbert16.PackageProofs.SourceRatios
