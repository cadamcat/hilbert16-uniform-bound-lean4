import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WideRectangleUpgrade.FreeScaleTaylor
import Hilbert16.PackageProofs.WideRectangleUpgrade.UncappedFreeTube
/-!
# Scalar Taylor tools for free continuations

Relative scale errors preserve their quadratic coefficient. Positive
exponential gaps retain their exact derivative, and the common free-tube
modulus contains only the original angular and absolute proxy errors.
Source: 02-flags.tex:299–320,426–447; 03-separation.tex:959–977.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A quadratic error at a small imaginary displacement controls both the
linear size and the absolute size of the relative input perturbation. -/
theorem norm_perturbation_le_of_quadratic_error {w : ℂ} {t K : ℝ}
    (hK : 0 ≤ K) (hsmall : |t| ≤ 1 / (4 * (K + 1)))
    (herr : ‖w - Complex.I * (t : ℂ)‖ ≤ K * t ^ 2) :
    ‖w‖ ≤ 2 * |t| ∧ ‖w‖ ≤ 1 / 2 := by
  have hprod := (le_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp hsmall
  have hquarter : |t| ≤ 1 / 4 := by
    nlinarith only [hprod, mul_nonneg hK (abs_nonneg t)]
  have hKsmall : K * |t| ≤ 1 := by
    nlinarith only [hprod, abs_nonneg t]
  have hpaid : K * t ^ 2 ≤ |t| := by
    calc
      _ = (K * |t|) * |t| := by rw [← sq_abs]; ring
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hKsmall (abs_nonneg t)
      _ = _ := one_mul _
  have htriangle := norm_add_le (w - Complex.I * (t : ℂ)) (Complex.I * (t : ℂ))
  simp only [sub_add_cancel, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_mul] at htriangle
  constructor <;> linarith only [htriangle, herr, hpaid, hquarter]

/-- Dividing an original scale Taylor error by its positive real reference
preserves the quadratic coefficient and removes the scale amplitude. -/
theorem norm_relative_scale_linear_remainder_le {w : ℂ} {s K v L : ℝ}
    (hs : 0 < s)
    (h : ‖w - (s : ℂ) - Complex.I * (v : ℂ) * ((s * L : ℝ) : ℂ)‖ ≤
      K * v ^ 2 * s * L ^ 2) :
    ‖w / (s : ℂ) - 1 - Complex.I * (v : ℂ) * (L : ℂ)‖ ≤ K * v ^ 2 * L ^ 2 := by
  have hsComplex : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have heq : w / (s : ℂ) - 1 - Complex.I * (v : ℂ) * (L : ℂ) =
      (w - (s : ℂ) - Complex.I * (v : ℂ) * ((s * L : ℝ) : ℂ)) / (s : ℂ) := by
    push_cast
    field_simp [hsComplex]
  rw [heq, norm_div, Complex.norm_of_nonneg hs.le]
  apply (div_le_iff₀ hs).mpr
  convert h using 1
  ring

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The capped free tube adds only the common original angular error and
the absolute proxy correction after its explicit inverse-slope cost. -/
noncomputable def cappedFreeTubeError (B : CoupledProxyFamily G) (W : ℝ) : VanishingModulus where
  value u := B.error.value u + (1 + 2 * |W|) * A.geometry_error.value u
  nonnegative u := by
    have hproxy := B.error.nonnegative u
    have hgeometry := A.geometry_error.nonnegative u
    positivity
  tends_zero := by
    simpa only [mul_zero, add_zero] using
      B.error.tends_zero.add (A.geometry_error.tends_zero.const_mul (1 + 2 * |W|))

/-- The uncapped gap through its specified real anchor. -/
noncomputable def exponentialGap (x₀ u₀ u : ℝ) : ℝ := x₀ * Real.exp (u - u₀)

theorem exponentialGap_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (u₀ u : ℝ) :
    0 < exponentialGap x₀ u₀ u := mul_pos hx₀ (Real.exp_pos _)

/-- The exponential gap has derivative equal to itself. -/
theorem hasDerivAt_exponentialGap (x₀ u₀ u : ℝ) :
    HasDerivAt (exponentialGap x₀ u₀) (exponentialGap x₀ u₀ u) u := by
  change HasDerivAt (fun t => x₀ * Real.exp (t - u₀)) (x₀ * Real.exp (u - u₀)) u
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id u).sub_const u₀).exp.const_mul x₀)

/-- Differentiating the actual cap value multiplies it by f'. -/
theorem hasDerivAt_capValue {f : ℝ → ℝ} {u L η : ℝ} (hf : HasDerivAt f L u) :
    HasDerivAt (fun t => η * Real.exp (f t)) (L * (η * Real.exp (f u))) u := by
  convert hf.exp.const_mul η using 1
  ring


end Hilbert16.PackageProofs.WideRectangleUpgrade
