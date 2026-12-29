import Hilbert16.Separation.UncappedFreeTube
import Hilbert16.Separation.FreeGapPaths
import Hilbert16.Separation.CappedGapTaylor
/-!
The original retained free-child exponential controls the capped preceding
free logarithm on wider tubes. The cap's weighted rate is paid by the actual
preceding rate. A common vanishing modulus accounts only for the original
angular comparison and the final absolute proxy correction.
Source: §2, lines 307–320 and 426–447; §3, lines 959–977.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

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

end Hilbert16.Separation
