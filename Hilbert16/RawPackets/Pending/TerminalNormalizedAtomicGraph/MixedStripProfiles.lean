import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Exact finite mixed fields on rescaled endpoint strips -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

theorem mixedFiniteProfiles_scaled_time (R : MixedRateList) (L W ell s : ℝ) (e : Space R.count) :
    mixedFiniteProfiles R L W (ell*s) e = mixedFiniteProfiles R (ell*L) (ell*W) s e := by
  ext j
  simp only [mixedFiniteProfiles]
  congr 2
  ring

theorem mixedFiniteProfiles_strip_reanchor (R : MixedRateList) (L W ell s : ℝ) (e : Space R.count) :
    mixedFiniteProfiles R L W (1-ell*s) e =
      mixedFiniteProfiles R (ell*L) (ell*W) (1-s) (mixedFiniteProfiles R L W (1-ell) e) := by
  ext j
  simp only [mixedFiniteProfiles, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem MixedChargeNormalization.strip_length {S : MixedSpec} (N : MixedChargeNormalization S)
    (A L : ℝ) (hL : L ≠ 0) : (A/N.clock L)*L = A*(N.scale : ℝ) := by
  have hq : N.clock L ≠ 0 := div_ne_zero hL (Nat.cast_ne_zero.mpr N.scale_positive.ne')
  calc (A/N.clock L)*L = (A/N.clock L)*((N.scale : ℝ)*N.clock L) := by rw [N.scale_mul_clock]
    _ = ((A/N.clock L)*N.clock L)*(N.scale : ℝ) := by ring
    _ = _ := by rw [div_mul_cancel₀ A hq]

/-- Both strip clocks are the old clocks multiplied by the physical strip
length. The first one is exactly A*D, with the same fixed integer D.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem MixedChargeNormalization.strip_profiles {S : MixedSpec} (N : MixedChargeNormalization S)
    (R : MixedRateList) (A L W s : ℝ) (e : Space R.count) (hL : L ≠ 0) :
    mixedProfiles R L W ((A/N.clock L)*s) e =
      mixedFiniteProfiles R (A*(N.scale : ℝ)) ((A/N.clock L)*W) s e ∧
    mixedProfiles R L W (1-(A/N.clock L)*s) e =
      mixedFiniteProfiles R (A*(N.scale : ℝ)) ((A/N.clock L)*W) (1-s)
        (mixedProfiles R L W (1-A/N.clock L) e) := by
  rw [mixedProfiles_eq_finite R _ _ _ _ hL, mixedProfiles_eq_finite R _ _ _ _ hL,
    mixedProfiles_eq_finite R _ _ _ _ hL]
  rw [mixedFiniteProfiles_scaled_time, mixedFiniteProfiles_strip_reanchor, N.strip_length A L hL]
  exact ⟨rfl,rfl⟩

end Hilbert16.RawPackets
