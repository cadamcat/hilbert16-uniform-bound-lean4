import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
/-! # Entire Gaussian scalar tests with a prescribed width -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/- Reuse exists_fullStrip_expInterpolant_test for the scalar Gaussian 0 to 1
and its global reference, return and slow jets. Its explicit Gaussian function
is analytic on all of C and real-symmetric there, so replace the domain by
univ, start by the prescribed start and width by the given positive width.
The real agreement follows either from expInterpolant_real or from the old
strip witness, since every real point belongs to that strip. -/
open private exists_fullStrip_expInterpolant_test analyticAt_expInterpolant_local
    expInterpolant_star scalar_gauss_value
    from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

/-- A Gaussian scalar has an ordinary test on the whole complex plane. The
finite order and the advertised positive strip width do not change its
complex function or real reference.
Source: 04-calculus.tex:715–754,767–784. -/
theorem entireGaussianScalar_exists (delta center start width : ℝ)
    (hdelta : 0 < delta) (hwidth : 0 < width) (N : ℕ) :
    ∃ scalar : OrdinaryTest 1 (0 : Space 1) N,
      scalar.domain = Set.univ ∧ scalar.start = start ∧ scalar.halfWidth = width ∧
      (∀ (z : ℂ) (j : Fin 1), scalar.value z j =
        Complex.exp (-((delta : ℂ) * (z - (center : ℂ))) ^ 2)) ∧
      (∀ (u : ℝ) (j : Fin 1), scalar.real_reference u j =
        Real.exp (-(delta * (u - center)) ^ 2)) := by
  obtain ⟨O, hOv, _, _, hOd, hOr⟩ :=
    exists_fullStrip_expInterpolant_test (0 : Space 1) (1 : Space 1) hdelta center N start
  refine ⟨
    { domain := Set.univ
      domain_open := isOpen_univ
      value := O.value
      holomorphic := by
        intro z _
        rw [hOv]
        exact analyticAt_expInterpolant_local (0 : Space 1) (1 : Space 1) delta center z
      real_symmetric := by
        intro z _ _
        rw [hOv]
        exact expInterpolant_star (0 : Space 1) (1 : Space 1) delta center z
      start := start
      halfWidth := width
      halfWidth_positive := hwidth
      forward_domain := fun _ _ _ => Set.mem_univ _
      real_reference := O.real_reference
      real_agreement := by
        intro u _
        apply O.real_agreement
        rw [hOd]
        show |(u : ℂ).im| < 1
        rw [Complex.ofReal_im, abs_zero]
        exact one_pos
      return_to_germ := O.return_to_germ
      slow_jets := O.slow_jets },
    rfl, rfl, rfl, ?_, ?_⟩
  · intro z j
    rw [hOv]
    exact scalar_gauss_value delta center z j
  · intro u j
    rw [hOr]
    simp only [Pi.zero_apply, Pi.one_apply, sub_zero, one_mul, zero_add]

end Hilbert16.OrdinaryPacketPackages
