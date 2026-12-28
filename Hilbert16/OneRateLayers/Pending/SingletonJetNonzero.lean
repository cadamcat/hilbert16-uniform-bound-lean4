import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # A nonzero differential has a nonzero coordinate jet -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- A real differential on complex independent coordinates is detected by one
of the retained real or imaginary singleton jets.
Source: `04-calculus.tex:95–109`.
Argue by contraposition. The real and imaginary coordinate vectors span the
real vector space: write each coordinate as its real part times `1` plus
its imaginary part times `I`, then sum the coordinate vectors. Real linearity
therefore makes a differential vanishing on every slot equal to zero. -/
theorem exists_singleton_jet_ne_zero_of_fderiv_ne_zero {q : ℕ}
    (f : ComplexSpace q → ℂ) (x : ComplexSpace q)
    (hf : fderiv ℝ f x ≠ 0) :
    ∃ slot : ComplexDerivativeSlot q, complexIndependentJet [slot] f x ≠ 0 := by
  by_contra hslot
  push Not at hslot
  apply hf
  ext v
  have hv : v = ∑ j : Fin q, Pi.single j (v j) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hsplit : (Pi.single j (v j) : ComplexSpace q) =
      (v j).re • (Pi.single j (1 : ℂ) : ComplexSpace q) +
        (v j).im • (Pi.single j Complex.I : ComplexSpace q) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [Complex.real_smul]
    · simp [hij]
  rw [hsplit, map_add, map_smul, map_smul]
  have hre : fderiv ℝ f x (Pi.single j (1 : ℂ)) = 0 := by
    simpa [complexIndependentJet] using hslot (j, false)
  have him : fderiv ℝ f x (Pi.single j Complex.I) = 0 := by
    simpa [complexIndependentJet] using hslot (j, true)
  simp [hre, him]

end Hilbert16.OneRateLayers
