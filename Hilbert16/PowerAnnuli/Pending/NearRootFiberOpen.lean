import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.PowerAnnuli.UnitDefinable
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Fibers of the near-root band are open

In a physical fiber the amplitude is constant and the ratio `kT/U` is
continuous, so the band `|log(kT/U)| < ρ₀` with `k > 0` is open in the fiber.
Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. Fix `p`. The fiber is
`{z | x ∈ P.region} ∩ {z | 0 < N.amplitude p ∧ |log (swapRatio N x)| < ρ₀}`
with `x = Fin.append p (planeCoordinates z)`; the amplitude term is
`N.amplitude p` (`amplitude_append`, UnitCuts.lean), constant in `z`. The
fiber of `P.region` is open (`P.region_fiber_open p`) and the ratio is
continuous on it (`ratio_continuousOn N p`, UnitCuts.lean) and positive
(`swapRatio_pos`), so `fun z => |log (ratio)|` is continuous on it
(`Real.continuousOn_log`/`ContinuousOn.log` with positivity, `.abs`) and
`ContinuousOn.isOpen_inter_preimage` gives openness; intersect with the
constant set (`Set.univ` or `∅`, by cases on `0 < N.amplitude p`). -/
theorem nearRoot_fiber_open (N : AnnulusData P ε) (ρ₀ : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ nearRootSet N ρ₀} := by
  by_cases hA : 0 < N.amplitude p
  · have hcont : ContinuousOn
        (fun z : Plane => |Real.log (swapRatio N (Fin.append p (planeCoordinates z)))|)
        {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} := by
      have hratio := ratio_continuousOn N p
      have hpos : ∀ z ∈ {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region},
          swapRatio N (Fin.append p (planeCoordinates z)) ≠ 0 :=
        fun z hz => (swapRatio_pos N _ hz).ne'
      exact (hratio.log hpos).abs
    have hopen := hcont.isOpen_inter_preimage (P.region_fiber_open p) (isOpen_Iio (a := ρ₀))
    convert hopen using 1
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Iio, nearRootSet, Set.mem_ofPred_eq]
    rw [amplitude_append N.amplitude p z]
    tauto
  · have : {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ nearRootSet N ρ₀} = ∅ := by
      ext z
      simp only [mem_inter_iff, nearRootSet, Set.mem_ofPred_eq, mem_empty_iff_false]
      rw [amplitude_append N.amplitude p z]
      tauto
    rw [this]
    exact isOpen_empty

end Hilbert16.PowerAnnuli
