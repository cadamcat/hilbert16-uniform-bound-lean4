import Hilbert16.Blueprint.Elimination.Monomials.AtAnchor
import Hilbert16.Blueprint.Elimination.Monomials.CurrentMonomial
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.Blueprint.Elimination.Monomials.Value
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `MonomialSensitivity`

One declaration of `Hilbert16.Blueprint.Elimination.Monomials`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {m k n : ℕ} {F : FlagSignature m k}

/-- Finite logarithmic jets and monomial ratios on an actual power ball,
with the anchored free inputs kept within their room at the anchor.
Source: `02-flags.tex:563–568`; `05-elimination.tex:120–139,157–173,500–517`. -/
structure MonomialSensitivity (C : CurrentScaleChart F n) (W : CurrentWidth C)
    (exponent : Space m) (order : ℕ) where
  sourceExponent : ℕ
  sourceExponent_positive : 0 < sourceExponent
  radius : ℝ
  radius_positive : 0 < radius
  constant : ℝ
  constant_positive : 0 < constant
  logPower : ℕ
  estimates : ∀ᶠ q in atTop, ∀ x,
    x ∈ Metric.ball (C.point q) (radius * W.atAnchor q ^ sourceExponent) →
    (∀ i ∈ C.anchoredFree, dist (x (Fin.natAdd n i)) (C.point q (Fin.natAdd n i)) < C.freeRoom q) →
    x ∈ C.domain q ∧
    (∀ j, j ≤ order →
      ‖iteratedFDeriv ℝ j (fun y => Real.log (currentMonomial C exponent q y)) x‖ ≤
        constant * (1 + |Real.log (W.atAnchor q)|) ^ logPower) ∧
    (∀ j, j ≤ order →
      ‖iteratedFDeriv ℝ j (fun y => Real.log (W.value q y)) x‖ ≤
        constant * (1 + |Real.log (W.atAnchor q)|) ^ logPower) ∧
    (1 / 2 ≤ currentMonomial C exponent q x / currentMonomial C exponent q (C.point q) ∧
      currentMonomial C exponent q x / currentMonomial C exponent q (C.point q) ≤ 2) ∧
    (1 / 2 ≤ W.value q x / W.atAnchor q ∧ W.value q x / W.atAnchor q ≤ 2)
