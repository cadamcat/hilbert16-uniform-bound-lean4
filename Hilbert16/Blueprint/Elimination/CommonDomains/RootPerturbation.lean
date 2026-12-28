import Hilbert16.Blueprint.Elimination.CommonDomains.RootCenter
import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `RootPerturbation`

One declaration of `Hilbert16.Blueprint.Elimination.CommonDomains`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- A selected finite replay formula for one power accuracy. Its derivatives
are compared before restricting to either root. Available constants can depend
on the finite formula; source and tube exponents cannot.
Source: `05-elimination.tex:529–556`. -/
structure RootPerturbation {n p k a e c : ℕ} {b d : ℕ → ℕ} {r : NumericalWidth}
    (C : RootCenter n p k a e c b d r) (T : ℕ) where
  field : ℕ → Space (n + p) → Space p
  domain : ℕ → Set (Space (n + p))
  domain_open : ∀ q, IsOpen (domain q)
  field_analytic : ∀ q, AnalyticOnNhd ℝ (field q) (domain q)
  sourceConstant : ℝ
  sourceConstant_positive : 0 < sourceConstant
  unknownConstant : ℝ
  unknownConstant_positive : 0 < unknownConstant
  constant : ℝ
  constant_positive : 0 < constant
  estimates : ∀ᶠ q in atTop, ∀ z,
    z ∈ rootTube (C.anchor q) (C.root q)
      (min C.sourceConstant sourceConstant * r.value q ^ a)
      (min C.unknownConstant unknownConstant * r.value q ^ e) →
      z ∈ domain q ∧ ∀ j, j ≤ max k 2 + 1 →
        ‖iteratedFDeriv ℝ j (fun y => field q y - C.field q y) z‖ ≤
          constant * r.value q ^ T
