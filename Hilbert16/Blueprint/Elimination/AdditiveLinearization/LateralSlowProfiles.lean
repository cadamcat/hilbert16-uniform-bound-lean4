import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `lateralSlowProfiles`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLinearization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- All slow profiles, including the independent logarithmic correction,
on the chosen actual logarithm branch. -/
def lateralSlowProfiles (G : AdditiveLateralGeometry) (S : SlowProfileList)
    {p : ℕ} (upper : Bool) (q R : ℝ)
    (x : ℂ × ℂ × ComplexSpace (S.count + 1 + p)) : ComplexSpace (S.count + 1) :=
  fun i => x.2.2 (Fin.castAdd p i) * Complex.exp ((additiveSlowWeight S i : ℂ) *
    (if 0 < additiveSlowWeight S i then G.logarithm upper q R x.2.1 else
      G.logarithm upper q R x.2.1 - G.logarithm upper q R x.1))
