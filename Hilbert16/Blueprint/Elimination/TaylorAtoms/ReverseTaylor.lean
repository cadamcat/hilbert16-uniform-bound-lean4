import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems

/-!
# `reverseTaylor`

One declaration of `Hilbert16.Blueprint.Elimination.TaylorAtoms`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- The reverse Taylor polynomial is evaluated at the current input, with
ambient partial derivatives formed before any chart substitution.
Source: `05-elimination.tex:270–282`. -/
def reverseTaylor {n : ℕ} (slot : Fin n) (J : ℕ) (f : Space n → ℝ)
    (x : Space n) : ℝ :=
  ∑ j ∈ Finset.range J, (-x slot) ^ j / (Nat.factorial j : ℝ) *
    ambientJet (List.replicate j slot) f x
