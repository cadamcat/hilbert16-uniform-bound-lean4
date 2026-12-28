import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Elimination.FiniteFormulas.ReplayPacketAtom
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems

/-!
# `ReplayBasis`

One declaration of `Hilbert16.Blueprint.Elimination.FiniteFormulas`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Analytic data on an actual comparison region. The region contains each
transverse segment to the center. Generator moderation and logarithmic jets
are estimates on current functions in that region, not on frozen values.
Source: `05-elimination.tex:270–305,454–470,500–517`. -/
structure ReplayBasis (D : ℕ) (r : NumericalWidth) where
  slot : Fin D
  region : ℕ → Set (Space D)
  transverse_stable : ∀ q x, x ∈ region q → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    Function.update x slot (θ * x slot) ∈ region q
  transverseConstant : ℝ
  transverseConstant_positive : 0 < transverseConstant
  thickness : ∀ q x, x ∈ region q → |x slot| ≤ transverseConstant * r.value q
  variableCount : ℕ
  variableSlot : Fin variableCount → Fin D
  variable_bound : ∀ i, ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ᶠ q in atTop,
    ∀ x ∈ region q, |x (variableSlot i)| ≤ C * (r.value q ^ N)⁻¹
  atomCount : ℕ
  atom : Fin atomCount → ReplayPacketAtom D
  atom_room : ∀ i, ∀ᶠ q in atTop, region q ⊆ (atom i).domain q
  atom_jets : ∀ i j, ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop,
    ∀ x ∈ region q, ‖iteratedFDeriv ℝ j ((atom i).value q) x‖ ≤ C
  generatorCount : ℕ
  generator : Fin generatorCount → ℕ → Space D → ℝ
  generatorDomain : Fin generatorCount → ℕ → Set (Space D)
  generatorDomain_open : ∀ i q, IsOpen (generatorDomain i q)
  generator_analytic : ∀ i q, AnalyticOnNhd ℝ (generator i q) (generatorDomain i q)
  generator_room : ∀ i, ∀ᶠ q in atTop, region q ⊆ generatorDomain i q
  generator_positive : ∀ i q x, x ∈ region q → 0 < generator i q x
  generator_moderate : ∀ i, ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ᶠ q in atTop,
    ∀ x ∈ region q,
      r.value q ^ N / C ≤ generator i q x ∧ generator i q x ≤ C * (r.value q ^ N)⁻¹
  generator_log_jets : ∀ i j, ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ᶠ q in atTop,
    ∀ x ∈ region q, ‖iteratedFDeriv ℝ j (fun y => Real.log (generator i q y)) x‖ ≤
      C * (1 + |Real.log (r.value q)|) ^ N
