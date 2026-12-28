import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `PacketCentralFormula`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace PacketPolynomial

end PacketPolynomial

/-- Local formula realization, with all atoms evaluated at the same retained
lift. Extracted factors are explicit expressions in the current logarithms.
Source: 04-calculus.tex:141–178,315–354. -/
structure PacketCentralFormula (C D : PacketCore Tag F n b) (f : PacketFormula C) where
  restriction : PacketRestriction C D
  local_formula : ∀ r x, x ∈ D.central.domain r →
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ D.central.domain r ∧
      (∀ a ∈ f.atoms, ∃ r' : a.function.Representative,
        a.function.tag r' = D.central.tag r ∧ W ⊆ a.function.domain r' ∧
          Set.EqOn (v a) (a.function.value r') W) ∧
      (∀ y ∈ W, f.RegularAt v y) ∧ Set.EqOn (D.central.value r) (f.eval v) W
