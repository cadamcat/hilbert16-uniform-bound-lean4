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
# `PacketLateralCentralFormula`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace PacketPolynomial

end PacketPolynomial

/-- Local formula realization indexed by lateral sign `sign : Bool`, allowing
each central representative to be realized by either lateral branch at the same
retained lift. Source: 04-calculus.tex:141–178,315–354. -/
structure PacketLateralCentralFormula (C D : PacketCore Tag F n b)
    (f : Bool → PacketFormula C) where
  restriction : PacketRestriction C D
  local_formula : ∀ r x, x ∈ D.central.domain r →
    ∃ (sign : Bool) (W : Set (ComplexSpace (n + k)))
      (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ D.central.domain r ∧
      (∀ a ∈ (f sign).atoms, ∃ r' : a.function.Representative,
        a.function.tag r' = D.central.tag r ∧ W ⊆ a.function.domain r' ∧
          Set.EqOn (v a) (a.function.value r') W) ∧
      (∀ y ∈ W, (f sign).RegularAt v y) ∧
      Set.EqOn (D.central.value r) ((f sign).eval v) W
