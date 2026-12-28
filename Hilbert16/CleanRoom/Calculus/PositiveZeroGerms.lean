import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common zero germ of a positive packet

The first paired coefficient is the zero coefficient if either side is
nonzero at exponent zero. The first-leaf comparison identifies those two
lateral germs. Source: `03-separation.tex:1128–1166`; `04-calculus.tex:197–205,561–575`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- For a positive scalar, the zero exponent is its first paired exponent if
either of the two zero coefficients is nonzero. -/
theorem zeroGermsAgree_of_positive (D : PacketData C) (positive : C.tree.array.IsPositive) :
    ZeroGermsAgree C := by
  classical
  change (C.tree.array true).coeff (exponentOfCoordinates m 0) =
    (C.tree.array false).coeff (exponentOfCoordinates m 0)
  rw [exponentOfCoordinates_zero]
  by_cases zero : ∀ sign, (C.tree.array sign).coeff 0 = 0
  · rw [zero true, zero false]
  have present : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0 := not_forall.mp zero
  have nonzero : ¬ C.tree.array.IsZero := by
    obtain ⟨sign, h⟩ := present
    exact fun vanishes => h (vanishes sign 0)
  obtain ⟨ν, ⟨sign, hsign⟩, minimal, agree, _⟩ := realLeadingSeparation D nonzero
  have nonnegative : 0 ≤ ν := le_of_not_gt fun hν => hsign (positive sign ν hν)
  have nonpositive : ν ≤ 0 := le_of_not_gt fun hν => by
    obtain ⟨s, hs⟩ := present
    exact hs (minimal s 0 hν)
  rw [le_antisymm nonpositive nonnegative] at agree
  exact agree

#print axioms zeroGermsAgree_of_positive

end Hilbert16.CleanRoom.JointGrowth
