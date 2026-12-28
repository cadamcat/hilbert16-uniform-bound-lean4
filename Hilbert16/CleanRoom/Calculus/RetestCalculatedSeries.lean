import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained signed arrays of calculated polynomial expressions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D)

/-- A polynomial evaluated on the corresponding old and refined operands has the same
formal expression in both signs, with the refined exponents inserted at their actual indices.
Source: `04-calculus.tex:245–313,1121–1133`. -/
theorem joint_series {s : ℕ} (f : PacketPolynomial s) (slots : Fin s → Fin (E.d + 1))
    {Q : PacketCore E.Tag E.F E.n E.b} {Q' : PacketCore D.Tag D.F D.n D.b}
    (old : RootExpression.joint f (fun i => (E.slots (slots i)).core) Q)
    (new : RootExpression.joint f (fun i => (D.slots (p.slot (slots i))).core) Q')
    (retained : ∀ i, p.arrays (slots i)) (sign : Bool) :
    (Q'.tree.array sign).toHahnSeries = p.reindexSeries (Q.tree.array sign).toHahnSeries := by
  rw [old.2.2.2.1, new.2.2.2.1]
  exact p.reindexSeries_polynomial _ _ (fun i => arrays.reindexSeries p (retained i) sign) f

#print axioms joint_series

end Hilbert16.CleanRoom.Retention
