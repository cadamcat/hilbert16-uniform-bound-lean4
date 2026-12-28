import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CorrectionValue
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactoredUnit
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.NetWidthProduct
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # The correction of a whole numerator

The rescaled difference proves that the ratio of the reverse
polynomial to the current numerator is a unit with coefficient
one. Collect this ratio with the inverse correction of the
width before multiplying by the monomial of the original term.
Source: `05-elimination.tex:264–281,283–317,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Correction

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {G : PacketFormula (E.d + 1) E.n E.m E.k} {α ν : Space E.m} {j : Fin (E.d + 1)}

theorem numerator (calculus : Packages.FormulaPacketClosure source)
    (test : Correction E (some (((PacketFormula.base (n := E.n) (k := E.k) j).mul (.monomial (-ν))).factoredUnit α))) :
    Correction E (some ((PacketFormula.base (n := E.n) (k := E.k) j).mul (.monomial (-ν)))) := by
  refine test.of_value_eq (g := .mul (.base j) (.monomial (-ν))) calculus ⟨trivial, trivial⟩ ?_
  funext x
  exact PacketFormula.eval_factoredUnit _ _ _ _ x

theorem numerator_unit (calculus : Packages.FormulaPacketClosure source)
    (first : Correction E (some (((PacketFormula.base (n := E.n) (k := E.k) j).mul (.monomial (-ν))).factoredUnit α)))
    (second : Correction E (some G)) :
    Correction E (some (PacketFormula.numeratorUnit j G ν)) :=
  (first.numerator calculus).mul calculus second

#print axioms numerator
#print axioms numerator_unit

end Hilbert16.CleanRoom.Correction
