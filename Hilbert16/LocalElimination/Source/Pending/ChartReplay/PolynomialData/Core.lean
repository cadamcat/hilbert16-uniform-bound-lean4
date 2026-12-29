import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.LocalElimination.Recipe.SmallerBase
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.PacketCalculus.FormalExponential
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # The terminal atlas on a smaller base

Changing to a smaller base of the same packet preserves the complex polynomial atlas and the
ordinary domains read by later requests. The output over the smaller base has a smaller real
product room. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313. -/

noncomputable section

namespace Hilbert16.LocalElimination.PolynomialData

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {s : ℕ}

/-- The same operands, with their common flag read on the smaller base. -/
def tupleOnSmallerBase (A : PacketTuple C s) (h : SmallerPacketBase C K) :
    PacketTuple K s :=
  let P := h.restriction.some
  { A with
    backgroundAtlas := fun i => (A.backgroundAtlas i).trans P.backgroundAtlas.symm
    background := fun i => (A.background i).trans P.background.symm
    logarithm := fun i => (A.logarithm i).trans P.logarithm.symm
    lift := fun i => (A.lift i).trans P.lift.symm
    free_domain := fun i => (A.free_domain i).trans h.free_domain.symm }

variable (A : PacketTuple C s) (p : PacketPolynomial s) (h : SmallerPacketBase C K)

@[simp] theorem tupleOnSmallerBase_tree :
    (polyRawFamily (tupleOnSmallerBase A h) p).tree = (polyRawFamily A p).tree := by
  rw [polyRawFamily_tree, polyRawFamily_tree]
  rfl

end Hilbert16.LocalElimination.PolynomialData
