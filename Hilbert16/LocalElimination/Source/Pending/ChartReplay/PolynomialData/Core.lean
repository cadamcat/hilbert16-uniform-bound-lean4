import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundOrdinary
import Hilbert16.LocalElimination.Recipe.SmallerBase
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The terminal atlas on a smaller base

Changing to a smaller base of the same packet preserves the complex polynomial atlas and the
ordinary domains read by later requests. The output over the smaller base has a smaller real
product room. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,245–313. -/

set_option autoImplicit false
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

theorem smallerBase_firstBand : K.firstBand = C.firstBand :=
  Fin.ext (K.firstBand_zero.trans C.firstBand_zero.symm)

variable (A : PacketTuple C s) (p : PacketPolynomial s) (h : SmallerPacketBase C K)

@[simp] theorem tupleOnSmallerBase_tree :
    (polyRawFamily (tupleOnSmallerBase A h) p).tree = (polyRawFamily A p).tree := by
  rw [polyRawFamily_tree, polyRawFamily_tree]
  rfl

theorem tupleOnSmallerBase_fiber (q : PacketPolynomial s) (sign : Bool)
    (d : Fin (m + 1)) (α : Space d.val) :
    rawProductFiberFinset (polyRawFamily (tupleOnSmallerBase A h) p)
      (polyRawFamily (tupleOnSmallerBase A h) q) sign d α =
    rawProductFiberFinset (polyRawFamily A p) (polyRawFamily A q) sign d α := by
  ext x
  simp only [rawProductFiberFinset, Set.Finite.mem_toFinset, tupleOnSmallerBase_tree]

theorem tupleOnSmallerBase_sources (sign : Bool) :
    ∀ (d : Fin (m + 1)) (α : Space d.val),
      polyRawSourcePrefixes (tupleOnSmallerBase A h) sign p d α =
        polyRawSourcePrefixes A sign p d α := by
  induction p with
  | constant _ => intro d α; rfl
  | input _ => intro d α; rfl
  | add f g hf hg =>
    intro d α
    simp only [polyRawSourcePrefixes, hf, hg]
  | mul f g hf hg =>
    intro d α
    simp only [polyRawSourcePrefixes, tupleOnSmallerBase_fiber, hf, hg]

theorem tupleOnSmallerBase_sourceTransitions (sign : Bool) :
    ∀ (j : Fin m) (α : Space j.val) (B : ℝ),
      polyTransitionSources (tupleOnSmallerBase A h) sign p j α B =
        polyTransitionSources A sign p j α B := by
  induction p with
  | constant _ => intro j α B; rfl
  | input _ => intro j α B; rfl
  | add f g hf hg =>
    intro j α B
    simp only [polyTransitionSources, hf, hg]
  | mul f g hf hg =>
    intro j α B
    simp only [polyTransitionSources, tupleOnSmallerBase_fiber, tupleOnSmallerBase_tree, hf, hg]

theorem tupleOnSmallerBase_coefficientDomain (sign : Bool) :
    ∀ ν, (polyTerminalCoefficient (tupleOnSmallerBase A h) p sign ν).domain =
      (polyTerminalCoefficient A p sign ν).domain := by
  induction p with
  | constant _ => intro ν; rfl
  | input _ => intro ν; rfl
  | add f g hf hg =>
    intro ν
    simp only [polyTerminalCoefficient, ordinaryCoefficientAdd, hf, hg]
  | mul f g hf hg =>
    intro ν
    simp only [polyTerminalCoefficient, ordinaryCoefficientRewrite, ordinaryCoefficientSum,
      ordinaryCoefficientMul, hf, hg]
    unfold RawProductIndex
    rw [tupleOnSmallerBase_fiber]

theorem tupleOnSmallerBase_coefficientValue (sign : Bool) :
    ∀ ν, (polyTerminalCoefficient (tupleOnSmallerBase A h) p sign ν).value =
      (polyTerminalCoefficient A p sign ν).value := by
  induction p with
  | constant _ => intro ν; rfl
  | input _ => intro ν; rfl
  | add f g hf hg =>
    intro ν
    simp only [polyTerminalCoefficient, ordinaryCoefficientAdd, hf, hg]
  | mul f g hf hg =>
    intro ν
    simp only [polyTerminalCoefficient, ordinaryCoefficientRewrite, ordinaryCoefficientSum,
      ordinaryCoefficientMul, hf, hg]
    unfold RawProductIndex
    rw [tupleOnSmallerBase_fiber]

theorem tupleOnSmallerBase_realSubset :
    (polyOrdinaryTerminalCore (tupleOnSmallerBase A h) p).realDomain ⊆
      (polyOrdinaryTerminalCore A p).realDomain := by
  intro x hx
  exact ⟨h.restriction.some.real_subset hx.1, hx.2⟩

end Hilbert16.LocalElimination.PolynomialData
