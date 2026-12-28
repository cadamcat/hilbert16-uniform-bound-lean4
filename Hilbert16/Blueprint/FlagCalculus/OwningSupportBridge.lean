import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Differentiation
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Triangular owning support in recursive exponent coordinates -/

namespace Hilbert16.Blueprint

/-- The displayed exponent coordinates are the additive coordinate maps
used by symbolic differentiation. Source: 04-calculus.tex:356–390. -/
theorem exponentCoordinates_eq_coordinateHom {m : ℕ} (ν : Retest.FlagExponent m)
    (i : Fin m) : exponentCoordinates m ν i = Retest.FlagExponent.coordinateHom i ν := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (ofLex ν).2 i

/-- The owning support condition allows negative later coordinates and
is exactly the triangular rate condition of the symbolic support theorem.
Source: 04-calculus.tex:354–359,381–395. -/
theorem logRateExponent_of_coordinates {m : ℕ} (i : Fin m) (ν : Retest.FlagExponent m)
    (before : ∀ j, j < i → exponentCoordinates m ν j = 0)
    (own : 0 ≤ exponentCoordinates m ν i) : Retest.FlagExponent.LogRateExponent i ν := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact own
    | succ i =>
      refine ⟨before 0 (by change (0 : ℕ) < i.val + 1; omega), ?_⟩
      exact ih i (ofLex ν).2 (fun j hj => before j.succ (Fin.succ_lt_succ_iff.mpr hj)) own

/-- Actual owning-symbol arrays satisfy the proved rate/Euler support
hypothesis without any whole-array positivity assumption. -/
theorem OwningDerivativeSymbol.logRateSupport
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    (S : OwningDerivativeSymbol C i slot) (sign : Bool) :
    ∀ ν ∈ Function.support (S.atlas.tree.array sign).coeff,
      Retest.FlagExponent.LogRateExponent i ν := by
  intro ν hν
  exact logRateExponent_of_coordinates i ν (S.support sign ν hν).1 (S.support sign ν hν).2

#print axioms exponentCoordinates_eq_coordinateHom
#print axioms logRateExponent_of_coordinates
#print axioms OwningDerivativeSymbol.logRateSupport

end Hilbert16.Blueprint
