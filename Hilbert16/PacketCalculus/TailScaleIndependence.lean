import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
/-!
# Independence of current tail scales

Triangular flag equations and the actual background independence make
every retained scale independent of discarded free coordinates. The proof
uses only the processed suffix of the flag.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}

namespace CurrentRoom

/-- The current tail scales retain exactly the independent inputs allowed
at this band. Earlier free coordinates can change arbitrarily inside the
same original room. Source: 04-calculus.tex:95–109,315–336. -/
theorem tail_scales_independent (R : CurrentRoom C sign band)
    (x y : ComplexSpace (n + k)) (hx : x ∈ R.domain) (hy : y ∈ R.domain)
    (ordinary : ∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j))
    (free : ∀ l : Fin k, band.val ≤ (F.freeNode l).val →
      x (Fin.natAdd n l) = y (Fin.natAdd n l))
    (i : Fin m) (hi : band ≤ i) :
    Complex.exp ((C.logarithm sign band i).value (R.logarithm i) x) =
      Complex.exp ((C.logarithm sign band i).value (R.logarithm i) y) := by
  classical
  have hbackground (l : Fin m) :
      (C.background sign band l).value (R.background l) x =
        (C.background sign band l).value (R.background l) y :=
    C.background_independent sign band l (R.background l) x y
      (((R.mem_domain x).mp hx).2 l) (((R.mem_domain y).mp hy).2 l) ordinary free
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r → band ≤ i →
      Complex.exp ((C.logarithm sign band i).value (R.logarithm i) x) =
        Complex.exp ((C.logarithm sign band i).value (R.logarithm i) y) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir hbi
      by_cases hfree : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := hfree
        exact ((R.flag_equations x hx).1 l).trans
          ((free l hbi).trans ((R.flag_equations y hy).1 l).symm)
      · apply congrArg Complex.exp
        rw [(R.flag_equations x hx).2 i hfree,
          (R.flag_equations y hy).2 i hfree, triangular_sum, triangular_sum,
          hbackground i]
        congr 1
        apply Finset.sum_congr rfl
        intro l hl
        have hil : i < l := (Finset.mem_filter.mp hl).2
        have hlt : m - l.val < r := by have := l.isLt; omega
        exact congrArg (fun z : ℂ => (F.coefficient i l : ℂ) * z)
          (ih _ hlt l rfl (hbi.trans hil.le))
  exact aux (m - i.val) i rfl hi

/-- A current monomial with zero earlier exponents is independent of all
discarded free coordinates on its actual ambient room.
Source: 04-calculus.tex:95–109,337–354. -/
theorem tail_monomial_independent (R : CurrentRoom C sign band) (γ : Space m)
    (earlier : ∀ i, i < band → γ i = 0)
    (x y : ComplexSpace (n + k)) (hx : x ∈ R.domain) (hy : y ∈ R.domain)
    (ordinary : ∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j))
    (free : ∀ l : Fin k, band.val ≤ (F.freeNode l).val →
      x (Fin.natAdd n l) = y (Fin.natAdd n l)) :
    R.monomialValue γ x = R.monomialValue γ y := by
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : band ≤ i
  · exact congrArg (fun z : ℂ => (γ i : ℂ) * z)
      (R.tail_scales_independent x y hx hy ordinary free i hi)
  · simp only [earlier i (lt_of_not_ge hi), Complex.ofReal_zero, zero_mul]

end CurrentRoom

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.CurrentRoom.tail_scales_independent
#print axioms Hilbert16.PacketCalculus.CurrentRoom.tail_monomial_independent
