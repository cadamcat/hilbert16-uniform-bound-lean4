import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Pending.AdditiveAExplicitFamily
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.BoxKernels.SimpleNonzero.Form
/-!
# Room data of the additive models of a box with nonzero time exponent

The additive model of a root branch has the slow profiles `Y_j` with
exponents `r_j / λ` and the ratio `γ / w` with exponent `-1`, the ordinary
block of the factor as parameters, a sign `σ = ±1`, and field bound over state
radius equal to `M / R` for the remainder bound `M` and the room `R` of the
form. Its explicit library room depends only on these data.
Source: 10-terminal.tex:281–330; 06-additive.tex:11–15.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- Pure-time profiles have nonzero clock powers. -/
theorem box_profile_clockPower_ne (N : TerminalBoxForm P ε) (j : Fin N.profiles.count) :
    N.profiles.clockPower j ≠ 0 := by
  rcases N.profiles.nonconstant j with h | h
  · exact h
  · exact absurd (N.pure_time j) h

/-- The slow profiles of the additive model: `Y_j` with exponent `r_j / λ`
and `γ / w` with exponent `-1`. -/
def nonzeroSlow (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0) : SlowProfileList where
  count := N.profiles.count + 1
  exponent := Fin.snoc (fun j => N.profiles.clockPower j / N.clockPower) (-1)
  nonzero := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp only [Fin.snoc_castSucc]
      exact div_ne_zero (box_profile_clockPower_ne N i) hlam

/-- The room data of the additive model of a branch with sign `σ` and
bound ratio `ρ`. -/
def nonzeroRoomData (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0) (σ ρ : ℝ) :
    Elimination.AdditiveARoomData :=
  ⟨nonzeroSlow N hlam, N.factor.ordinaryCount, σ, ρ⟩

/-- The damped additive library family with explicit rooms `κ`: every
damped additive model has a library whose amplitude and parameter bounds are
the fractions `κ` of its boxes. -/
def AdditiveExplicitLibrary (κ : Elimination.AdditiveARoomData → ℝ) : Prop :=
  ∀ S : AdditiveASpec, ∃ (L : Elimination.AdditiveALateralLinearization S)
    (A' : Elimination.AdditiveASlowCoefficientLibrary L)
    (P' : Elimination.AdditiveACommonPrimitives A') (B : Elimination.AdditiveALibrarySize P'),
    κ (Elimination.additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius ≤
      B.amplitude ∧
    κ (Elimination.additiveARoomData S) * S.parameterRadius ≤ B.parameterRadius ∧
    ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), B.Compatible C →
      Nonempty (RetestablePrimitiveLibrary (.additiveA S C))

/-- The explicit additive library family exists. -/
theorem exists_additive_explicit_library :
    ∃ κ : Elimination.AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ AdditiveExplicitLibrary κ :=
  Elimination.additive_a_library_family_explicit

end Hilbert16.BoxKernels
