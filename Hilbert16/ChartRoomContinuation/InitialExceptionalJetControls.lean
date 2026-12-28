import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialExceptionalUpperAnyPower
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
/-! # Exceptional bounds from scalar logarithmic gap estimates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.PackageProofs.RetainedContours

/-- A common logarithmic gap bound with coefficient one on the entering
datum gives common vanishing errors for every fixed retained-buffer power.
Source: `02-flags.tex:793–829` and `03-separation.tex:959–980`. -/
theorem initialExceptional_moduli_of_log_gaps {B C : ℝ} (rateCap : 0 ≤ B)
    (logCap : 0 ≤ C) (p : ℕ) :
    ∃ E : ℕ → VanishingModulus, ∀ {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
      (u : ℝ) (j : Fin m) (positive : 0 < j.val),
      let prev : Fin m := ⟨j.val - 1, by omega⟩
      let f := P.referenceLog j u
      let gap := P.referenceLog prev u - f
      0 ≤ P.rate prev u → 0 ≤ P.rate j u → 1 ≤ f → 0 < gap → Real.exp u ≤ f →
      (P.rate prev u - P.rate j u) / gap ≤ B * P.rate j u →
      P.rate j u ≤ B * f * plog p f →
      Real.log (1 + gap) ≤ P.enteringExceptional j + C * f →
      ∀ n : ℕ, Real.log (2 + P.rate prev u) ≤ P.enteringExceptional j +
        (E n).value u * P.scale j u / (1 + f) ^ n := by
  classical
  choose E bound using fun n => initialExceptional_upper_of_power_exists B C rateCap logCap p n
  refine ⟨E, ?_⟩
  intro m k F P u j positive prev f gap prevNonnegative nextNonnegative one gapPositive expFloor
    relative nextRate logGap n
  have product := (div_le_iff₀ gapPositive).mp relative
  have upper := bound n prevNonnegative nextNonnegative one gapPositive.le expFloor
    product nextRate logGap (le_refl (Real.exp f / (1 + f) ^ n))
  simpa only [FreePath.scale, mul_div_assoc] using upper

/-- The nonnegative entering datum allows the leading coefficient in the
exceptional estimate to increase along with the common jet constant. -/
theorem initialExceptional_widen_datum
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {u : ℝ}
    (j : Fin m) (positive : 0 < j.val) {C rest : ℝ} (one : 1 ≤ C)
    (bound : Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤ P.enteringExceptional j + rest) :
    Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤ C * P.enteringExceptional j + rest :=
  bound.trans (add_le_add
    (le_mul_of_one_le_left (Setup.enteringExceptional_nonneg P j) one) le_rfl)

#print axioms initialExceptional_moduli_of_log_gaps
#print axioms initialExceptional_widen_datum

end Hilbert16.FramePolynomial.ChartRoomAssembly
