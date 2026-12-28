import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialExceptionalUpperSpeed
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.UniformBounds
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
/-! # The real exceptional-rate bound for a sixth-power buffer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
  Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

/-- Choose an extra exceptional modulus from common numerical controls.
Only an uncapped predecessor needs the sharp logarithmic gap input.
Source `02-flags.tex:793–829` and `03-separation.tex:959–980`. -/
theorem initialExceptional_real_control_exists (B C : ℝ) (cap : 0 ≤ B) (gapCap : 0 ≤ C) (p : ℕ) :
    ∃ E : VanishingModulus, ∀ {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
      {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
      (H : PathEstimates P D N width start) (bound : H.constant ≤ B) (power : H.polylogPower ≤ p)
      (j : Fin m) (h : 0 < j.val) {u c : ℝ} (late : start < u) (constant : 1 ≤ c)
      (ω : VanishingModulus),
      Real.exp u ≤ P.referenceLog j u →
      (H.exceptional_error 6).value u + E.value u ≤ ω.value u →
      let i : Fin m := ⟨j.val - 1, by omega⟩
      0 < P.referenceLog i u - P.referenceLog j u →
      (P.uncappedAnchor i ≠ none → Real.log (1 + (P.referenceLog i u - P.referenceLog j u)) ≤
        P.enteringExceptional j + C * P.referenceLog j u) →
      Real.log (2 + P.rate i u) ≤ c * P.enteringExceptional j +
        ω.value u * (P.scale j u / (1 + P.referenceLog j u) ^ 6) := by
  obtain ⟨uncapped, sharp⟩ := initialExceptional_upper_exists B C cap gapCap p
  obtain ⟨L, LOne, polynomial⟩ := exists_poly_exp_half 7
  let capped := expModulus (B * L) (mul_nonneg cap (zero_le_one.trans LOne))
    Real.exp Real.tendsto_exp_atTop
  let E : VanishingModulus :=
    { value := fun u => uncapped.value u + capped.value u
      nonnegative := fun u => add_nonneg (uncapped.nonnegative u) (capped.nonnegative u)
      tends_zero := by simpa using uncapped.tends_zero.add capped.tends_zero }
  refine ⟨E, ?_⟩
  intro m k F P D N width start H bound power j h u c late constant ω floor error i positiveGap logGap
  let f := P.referenceLog j u
  let buffer := Real.exp f / (1 + f) ^ 6
  have fOne : 1 ≤ f := (H.positive j u late).1.le
  have bufferNonnegative : 0 ≤ buffer := by dsimp only [buffer]; positivity
  have demand : 0 ≤ P.enteringExceptional j := Setup.enteringExceptional_nonneg P j
  have demandBound := le_mul_of_one_le_left demand constant
  by_cases noDatum : P.uncappedAnchor i = none
  · have entering : P.enteringExceptional j = 1 := by
      simp only [FreePath.enteringExceptional, dite_eq_left h]
      change P.exceptional i = 1
      simp [FreePath.exceptional, noDatum]
    have coarse := H.exceptional j h 6 u late
    rw [entering, mul_one, mul_div_assoc] at coarse
    change Real.log (2 + P.rate i u) ≤ H.constant + (H.exceptional_error 6).value u * buffer at coarse
    have loss : H.constant ≤ capped.value u * buffer :=
      (bound.trans (le_mul_of_one_le_right cap fOne)).trans (by
        simpa only [capped, expModulus, buffer, mul_div_assoc] using
          (exc_err (p := 6) cap polynomial (zero_le_one.trans fOne) floor))
    have cappedError : capped.value u + (H.exceptional_error 6).value u ≤ ω.value u := by
      change (H.exceptional_error 6).value u + (uncapped.value u + capped.value u) ≤ ω.value u at error
      linarith only [error, uncapped.nonnegative u]
    calc
      _ ≤ H.constant + (H.exceptional_error 6).value u * buffer := coarse
      _ ≤ (capped.value u + (H.exceptional_error 6).value u) * buffer := by
        rw [add_mul]
        exact add_le_add loss le_rfl
      _ ≤ ω.value u * buffer := mul_le_mul_of_nonneg_right cappedError bufferNonnegative
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans constant) demand)
  · have adjacent : i.val + 1 < m := by dsimp only [i]; omega
    have next : (⟨i.val + 1, adjacent⟩ : Fin m) = j := by
      apply Fin.ext
      dsimp only [i]
      omega
    have gapSpeed := H.adjacent_speed i adjacent u late
    rw [next] at gapSpeed
    have ratePositive := (H.positive j u late).2
    have relative := (div_le_iff₀ positiveGap).mp
      (gapSpeed.trans (mul_le_mul_of_nonneg_right bound ratePositive.le))
    have rate := (H.first_bounds j u late).2.trans
      (poly_mono H.constant_positive.le bound power fOne)
    have upper := sharp (H.positive i u late).2.le ratePositive.le fOne positiveGap.le floor
      relative rate (logGap noDatum) (le_refl buffer)
    have uncappedError : uncapped.value u ≤ ω.value u := by
      change (H.exceptional_error 6).value u + (uncapped.value u + capped.value u) ≤ ω.value u at error
      linarith only [error, capped.nonnegative u, (H.exceptional_error 6).nonnegative u]
    exact upper.trans (add_le_add demandBound (mul_le_mul_of_nonneg_right uncappedError bufferNonnegative))

#print axioms initialExceptional_real_control_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
