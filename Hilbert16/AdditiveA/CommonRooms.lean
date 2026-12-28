import Hilbert16.AdditiveA.CanonicalInfinite
import Hilbert16.AdditiveA.Pending.FormalHalf
import Hilbert16.AdditivePrimitives.RadialPackage
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.CanonicalInfinitePrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Common primitive rooms of the damped additive slow words

For every finite word the canonical formal primitives live on the half boxes
of the formal coefficient series, which are twice the formal coefficient
rooms. One sixteenth of the formal rooms is therefore a common room for all
words, fixed before any word, derivative order or lateral side is chosen.
The finite radial normalization and the canonical infinite-anchor
normalization are then applied word by word.
Source: `06-additive.tex:11–15,755–811,813–826,978–1002,1023–1063`.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Elimination

/-- Common primitive rooms are one sixteenth of the formal coefficient rooms.
Source: `06-additive.tex:11–15,755–811,813–826,978–1002,1023–1063`. -/
theorem additive_a_common_primitive_rooms_proof :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveASpec}
      {L : AdditiveALateralLinearization S} (A : AdditiveASlowCoefficientLibrary L),
      ∃ P : AdditiveACommonPrimitives A,
        κ (additiveARoomData S) * A.formal.profileRadius ≤ P.profileRadius ∧
        κ (additiveARoomData S) * A.formal.parameterRadius ≤ P.parameterRadius := by
  refine ⟨fun _ => 1 / 16, fun _ => by norm_num, ?_⟩
  intro S L A
  have hB := fun (length : ℕ) (entries : Fin length → AdditiveASlowEntry)
      (degree : Fin length → ℚ) =>
    Hilbert16.AdditiveA.exists_formalSlowPrimitives_half (A.formal.series entries degree)
  choose B hBprofile hBparameter using hB
  have hρ := A.formal.profileRadius_positive
  have hη := A.formal.parameterRadius_positive
  refine ⟨{
    profileRadius := A.formal.profileRadius / 16
    profileRadius_positive := by positivity
    profile_inside := by linarith
    parameterRadius := A.formal.parameterRadius / 16
    parameterRadius_positive := by positivity
    parameter_inside := by linarith
    formal := B
    formal_profile := fun length entries degree => by
      rw [hBprofile length entries degree]
      change 8 * (A.formal.profileRadius / 16) ≤ 4 * A.formal.profileRadius / 2
      linarith
    formal_parameter := fun length entries degree => by
      rw [hBparameter length entries degree]
      change 8 * (A.formal.parameterRadius / 16) ≤ 4 * A.formal.parameterRadius / 2
      linarith
    finite := fun length entries degree D upper =>
      Classical.choice (additive_normalized_radial_primitives_proof
        (A.radial length entries degree (B length entries degree) D upper))
    infinite := fun length entries degree D upper =>
      Classical.choice (additive_canonical_infinite_primitives_proof
        (A.infinite length entries degree (B length entries degree) D upper) _) },
    le_of_eq (by ring), le_of_eq (by ring)⟩

#print axioms additive_a_common_primitive_rooms_proof

end Hilbert16.Blueprint.Packages
