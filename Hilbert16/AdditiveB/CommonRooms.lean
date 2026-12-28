import Hilbert16.AdditiveA.CanonicalInfinite
import Hilbert16.AdditiveA.Pending.FormalHalf
import Hilbert16.AdditivePrimitives.RadialPackage
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.CanonicalInfinitePrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Common primitive rooms of the residual additive slow words

For every finite residual word the canonical formal primitives live on the
half boxes of the formal coefficient series, which are twice the formal
coefficient rooms (profile and ordinary, the state being an ordinary slot).
One sixteenth of the formal rooms is therefore a common room for all words,
fixed before any word, state derivative, slow order or lateral side is
chosen. The finite radial normalization and the canonical infinite-anchor
normalization are then applied word by word.
Source: `06-additive.tex:11–15,365–415,735–741,755–811,978–1063`.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Elimination

/-- Common primitive rooms are one sixteenth of the formal coefficient rooms.
Source: `06-additive.tex:11–15,365–415,735–741,755–811,978–1063`. -/
theorem additive_b_common_primitive_rooms_proof :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveBSpec}
      {T : AdditiveBResidualTransformation S} (A : AdditiveBSlowCoefficientLibrary T),
      ∃ P : AdditiveBCommonPrimitives A,
        κ (additiveBRoomData S) * A.formal.profileRadius ≤ P.profileRadius ∧
        κ (additiveBRoomData S) * A.formal.ordinaryRadius ≤ P.ordinaryRadius := by
  refine ⟨fun _ => 1 / 16, fun _ => by norm_num, ?_⟩
  intro S T A
  have hB := fun (length : ℕ) (entries : Fin length → AdditiveBSlowEntry S)
      (degree : Fin length → ℚ) =>
    Hilbert16.AdditiveA.exists_formalSlowPrimitives_half (A.formal.series entries degree)
  choose B hBprofile hBordinary using hB
  have hρ := A.formal.profileRadius_positive
  have hη := A.formal.ordinaryRadius_positive
  refine ⟨{
    profileRadius := A.formal.profileRadius / 16
    profileRadius_positive := by positivity
    profile_inside := by linarith
    ordinaryRadius := A.formal.ordinaryRadius / 16
    ordinaryRadius_positive := by positivity
    ordinary_inside := by linarith
    formal := B
    formal_profile := fun length entries degree => by
      rw [hBprofile length entries degree]
      change 8 * (A.formal.profileRadius / 16) ≤ 4 * A.formal.profileRadius / 2
      linarith
    formal_ordinary := fun length entries degree => by
      rw [hBordinary length entries degree]
      change 8 * (A.formal.ordinaryRadius / 16) ≤ 4 * A.formal.ordinaryRadius / 2
      linarith
    finite := fun length entries degree D upper =>
      Classical.choice (additive_normalized_radial_primitives_proof
        (A.radial length entries degree (B length entries degree) D upper))
    infinite := fun length entries degree D upper =>
      Classical.choice (additive_canonical_infinite_primitives_proof
        (A.infinite length entries degree (B length entries degree) D upper) _) },
    le_of_eq (by ring), le_of_eq (by ring)⟩

#print axioms additive_b_common_primitive_rooms_proof

end Hilbert16.Blueprint.Packages
