import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.RealAnchorInterpolation
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Exact real-anchor values on every later ordinary request -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The preserved zeroth real jet is the actual holomorphic value at the
real anchor. No new interpolation at a later order is necessary. -/
theorem LowerJetInterpolant.real_anchor_value {n : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {D : OrdinaryInterpolationDatum Q}
    {c c₀ C : ℝ} (I : LowerJetInterpolant Q D c c₀ C) :
    I.test.value (D.anchor : ℂ) = fun j => (D.jet 0 j : ℂ) := by
  have hdomain : (D.anchor : ℂ) ∈ I.test.domain := by
    rw [I.domain]
    simpa [interpolationStrip] using Q.width_positive
  ext j
  exact (congrFun (I.test.real_agreement D.anchor hdomain) j).trans
    (I.lower_jets 0 (Nat.zero_le _) j)

/-- The SAME selected interpolants hit the original real anchor values
at every fixed future finite order. Source: 04-calculus.tex:704–786. -/
theorem ControlledOrdinaryInterpolants.realAnchor_value {n : ℕ}
    {room : OrdinaryRoom n (0 : Space n)} {N : ℕ} {backstep : ℝ} {hback : 0 ≤ backstep}
    {S : OrdinaryInterpolationScheme (realAnchorInterpolationRequest room N backstep hback)}
    {ι : Type} {anchor : ι → ℝ} {x : ι → Space n}
    {hx : ∀ i, (fun j => (x i j : ℂ)) ∈ room.smaller} {hunit : ∀ i, ‖x i‖ ≤ 1}
    (U : ControlledOrdinaryInterpolants (realAnchorInterpolationFamilyInput S anchor x hx hunit))
    (i : ι) (order : ℕ) :
    (U.completeTest i order).value (anchor i : ℂ) = fun j => (x i j : ℂ) := by
  exact (U.selected i).real_anchor_value

#print axioms LowerJetInterpolant.real_anchor_value
#print axioms ControlledOrdinaryInterpolants.realAnchor_value

end Hilbert16.Blueprint
