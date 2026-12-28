import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.Pending.SlowIntegral
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Passage rooms

The conditions on a point of the continued passage, for given threshold,
slope, cone angle and deviation, under which the passage path stays in the
lateral polygons of fitting frozen moduli, the slow profiles stay in their
rooms and the linear coordinate stays in its disk.

Source: `06-additive.tex:129–170`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : AdditiveASpec}

/-- A common bound for the slow profile ratios along the passage path. -/
def passageProfileFactor (S : SlowProfileList) : ℝ :=
  ∑ j, (5 : ℝ) ^ |((S.exponent j : ℚ) : ℝ)|

/-- The slow integral constant of the slow exponents. -/
def slowPathConstant (S : SlowProfileList) : ℝ :=
  ∑ j, slowIntegralConstant ((S.exponent j : ℚ) : ℝ)

/-- The passage room of a point for given constants: clocks in the wide clock room,
a small correction of small imaginary part, also small against the aperture, amplitudes small against the
lateral and field profile rooms and against the slow integral, the state in
the inverse room and the parameters in the lateral parameter room. -/
structure PassageRoom (L : AdditiveALateralLinearization S) (θ s ε κ : ℝ) (upper : Bool)
    (p : ℂ × ℂ × AdditiveABoundedPoint S) : Prop where
  one_le : 1 ≤ θ
  slope_nonneg : 0 ≤ s
  angle_pos : 0 < ε
  angle_le : ε ≤ L.geometry.tilt / 64
  deviation_le : κ ≤ L.geometry.tilt / 1000
  clocks : (p.1, p.2.1) ∈ additiveWideClockRoom θ s ε upper
  correction : ‖p.2.2.1‖ < min (1 / 1024) (L.profileRadius / 2)
  correction_im : |p.2.2.1.im| < κ
  correction_tilt : ‖p.2.2.1‖ ≤ L.geometry.tilt / 1000
  amplitudes : ‖p.2.2.2.1‖ * passageProfileFactor S.slow < min L.profileRadius S.profileRadius / 2
  damping : ‖p.2.2.2.1‖ * (4 * S.field.bound / (S.profileRadius * S.stateRadius)) *
    slowPathConstant S.slow < 1 / 4
  state : ‖p.2.2.2.2.1‖ < L.stateRadius / 8
  parameters : ‖p.2.2.2.2.2 - complexify S.parameterCenter‖ < L.parameterRadius

/-- The lateral point of the passage at the endpoint value `w`. -/
def passagePoint (S : AdditiveASpec) (p : ℂ × ℂ × AdditiveABoundedPoint S) (w : ℂ) :
    AdditiveLateralPoint S :=
  (p.1, w, passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2)

/-- The conjugacy formula at a point with the inverse-action outer endpoint. -/
def framedPassage (L : AdditiveALateralLinearization S) (upper : Bool) (q R : ℝ)
    (Λ : AdditiveLateralPoint S → ℂ) (p : ℂ × ℂ × AdditiveABoundedPoint S) : ℂ :=
  lateralPassage L upper q R Λ p.1 (inverseAction (p.1, p.2.2.1, p.2.1))
    (passageParameters S p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2) p.2.2.2.2.1

end Hilbert16.AdditiveA
