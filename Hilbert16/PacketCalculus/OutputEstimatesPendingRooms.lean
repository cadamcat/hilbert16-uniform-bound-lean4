import Hilbert16.Blueprint.FlagGeometry
/-!
# Pending: openness of band rooms

A band room domain is cut out by strict inequalities in continuous data.
-/

namespace Hilbert16.Blueprint

/-- A band room domain is open.
Sketch: write the domain as `{z | start < z.re} ∩ {z | lower (z.re) < height z}
∩ {z | height z < upper (z.re)}`; each piece is the preimage of an open set
(`Ioi`, resp. `{p | p.1 < p.2}`) under a continuous map (`re`/`im` are
continuous, `lower`/`upper` by the room fields, height is a constant multiple
of `im`); conclude by `IsOpen.inter`. -/
theorem BandRoom.domain_open {sign : Bool} (B : BandRoom sign) :
    IsOpen B.domain := by
  have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) height).inter
      (isOpen_lt height (B.continuous_upper.comp Complex.continuous_re)))

end Hilbert16.Blueprint
