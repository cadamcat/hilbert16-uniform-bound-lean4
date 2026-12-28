import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolationFamilyGoal
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.Blueprint.Systems
/-! # Controlled later requests on the original selected interpolants -/

namespace Hilbert16.Blueprint

/-- The original finite family interface follows from the bounds for any
fixed scale. Source: 04-calculus.tex:751–786. -/
theorem complete_interpolation_family_proof : CompleteInterpolationFamilyStatement := by
  intro n b Q S hSscale ι inputs U N
  exact complete_interpolation_family_all_scales n b Q S ι inputs U N

end Hilbert16.Blueprint
