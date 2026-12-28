import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
/-! # Exact transport between the two centers of the same mixed field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

variable (S : MixedSpec) (r : ℝ) (rates : MixedUndampedSlopeData S r)
  (v : ℝ) (hv : |v-S.stateCenter| < S.stateRadius)
  (η₀ : Space S.ordinaryDimension) (slack : ℝ) (hslack : slack < S.parameterRadius)
  (hη₀ : ‖η₀-S.parameterCenter‖ ≤ slack)

theorem mixedUndampedRecenteredArgument (p : MixedFiniteParameters S) (t z : ℝ) :
    mixedFiniteArgument (mixedUndampedRecenteredSpec S r rates v hv η₀ slack hslack hη₀) (p,t,z-v) =
      mixedFiniteArgument S (p,t,z-S.stateCenter) := by
  simp only [mixedFiniteArgument,mixedUndampedRecenteredSpec,sub_add_cancel]

theorem mixedUndampedRecenteredField (hdamp : S.damped = false)
    (p : MixedFiniteParameters S) (t z : ℝ) :
    mixedFiniteField (mixedUndampedRecenteredSpec S r rates v hv η₀ slack hslack hη₀) (p,t,z-v) =
      mixedFiniteField S (p,t,z-S.stateCenter) := by
  unfold mixedFiniteField
  simp only [mixedUndampedRecenteredSpec,hdamp,Bool.false_eq_true,ite_false,zero_add]
  congr 1
  exact congrArg S.field.realValue (mixedUndampedRecenteredArgument S r rates v hv η₀ slack hslack hη₀ p t z)

end Hilbert16.RawPackets
