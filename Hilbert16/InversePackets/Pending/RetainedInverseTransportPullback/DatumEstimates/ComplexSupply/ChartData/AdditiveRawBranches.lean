import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.Retest.FormalArray
/-! # Representative transport for the canonical additive raw jet -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.AdditiveA
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private def AdditiveRawRepresentations (g : LiftedFunction (FlagLift F) (n + k)) : Prop :=
  (∀ r s : g.Representative, g.domain r = g.domain s ∧ g.value r = g.value s) ∧
    ∀ (t : FlagLift F) (r : g.Representative),
      ∃ s : g.Representative, g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r

/-- Every label of the canonical additive raw jet has domains and value
functions independent of the representative. Each determination represents
those same functions, including central, absent, terminal and prefix labels.
Source: 04-calculus.tex:93–100; 06-additive.tex:1209–1434. -/
theorem additivePrefixJet_representations (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (α : PacketLabel m) :
    let g := (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw sign α
    (∀ r s : g.Representative, g.domain r = g.domain s ∧ g.value r = g.value s) ∧
      ∀ (t : FlagLift F) (r : g.Representative),
        ∃ s : g.Representative, g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r := by
  classical
  change AdditiveRawRepresentations (additiveRaw X (additiveChartData G) word
    (additiveTree X G word (additivePrefixData_mk hmodel X G word))
    (additivePrefixRaw hmodel X G word) sign α)
  unfold additiveRaw
  split_ifs
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · unfold additivePrefixRaw
    split_ifs <;> exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩

/-- Representatives of the canonical additive jet have the same ambient
function germ, including at different determination tags.
Source: 04-calculus.tex:93–100,663–674; 06-additive.tex:1209–1434. -/
theorem additivePrefixJet_germs (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (α : PacketLabel m) {s t : FlagLift F} {x y : ComplexSpace (n + k)}
    (r : RepresentativeAt
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw sign α) s x)
    (r' : RepresentativeAt
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw sign α) t y) :
    ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw sign α).value
      r.representative =ᶠ[𝓝 x]
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).raw sign α).value
        r'.representative :=
  Filter.EventuallyEq.of_eq
    ((additivePrefixJet_representations hmodel X G word sign α).1 r.representative r'.representative).2

end Hilbert16.InversePackets.DatumEstimates
