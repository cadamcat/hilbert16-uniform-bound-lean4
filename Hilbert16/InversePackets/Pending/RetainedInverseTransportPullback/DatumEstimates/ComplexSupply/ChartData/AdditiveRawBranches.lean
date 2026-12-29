import Hilbert16.AdditiveA.PrefixValues
/-! # Representative transport for the canonical additive raw jet -/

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

end Hilbert16.InversePackets.DatumEstimates
