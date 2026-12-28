import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
/-! # Items of the charge-chart plans -/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.OrdinaryPacketPackages

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

/-- The selected plan keeps the original terminal labels and reads additional
terminal uses on their source cuts. Source: 03-separation.tex:91–112,132–147;
04-calculus.tex:141–158. -/
theorem plan_items (R : PacketRequest m n k b) :
    (∀ t ∈ (X.plan array R).working.transitions, t ∈ R.transitions) ∧
    (∀ x ∈ (X.plan array R).working.labels, x ∉ R.labels →
      x.2.1 = Fin.last m →
      (∀ u ∈ R.domainUses, (u.sign, u.label) ≠ x) →
      ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
        ((t.sign = x.1 ∧
            a ∈ ((X.jet array).toCore X.nodes_pos).tree.children x.1 t.band t.prefixValues ∧
            x.2 = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m,
            a ∈ (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree.children x.1 j 0 ∧
            x.2 = PacketLabel.child j 0 a)) ∧
    (∀ u ∈ (X.plan array R).working.domainUses, u ∉ R.domainUses →
      u.label.1 = Fin.last m →
      (∀ L, u ∈ (X.plan array L).working.domainUses) ∨
      ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
        ((t.sign = u.sign ∧
            a ∈ ((X.jet array).toCore X.nodes_pos).tree.children u.sign t.band t.prefixValues ∧
            u.label = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m,
            a ∈ (((X.jet array).toCore X.nodes_pos).backgroundAtlas l).tree.children u.sign j 0 ∧
            u.label = PacketLabel.child j 0 a)) := by
  let core := (X.jet array).toCore X.nodes_pos
  refine ⟨fun _ ht => ht, ?_, ?_⟩
  · intro x listed fresh terminal _
    exact (fresh ((buildInitialSourcePlan_terminalLabel_iff core R terminal).mp listed)).elim
  · intro u used fresh terminal
    exact terminalSourceUse_window_of_new core R used fresh terminal

end MixedChargeChart

end Hilbert16.MixedLayers

#print axioms Hilbert16.MixedLayers.MixedChargeChart.plan_items
