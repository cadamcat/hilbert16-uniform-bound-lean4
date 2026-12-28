import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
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
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
/-! # Items of the layer plans -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.OrdinaryPacketPackages

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The selected plan keeps the original terminal labels and reads additional
terminal uses on their source cuts. Source: 03-separation.tex:91–112,132–147;
04-calculus.tex:141–158. -/
theorem layerRequestPlan_items (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) :
    (∀ t ∈ (layerRequestPlan X C hC A word R').working.transitions, t ∈ R'.transitions) ∧
    (∀ x ∈ (layerRequestPlan X C hC A word R').working.labels, x ∉ R'.labels →
      x.2.1 = Fin.last m →
      (∀ u ∈ R'.domainUses, (u.sign, u.label) ≠ x) →
      ∃ t ∈ R'.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
        ((t.sign = x.1 ∧
            a ∈ (layerCore X C hC A word).tree.children x.1 t.band t.prefixValues ∧
            x.2 = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m,
            a ∈ ((layerCore X C hC A word).backgroundAtlas l).tree.children x.1 j 0 ∧
            x.2 = PacketLabel.child j 0 a)) ∧
    (∀ u ∈ (layerRequestPlan X C hC A word R').working.domainUses, u ∉ R'.domainUses →
      u.label.1 = Fin.last m →
      (∀ L, u ∈ (layerRequestPlan X C hC A word L).working.domainUses) ∨
      ∃ t ∈ R'.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
        ((t.sign = u.sign ∧
            a ∈ (layerCore X C hC A word).tree.children u.sign t.band t.prefixValues ∧
            u.label = PacketLabel.child t.band t.prefixValues a) ∨
          ∃ j l : Fin m,
            a ∈ ((layerCore X C hC A word).backgroundAtlas l).tree.children u.sign j 0 ∧
            u.label = PacketLabel.child j 0 a)) := by
  let core := layerCore X C hC A word
  refine ⟨fun _ ht => ht, ?_, ?_⟩
  · intro x listed fresh terminal _
    exact (fresh ((buildInitialSourcePlan_terminalLabel_iff core R' terminal).mp listed)).elim
  · intro u used fresh terminal
    exact terminalSourceUse_window_of_new core R' used fresh terminal

end Hilbert16.OneRateLayers
