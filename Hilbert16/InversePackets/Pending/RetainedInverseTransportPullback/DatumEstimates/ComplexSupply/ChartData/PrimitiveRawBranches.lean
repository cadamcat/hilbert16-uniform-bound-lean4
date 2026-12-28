import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Representative transport for the layer and stable primitive raws -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {K : ScalarKernel a}

private def RawRepresentations (g : LiftedFunction (FlagLift F) (n + k)) : Prop :=
  (∀ r s : g.Representative, g.domain r = g.domain s ∧ g.value r = g.value s) ∧
    ∀ (t : FlagLift F) (r : g.Representative),
      ∃ s : g.Representative, g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r

section Layer

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}

/-- Every label of the actual layer raw jet has representative-independent
domains and values. Its central, zero, terminal and extracted prefix formulas
all admit every determination as a tag of those same functions.
Source: 03-separation.tex:62–76; 04-calculus.tex:93–100; 07-regular.tex:449–509. -/
theorem layerRawJet_representations (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (E : FlagChartExtension D) (Y : LayerChartData A E) (hsm : LayerPrefixSmooth X C word Y)
    (sign : Bool) (α : PacketLabel m) :
    let g := (layerRawJet X C hC A word E Y hsm).raw sign α
    (∀ r s : g.Representative, g.domain r = g.domain s ∧ g.value r = g.value s) ∧
      ∀ (t : FlagLift F) (r : g.Representative),
        ∃ s : g.Representative, g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r := by
  classical
  change RawRepresentations (layerRaw Φ Y word (layerTree X C A word)
    (layerPrefixRaw X C hC A word E Y hsm) sign α)
  unfold layerRaw
  split_ifs
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · unfold layerPrefixRaw
    split_ifs <;> exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩

/-- Actual layer raw representatives give the same ambient germ, including
when their retained tags differ. Source: 04-calculus.tex:93–100,663–674. -/
theorem layerRawJet_germs (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (E : FlagChartExtension D) (Y : LayerChartData A E) (hsm : LayerPrefixSmooth X C word Y)
    (sign : Bool) (α : PacketLabel m) {s t : FlagLift F} {x y : ComplexSpace (n + k)}
    (r : RepresentativeAt ((layerRawJet X C hC A word E Y hsm).raw sign α) s x)
    (r' : RepresentativeAt ((layerRawJet X C hC A word E Y hsm).raw sign α) t y) :
    ((layerRawJet X C hC A word E Y hsm).raw sign α).value r.representative =ᶠ[𝓝 x]
      ((layerRawJet X C hC A word E Y hsm).raw sign α).value r'.representative :=
  Filter.EventuallyEq.of_eq
    ((layerRawJet_representations X C hC A word E Y hsm sign α).1 r.representative r'.representative).2

end Layer

section Stable

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B}

/-- Every label of the actual stable raw jet has representative-independent
domains and values, and every tag represents those same functions. This
includes the central, absent, terminal and extracted prefix cases.
Source: 03-separation.tex:62–76; 04-calculus.tex:93–100; 07-regular.tex:449–509. -/
theorem stableRawJet_representations (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (E : FlagChartExtension D) (Y : StableChartData A E) (hsm : StablePrefixSmooth X C word Y)
    (sign : Bool) (α : PacketLabel m) :
    let g := (stableRawJet X C hC A word E Y hsm).raw sign α
    (∀ r s : g.Representative, g.domain r = g.domain s ∧ g.value r = g.value s) ∧
      ∀ (t : FlagLift F) (r : g.Representative),
        ∃ s : g.Representative, g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r := by
  classical
  change RawRepresentations (stableRaw Φ Y word (stableTree X C A word)
    (stablePrefixRaw X C hC A word E Y hsm) sign α)
  unfold stableRaw
  split_ifs
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩
  · unfold stablePrefixRaw
    split_ifs <;> exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun t _ => ⟨t, rfl, rfl, rfl⟩⟩

/-- Actual stable raw representatives give the same ambient germ, including
when their retained tags differ. Source: 04-calculus.tex:93–100,663–674. -/
theorem stableRawJet_germs (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (E : FlagChartExtension D) (Y : StableChartData A E) (hsm : StablePrefixSmooth X C word Y)
    (sign : Bool) (α : PacketLabel m) {s t : FlagLift F} {x y : ComplexSpace (n + k)}
    (r : RepresentativeAt ((stableRawJet X C hC A word E Y hsm).raw sign α) s x)
    (r' : RepresentativeAt ((stableRawJet X C hC A word E Y hsm).raw sign α) t y) :
    ((stableRawJet X C hC A word E Y hsm).raw sign α).value r.representative =ᶠ[𝓝 x]
      ((stableRawJet X C hC A word E Y hsm).raw sign α).value r'.representative :=
  Filter.EventuallyEq.of_eq
    ((stableRawJet_representations X C hC A word E Y hsm sign α).1 r.representative r'.representative).2

end Stable

end Hilbert16.InversePackets.DatumEstimates
