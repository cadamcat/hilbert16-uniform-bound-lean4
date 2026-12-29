import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
/-! # Representative transport for the layer and stable primitive raws -/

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

end Stable

end Hilbert16.InversePackets.DatumEstimates
