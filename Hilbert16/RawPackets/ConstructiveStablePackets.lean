import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.Stable.Pending.StableExtractedPackets
import Hilbert16.RawPackets.ConstructiveLayerPackets
/-! # Safe stable packets from the chart room path supply

The stable extraction retains its actual array and every-column safety
through the proved chart room packet factory.
Source: `03-separation.tex:78–112`; `04-calculus.tex:141–158`;
`07-regular.tex:433–566,568–641`.
-/

noncomputable section
namespace Hilbert16.OneRateLayers
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The actual stable chart dispersal uses the room path factory with
its original anchored-response safety certificate.
Source: `07-regular.tex:433–566,568–641`; `04-calculus.tex:141–158`. -/
theorem exists_stableExtracted_packets_from_rooms_with_sourceRetention {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    (hC : B.Compatible C) {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ∃ P : PrimitivePacketConstruction A word,
      P.core.tree.array = stableExtractedArray X C A word ∧ EveryColumnSafe P ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions P.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains P.data.uniform_forward_anchors := by
  obtain ⟨P, harray, hsafe, hcut, hrebase, _⟩ :=
    (stableChartDispersal X C hC A word (stable_chartColumnStructure X C hC A word)).exists_construction_of_safe_from_rooms_with_sourceRetention
      (stable_anchoredResponses X C hC A word).safe
  exact ⟨P, harray, hsafe, hcut, hrebase⟩

end Hilbert16.OneRateLayers
