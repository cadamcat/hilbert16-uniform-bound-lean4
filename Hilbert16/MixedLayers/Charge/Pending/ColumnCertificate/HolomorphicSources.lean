import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RawAnalytic
/-! # Vanishing raw sources on arbitrary requests of charge charts -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- On an overlay the same holomorphic representatives have empty
source lists on the common coverage window.
Source: 03-separation.tex:91–147,174–205, 04-calculus.tex:95–127 and 08-mixed.tex:438–517. -/
theorem MixedChargeChart.eventualSources_anyRequest (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (seed Ev : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (Ev i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      Nonempty (RawSourceBounds T Ev H K (fun i sign r _ => chartNormalization (Ev i) sign r)) := by
  exact X.coveredSources array T seed Ev hE window

end Hilbert16.MixedLayers
