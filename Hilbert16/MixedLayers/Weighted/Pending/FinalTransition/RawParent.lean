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
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-! # Raw parent values on final bands -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. Unfold rawFun as in the parent identity for bands with bins.
The strict lead inequality excludes the root and central cases, and castSucc is not terminal.
The present label and nonnegative charge select its presentation; the final-band inequality
selects the extraction at finalBin. This is an equality of functions on all inputs.
Source: `08-mixed.tex:1138–1155,1175–1183,1216–1225`. -/
/-- On a final band, a present parent of nonnegative charge has the raw value of its final-bin
extraction. Source: `08-mixed.tex:1138–1155,1175–1183,1216–1225`. -/
theorem MixedWeightedChart.final_rawFun_parent
    (X : MixedWeightedChart word A) (array : PairedArray m n b) (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hν : 0 ≤ X.charge t.prefixValues)
    (hb : X.binLimit ≤ t.band.val) :
    X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      (X.rawPres _ hν true (X.finalBin t.prefixValues)).extract
        t.band.val t.band.isLt.le t.prefixValues := by
  classical
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  unfold MixedWeightedChart.rawFun
  have h0 : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hlast : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    have := t.band.isLt
    omega
  have hle : ¬ ((⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤ X.lead.val) := by
    simp only [Fin.val_castSucc]
    omega
  have hb' : ¬ ((⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val < X.binLimit) := by
    simp only [Fin.val_castSucc]
    omega
  rw [if_neg h0, if_neg hpres, dif_neg hlast]
  dsimp only
  rw [if_neg hle, dif_pos hν, if_neg hb']
  rfl

end Hilbert16.MixedLayers
