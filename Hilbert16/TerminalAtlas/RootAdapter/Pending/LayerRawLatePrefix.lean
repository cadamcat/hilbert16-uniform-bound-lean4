import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.LayerSourcesAssembly
/-! # The raw layer function at an extracted prefix

A nonterminal raw after the leading band is zero at an absent label.
At a present label it is the differentiated layer prefix value on its
actual extraction domain.
Source: `03-separation.tex:62–76`, `07-regular.tex:449–509`. -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private layerCore_raw_eq from Hilbert16.OneRateLayers.Pending.LayerSourcesAssembly

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {K : ScalarKernel a} {S : LayerSpec} {R : LayerRectification S}
  {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
  {C : LayerCertificate K S}

open Classical in
/-- The selected nonterminal raw after the lead reads absence and the
actual prefix function of the selected atlas. -/
theorem layerCore_raw_late_prefix (X : LayerChargeDescription Φ) (fit : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (sign : Bool)
    (j : Fin m) (α : Space j.val) (late : (layerLeadNode A).val < j.val) :
    (layerCore X C fit A word).raw sign ⟨j.castSucc, α⟩ =
      if labelAbsent (layerTree X C A word) sign ⟨j.castSucc, α⟩ then zeroLifted (FlagLift F) (n + k)
      else layerPrefixRaw X C fit A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ := by
  have root : j.castSucc ≠ 0 := by
    intro eq
    have no := congrArg Fin.val eq
    simp only [Fin.val_castSucc, Fin.val_zero] at no
    omega
  have terminal : j.castSucc ≠ Fin.last m := by
    intro eq
    have no := congrArg Fin.val eq
    simp only [Fin.val_castSucc, Fin.val_last] at no
    exact j.isLt.ne no
  rw [layerCore_raw_eq]
  unfold layerRaw
  rw [ite_eq_right root, dite_eq_right terminal]

end Hilbert16.OneRateLayers
