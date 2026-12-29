import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableSourcesAssembly
/-! # The raw stable function at an extracted prefix

A nonterminal raw after the leading band is zero at an absent label.
At a present label it is the differentiated stable prefix value on its
actual extraction domain.
Source: `03-separation.tex:62–76`, `07-regular.tex:449–509`. -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private stableCore_raw_eq from Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableSourcesAssembly

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {K : ScalarKernel a} {S : StableSpec}
  {N : StableFormalNormalization S} {B : StableLibrarySize N} {Φ : StableComplexPassage B}
  {C : StableCertificate K S}

open Classical in
/-- The selected nonterminal raw after the lead reads absence and the
actual prefix function of the selected atlas. -/
theorem stableCore_raw_late_prefix (X : StableChargeDescription Φ) (fit : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (sign : Bool)
    (j : Fin m) (α : Space j.val) (late : (stableLeadNode A).val < j.val) :
    (stableCore X C fit A word).raw sign ⟨j.castSucc, α⟩ =
      if labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩ then zeroLifted (FlagLift F) (n + k)
      else stablePrefixRaw X C fit A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ := by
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
  rw [stableCore_raw_eq]
  unfold stableRaw
  rw [ite_eq_right root, dite_eq_right terminal]

end Hilbert16.OneRateLayers
