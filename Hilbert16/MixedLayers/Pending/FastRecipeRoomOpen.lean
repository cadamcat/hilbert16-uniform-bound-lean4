import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
/-! # Openness of fast coefficient rooms -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- The fast recipe's ordinary room is open. Source: `08-mixed.tex:1073–1080`. -/
theorem isOpen_fastRecipeRoom (C : MixedCertificate K S) (rE rv reta : ℝ) :
    IsOpen (fastRecipeRoom C rE rv reta) := by
  have hbox : IsOpen (mixedCoefficientBox S (2 * rE) (2 * rv) (2 * reta)) := by
    have hE : Continuous fun w : MixedCoefficientPoint S => w.1 := continuous_fst
    have hH : Continuous fun w : MixedCoefficientPoint S => w.2.1 :=
      continuous_fst.comp continuous_snd
    have hz : Continuous fun w : MixedCoefficientPoint S =>
        w.2.2.1 - (S.stateCenter : ℂ) :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const
    have hη : Continuous fun w : MixedCoefficientPoint S =>
        w.2.2.2 - complexify S.parameterCenter :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const
    unfold mixedCoefficientBox
    exact (isOpen_lt (continuous_norm.comp hE) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hH) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp hz) continuous_const).inter
          (isOpen_lt (continuous_norm.comp hη) continuous_const)))
  have hcomplexify (q : ℕ) : Continuous (@complexify q) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hlayout : Continuous (fun x : Space a => C.layout x) := C.layout.continuous
  have hE : Continuous (fun x : Space a => complexify ((C.layout x).2.2.1)) :=
    (hcomplexify _).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hlayout)))
  have hH : Continuous (fun x : Space a => complexify ((C.layout x).2.2.2.1)) :=
    (hcomplexify _).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp hlayout))))
  have hz : Continuous (fun x : Space a => (((C.layout x).2.2.2.2.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp hlayout)))))
  have hη : Continuous (fun x : Space a => complexify ((C.layout x).2.2.2.2.2)) :=
    (hcomplexify _).comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp hlayout)))))
  have hpoint : Continuous (mixedKernelPoint C) := by
    change Continuous (fun x : Space a =>
      (complexify ((C.layout x).2.2.1), complexify ((C.layout x).2.2.2.1),
        (((C.layout x).2.2.2.2.1 : ℝ) : ℂ), complexify ((C.layout x).2.2.2.2.2)))
    exact hE.prodMk (hH.prodMk (hz.prodMk hη))
  unfold fastRecipeRoom
  exact hpoint.isOpen_preimage _ hbox

end Hilbert16.MixedLayers
