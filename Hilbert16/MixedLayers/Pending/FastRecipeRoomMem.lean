import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
/-! # The limiting bounded input belongs to the coefficient room -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

private theorem fastRecipeRoom_norm_complexify {q : ℕ} (v : Space q) :
    ‖complexify v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm v j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify v))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify v) j

/-- Admission puts the limiting bounded arguments in the smaller coefficient room.
Source: `08-mixed.tex:54–64,1073–1080,1130–1135`. -/
theorem fastRecipeRoom_mem (C : MixedCertificate K S) (A : PrimitiveFlagMap (.mixed S C) D)
    (rE rv reta : ℝ) (hE : C.amplitude ≤ rE) (hv : C.inputRadius ≤ rv)
    (heta : C.parameterSlack ≤ reta) : A.boundedArguments b ∈ fastRecipeRoom C rE rv reta := by
  let x : Space (n + k) := Fin.append b (fun j => D.reference 0 (Fin.natAdd n j))
  have hOrd : (fun j : Fin n => x (Fin.castAdd k j)) = b := by
    funext j
    simp [x]
  have hx : x ∈ D.domain := by
    refine ⟨?_, ?_⟩
    · rw [hOrd]
      exact D.ordinary_contains
    · change (fun j => Fin.append b (fun l => D.reference 0 (Fin.natAdd n l))
        (Fin.natAdd n j)) ∈ D.freeDomain
      simpa only [Fin.append_right] using D.reference_free 0
  have harg : A.arguments x ∈ K.domain := A.admitted x hx
  have hadm := (C.admitted (A.arguments x)).mp harg
  have hadm' : 0 < (C.layout (A.arguments x)).1 ∧ 0 < (C.layout (A.arguments x)).2.1 ∧
      (S.damped = false → (C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1 < C.maxSlope) ∧
      (∀ j, 0 < S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j, 0 < S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 <
        S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 <
        S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      ‖(C.layout (A.arguments x)).2.2.1‖ < C.amplitude ∧
      ‖(C.layout (A.arguments x)).2.2.2.1‖ < C.amplitude ∧
      |(C.layout (A.arguments x)).2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
      ‖(C.layout (A.arguments x)).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hadm
  rcases hlay : C.layout (A.arguments x) with ⟨L, W, e, d, z, η⟩
  rw [hlay] at hadm'
  simp only at hadm'
  obtain ⟨_, _, _, _, _, _, _, he, hd, hz, hη⟩ := hadm'
  have hid : PrimitiveCertificate.withoutClocks (.mixed S C) (A.arguments x) =
      A.boundedArguments b := by
    simpa only [hOrd] using A.bounded_identity x hx
  have hwithout (y : Space a) :
      C.layout (PrimitiveCertificate.withoutClocks (.mixed S C) y) =
        (0, 0, (C.layout y).2.2.1, (C.layout y).2.2.2.1,
          (C.layout y).2.2.2.2.1, (C.layout y).2.2.2.2.2) := by
    dsimp [PrimitiveCertificate.withoutClocks]
    exact C.layout.apply_symm_apply _
  have hbl : C.layout (A.boundedArguments b) = (0, 0, e, d, z, η) := by
    rw [← hid]
    simpa only [hlay] using hwithout (A.arguments x)
  have hpt : mixedKernelPoint C (A.boundedArguments b) =
      (complexify e, complexify d, (z : ℂ), complexify η) := by
    simp [mixedKernelPoint, hbl]
  change mixedKernelPoint C (A.boundedArguments b) ∈
    mixedCoefficientBox S (2 * rE) (2 * rv) (2 * reta)
  rw [hpt]
  simp only [mixedCoefficientBox, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      ‖complexify e‖ = ‖e‖ := fastRecipeRoom_norm_complexify e
      _ < C.amplitude := he
      _ ≤ rE := hE
      _ < 2 * rE := by linarith [C.amplitude_positive]
  · calc
      ‖complexify d‖ = ‖d‖ := fastRecipeRoom_norm_complexify d
      _ < C.amplitude := hd
      _ ≤ rE := hE
      _ < 2 * rE := by linarith [C.amplitude_positive]
  · calc
      ‖(z : ℂ) - (S.stateCenter : ℂ)‖ = |z - S.stateCenter| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ < C.inputRadius := hz
      _ ≤ rv := hv
      _ < 2 * rv := by linarith [C.inputRadius_positive]
  · have hηsub : complexify η - complexify S.parameterCenter =
        complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify]
    calc
      ‖complexify η - complexify S.parameterCenter‖ =
          ‖complexify (η - S.parameterCenter)‖ := by rw [hηsub]
      _ = ‖η - S.parameterCenter‖ := fastRecipeRoom_norm_complexify _
      _ < C.parameterSlack := hη
      _ ≤ reta := heta
      _ < 2 * reta := by linarith [C.parameterSlack_positive]

end Hilbert16.MixedLayers
