import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The germ point lies in the layer box room
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
  {E : FlagChartExtension D}

private theorem complexify_real_sum {ι n : ℕ} (c : Fin ι → ℝ)
    (f : Fin ι → Space n) :
    ∑ j, (c j : ℂ) • complexify (f j) = complexify (∑ j, c j • f j) := by
  funext i
  simp [complexify, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

private theorem complexify_norm_eq {n : ℕ} (x : Space n) :
    ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) j

set_option linter.unusedSimpArgs false in
private theorem layerComplexLayout_real {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (y : Space a) :
    layerComplexLayout C (complexify y) =
      ((layerClock C y : ℂ), layerBoundedArguments C y) := by
  classical
  have hdecomp : y = ∑ j, y j • (Pi.single j (1 : ℝ)) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have hmap : C.layout y = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
    calc
      C.layout y = C.layout (∑ j, y j • (Pi.single j (1 : ℝ))) :=
        congrArg C.layout hdecomp
      _ = ∑ j, C.layout (y j • (Pi.single j (1 : ℝ))) := map_sum C.layout _ _
      _ = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact C.layout.map_smul (y j) (Pi.single j (1 : ℝ))
  apply Prod.ext
  · simp [layerComplexLayout, layerDirection, layerClock, hmap, Prod.fst_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, complexify]
  · simp only [layerComplexLayout, Prod.snd_sum, layerDirection, layerBoundedDirection,
      layerBoundedArguments, complexify]
    rw [hmap]
    simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
      exact complexify_real_sum (fun j => y j)
        (fun j => (C.layout (Pi.single j (1 : ℝ))).2.1)
    · apply Prod.ext
      · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
        exact complexify_real_sum (fun j => y j)
          (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2.1)
      · apply Prod.ext
        · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
          simp [Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul]
        · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
          exact complexify_real_sum (fun j => y j)
            (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2.2.2)

/- Proof sketch. Ordinary domain: `E.ball_domain`, `Y.clock.ball_domain`, `(Y.bounded j).ball_domain` at `b` (centre of the ball, `E.radius_positive`). Take the free part `S₀ := fun j => D.reference 0 (Fin.natAdd n j)` (`D.reference_free 0`), so `x := Fin.append b S₀ ∈ D.domain` (`D.ordinary_contains`). By `(Y.bounded j).real_agreement` the complex bounded values at `complexify b` are the real `A.boundedArguments b j`; `A.bounded_identity x` gives `A.boundedArguments b = (PrimitiveCertificate.layer S C).withoutClocks (A.arguments x)`, i.e. `C.layout.symm (0, e, d, z, η)` for `C.layout (A.arguments x) = (q, e, d, z, η)`. For a real vector `y`, `layerComplexLayout C (complexify y)` has bounded part the complexified `(e, d, z, η)` of `C.layout y` (linearity, `map_sum`, `Finset.univ_sum_single`, as in `complexify_mem_layerCentralDomain`). `A.admitted x` and `C.admitted` give `‖e‖, ‖d‖ < C.amplitude`, `|z - centre| < C.inputRadius`, `‖η - centre‖ < C.parameterSlack`; `hC : B.Compatible C` gives `C.amplitude ≤ B.amplitude`, `C.inputRadius ≤ B.inputRadius`, `C.parameterSlack ≤ B.parameterRadius`; complexification preserves the norms. So every component of the germ's bounded point `w = layerBoundedArguments C (A.boundedArguments b)` has distance `δ > 0` to the boundary of the library box, and `layerBoxMargin B A ≤ δ / 2 < δ` (`max 0 (min … / 2)`), giving membership in the shrunk box. -/
/-- For a compatible layer certificate the germ point lies in the layer box room. -/
theorem germ_mem_layerBoxRoom (B : LayerLibrarySize N) (hC : B.Compatible C) (Y : LayerChartData A E) :
    (fun j => (b j : ℂ)) ∈ layerBoxRoom B Y := by
  classical
  have hb : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  have hord : (fun j => (b j : ℂ)) ∈ Y.ordinaryDomain := by
    change (complexify b : ComplexSpace n) ∈ Y.ordinaryDomain
    simp only [LayerChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨⟨E.ball_domain b hb, Y.clock.ball_domain b hb⟩, fun j => (Y.bounded j).ball_domain b hb⟩
  let s₀ : Space k := fun q => D.reference 0 (Fin.natAdd n q)
  have hs₀ : s₀ ∈ D.freeDomain := D.reference_free 0
  have hxD : Fin.append b s₀ ∈ D.domain := by
    change (fun q => Fin.append b s₀ (Fin.castAdd k q)) ∈ D.ordinaryDomain ∧
      (fun q => Fin.append b s₀ (Fin.natAdd n q)) ∈ D.freeDomain
    simpa using And.intro D.ordinary_contains hs₀
  let x₀ := Fin.append b s₀
  let y₀ := A.arguments x₀
  rcases hL : C.layout y₀ with ⟨q, e, d, z, η⟩
  have hy₀ : y₀ ∈ K.domain := A.admitted x₀ hxD
  have hadm := C.admitted y₀
  rw [hL] at hadm
  obtain ⟨_, he, hd, hz, hη⟩ := hadm.mp hy₀
  have hboundedId : C.layout.symm (0, e, d, z, η) = A.boundedArguments b := by
    have h := A.bounded_identity x₀ hxD
    simpa [x₀, y₀, PrimitiveCertificate.withoutClocks, hL] using h
  have hlayout : C.layout (A.boundedArguments b) = (0, e, d, z, η) := by
    simpa using congrArg C.layout hboundedId.symm
  have hbounded :
      (fun j => (Y.bounded j).value (fun j => (b j : ℂ))) = complexify (A.boundedArguments b) := by
    funext j
    exact (Y.bounded j).real_agreement b hb
  have hpoint :
      layerBoundedPointAt Y (fun j => (b j : ℂ)) =
        layerBoundedArguments C (A.boundedArguments b) := by
    dsimp [layerBoundedPointAt]
    rw [hbounded]
    exact congrArg Prod.snd (layerComplexLayout_real C (A.boundedArguments b))
  let w := layerBoundedArguments C (A.boundedArguments b)
  have hw_def : w = (complexify e, complexify d, (z : ℂ), complexify η) := by
    dsimp [w, layerBoundedArguments]
    rw [hlayout]
  rcases hC with ⟨_, hAmp, hInput, hParam⟩
  have hwe : ‖w.1‖ = ‖e‖ := by
    rw [hw_def]
    exact complexify_norm_eq e
  have hwd : ‖w.2.1‖ = ‖d‖ := by
    rw [hw_def]
    exact complexify_norm_eq d
  have hwz : ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ = |z - S.base.stateCenter| := by
    rw [hw_def]
    dsimp
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hwη : ‖w.2.2.2 - complexify S.base.parameterCenter‖ = ‖η - S.base.parameterCenter‖ := by
    rw [hw_def]
    dsimp
    have hsub : complexify η - complexify S.base.parameterCenter =
        complexify (η - S.base.parameterCenter) := by
      funext j
      simp [complexify]
    rw [hsub]
    exact complexify_norm_eq _
  have he_lt : ‖w.1‖ < B.amplitude := by
    rw [hwe]
    exact lt_of_lt_of_le he hAmp
  have hd_lt : ‖w.2.1‖ < B.amplitude := by
    rw [hwd]
    exact lt_of_lt_of_le hd hAmp
  have hz_lt : ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ < B.inputRadius := by
    rw [hwz]
    exact lt_of_lt_of_le hz hInput
  have hη_lt : ‖w.2.2.2 - complexify S.base.parameterCenter‖ < B.parameterRadius := by
    rw [hwη]
    exact lt_of_lt_of_le hη hParam
  let δ₁ := B.amplitude - ‖w.1‖
  let δ₂ := B.amplitude - ‖w.2.1‖
  let δ₃ := B.inputRadius - ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖
  let δ₄ := B.parameterRadius - ‖w.2.2.2 - complexify S.base.parameterCenter‖
  let δ := min (min δ₁ δ₂) (min δ₃ δ₄)
  let R₀ := min B.amplitude (min B.inputRadius B.parameterRadius) / 2
  have hδ₁ : 0 < δ₁ := sub_pos.mpr he_lt
  have hδ₂ : 0 < δ₂ := sub_pos.mpr hd_lt
  have hδ₃ : 0 < δ₃ := sub_pos.mpr hz_lt
  have hδ₄ : 0 < δ₄ := sub_pos.mpr hη_lt
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  have hR₀ : 0 < R₀ := by
    have h1 : 0 < min B.inputRadius B.parameterRadius := lt_min B.input_positive B.parameter_positive
    have h2 : 0 < min B.amplitude (min B.inputRadius B.parameterRadius) := lt_min B.amplitude_positive h1
    exact half_pos h2
  have hmin : 0 < min R₀ δ := lt_min hR₀ hδ
  have hmargin_eq : layerBoxMargin B A = (min R₀ δ) / 2 := by
    dsimp [layerBoxMargin, w, δ₁, δ₂, δ₃, δ₄, δ, R₀]
    rw [max_eq_right (half_pos hmin).le]
  have hmargin_lt_δ : layerBoxMargin B A < δ := by
    rw [hmargin_eq]
    have hle : min R₀ δ ≤ δ := min_le_right _ _
    linarith
  have hδ_le₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le₃ : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le₄ : δ ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hmargin_lt₁ : layerBoxMargin B A < δ₁ := hmargin_lt_δ.trans_le hδ_le₁
  have hmargin_lt₂ : layerBoxMargin B A < δ₂ := hmargin_lt_δ.trans_le hδ_le₂
  have hmargin_lt₃ : layerBoxMargin B A < δ₃ := hmargin_lt_δ.trans_le hδ_le₃
  have hmargin_lt₄ : layerBoxMargin B A < δ₄ := hmargin_lt_δ.trans_le hδ_le₄
  have hbox₁ : ‖w.1‖ < B.amplitude - layerBoxMargin B A := by
    dsimp [δ₁] at hmargin_lt₁
    linarith
  have hbox₂ : ‖w.2.1‖ < B.amplitude - layerBoxMargin B A := by
    dsimp [δ₂] at hmargin_lt₂
    linarith
  have hbox₃ : ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ < B.inputRadius - layerBoxMargin B A := by
    dsimp [δ₃] at hmargin_lt₃
    linarith
  have hbox₄ : ‖w.2.2.2 - complexify S.base.parameterCenter‖ < B.parameterRadius - layerBoxMargin B A := by
    dsimp [δ₄] at hmargin_lt₄
    linarith
  have hw_box : w ∈ layerBoundedBox S (B.amplitude - layerBoxMargin B A)
      (B.inputRadius - layerBoxMargin B A) (B.parameterRadius - layerBoxMargin B A) :=
    ⟨hbox₁, hbox₂, hbox₃, hbox₄⟩
  refine ⟨hord, ?_⟩
  change layerBoundedPointAt Y (fun j => (b j : ℂ)) ∈
    layerBoundedBox S (B.amplitude - layerBoxMargin B A) (B.inputRadius - layerBoxMargin B A)
      (B.parameterRadius - layerBoxMargin B A)
  rw [hpoint]
  exact hw_box

end Hilbert16.OneRateLayers
