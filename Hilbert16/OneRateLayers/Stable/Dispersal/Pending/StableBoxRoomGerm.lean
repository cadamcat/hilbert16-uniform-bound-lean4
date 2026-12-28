import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ComplexPassage
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomGerm
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The germ point lies in the stable box room

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
  {E : FlagChartExtension D}

private theorem stableComplexify_real_sum {ι n : ℕ} (c : Fin ι → ℝ)
    (f : Fin ι → Space n) :
    ∑ j, (c j : ℂ) • complexify (f j) = complexify (∑ j, c j • f j) := by
  funext i
  simp [complexify, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

private theorem stableComplexLayout_snd_complexify (y : Space a) :
    (stableComplexLayout C (complexify y)).2 = stableBoundedArguments C y := by
  classical
  have hdecomp : y = ∑ j, y j • Pi.single j (1 : ℝ) := by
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
  simp only [stableComplexLayout, Prod.snd_sum, stableDirection,
    stableBoundedDirection, stableBoundedArguments, complexify]
  rw [hmap]
  simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    simp [Complex.ofReal_sum, Complex.ofReal_mul]
  · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    exact stableComplexify_real_sum (fun j => y j)
      (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2)

/- Proof sketch. Ordinary domain: `E.ball_domain`, `Y.clock.ball_domain`, `(Y.bounded j).ball_domain` at `b` (centre of the ball, `E.radius_positive`). Take the free part `S₀ := fun j => D.reference 0 (Fin.natAdd n j)` (`D.reference_free 0`), so `x := Fin.append b S₀ ∈ D.domain` (`D.ordinary_contains`). By `(Y.bounded j).real_agreement` the complex bounded values at `complexify b` are the real `A.boundedArguments b j`; `A.bounded_identity x` gives `A.boundedArguments b = (PrimitiveCertificate.stable S C).withoutClocks (A.arguments x)`, i.e. `C.layout.symm (0, e, d, z, η)` for `C.layout (A.arguments x) = (q, e, d, z, η)`. For a real vector `y`, `stableComplexLayout C (complexify y)` has bounded part the complexified `(e, d, z, η)` of `C.layout y` (linearity, `map_sum`, `Finset.univ_sum_single`, as in `complexify_mem_stableCentralDomain`). `A.admitted x` and `C.admitted` give `‖e‖, ‖d‖ < C.amplitude`, `|z - centre| < C.inputRadius`, `‖η - centre‖ < C.parameterSlack`; `hC : B.Compatible C` gives `C.amplitude ≤ B.amplitude`, `C.inputRadius ≤ B.inputRadius`, `C.parameterSlack ≤ B.parameterRadius`; complexification preserves the norms. So every component of the germ's bounded point `w = stableBoundedArguments C (A.boundedArguments b)` has distance `δ > 0` to the boundary of the library box, and `stableBoxMargin B A ≤ δ / 2 < δ` (`max 0 (min … / 2)`), giving membership in the shrunk box. -/
/-- For a compatible stable certificate the germ point lies in the stable box room. -/
theorem germ_mem_stableBoxRoom (B : StableLibrarySize N) (hC : B.Compatible C) (Y : StableChartData A E) :
    (fun j => (b j : ℂ)) ∈ stableBoxRoom B Y := by
  let s₀ : Space k := fun j => D.reference 0 (Fin.natAdd n j)
  have hs₀ : s₀ ∈ D.freeDomain := D.reference_free 0
  have hxD : Fin.append b s₀ ∈ D.domain := by
    change (fun q => Fin.append b s₀ (Fin.castAdd k q)) ∈ D.ordinaryDomain ∧
      (fun q => Fin.append b s₀ (Fin.natAdd n q)) ∈ D.freeDomain
    simpa using And.intro D.ordinary_contains hs₀
  let x₀ := Fin.append b s₀
  let y₀ := A.arguments x₀
  rcases hL : C.layout y₀ with ⟨q, v, η⟩
  have hy₀ : y₀ ∈ K.domain := A.admitted x₀ hxD
  have hadm := C.admitted y₀
  rw [hL] at hadm
  obtain ⟨_, hv, hη⟩ := hadm.mp hy₀
  have hboundedId : C.layout.symm (0, v, η) = A.boundedArguments b := by
    have h := A.bounded_identity x₀ hxD
    simpa [x₀, y₀, PrimitiveCertificate.withoutClocks, hL] using h
  have hboundedLayout : C.layout (A.boundedArguments b) = (0, v, η) := by
    simpa using congrArg C.layout hboundedId.symm
  let w : StableBoundedPoint S := stableBoundedArguments C (A.boundedArguments b)
  have hwbox : w ∈ stableBoundedBox S B.inputRadius B.parameterRadius := by
    change ‖((C.layout (A.boundedArguments b)).2.1 : ℂ)‖ < B.inputRadius ∧
      ‖complexify (C.layout (A.boundedArguments b)).2.2 -
        complexify S.parameterCenter‖ < B.parameterRadius
    rw [hboundedLayout]
    change ‖(v : ℂ)‖ < B.inputRadius ∧
      ‖complexify η - complexify S.parameterCenter‖ < B.parameterRadius
    rcases hC with ⟨_, hAmp, hParameter⟩
    constructor
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using hv.trans_le hAmp
    · rw [complexify_sub_layer, norm_complexify_layer]
      exact hη.trans_le hParameter
  have hinputSlack : 0 < B.inputRadius - ‖w.1‖ := by
    have := hwbox.1
    dsimp [w] at this
    linarith
  have hparameterSlack : 0 < B.parameterRadius - ‖w.2 - complexify S.parameterCenter‖ := by
    have := hwbox.2
    dsimp [w] at this
    linarith
  have hmarginInput : stableBoxMargin B A < B.inputRadius - ‖w.1‖ := by
    dsimp [stableBoxMargin]
    apply max_lt_iff.mpr
    refine ⟨hinputSlack, ?_⟩
    have hle :
        min (min B.inputRadius B.parameterRadius / 2)
          (min (B.inputRadius - ‖w.1‖)
            (B.parameterRadius - ‖w.2 - complexify S.parameterCenter‖)) ≤
          B.inputRadius - ‖w.1‖ :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hmarginParameter :
      stableBoxMargin B A < B.parameterRadius - ‖w.2 - complexify S.parameterCenter‖ := by
    dsimp [stableBoxMargin]
    apply max_lt_iff.mpr
    refine ⟨hparameterSlack, ?_⟩
    have hle :
        min (min B.inputRadius B.parameterRadius / 2)
          (min (B.inputRadius - ‖w.1‖)
            (B.parameterRadius - ‖w.2 - complexify S.parameterCenter‖)) ≤
          B.parameterRadius - ‖w.2 - complexify S.parameterCenter‖ :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hwshrunk : w ∈ stableBoundedBox S
      (B.inputRadius - stableBoxMargin B A)
      (B.parameterRadius - stableBoxMargin B A) := by
    change ‖w.1‖ < B.inputRadius - stableBoxMargin B A ∧
      ‖w.2 - complexify S.parameterCenter‖ < B.parameterRadius - stableBoxMargin B A
    constructor <;> linarith [hwbox.1, hwbox.2, hmarginInput, hmarginParameter]
  have hvalues :
      (fun j => (Y.bounded j).value (fun j => (b j : ℂ))) =
        complexify (A.boundedArguments b) := by
    funext j
    change (Y.bounded j).value (complexify b) = (A.boundedArguments b j : ℂ)
    exact (Y.bounded j).real_agreement b (Metric.mem_ball_self E.radius_positive)
  change (fun j => (b j : ℂ)) ∈
    Y.ordinaryDomain ∩ {z | stableBoundedPointAt Y z ∈
      stableBoundedBox S (B.inputRadius - stableBoxMargin B A)
        (B.parameterRadius - stableBoxMargin B A)}
  have hb : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  have hord : (fun j => (b j : ℂ)) ∈ Y.ordinaryDomain := by
    rw [StableChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_inter_iff]
    refine ⟨⟨E.ball_domain b hb, Y.clock.ball_domain b hb⟩, ?_⟩
    rw [Set.mem_iInter]
    intro j
    exact (Y.bounded j).ball_domain b hb
  refine ⟨hord, ?_⟩
  change stableBoundedPointAt Y (fun j => (b j : ℂ)) ∈
    stableBoundedBox S (B.inputRadius - stableBoxMargin B A)
      (B.parameterRadius - stableBoxMargin B A)
  rw [stableBoundedPointAt, hvalues, stableComplexLayout_snd_complexify]
  exact hwshrunk

end Hilbert16.OneRateLayers
