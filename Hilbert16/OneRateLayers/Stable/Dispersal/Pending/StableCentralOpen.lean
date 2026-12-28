import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ClockSectorOpen
import Hilbert16.OneRateLayers.Pending.LayerCentralOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableBoxOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Openness of the central domain

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S} {B : StableLibrarySize N}
  {a : ℕ} {K : ScalarKernel a} {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
  {E : FlagChartExtension D}

private theorem continuous_complexOrdinaryPart :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

private theorem continuousOn_background :
    ContinuousOn (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x))
      (complexOrdinaryPart ⁻¹' E.domain) := by
  rw [continuousOn_pi]
  intro l
  exact (E.background_analytic l).continuousOn.comp
    (continuous_complexOrdinaryPart.continuousOn (s := complexOrdinaryPart ⁻¹' E.domain))
    fun _ hx => hx

/-- A free node of one triangular scale step reads the corresponding free coordinate. -/
private theorem flagScaleStep_free (Bg : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F Bg X Z i = X (Classical.choose h) := by
  have hstep : flagScaleStep F Bg X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := by
    classical
    rfl
  rw [hstep, dif_pos h]

/-- A dependent node of one triangular scale step is an exponential of a linear form. -/
private theorem flagScaleStep_dependent (Bg : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    {i : Fin m} (h : i ∉ Set.range F.freeNode) :
    flagScaleStep F Bg X Z i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i) := by
  have hstep : flagScaleStep F Bg X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := by
    classical
    rfl
  rw [hstep, dif_neg h]

private theorem continuousOn_flagScaleStep {Z : ComplexSpace (n + k) → Fin m → ℂ}
    (hZ : ContinuousOn Z (complexOrdinaryPart ⁻¹' E.domain)) :
    ContinuousOn
      (fun x => flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x) (Z x))
      (complexOrdinaryPart ⁻¹' E.domain) := by
  rw [continuousOn_pi]
  intro i
  by_cases hi : i ∈ Set.range F.freeNode
  · refine ((continuous_apply (Fin.natAdd n (Classical.choose hi))).continuousOn
      (s := complexOrdinaryPart ⁻¹' E.domain)).congr ?_
    intro x _hx
    exact flagScaleStep_free (E.background (complexOrdinaryPart x)) (complexFreePart x) (Z x) hi
  · have hexp : ContinuousOn
        (fun x => Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z x j +
          E.background (complexOrdinaryPart x) i))
        (complexOrdinaryPart ⁻¹' E.domain) := by
      refine Complex.continuous_exp.comp_continuousOn ?_
      refine ContinuousOn.add ?_ ?_
      · refine continuousOn_finsetSum Finset.univ fun j _ => ?_
        exact ((continuous_apply j).comp_continuousOn hZ).const_mul (F.coefficient i j : ℂ)
      · exact (continuous_apply i).comp_continuousOn continuousOn_background
    refine hexp.congr ?_
    intro x _hx
    exact flagScaleStep_dependent (E.background (complexOrdinaryPart x)) (complexFreePart x)
      (Z x) hi

private theorem continuousOn_flagScaleIter (r : ℕ) :
    ContinuousOn
      (fun x : ComplexSpace (n + k) =>
        (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x))^[r]
          (0 : Fin m → ℂ))
      (complexOrdinaryPart ⁻¹' E.domain) := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero]
    exact continuousOn_const
  | succ r ih =>
    refine (continuousOn_flagScaleStep ih).congr fun x _ => ?_
    exact Function.iterate_succ_apply'
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)) r
      (0 : Fin m → ℂ)

private theorem isOpen_chartOrdinaryDomain (Y : StableChartData A E) : IsOpen Y.ordinaryDomain := by
  unfold StableChartData.ordinaryDomain
  exact (E.domain_open.inter Y.clock.domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

/-- The logarithmic clock sector is open for every real threshold. -/
private theorem isOpen_clockSector_any (T κ : ℝ) : IsOpen (clockSector T κ) := by
  let f : ℂ → ℝ := fun q => q.re - κ * Real.log ‖q‖
  have hcont : ContinuousOn f {q : ℂ | q ≠ 0} := by
    intro q hq
    have hnorm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hlog : ContinuousAt (fun z : ℂ => Real.log ‖z‖) q :=
      (Real.continuousAt_log hnorm).comp continuous_norm.continuousAt
    exact (Complex.continuous_re.continuousAt.sub
      ((continuousAt_const : ContinuousAt (fun _ : ℂ => κ) q).mul hlog)).continuousWithinAt
  have hD : IsOpen {q : ℂ | q ≠ 0} := by
    have hnorm : IsOpen {q : ℂ | (0 : ℝ) < ‖q‖} :=
      isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) continuous_norm
    simpa only [norm_pos_iff] using hnorm
  have hrest : IsOpen ({q : ℂ | q ≠ 0} ∩ f ⁻¹' Set.Ioi (0 : ℝ)) :=
    hcont.isOpen_inter_preimage hD isOpen_Ioi
  have hfirst : IsOpen {q : ℂ | T < q.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have heq : clockSector T κ =
      {q : ℂ | T < q.re} ∩ ({q : ℂ | q ≠ 0} ∩ f ⁻¹' Set.Ioi (0 : ℝ)) := by
    ext q
    constructor
    · intro hq
      change T < q.re ∧ κ * Real.log ‖q‖ < q.re at hq
      have hq0 : q ≠ 0 := by
        intro hzero
        rw [hzero] at hq
        simp only [Complex.zero_re, norm_zero, Real.log_zero, mul_zero] at hq
        exact lt_irrefl (0 : ℝ) hq.2
      refine ⟨hq.1, hq0, ?_⟩
      change 0 < f q
      change 0 < q.re - κ * Real.log ‖q‖
      linarith
    · rintro ⟨hqre, _hq0, hqf⟩
      change 0 < f q at hqf
      change 0 < q.re - κ * Real.log ‖q‖ at hqf
      change T < q.re ∧ κ * Real.log ‖q‖ < q.re
      exact ⟨hqre, by linarith⟩
  rw [heq]
  exact hfirst.inter hrest

private theorem isOpen_stableCentralPassage (Φ : StableComplexPassage B) :
    IsOpen (stableCentralPassageDomain Φ) := by
  unfold stableCentralPassageDomain
  exact (isOpen_clockSector_any Φ.sectorThreshold Φ.sectorSlope).prod
    (isOpen_stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius))

private theorem isOpen_stablePassage (Φ : StableComplexPassage B) :
    IsOpen (stablePassageDomain Φ) := by
  unfold stablePassageDomain
  exact (isOpen_clockSector_any Φ.sectorThreshold Φ.sectorSlope).prod
    (isOpen_stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))

private theorem ordinaryDomain_parts (Y : StableChartData A E) {w : ComplexSpace n}
    (hw : w ∈ Y.ordinaryDomain) :
    w ∈ E.domain ∧ w ∈ Y.clock.domain ∧ ∀ j : Fin a, w ∈ (Y.bounded j).domain := by
  unfold StableChartData.ordinaryDomain at hw
  exact ⟨hw.1.1, hw.1.2, Set.mem_iInter.mp hw.2⟩

private theorem continuousOn_stablePoint (Y : StableChartData A E) :
    ContinuousOn Y.point (complexOrdinaryPart ⁻¹' Y.ordinaryDomain) := by
  let s : Set (ComplexSpace (n + k)) :=
    (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) ⁻¹' Y.ordinaryDomain
  have hsub : s ⊆
      (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) ⁻¹' E.domain := by
    intro x hx
    exact (ordinaryDomain_parts Y hx).1
  have hscales : ContinuousOn (fun x => flagScales E x) s := by
    have hiter := (continuousOn_flagScaleIter m).mono hsub
    refine hiter.congr fun x _ => ?_
    rfl
  have hclock : ContinuousOn
      (fun x => flagComplexClock E (A.clockExpression 0) Y.clock x) s := by
    unfold flagComplexClock
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_finsetSum Finset.univ fun l _ => ?_
      exact ((continuous_apply l).comp_continuousOn hscales).const_mul
        (clockCoefficients (A.clockExpression 0) l : ℂ)
    · refine Y.clock.analytic.continuousOn.comp
        (continuous_complexOrdinaryPart.continuousOn (s := s)) ?_
      intro x hx
      exact (ordinaryDomain_parts Y hx).2.1
  have hbounded : ∀ j : Fin a, ContinuousOn
      (fun x => (Y.bounded j).value (complexOrdinaryPart x)) s := by
    intro j
    refine (Y.bounded j).analytic.continuousOn.comp
      (continuous_complexOrdinaryPart.continuousOn (s := s)) ?_
    intro x hx
    exact (ordinaryDomain_parts Y hx).2.2 j
  have hlayout : ContinuousOn
      (fun x => stableComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))) s := by
    unfold stableComplexLayout
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact (hbounded j).smul
      (continuousOn_const : ContinuousOn
        (fun _ : ComplexSpace (n + k) => stableDirection (C.layout (Pi.single j (1 : ℝ)))) s)
  unfold StableChartData.point
  exact hclock.prodMk (continuous_snd.comp_continuousOn hlayout)

/- Proof sketch. `Y.ordinaryDomain` is a finite intersection of open sets; its preimage under `complexOrdinaryPart` is open (`isOpen_complexOrdinaryPreimage`). `Y.point` is continuous on that preimage: the flag scales are finite iterates of sums, products and `Complex.exp` of continuous functions (`E.background_analytic`), the extensions are continuous on their domains, `stableComplexLayout` is a finite sum. `stablePassageDomain Φ` is open (`isOpen_clockSector` in Pending/ClockSectorOpen.lean needs `0 ≤ T`; for a general threshold the sector is still open: `q = 0` is excluded since `slope * log 0 = 0` and `q.re > T` forces nothing, so argue on `{q ≠ 0}` where `log ‖q‖` is continuous, or reduce to `max T 0` only if needed; the box lemma in Pending/StableBoxOpen.lean, `IsOpen.prod`). Conclude with `ContinuousOn.isOpen_inter_preimage`. -/
/-- The central domain of a stable jet is open. -/
theorem isOpen_stableCentralDomain (Φ : StableComplexPassage B) (Y : StableChartData A E) :
    IsOpen (stableCentralDomain Φ Y) :=
  (continuousOn_stablePoint Y).isOpen_inter_preimage
    ((isOpen_chartOrdinaryDomain Y).preimage continuous_complexOrdinaryPart)
    (isOpen_stableCentralPassage Φ)

end Hilbert16.OneRateLayers
