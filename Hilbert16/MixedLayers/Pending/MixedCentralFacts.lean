import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The central domain of a comparable mixed passage
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-- The logarithmic clock sector is open for every real threshold and slope. -/
private theorem mixedCentral_isOpen_clockSector (T κ : ℝ) : IsOpen (clockSector T κ) := by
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

/-- The complex domain of comparable clocks is open: the sector condition is open, the
ratio condition is continuous on the sector (where the first clock is nonzero), and the
detuning inequality is a strict inequality between continuous functions. -/
private theorem mixedCentral_isOpen_comparableDomain (c₀ threshold slope δ₀ : ℝ) :
    IsOpen (mixedComparableDomain c₀ threshold slope δ₀) := by
  have hW : IsOpen (Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) :=
    (mixedCentral_isOpen_clockSector threshold slope).preimage continuous_fst
  have hne : ∀ p ∈ (Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)), p.1 ≠ 0 := by
    intro p hp hzero
    have hq : threshold < p.1.re ∧ slope * Real.log ‖p.1‖ < p.1.re := hp
    rw [hzero] at hq
    simp only [Complex.zero_re, norm_zero, Real.log_zero, mul_zero] at hq
    exact lt_irrefl (0 : ℝ) hq.2
  have hdiv : ContinuousOn (fun p : ℂ × ℂ => p.2 / p.1)
      (Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) :=
    continuous_snd.continuousOn.div continuous_fst.continuousOn hne
  have hratio : ContinuousOn (fun p : ℂ × ℂ => ‖p.2 / p.1 - (c₀ : ℂ)‖)
      (Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) :=
    (hdiv.sub continuousOn_const).norm
  have hA : IsOpen ((Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) ∩
      (fun p : ℂ × ℂ => ‖p.2 / p.1 - (c₀ : ℂ)‖) ⁻¹' Set.Iio δ₀) :=
    hratio.isOpen_inter_preimage hW isOpen_Iio
  have hB : IsOpen {p : ℂ × ℂ | |(p.2 - (c₀ : ℂ) * p.1).re| < δ₀ * p.1.re} :=
    isOpen_lt (Complex.continuous_re.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).abs
      (continuous_const.mul (Complex.continuous_re.comp continuous_fst))
  have heq : mixedComparableDomain c₀ threshold slope δ₀ =
      ((Prod.fst ⁻¹' clockSector threshold slope : Set (ℂ × ℂ)) ∩
        (fun p : ℂ × ℂ => ‖p.2 / p.1 - (c₀ : ℂ)‖) ⁻¹' Set.Iio δ₀) ∩
        {p : ℂ × ℂ | |(p.2 - (c₀ : ℂ) * p.1).re| < δ₀ * p.1.re} := by
    ext p
    simp only [mixedComparableDomain, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Iio]
    tauto
  rw [heq]
  exact hA.inter hB

/-- Coefficient boxes of the mixed passage are open for all real radii. -/
private theorem mixedCentral_isOpen_box (rE rv reta : ℝ) :
    IsOpen (mixedCoefficientBox S rE rv reta) := by
  have hleft : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < rE} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.1‖ < rE} =
        (fun x : MixedCoefficientPoint S => x.1) ⁻¹'
          Metric.ball (0 : ComplexSpace S.left.count) rE by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage continuous_fst
  have hright : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.2.1‖ < rE} =
        (fun x : MixedCoefficientPoint S => x.2.1) ⁻¹'
          Metric.ball (0 : ComplexSpace S.right.count) rE by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage (continuous_fst.comp continuous_snd)
  have hstate : IsOpen {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rv} =
        (fun x : MixedCoefficientPoint S => x.2.2.1) ⁻¹'
          Metric.ball (S.stateCenter : ℂ) rv by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hparameter : IsOpen
      {x : MixedCoefficientPoint S | ‖x.2.2.2 - complexify S.parameterCenter‖ < reta} := by
    rw [show {x : MixedCoefficientPoint S | ‖x.2.2.2 - complexify S.parameterCenter‖ < reta} =
        (fun x : MixedCoefficientPoint S => x.2.2.2) ⁻¹'
          Metric.ball (complexify S.parameterCenter) reta by
      ext x
      simp [Metric.mem_ball, dist_eq_norm]]
    exact Metric.isOpen_ball.preimage
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  unfold mixedCoefficientBox
  simpa only [Set.setOf_and] using hleft.inter (hright.inter (hstate.inter hparameter))

private theorem mixedCentral_continuous_complexOrdinaryPart :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

private theorem mixedCentral_isOpen_ordinaryDomain {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) : IsOpen (MixedChartData.ordinaryDomain Y) := by
  unfold MixedChartData.ordinaryDomain
  exact ((E.domain_open.inter (Y.clock 0).domain_open).inter (Y.clock 1).domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)

private theorem mixedCentral_mem_ordinaryDomain {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) {w : ComplexSpace n} (hw : w ∈ MixedChartData.ordinaryDomain Y) :
    w ∈ E.domain ∧ w ∈ (Y.clock 0).domain ∧ w ∈ (Y.clock 1).domain ∧
      ∀ j : Fin a, w ∈ (Y.bounded j).domain := by
  unfold MixedChartData.ordinaryDomain at hw
  exact ⟨hw.1.1.1, hw.1.1.2, hw.1.2, Set.mem_iInter.mp hw.2⟩

private theorem mixedCentral_continuousOn_background :
    ContinuousOn (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x))
      (complexOrdinaryPart ⁻¹' E.domain) := by
  rw [continuousOn_pi]
  intro l
  exact (E.background_analytic l).continuousOn.comp
    (mixedCentral_continuous_complexOrdinaryPart.continuousOn
      (s := complexOrdinaryPart ⁻¹' E.domain))
    fun _ hx => hx

private theorem mixedCentral_flagScaleStep_free (Bg : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F Bg X Z i = X (Classical.choose h) := by
  have hstep : flagScaleStep F Bg X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := by
    classical
    rfl
  rw [hstep, dif_pos h]

private theorem mixedCentral_flagScaleStep_dependent (Bg : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) {i : Fin m} (h : i ∉ Set.range F.freeNode) :
    flagScaleStep F Bg X Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i) := by
  have hstep : flagScaleStep F Bg X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := by
    classical
    rfl
  rw [hstep, dif_neg h]

private theorem mixedCentral_continuousOn_flagScaleStep {Z : ComplexSpace (n + k) → Fin m → ℂ}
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
    exact mixedCentral_flagScaleStep_free (E.background (complexOrdinaryPart x))
      (complexFreePart x) (Z x) hi
  · have hexp : ContinuousOn
        (fun x => Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z x j +
          E.background (complexOrdinaryPart x) i))
        (complexOrdinaryPart ⁻¹' E.domain) := by
      refine Complex.continuous_exp.comp_continuousOn ?_
      refine ContinuousOn.add ?_ ?_
      · refine continuousOn_finsetSum Finset.univ fun j _ => ?_
        exact ((continuous_apply j).comp_continuousOn hZ).const_mul (F.coefficient i j : ℂ)
      · exact (continuous_apply i).comp_continuousOn mixedCentral_continuousOn_background
    refine hexp.congr ?_
    intro x _hx
    exact mixedCentral_flagScaleStep_dependent (E.background (complexOrdinaryPart x))
      (complexFreePart x) (Z x) hi

private theorem mixedCentral_continuousOn_flagScaleIter (r : ℕ) :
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
    refine (mixedCentral_continuousOn_flagScaleStep ih).congr fun x _ => ?_
    exact Function.iterate_succ_apply'
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)) r
      (0 : Fin m → ℂ)

private theorem mixedCentral_continuousOn_flagComplexClock {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c)) {s : Set (ComplexSpace (n + k))}
    (hso : s ⊆ complexOrdinaryPart ⁻¹' o.domain)
    (hscales : ContinuousOn (fun x : ComplexSpace (n + k) => flagScales E x) s) :
    ContinuousOn (fun x => flagComplexClock E c o x) s := by
  unfold flagComplexClock
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_finsetSum Finset.univ fun l _ => ?_
    exact ((continuous_apply l).comp_continuousOn hscales).const_mul
      (clockCoefficients c l : ℂ)
  · refine o.analytic.continuousOn.comp
      (mixedCentral_continuous_complexOrdinaryPart.continuousOn (s := s)) ?_
    intro x hx
    exact hso hx

/-- The chart point is continuous on the open ordinary preimage of the chart domain. -/
private theorem mixedCentral_continuousOn_chartPoint {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) :
    ContinuousOn Y.point (complexOrdinaryPart ⁻¹' MixedChartData.ordinaryDomain Y) := by
  let s : Set (ComplexSpace (n + k)) := complexOrdinaryPart ⁻¹' MixedChartData.ordinaryDomain Y
  have hsub : s ⊆ complexOrdinaryPart ⁻¹' E.domain := fun x hx =>
    (mixedCentral_mem_ordinaryDomain Y (w := complexOrdinaryPart x) hx).1
  have hscales : ContinuousOn (fun x : ComplexSpace (n + k) => flagScales E x) s := by
    refine ((mixedCentral_continuousOn_flagScaleIter (E := E) m).mono hsub).congr ?_
    intro x _
    rfl
  have h0 : ContinuousOn (fun x => flagComplexClock E (A.clockExpression 0) (Y.clock 0) x) s :=
    mixedCentral_continuousOn_flagComplexClock (A.clockExpression 0) (Y.clock 0)
      (fun x hx => (mixedCentral_mem_ordinaryDomain Y (w := complexOrdinaryPart x) hx).2.1) hscales
  have h1 : ContinuousOn (fun x => flagComplexClock E (A.clockExpression 1) (Y.clock 1) x) s :=
    mixedCentral_continuousOn_flagComplexClock (A.clockExpression 1) (Y.clock 1)
      (fun x hx => (mixedCentral_mem_ordinaryDomain Y (w := complexOrdinaryPart x) hx).2.2.1)
      hscales
  have hbounded : ∀ j : Fin a,
      ContinuousOn (fun x => (Y.bounded j).value (complexOrdinaryPart x)) s := by
    intro j
    refine (Y.bounded j).analytic.continuousOn.comp
      (mixedCentral_continuous_complexOrdinaryPart.continuousOn (s := s)) ?_
    intro x hx
    exact (mixedCentral_mem_ordinaryDomain Y (w := complexOrdinaryPart x) hx).2.2.2 j
  have hlayout : ContinuousOn
      (fun x => (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))).2) s := by
    have hsum : ContinuousOn
        (fun x => mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))) s := by
      unfold mixedComplexLayout
      refine continuousOn_finsetSum Finset.univ fun j _ => ?_
      exact (hbounded j).smul
        (continuousOn_const : ContinuousOn
          (fun _ : ComplexSpace (n + k) => mixedDirection (C.layout (Pi.single j (1 : ℝ)))) s)
    exact continuous_snd.comp_continuousOn hsum
  unfold MixedChartData.point
  exact (h0.prodMk h1).prodMk hlayout

/- Proof sketch. As `isOpen_layerCentralDomain` (Pending/LayerCentralOpen.lean): preimage of the open comparable domain and
coefficient box under the continuous point map on the open ordinary domain (flag scales, clock extensions and bounded
extensions are continuous there; `mixedComparableDomain` is open: `clockSector` open, the ratio and detuning conditions open where
`p.1 ≠ 0`, which holds in the sector). -/
theorem isOpen_mixedCentralDomain {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) : IsOpen (mixedCentralDomain P Y) := by
  have hs : IsOpen (complexOrdinaryPart ⁻¹' MixedChartData.ordinaryDomain Y :
      Set (ComplexSpace (n + k))) :=
    (mixedCentral_isOpen_ordinaryDomain Y).preimage mixedCentral_continuous_complexOrdinaryPart
  have hT : IsOpen (mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius)) :=
    (mixedCentral_isOpen_comparableDomain c₀ P.threshold P.slope P.ratioRadius).prod
      (mixedCentral_isOpen_box _ _ _)
  have heq : mixedCentralDomain P Y =
      (complexOrdinaryPart ⁻¹' MixedChartData.ordinaryDomain Y) ∩
        (Y.point ⁻¹' (mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
          mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
            (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius))) := by
    ext x
    rfl
  rw [heq]
  exact (mixedCentral_continuousOn_chartPoint Y).isOpen_inter_preimage hs hT

private theorem mixedCentral_analyticAt_complexOrdinaryPart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem mixedCentral_analyticAt_complexFreePart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

private theorem mixedCentral_analyticAt_flagScaleTransition (F : FlagSignature m k)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun q => (q.1, flagScaleStep F q.1.1 q.1.2 q.2)) q := by
  apply AnalyticAt.prod
  · exact analyticAt_fst
  · apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2 i) q
    by_cases hi : i ∈ Set.range F.freeNode
    · have hX : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.2) q := analyticAt_snd.comp analyticAt_fst
      have hXi := (analyticAt_pi_iff.mp hX) (Classical.choose hi)
      simpa [flagScaleStep, hi] using hXi
    · have hB : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.1) q := analyticAt_fst.comp analyticAt_fst
      have hZ : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.2) q := analyticAt_snd
      have hsum : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          ∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) q :=
        Finset.analyticAt_fun_sum _ fun j _ =>
          analyticAt_const.mul ((analyticAt_pi_iff.mp hZ) j)
      have hdep : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) q := by
        exact (hsum.add ((analyticAt_pi_iff.mp hB) i)).cexp
      simpa [flagScaleStep, hi] using hdep

private theorem mixedCentral_analyticAt_flagScaleTransition_iter (F : FlagSignature m k) (r : ℕ)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ
      (fun z => (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] z) q := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change AnalyticAt ℂ (fun z => T^[r] z) q
  induction r with
  | zero =>
      change AnalyticAt ℂ id q
      exact analyticAt_id
  | succ r ih =>
      have heq : (fun z => T^[Nat.succ r] z) = (fun z => T (T^[r] z)) := by
        funext z
        exact Function.iterate_succ_apply' T r z
      rw [heq]
      exact (mixedCentral_analyticAt_flagScaleTransition F (T^[r] q)).comp ih

private theorem mixedCentral_flagScaleTransition_iter_fst (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).1 = p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).1 = p
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      simp [T, ih]

private theorem mixedCentral_flagScaleTransition_iter_snd (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).2 =
      (flagScaleStep F p.1 p.2)^[r] 0 := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).2 = (flagScaleStep F p.1 p.2)^[r] 0
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [T]
      rw [mixedCentral_flagScaleTransition_iter_fst F r p, ih]

private theorem mixedCentral_analyticAt_flagScaleVector (F : FlagSignature m k)
    (p : ComplexSpace m × ComplexSpace k) :
    AnalyticAt ℂ (fun z : ComplexSpace m × ComplexSpace k => flagScaleVector F z.1 z.2) p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  let embed : (ComplexSpace m × ComplexSpace k) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun z => (z, 0)
  have hembed : AnalyticAt ℂ embed p := by
    change AnalyticAt ℂ (fun z => (z, (0 : ComplexSpace m))) p
    exact analyticAt_id.prod analyticAt_const
  have hiter := mixedCentral_analyticAt_flagScaleTransition_iter F m (p, (0 : ComplexSpace m))
  have hcompMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) p :=
    AnalyticAt.comp
      (g := fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q)
      (f := embed) (x := p) hiter hembed
  have hcompEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) =
        (fun z => T^[m] (z, 0)) := by
    funext z
    rfl
  have hcomp : AnalyticAt ℂ (fun z => T^[m] (z, 0)) p := by
    rw [← hcompEq]
    exact hcompMap
  have houtMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) p := analyticAt_snd.comp hcomp
  have houtEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) = (fun z => (T^[m] (z, 0)).2) := by
    funext z
    rfl
  have hout : AnalyticAt ℂ (fun z => (T^[m] (z, 0)).2) p := by
    rw [← houtEq]
    exact houtMap
  have heq : (fun z : ComplexSpace m × ComplexSpace k => (T^[m] (z, 0)).2) =
      (fun z => flagScaleVector F z.1 z.2) := by
    funext z
    simpa [flagScaleVector] using mixedCentral_flagScaleTransition_iter_snd F m z
  rw [← heq]
  exact hout

private theorem mixedCentral_analyticAt_flagScales (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  have hbackground : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w)
      (complexOrdinaryPart x) := by
    apply analyticAt_pi_iff.mpr
    intro l
    exact E.background_analytic l _ hx
  have hinput : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) x :=
    (hbackground.comp (mixedCentral_analyticAt_complexOrdinaryPart x)).prod
      (mixedCentral_analyticAt_complexFreePart x)
  let z₀ : ComplexSpace m × ComplexSpace k :=
    (E.background (complexOrdinaryPart x), complexFreePart x)
  have hscaleMap : AnalyticAt ℂ
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) x :=
    AnalyticAt.comp
      (g := fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2)
      (f := fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) (x := x)
      (mixedCentral_analyticAt_flagScaleVector F z₀) hinput
  have hscaleEq :
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) =
        (fun z : ComplexSpace (n + k) =>
          flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) := by
    funext z
    rfl
  have hscale : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) x := by
    rw [← hscaleEq]
    exact hscaleMap
  simpa [flagScales] using hscale

private theorem mixedCentral_analyticAt_flagComplexClock {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c)) (x : ComplexSpace (n + k))
    (hE : complexOrdinaryPart x ∈ E.domain) (ho : complexOrdinaryPart x ∈ o.domain) :
    AnalyticAt ℂ (fun z => flagComplexClock E c o z) x := by
  have hscales := mixedCentral_analyticAt_flagScales x hE
  have hsum : AnalyticAt ℂ (fun z : ComplexSpace (n + k) =>
      ∑ l : Fin m, (clockCoefficients c l : ℂ) * flagScales E z l) x :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)
  have hrest : AnalyticAt ℂ (fun z : ComplexSpace (n + k) => o.value (complexOrdinaryPart z)) x :=
    (o.analytic _ ho).comp (mixedCentral_analyticAt_complexOrdinaryPart x)
  unfold flagComplexClock
  exact hsum.add hrest

/-- The chart point is analytic at every point whose ordinary part lies in the chart domain. -/
private theorem mixedCentral_analyticAt_chartPoint {A : PrimitiveFlagMap (.mixed S C) D}
    (Y : MixedChartData A E) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ MixedChartData.ordinaryDomain Y) :
    AnalyticAt ℂ (fun z => Y.point z) x := by
  obtain ⟨hE, hc0, hc1, hbounded⟩ :=
    mixedCentral_mem_ordinaryDomain Y (w := complexOrdinaryPart x) hx
  have hclock0 := mixedCentral_analyticAt_flagComplexClock (A.clockExpression 0) (Y.clock 0) x hE hc0
  have hclock1 := mixedCentral_analyticAt_flagComplexClock (A.clockExpression 1) (Y.clock 1) x hE hc1
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) => fun j : Fin a => (Y.bounded j).value (complexOrdinaryPart z)) x := by
    apply analyticAt_pi_iff.mpr
    intro j
    exact ((Y.bounded j).analytic _ (hbounded j)).comp (mixedCentral_analyticAt_complexOrdinaryPart x)
  let layoutCLM : ComplexSpace a →L[ℂ] (ℂ × ℂ) × MixedCoefficientPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := mixedComplexLayout C
        map_add' := by
          intro x y
          simp [mixedComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [mixedComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))) x :=
    (layoutCLM.analyticAt _).comp hboundedValues
  have hlayoutSnd : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2) x :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ
    (fun z : ComplexSpace (n + k) =>
      ((flagComplexClock E (A.clockExpression 0) (Y.clock 0) z,
          flagComplexClock E (A.clockExpression 1) (Y.clock 1) z),
        (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2)) x
  exact (hclock0.prod hclock1).prod hlayoutSnd

/-- Coefficient points of the central box lie in the doubled box, since a norm bound
`‖w‖ < 5/4 r` forces `r ≥ 0` and then `5/4 r ≤ 2 r`. -/
private theorem mixedCentral_box_subset {r₁ r₂ r₃ : ℝ} {x : MixedCoefficientPoint S}
    (hx : x ∈ mixedCoefficientBox S (5 / 4 * r₁) (5 / 4 * r₂) (5 / 4 * r₃)) :
    x ∈ mixedCoefficientBox S (2 * r₁) (2 * r₂) (2 * r₃) := by
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hx ⊢
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
  exact ⟨by linarith [norm_nonneg x.1], by linarith [norm_nonneg x.2.1],
    by linarith [norm_nonneg (x.2.2.1 - (S.stateCenter : ℂ))],
    by linarith [norm_nonneg (x.2.2.2 - complexify S.parameterCenter)]⟩

/-- The passage jet is analytic at every point of the open comparable domain times the
doubled box: the jet is the iterated Fréchet derivative of the analytic output. -/
private theorem mixedCentral_analyticAt_complexJet {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (word : List (Fin a))
    (p : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hp : p ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius)) :
    AnalyticAt ℂ (fun z => mixedComplexJet P C word z) p := by
  induction word with
  | nil =>
      change AnalyticAt ℂ (Function.uncurry P.output) p
      exact P.analytic p hp
  | cons j rest ih =>
      have hderiv : AnalyticAt ℂ (fderiv ℂ (fun z => mixedComplexJet P C rest z)) p :=
        ih.fderiv
      let evalCLM : (((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))
      have hEvalAt := (evalCLM.analyticAt
        (fderiv ℂ (fun z => mixedComplexJet P C rest z) p)).comp hderiv
      have hEvalEq :
          (evalCLM ∘ fderiv ℂ (fun z => mixedComplexJet P C rest z)) =
            (fun z => (fderiv ℂ (fun z => mixedComplexJet P C rest z) z)
              (mixedDirection (C.layout (Pi.single j 1)))) := by
        funext z
        simp [evalCLM]
      rw [hEvalEq] at hEvalAt
      exact hEvalAt

/- Proof sketch. As `analyticOnNhd_layerCentral` (Pending/LayerCentralAnalytic.lean): `mixedComplexJet P C word` is analytic
on the comparable domain times the doubled box (iterated `fderiv` of the analytic `uncurry P.output`, `P.analytic`), and the
point map is holomorphic on the ordinary domain (`analyticOnNhd_flagScales`, clock and bounded extensions, the linear
`mixedComplexLayout`). -/
theorem analyticOnNhd_mixedCentral {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (fun x => mixedComplexJet P C word (Y.point x)) (mixedCentralDomain P Y) := by
  intro x hx
  obtain ⟨hordinary, hcomp, hbox⟩ := hx
  have hpoint := mixedCentral_analyticAt_chartPoint Y x hordinary
  have hmem : Y.point x ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius) :=
    Set.mk_mem_prod hcomp (mixedCentral_box_subset hbox)
  have hjet := mixedCentral_analyticAt_complexJet (C := C) P word (Y.point x) hmem
  exact hjet.comp hpoint

end Hilbert16.MixedLayers
