import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.ColumnCertificate.RawAnalytic
import Hilbert16.MixedLayers.Charge.Pending.Sources
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.Retest.FormalArray
/-! # Vanishing raw sources on arbitrary requests of charge charts -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Transport of holomorphy along an equality of lifted functions. -/
private theorem analytic_of_eq_analytic {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (hgh : g = h)
    (hh : ∀ r, AnalyticOnNhd ℂ (h.value r) (h.domain r)) :
    ∀ r, AnalyticOnNhd ℂ (g.value r) (g.domain r) := by
  intro r
  cases hgh
  exact hh r

/-- A free node of the triangular scale system takes the free coordinate. -/
private theorem flagScaleStep_apply_free (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) (i : Fin m) (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F B X Z i = X (Classical.choose h) := by
  simp only [flagScaleStep, dif_pos h]

/-- A dependent node of the triangular scale system is the exponential of its linear relation. -/
private theorem flagScaleStep_apply_dep (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) (i : Fin m) (h : i ∉ Set.range F.freeNode) :
    flagScaleStep F B X Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
  simp only [flagScaleStep, dif_neg h]

/-- Each iterate of the triangular scale system is holomorphic at a point whose ordinary part
lies in the chart domain. -/
private theorem flagScaleIterate_analyticAt (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ E.domain) (t : ℕ) (i : Fin m) :
    AnalyticAt ℂ (fun y : ComplexSpace (n + k) =>
      (flagScaleStep F (E.background (complexOrdinaryPart y)) (complexFreePart y))^[t] 0 i) x := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, Pi.zero_apply]
    exact analyticAt_const
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    by_cases h : i ∈ Set.range F.freeNode
    · simp only [flagScaleStep_apply_free _ _ _ i h]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
        (Fin.natAdd n (Classical.choose h))).analyticAt x
    · simp only [flagScaleStep_apply_dep _ _ _ i h]
      have hsum : AnalyticAt ℂ (fun y : ComplexSpace (n + k) => ∑ j : Fin m,
          (F.coefficient i j : ℂ) * ((flagScaleStep F (E.background (complexOrdinaryPart y))
            (complexFreePart y))^[t] 0) j) x :=
        Finset.analyticAt_fun_sum Finset.univ (fun j _ => analyticAt_const.mul (ih j))
      have hB : AnalyticAt ℂ (fun y : ComplexSpace (n + k) =>
          E.background (complexOrdinaryPart y) i) x :=
        analyticOnNhd_comp_complexOrdinaryPart (E.background_analytic i) x hx
      exact (hsum.add hB).cexp'

/-- Each complex flag scale is holomorphic on the preimage of the chart domain. -/
private theorem flagScales_analyticOnNhd_ordinary (E : FlagChartExtension D) (i : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => flagScales E x i)
      {x | complexOrdinaryPart x ∈ E.domain} := by
  intro x hx
  exact flagScaleIterate_analyticAt E x hx m i

/-- A complex flag clock is holomorphic where its ordinary parts lie in the chart and clock domains. -/
private theorem flagComplexClock_analyticAt {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (E : FlagChartExtension D) (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c)) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ E.domain) (ho : complexOrdinaryPart x ∈ o.domain) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => flagComplexClock E c o z) x := by
  unfold flagComplexClock
  exact (Finset.analyticAt_fun_sum Finset.univ (fun l _ =>
      analyticAt_const.mul (flagScales_analyticOnNhd_ordinary E l x hx))).add
    (analyticOnNhd_comp_complexOrdinaryPart o.analytic x ho)

/-- The chart point of a point of the ordinary domain is holomorphic there. -/
private theorem chartPoint_analyticAt {E : FlagChartExtension D} (Y : MixedChartData A E)
    (x : ComplexSpace (n + k)) (hO : complexOrdinaryPart x ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => Y.point z) x := by
  simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hO
  obtain ⟨⟨⟨hE, hc0⟩, hc1⟩, hb⟩ := hO
  have hLayout : AnalyticAt ℂ (fun z : ComplexSpace (n + k) =>
      mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))) x := by
    unfold mixedComplexLayout
    exact Finset.analyticAt_fun_sum Finset.univ (fun j _ =>
      (analyticOnNhd_comp_complexOrdinaryPart (Y.bounded j).analytic x (hb j)).smul analyticAt_const)
  have hbnd : AnalyticAt ℂ (fun z : ComplexSpace (n + k) =>
      (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2) x :=
    analyticAt_snd.comp hLayout
  exact ((flagComplexClock_analyticAt E (A.clockExpression 0) (Y.clock 0) x hE hc0).prod
    (flagComplexClock_analyticAt E (A.clockExpression 1) (Y.clock 1) x hE hc1)).prod hbnd

/-- The complex jet of the passage along any ambient word is holomorphic on the doubled comparable box. -/
private theorem mixedComplexJet_analyticAt {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) (word : List (Fin a)) :
    ∀ p ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
        mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius),
      AnalyticAt ℂ (mixedComplexJet P C word) p := by
  induction word with
  | nil =>
    intro p hp
    exact P.analytic p hp
  | cons j rest ih =>
    intro p hp
    have hv : AnalyticAt ℂ (fun q => fderiv ℂ (mixedComplexJet P C rest) q
        (mixedDirection (C.layout (Pi.single j 1)))) p :=
      ((ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).analyticAt
        (fderiv ℂ (mixedComplexJet P C rest) p)).comp (ih p hp).fderiv
    exact hv

/-- A five-quarters coefficient box lies in the doubled coefficient box. -/
private theorem box_five_quarters_le_two {S : MixedSpec} {amp inR parR : ℝ}
    {z : MixedCoefficientPoint S}
    (hz : z ∈ mixedCoefficientBox S (5 / 4 * amp) (5 / 4 * inR) (5 / 4 * parR)) :
    z ∈ mixedCoefficientBox S (2 * amp) (2 * inR) (2 * parR) := by
  simp only [mixedCoefficientBox, Set.mem_setOf_eq] at hz ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hz
  exact ⟨by linarith [norm_nonneg z.1], by linarith [norm_nonneg z.2.1],
    by linarith [norm_nonneg (z.2.2.1 - (S.stateCenter : ℂ))],
    by linarith [norm_nonneg (z.2.2.2 - complexify S.parameterCenter)]⟩

/-- The central function of a holomorphic chart is holomorphic on its central domain. -/
private theorem mixedCentral_analyticOnNhd {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (P : MixedComparablePassage G c₀) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (word : List (Fin a)) :
    AnalyticOnNhd ℂ (fun x => mixedComplexJet P C word (Y.point x)) (mixedCentralDomain P Y) := by
  intro x hx
  obtain ⟨hO, hP, hQ⟩ := hx
  have hmem : Y.point x ∈ mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius) :=
    Set.mem_prod.mpr ⟨hP, box_five_quarters_le_two hQ⟩
  exact (mixedComplexJet_analyticAt P word (Y.point x) hmem).comp (chartPoint_analyticAt Y x hO)

/-- The prefix raw function of a charge chart is holomorphic. -/
private theorem prefixRaw_analyticOnNhd (X : MixedChargeChart G c₀ word A)
    (sign : Bool) (α : PacketLabel m) :
    ∀ r, AnalyticOnNhd ℂ ((X.prefixRaw sign α).value r) ((X.prefixRaw sign α).domain r) := by
  by_cases hlead : α.1.val ≤ (mixedLeadNode A).val
  · have hprefix : X.prefixRaw sign α = mixedCentral X.passage X.data word := by
      unfold MixedChargeChart.prefixRaw
      rw [if_pos hlead]
    exact analytic_of_eq_analytic hprefix (by
      intro r
      simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using
        (mixedCentral_analyticOnNhd X.passage X.data word))
  · by_cases hcharge : 0 ≤ mixedLeadCharge A α.2
    · have hprefix : X.prefixRaw sign α = ExactZeroCharts.holomorphicLiftedFunction
          (FlagLift F) (n + k) ((X.rawPres _ hcharge).extractDomain α.1.val)
          ((X.rawPres _ hcharge).extract α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2)
          ((X.rawPres _ hcharge).isOpen_extractDomain α.1.val)
          ((X.rawPres _ hcharge).analyticOnNhd_extract α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2) := by
        unfold MixedChargeChart.prefixRaw
        rw [if_neg hlead, dif_pos hcharge]
      exact analytic_of_eq_analytic hprefix (by
        intro r
        simpa only [ExactZeroCharts.holomorphicLiftedFunction] using
          (X.rawPres _ hcharge).analyticOnNhd_extract α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2)
    · have hprefix : X.prefixRaw sign α = zeroLifted (FlagLift F) (n + k) := by
        unfold MixedChargeChart.prefixRaw
        rw [if_neg hlead, dif_neg hcharge]
      exact analytic_of_eq_analytic hprefix (by
        intro r
        simpa [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ComplexSpace (n + k) => (0 : ℂ)) Set.univ))

/-- Every raw representative of a charge chart is holomorphic. -/
private theorem raw_analyticOnNhd (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (sign : Bool) (α : PacketLabel m) :
    ∀ r, AnalyticOnNhd ℂ
      ((((X.jet array).toCore X.nodes_pos).raw sign α).value r)
      ((((X.jet array).toCore X.nodes_pos).raw sign α).domain r) := by
  let J := X.jet array
  change ∀ r, AnalyticOnNhd ℂ
    ((mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α).value r)
    ((mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α).domain r)
  by_cases hroot : α.1 = 0
  · have hraw : mixedRaw (mixedCentral X.passage X.data word)
        J.tree X.prefixRaw sign α = mixedCentral X.passage X.data word := by
      unfold mixedRaw
      rw [if_pos hroot]
    exact analytic_of_eq_analytic hraw (by
      intro r
      simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using
        (mixedCentral_analyticOnNhd X.passage X.data word))
  · by_cases habsent : labelAbsent J.tree sign α
    · have hraw : mixedRaw (mixedCentral X.passage X.data word)
          J.tree X.prefixRaw sign α = zeroLifted (FlagLift F) (n + k) := by
        unfold mixedRaw
        rw [if_neg hroot, if_pos habsent]
      exact analytic_of_eq_analytic hraw (by
        intro r
        simpa [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ComplexSpace (n + k) => (0 : ℂ)) Set.univ))
    · by_cases hleaf : α.1 = Fin.last m
      · have hraw : mixedRaw (mixedCentral X.passage X.data word)
            J.tree X.prefixRaw sign α =
            ordinaryCoefficientLift
              (flagCoefficient ((J.tree.array sign).coeff
                (exponentOfCoordinates m (leafExponent α hleaf)))) (FlagLift F) := by
          unfold mixedRaw
          rw [if_neg hroot, if_neg habsent, dif_pos hleaf]
        exact analytic_of_eq_analytic hraw (by
          intro r
          let arr := J.tree.array sign
          let coeff := arr.coeff (exponentOfCoordinates m (leafExponent α hleaf))
          let c := flagCoefficient coeff
          simpa [ordinaryCoefficientLift, arr, coeff, c,
            ExactZeroCharts.holomorphicLiftedFunction] using
            (analyticOnNhd_comp_complexOrdinaryPart c.analytic))
      · have hraw : mixedRaw (mixedCentral X.passage X.data word)
            J.tree X.prefixRaw sign α = X.prefixRaw sign α := by
          unfold mixedRaw
          rw [if_neg hroot, if_neg habsent, dif_neg hleaf]
        exact analytic_of_eq_analytic hraw
          (prefixRaw_analyticOnNhd X sign α)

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
