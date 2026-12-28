import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem continuous_complexOrdinaryPart :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

private theorem mixedSmallPassage_threshold_pos {G : MixedTreeCoefficients S}
    (P : MixedSmallPassage G) : 0 < P.threshold := by
  have hmul : (64 : ℝ) ≤ 64 * P.offset := by
    have h0 : (0 : ℝ) ≤ 64 := by norm_num
    simpa using mul_le_mul_of_nonneg_left P.offset_large h0
  linarith [P.threshold_large]

private theorem isOpen_ltOn {f g : ℂ × ℂ → ℝ} {U : Set (ℂ × ℂ)}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hU : IsOpen U) :
    IsOpen (U ∩ {p | f p < g p}) := by
  have hdiff : ContinuousOn (fun p => g p - f p) U := hg.sub hf
  have hopen : IsOpen (U ∩ (fun p => g p - f p) ⁻¹' Set.Ioi (0 : ℝ)) :=
    hdiff.isOpen_inter_preimage hU isOpen_Ioi
  have heq : U ∩ {p | f p < g p} = U ∩ (fun p => g p - f p) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    exact and_congr_right fun _ => sub_pos.symm
  exact heq.symm ▸ hopen

private theorem isOpen_mixedFastPolygonClocks {T : ℝ} (hT : 0 < T) (K δ : ℝ) :
    IsOpen (mixedFastPolygonClocks T K δ) := by
  let U : Set (ℂ × ℂ) := {p | 0 < p.1.re}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hlog : ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.1‖) U := by
    refine Real.continuousOn_log.comp
      ((continuous_norm.comp continuous_fst).continuousOn (s := U)) ?_
    intro p hp
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    change ‖p.1‖ ≠ 0
    rw [norm_ne_zero_iff]
    intro hz
    have hp' : 0 < p.1.re := by simpa [U, Set.mem_ofPred_eq] using hp
    rw [hz, Complex.zero_re] at hp'
    exact lt_irrefl (0 : ℝ) hp'
  have hlog1 : ContinuousOn (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1)) U :=
    (hlog.add continuousOn_const).const_mul K
  have hre1 : ContinuousOn (fun p : ℂ × ℂ => p.1.re) U :=
    (Complex.continuous_re.comp continuous_fst).continuousOn
  have hre2 : ContinuousOn (fun p : ℂ × ℂ => p.2.re) U :=
    (Complex.continuous_re.comp continuous_snd).continuousOn
  have hTconst : ContinuousOn (fun _ : ℂ × ℂ => T) U := continuousOn_const
  have hconj : ContinuousOn (fun p : ℂ × ℂ => (p.2 * (starRingEnd ℂ) p.1).re) U := by
    have hstar : Continuous (fun z : ℂ => (starRingEnd ℂ) z) := by
      have heq : (fun z : ℂ => (starRingEnd ℂ) z) = (star : ℂ → ℂ) := by
        funext z
        exact starRingEnd_apply z
      exact heq.symm ▸ continuous_star
    exact (Complex.continuous_re.comp
      (continuous_snd.mul (hstar.comp continuous_fst))).continuousOn
  have hleft : ContinuousOn (fun p : ℂ × ℂ => -δ * (‖p.1‖ + ‖p.2‖)) U :=
    (by fun_prop : Continuous fun p : ℂ × ℂ => -δ * (‖p.1‖ + ‖p.2‖)).continuousOn
  have hprod : ContinuousOn (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1) * ‖p.2‖) U :=
    hlog1.mul ((continuous_norm.comp continuous_snd).continuousOn (s := U))
  have hright : ContinuousOn
      (fun p : ℂ × ℂ => ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)) U :=
    (by fun_prop : Continuous fun p : ℂ × ℂ => ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)).continuousOn
  have h1 := isOpen_ltOn hTconst hre1 hU
  have h2 := isOpen_ltOn hTconst hre2 hU
  have h3 := isOpen_ltOn hlog1 hre1 hU
  have h4 := isOpen_ltOn hleft hconj hU
  have h5 := isOpen_ltOn hprod hright hU
  let S1 : Set (ℂ × ℂ) := U ∩ {p | T < p.1.re}
  let S2 : Set (ℂ × ℂ) := U ∩ {p | T < p.2.re}
  let S3 : Set (ℂ × ℂ) := U ∩ {p | K * (Real.log ‖p.1‖ + 1) < p.1.re}
  let S4 : Set (ℂ × ℂ) := U ∩ {p | -δ * (‖p.1‖ + ‖p.2‖) < (p.2 * (starRingEnd ℂ) p.1).re}
  let S5 : Set (ℂ × ℂ) := U ∩ {p | K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ <
    ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)}
  have hopen : IsOpen ((((S1 ∩ S2) ∩ S3) ∩ S4) ∩ S5) :=
    (((h1.inter h2).inter h3).inter h4).inter h5
  have heq : mixedFastPolygonClocks T K δ = (((S1 ∩ S2) ∩ S3) ∩ S4) ∩ S5 := by
    ext p
    simp only [mixedFastPolygonClocks, S1, S2, S3, S4, S5, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hp1, hp2, hp3, hp4, hp5⟩
      have hpU : 0 < p.1.re := lt_trans hT hp1
      exact ⟨⟨⟨⟨⟨hpU, hp1⟩, ⟨hpU, hp2⟩⟩, ⟨hpU, hp3⟩⟩, ⟨hpU, hp4⟩⟩, ⟨hpU, hp5⟩⟩
    · rintro ⟨⟨⟨⟨⟨_, hp1⟩, ⟨_, hp2⟩⟩, ⟨_, hp3⟩⟩, ⟨_, hp4⟩⟩, ⟨_, hp5⟩⟩
      exact ⟨hp1, hp2, hp3, hp4, hp5⟩
  rw [heq]
  exact hopen

/-- The small clocks are the polygon clocks cut by two strict slope inequalities. -/
private theorem isOpen_mixedSmallClocks {T : ℝ} (hT : 0 < T) (K δ : ℝ) :
    IsOpen (mixedSmallClocks S T K δ) := by
  have hpoly : IsOpen (mixedFastPolygonClocks T K δ) :=
    isOpen_mixedFastPolygonClocks hT K δ
  have hnorm : IsOpen {p : ℂ × ℂ | ‖p.2‖ < δ * mixedSmallSlope S * ‖p.1‖} :=
    isOpen_lt (continuous_norm.comp continuous_snd)
      ((continuous_const : Continuous fun _ : ℂ × ℂ => δ * mixedSmallSlope S).mul
        (continuous_norm.comp continuous_fst))
  have hre : IsOpen {p : ℂ × ℂ | p.2.re < δ * mixedSmallSlope S * p.1.re} :=
    isOpen_lt (Complex.continuous_re.comp continuous_snd)
      ((continuous_const : Continuous fun _ : ℂ × ℂ => δ * mixedSmallSlope S).mul
        (Complex.continuous_re.comp continuous_fst))
  have heq : mixedSmallClocks S T K δ =
      mixedFastPolygonClocks T K δ ∩
        {p : ℂ × ℂ | ‖p.2‖ < δ * mixedSmallSlope S * ‖p.1‖} ∩
        {p : ℂ × ℂ | p.2.re < δ * mixedSmallSlope S * p.1.re} := by
    ext p
    simp only [mixedSmallClocks, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hn, hr⟩
      exact ⟨⟨hp, hn⟩, hr⟩
    · rintro ⟨⟨hp, hn⟩, hr⟩
      exact ⟨hp, hn, hr⟩
  rw [heq]
  exact (hpoly.inter hnorm).inter hre

section

variable {E : FlagChartExtension D}

/-- A free node of one triangular scale step reads the corresponding free coordinate. -/
private theorem flagScaleStep_free (Bg : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F Bg X Z i = X (Classical.choose h) := by
  have hstep : flagScaleStep F Bg X Z i =
      (if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
        else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + Bg i)) := by
    classical
    rfl
  rw [hstep, dite_eq_left h]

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
  rw [hstep, dite_eq_right h]

private theorem continuousOn_background :
    ContinuousOn (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x))
      (complexOrdinaryPart ⁻¹' E.domain) := by
  rw [continuousOn_pi]
  intro l
  exact (E.background_analytic l).continuousOn.comp
    (continuous_complexOrdinaryPart.continuousOn (s := complexOrdinaryPart ⁻¹' E.domain))
    fun _ hx => hx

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
    refine ContinuousOn.congr (continuousOn_flagScaleStep ih) ?_
    intro x _
    exact Function.iterate_succ_apply'
      (flagScaleStep F (E.background (complexOrdinaryPart x)) (complexFreePart x)) r
      (0 : Fin m → ℂ)

private theorem continuousOn_flagComplexClock {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (c : ClockExpression D r primary) (o : FlagOrdinaryExtension E (clockOrdinaryPart c))
    {s : Set (ComplexSpace (n + k))}
    (hso : s ⊆ complexOrdinaryPart ⁻¹' o.domain)
    (hscales : ContinuousOn (fun x : ComplexSpace (n + k) => flagScales E x) s) :
    ContinuousOn (fun x => flagComplexClock E c o x) s := by
  unfold flagComplexClock
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_finsetSum Finset.univ fun l _ => ?_
    exact ((continuous_apply l).comp_continuousOn hscales).const_mul
      (clockCoefficients c l : ℂ)
  · refine o.analytic.continuousOn.comp
      (continuous_complexOrdinaryPart.continuousOn (s := s)) ?_
    intro x hx
    exact hso hx

end

private theorem continuousOn_smallPointClock {G : MixedTreeCoefficients S}
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    (κ : MixedSmallConstants g G) :
    ContinuousOn (fun x : ComplexSpace (n + k) => ((fastChartData A).point x).1)
      ((complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) ⁻¹'
        Metric.ball (fun j => (b j : ℂ)) κ.radius) := by
  let E := fastExtension D
  let Y := fastChartData A
  let s : Set (ComplexSpace (n + k)) :=
    (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) ⁻¹'
      Metric.ball (fun j => (b j : ℂ)) κ.radius
  have hball4 : Metric.ball (fun j => (b j : ℂ)) κ.radius ⊆
      Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos])
  have hsord : s ⊆ complexOrdinaryPart ⁻¹' Y.ordinaryDomain := by
    intro x hx
    exact κ.ball_inside (hball4 hx)
  have hparts : ∀ x ∈ s, complexOrdinaryPart x ∈ E.domain ∧
      complexOrdinaryPart x ∈ (Y.clock 0).domain ∧
      complexOrdinaryPart x ∈ (Y.clock 1).domain := by
    intro x hx
    rcases hsord hx with ⟨⟨⟨hE, h0⟩, h1⟩, _⟩
    exact ⟨hE, h0, h1⟩
  have hscales : ContinuousOn (fun x => flagScales E x) s := by
    have hsub : s ⊆ complexOrdinaryPart ⁻¹' E.domain := fun x hx => (hparts x hx).1
    refine ((continuousOn_flagScaleIter (E := E) m).mono hsub).congr ?_
    intro x _
    rfl
  have h0 : ContinuousOn
      (fun x => flagComplexClock E (A.clockExpression 0) (Y.clock 0) x) s :=
    continuousOn_flagComplexClock (A.clockExpression 0) (Y.clock 0)
      (fun x hx => (hparts x hx).2.1) hscales
  have h1 : ContinuousOn
      (fun x => flagComplexClock E (A.clockExpression 1) (Y.clock 1) x) s :=
    continuousOn_flagComplexClock (A.clockExpression 1) (Y.clock 1)
      (fun x hx => (hparts x hx).2.2) hscales
  refine ContinuousOn.congr (h0.prodMk h1) ?_
  intro x _
  rfl

/- Proof sketch. As `isOpen_fastCentralDomain` (`FastCentralOpen.lean`, proved; reuse `FastClocksOpen.lean` for the
polygon part): the central domain is the preimage of the open ball under the continuous `complexOrdinaryPart`
intersected with the preimage of `mixedSmallClocks S P.threshold P.offset 1` under the continuous clock map
`x ↦ ((fastChartData A).point x).1` on the open set where the chart point is defined/continuous (as in the fast proof).
`mixedSmallClocks` is open: the polygon clocks are open (`isOpen_mixedFastClockParts`, `0 < threshold`), and the two
slope conditions are strict inequalities between continuous functions. -/
/-- The central domain is open. Source: `08-mixed.tex:209–305,1138–1155`. -/
theorem isOpen_smallCentralDomain {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) :
    IsOpen (smallCentralDomain P κ) := by
  let U := (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) ⁻¹'
    Metric.ball (fun j => (b j : ℂ)) κ.radius
  have hU : IsOpen U := Metric.isOpen_ball.preimage continuous_complexOrdinaryPart
  have heq : smallCentralDomain P κ =
      U ∩ (fun x => ((fastChartData A).point x).1) ⁻¹' mixedSmallClocks S P.threshold P.offset 1 := by
    ext x
    rfl
  rw [heq]
  exact (continuousOn_smallPointClock κ).isOpen_inter_preimage hU
    (isOpen_mixedSmallClocks (mixedSmallPassage_threshold_pos P) P.offset 1)

end Hilbert16.MixedLayers
