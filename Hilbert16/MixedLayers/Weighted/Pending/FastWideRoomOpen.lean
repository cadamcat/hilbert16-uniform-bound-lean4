import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private def fastWideOmegaDenominator (S : MixedSpec) : ℕ :=
  (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den

private def fastWideOmegaIntScale (D : ℕ) (r : ℚ) : ℤ :=
  r.num * ((D / r.den : ℕ) : ℤ)

private theorem fastWideOmegaIntScale_cast {D : ℕ} {r : ℚ} (h : r.den ∣ D) :
    ((fastWideOmegaIntScale D r : ℤ) : ℚ) = (D : ℚ) * r := by
  obtain ⟨c, hc⟩ := h
  have hpos : 0 < r.den := r.den_pos
  unfold fastWideOmegaIntScale
  rw [hc, Nat.mul_div_cancel_left c hpos]
  push_cast
  rw [show (r.den : ℚ) * c * r = c * (r * r.den) by ring, Rat.mul_den_eq_num]
  ring

private theorem fastWideOmegaDenominator_pos (S : MixedSpec) : 0 < fastWideOmegaDenominator S := by
  unfold fastWideOmegaDenominator
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ => (S.left.intercept j).den_pos)
    (Finset.prod_pos fun j _ => (S.right.intercept j).den_pos)

private theorem fastWideOmegaDenominator_left_dvd (S : MixedSpec) (j : Fin S.left.count) :
    (S.left.intercept j).den ∣ fastWideOmegaDenominator S := by
  unfold fastWideOmegaDenominator
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

private theorem fastWideOmegaDenominator_right_dvd (S : MixedSpec) (j : Fin S.right.count) :
    (S.right.intercept j).den ∣ fastWideOmegaDenominator S := by
  unfold fastWideOmegaDenominator
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

private theorem fastWideOmegaIntScale_right_sum (S : MixedSpec) (μ : MixedFastIndex S) :
    (((∑ j : Fin S.right.count,
      fastWideOmegaIntScale (fastWideOmegaDenominator S) (S.right.intercept j) *
        (μ (Fin.natAdd S.left.count j) : ℤ)) : ℤ) : ℚ) =
      (fastWideOmegaDenominator S : ℚ) * mixedRightCost S false μ := by
  calc
    _ = ∑ j : Fin S.right.count,
        ((fastWideOmegaIntScale (fastWideOmegaDenominator S) (S.right.intercept j) : ℤ) : ℚ) *
          (μ (Fin.natAdd S.left.count j) : ℚ) := by simp
    _ = ∑ j : Fin S.right.count,
        (fastWideOmegaDenominator S : ℚ) * S.right.intercept j *
          (μ (Fin.natAdd S.left.count j) : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [fastWideOmegaIntScale_cast (fastWideOmegaDenominator_right_dvd S j)]
    _ = (fastWideOmegaDenominator S : ℚ) *
        ∑ j : Fin S.right.count, S.right.intercept j *
          (μ (Fin.natAdd S.left.count j) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (fastWideOmegaDenominator S : ℚ) * mixedRightCost S false μ := by
      simp [mixedRightCost]

private theorem fastWideOmegaIntScale_left_sum (S : MixedSpec) (μ : MixedFastIndex S) :
    (((∑ j : Fin S.left.count,
      fastWideOmegaIntScale (fastWideOmegaDenominator S) (S.left.intercept j) *
        (μ (Fin.castAdd S.right.count j) : ℤ)) : ℤ) : ℚ) =
      (fastWideOmegaDenominator S : ℚ) * mixedLeftCost S false μ := by
  calc
    _ = ∑ j : Fin S.left.count,
        ((fastWideOmegaIntScale (fastWideOmegaDenominator S) (S.left.intercept j) : ℤ) : ℚ) *
          (μ (Fin.castAdd S.right.count j) : ℚ) := by simp
    _ = ∑ j : Fin S.left.count,
        (fastWideOmegaDenominator S : ℚ) * S.left.intercept j *
          (μ (Fin.castAdd S.right.count j) : ℚ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [fastWideOmegaIntScale_cast (fastWideOmegaDenominator_left_dvd S j)]
    _ = (fastWideOmegaDenominator S : ℚ) *
        ∑ j : Fin S.left.count, S.left.intercept j *
          (μ (Fin.castAdd S.right.count j) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (fastWideOmegaDenominator S : ℚ) * mixedLeftCost S false μ := by
      simp [mixedLeftCost]

private theorem fastWideOmega_eq_inv_denominator (S : MixedSpec) :
    fastOmega S = 1 / (fastWideOmegaDenominator S : ℚ) := by
  simp [fastOmega, fastWideOmegaDenominator, Nat.cast_mul, Nat.cast_prod]

private theorem fastWideOmega_imbalance_multiple (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ q : ℤ, mixedChartImbalance S μ = fastOmega S * q := by
  let q : ℤ :=
    (∑ j : Fin S.right.count,
      fastWideOmegaIntScale (fastWideOmegaDenominator S) (S.right.intercept j) *
        (μ (Fin.natAdd S.left.count j) : ℤ)) -
    ∑ j : Fin S.left.count,
      fastWideOmegaIntScale (fastWideOmegaDenominator S) (S.left.intercept j) *
        (μ (Fin.castAdd S.right.count j) : ℤ)
  have hq : (q : ℚ) = (fastWideOmegaDenominator S : ℚ) * mixedChartImbalance S μ := by
    dsimp [q]
    rw [Int.cast_sub, fastWideOmegaIntScale_right_sum, fastWideOmegaIntScale_left_sum]
    rw [mixedChartImbalance, mixedChartRightCharge, mixedChartLeftCharge]
    ring
  have hω := fastWideOmega_eq_inv_denominator S
  have hD : (fastWideOmegaDenominator S : ℚ) ≠ 0 := by
    exact_mod_cast (fastWideOmegaDenominator_pos S).ne'
  refine ⟨q, ?_⟩
  rw [hω, hq]
  field_simp [hD]

private def fastWidePoleLocus (S : MixedSpec) (M : ℕ) : Set ℂ :=
  {z | ∃ μ : MixedFastIndex S, ∃ l : ℤ, l ≠ 0 ∧ l.natAbs ≤ M ∧
    (mixedChartImbalance S μ : ℂ) + (l : ℂ) * z = 0}

private theorem fastWideScaledInt_closed_discrete (α : ℂ) (hα : α ≠ 0) :
    IsClosed (Set.range (fun q : ℤ => α * (q : ℂ))) ∧
      IsDiscrete (Set.range (fun q : ℤ => α * (q : ℂ))) := by
  let hmul := Homeomorph.mulLeft₀ α hα
  have hclosed : IsClosed (hmul '' Set.range ((↑) : ℤ → ℂ)) :=
    hmul.isClosedMap _ Complex.isClosed_range_intCast
  have hdiscrete : IsDiscrete (Set.range ((↑) : ℤ → ℂ)) :=
    Complex.isometry_intCast.isEmbedding.isDiscrete_range
  have himage : IsDiscrete (hmul '' Set.range ((↑) : ℤ → ℂ)) :=
    hdiscrete.image hmul.isEmbedding.isInducing
  constructor
  · convert hclosed using 1
    ext z
    simp [hmul, Homeomorph.coe_mulLeft₀]
  · convert himage using 1
    ext z
    simp [hmul, Homeomorph.coe_mulLeft₀]

private theorem fastWidePoleLocus_closed (S : MixedSpec) (M : ℕ) :
    IsClosed (fastWidePoleLocus S M) := by
  classical
  by_cases hM : M = 0
  · subst M
    have hempty : fastWidePoleLocus S 0 = ∅ := by
      ext z
      constructor
      · intro hz
        rcases hz with ⟨μ, l, hl, hlM, _⟩
        have : 0 < l.natAbs := Int.natAbs_pos.mpr hl
        omega
      · simp
    rw [hempty]
    exact isClosed_empty
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    let α : ℂ := ((fastOmega S : ℝ) : ℂ) / (M.factorial : ℂ)
    have hα : α ≠ 0 := by
      dsimp [α]
      apply div_ne_zero
      · exact_mod_cast (ne_of_gt (fastOmega_pos S))
      · exact_mod_cast (Nat.factorial_ne_zero M)
    obtain ⟨hclosed, hdiscrete⟩ := fastWideScaledInt_closed_discrete α hα
    have hsubset : fastWidePoleLocus S M ⊆ Set.range (fun q : ℤ => α * (q : ℂ)) := by
      intro z hz
      rcases hz with ⟨μ, l, hl, hlM, heq⟩
      obtain ⟨q, hq⟩ := fastWideOmega_imbalance_multiple S μ
      have hqC : (mixedChartImbalance S μ : ℂ) =
          ((fastOmega S : ℝ) : ℂ) * (q : ℂ) := by exact_mod_cast hq
      have hnat : 0 < l.natAbs := Int.natAbs_pos.mpr hl
      have hnatDvd : l.natAbs ∣ M.factorial := Nat.dvd_factorial hnat hlM
      have hlDvd : l ∣ (M.factorial : ℤ) := Int.dvd_natCast.mpr hnatDvd
      obtain ⟨qD, hqD⟩ := hlDvd
      have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl
      have hfactC : (M.factorial : ℂ) = (l : ℂ) * (qD : ℂ) := by exact_mod_cast hqD
      have hqDC : (qD : ℂ) ≠ 0 := by
        intro hzero
        have hfactNZ : (M.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero M)
        apply hfactNZ
        rw [hfactC, hzero, mul_zero]
      have hrel : (l : ℂ) * z = -(((fastOmega S : ℝ) : ℂ) * (q : ℂ)) := by
        rw [hqC] at heq
        linear_combination heq
      have hzform : z = α * (-(q * qD : ℤ) : ℂ) := by
        dsimp [α]
        rw [hfactC]
        field_simp [hlC, hqDC]
        push_cast
        linear_combination hrel * (qD : ℂ)
      rw [Set.mem_range]
      exact ⟨-(q * qD), by simpa using hzform.symm⟩
    exact isClosed_of_subset_discrete_closed hsubset hdiscrete hclosed

private theorem fastWidePoleLocus_nonempty (S : MixedSpec) {M : ℕ} (hM : 0 < M) :
    (fastWidePoleLocus S M).Nonempty := by
  refine ⟨0, ?_⟩
  refine ⟨0, 1, by norm_num, ?_, ?_⟩
  · simp only [Int.natAbs_one]
    omega
  · simp [mixedChartImbalance, mixedChartLeftCharge, mixedChartRightCharge,
      mixedLeftCost, mixedRightCost]

private theorem fastWidePoleFree_iff_not_locus (S : MixedSpec) (M : ℕ) (c β : ℂ) :
    mixedChartPoleFree S M c β ↔ c - β ∉ fastWidePoleLocus S M := by
  constructor
  · intro h hp
    rcases hp with ⟨μ, l, hl, hlM, heq⟩
    exact h μ l hl hlM (by simpa using heq)
  · intro h μ l hl hlM heq
    apply h
    exact ⟨μ, l, hl, hlM, by simpa using heq⟩

private theorem fastWidePoleFreeDisk_iff (S : MixedSpec) {M : ℕ} (hM : 0 < M)
    (c : ℂ) (R : ℝ) :
    (∀ z : ℂ, ‖z‖ ≤ R → mixedChartPoleFree S M c z) ↔
      R < Metric.infDist c (fastWidePoleLocus S M) := by
  have hclosed := fastWidePoleLocus_closed S M
  have hnonempty := fastWidePoleLocus_nonempty S hM
  have havoid : (∀ z : ℂ, ‖z‖ ≤ R → mixedChartPoleFree S M c z) ↔
      ∀ p ∈ fastWidePoleLocus S M, R < dist c p := by
    constructor
    · intro h p hp
      by_contra hnot
      have hle : dist c p ≤ R := le_of_not_gt hnot
      rcases hp with ⟨μ, l, hl, hlM, hzero⟩
      let z := c - p
      have hz : ‖z‖ ≤ R := by simpa [z, dist_eq_norm] using hle
      have heq : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z) = 0 := by
        simpa [z] using hzero
      exact h z hz μ l hl hlM heq
    · intro h z hz μ l hl hlM heq
      have hp : c - z ∈ fastWidePoleLocus S M := by
        exact ⟨μ, l, hl, hlM, by simpa using heq⟩
      have hd : dist c (c - z) ≤ R := by simpa [dist_eq_norm] using hz
      exact (not_lt_of_ge hd) (h (c - z) hp)
  constructor
  · intro h
    obtain ⟨p, hp, hdist⟩ := hclosed.exists_infDist_eq_dist hnonempty c
    rw [hdist]
    exact (havoid.mp h) p hp
  · intro h
    apply havoid.mpr
    intro p hp
    exact lt_of_lt_of_le h (Metric.infDist_le_dist_of_mem hp)

private theorem isOpen_fastWideMixedFastChartDomain (S : MixedSpec) (N M : ℕ) (ρ : ℝ) :
    IsOpen (mixedFastChartDomain S N M ρ) := by
  have hLocus := fastWidePoleLocus_closed S M
  have hdiff : Continuous (fun x : MixedChartParameter S => x.1 - x.2.1) := by fun_prop
  have hfst : Continuous (fun x : MixedChartParameter S => x.1) := continuous_fst
  have hsnd : Continuous (fun x : MixedChartParameter S => x.2.1) := by fun_prop
  have hparam : Continuous (fun x : MixedChartParameter S => x.2.2) := by fun_prop
  have hdiffPole : IsOpen ((fun x : MixedChartParameter S => x.1 - x.2.1) ⁻¹'
      (fastWidePoleLocus S M)ᶜ) := hLocus.isOpen_compl.preimage hdiff
  have hfstPole : IsOpen ((fun x : MixedChartParameter S => x.1) ⁻¹'
      (fastWidePoleLocus S M)ᶜ) := hLocus.isOpen_compl.preimage hfst
  have hpoleLeft : IsOpen {x : MixedChartParameter S | mixedChartPoleFree S M x.1 x.2.1} := by
    have hsets : {x : MixedChartParameter S | mixedChartPoleFree S M x.1 x.2.1} =
        (fun x : MixedChartParameter S => x.1 - x.2.1) ⁻¹' (fastWidePoleLocus S M)ᶜ := by
      ext x
      exact fastWidePoleFree_iff_not_locus S M x.1 x.2.1
    rw [hsets]
    exact hdiffPole
  have hpoleRight : IsOpen {x : MixedChartParameter S | mixedChartPoleFree S M x.1 0} := by
    have hsets : {x : MixedChartParameter S | mixedChartPoleFree S M x.1 0} =
        (fun x : MixedChartParameter S => x.1) ⁻¹' (fastWidePoleLocus S M)ᶜ := by
      ext x
      simpa using (fastWidePoleFree_iff_not_locus S M x.1 0)
    rw [hsets]
    exact hfstPole
  have h1 : IsOpen {x : MixedChartParameter S | 64 * ((N : ℝ) + 1) < ‖x.1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp hfst)
  have h2 : IsOpen {x : MixedChartParameter S | -‖x.1‖ / 2 < x.1.re} := by
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have h3 : IsOpen {x : MixedChartParameter S | ‖x.2.1‖ < 1} :=
    isOpen_lt (continuous_norm.comp hsnd) continuous_const
  have h4 : IsOpen {x : MixedChartParameter S |
      ‖x.2.2 - complexify S.parameterCenter‖ < ρ} := by
    exact isOpen_lt (continuous_norm.comp (hparam.sub continuous_const)) continuous_const
  have hdom : mixedFastChartDomain S N M ρ =
      {x : MixedChartParameter S | 64 * ((N : ℝ) + 1) < ‖x.1‖} ∩
        ({x : MixedChartParameter S | -‖x.1‖ / 2 < x.1.re} ∩
          ({x : MixedChartParameter S | ‖x.2.1‖ < 1} ∩
            ({x : MixedChartParameter S | ‖x.2.2 - complexify S.parameterCenter‖ < ρ} ∩
              ({x : MixedChartParameter S | mixedChartPoleFree S M x.1 x.2.1} ∩
                {x : MixedChartParameter S | mixedChartPoleFree S M x.1 0})))) := by
    ext x
    simp [mixedFastChartDomain]
  rw [hdom]
  exact h1.inter (h2.inter (h3.inter (h4.inter (hpoleLeft.inter hpoleRight))))

private theorem fastWide_isOpen_ordinaryDomain {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (Y : MixedChartData A E) : IsOpen Y.ordinaryDomain := by
  change IsOpen (((E.domain ∩ (Y.clock 0).domain) ∩ (Y.clock 1).domain) ∩
    ⋂ j : Fin a, (Y.bounded j).domain)
  simpa only [Set.inter_assoc] using E.domain_open.inter ((Y.clock 0).domain_open.inter
    ((Y.clock 1).domain_open.inter (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)))

private theorem fastWide_continuousAt_fastCoefficientPoint
    {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) (w : ComplexSpace n) (hw : w ∈ Y.ordinaryDomain) :
    ContinuousAt (fastCoefficientPoint Y) w := by
  have hbounded : w ∈ ⋂ j : Fin a, (Y.bounded j).domain := by
    change w ∈ ((E.domain ∩ (Y.clock 0).domain) ∩ (Y.clock 1).domain) ∩
      ⋂ j : Fin a, (Y.bounded j).domain at hw
    exact hw.2
  have hvalues : ContinuousAt
      (fun z : ComplexSpace n => fun j : Fin a => (Y.bounded j).value z) w := by
    rw [continuousAt_pi]
    intro j
    exact ((Y.bounded j).analytic w (Set.mem_iInter.mp hbounded j)).continuousAt
  have hlayout : Continuous (mixedComplexLayout C) := by
    fun_prop [mixedComplexLayout]
  have hpoint : ContinuousAt
      (fun z : ComplexSpace n => (mixedComplexLayout C
        (fun j => (Y.bounded j).value z)).2) w := by
    exact continuousAt_snd.comp ((Continuous.continuousAt hlayout).comp hvalues)
  change ContinuousAt (fun z : ComplexSpace n => (mixedComplexLayout C
    (fun j => (Y.bounded j).value z)).2) w
  exact hpoint

private theorem fastWide_continuousAt_ratioUnit {A : PrimitiveFlagMap (.mixed S C) D}
    {d : Fin 2} (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D)
    (x : ComplexSpace n) (hx : x ∈ E.domain) :
    ContinuousAt (g.ratioUnit E) x := by
  have hbg₁ : AnalyticAt ℂ (fun z : ComplexSpace n => E.background z (g.leadingNode d)) x :=
    E.background_analytic (g.leadingNode d) x hx
  have hbg₂ : AnalyticAt ℂ
      (fun z : ComplexSpace n => E.background z (g.leadingNode (otherMixedClock d))) x :=
    E.background_analytic (g.leadingNode (otherMixedClock d)) x hx
  have hbg₃ : AnalyticAt ℂ (fun z : ComplexSpace n => E.background z g.ratioNode) x :=
    E.background_analytic g.ratioNode x hx
  have hexponent : AnalyticAt ℂ (fun z : ComplexSpace n =>
      E.background z (g.leadingNode d) - E.background z (g.leadingNode (otherMixedClock d)) -
        E.background z g.ratioNode) x :=
    (hbg₁.sub hbg₂).sub hbg₃
  have hanalytic : AnalyticAt ℂ (fun z : ComplexSpace n =>
      ((g.leadingCoeff d / g.leadingCoeff (otherMixedClock d) : ℝ) : ℂ) *
        Complex.exp (E.background z (g.leadingNode d) -
          E.background z (g.leadingNode (otherMixedClock d)) - E.background z g.ratioNode)) x :=
    analyticAt_const.mul (analyticAt_cexp.comp hexponent)
  change ContinuousAt (fun z : ComplexSpace n =>
    ((g.leadingCoeff d / g.leadingCoeff (otherMixedClock d) : ℝ) : ℂ) *
      Complex.exp (E.background z (g.leadingNode d) -
        E.background z (g.leadingNode (otherMixedClock d)) - E.background z g.ratioNode)) x
  exact hanalytic.continuousAt

/-- The wide rooms of the fast-damping presentations are open. Source: `08-mixed.tex:664–675,1138–1183`. -/
theorem fastPresWideRoom_isOpen {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (Φ : MixedFastChartLibrary S)
    (ε r ra rs rp ν : ℝ) (s : Bool) (p : ℤ) : IsOpen (fastPresWideRoom g Y Φ ε r ra rs rp ν s p) := by
  classical
  let J := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let O : Set J := {y | y.2 ∈ Y.ordinaryDomain}
  let coeff : J → MixedCoefficientPoint S := fun y => fastCoefficientPoint Y y.2
  let Q := fastPoleRatio g E
  let unit : J → ℂ := fun y => g.ratioUnit E y.2
  let numCorr : J → ℂ := fun y => 1 + ∑ t, Q.numerator t y.2 * y.1 t
  let denCorr : J → ℂ := fun y => 1 + ∑ t, Q.denominator t y.2 * y.1 t
  let inverseVal : J → ℂ := fun y => y.1 Q.inverseSlot
  let ratio : J → ℂ := fun y => Q.value y
  let chart : J → MixedChartParameter S := fun y => (ratio y, 0, (coeff y).2.2.2)
  let rad : J → ℝ := fun y => ‖fastSlotAt g y.1 .shift trivial‖
  let ampRoom : Set J := {y | ‖fastAmplitudes (coeff y)‖ < 2 * ra}
  let stateRoom : Set J := {y | ‖(coeff y).2.2.1‖ < 2 * rs}
  let parameterRoom : Set J :=
    {y | ‖(coeff y).2.2.2 - complexify S.parameterCenter‖ < 2 * rp}
  let slotRoom : Set J := {y | ∀ t, ‖y.1 t‖ < 2 * r}
  let nonzeroRoom : Set J := {y | unit y * numCorr y ≠ 0}
  let unitBoundRoom : Set J := {y | 2048 * ε < ‖unit y‖}
  let regularRoom : Set J := {y | Q.Regular y}
  let chartRoom : Set J :=
    chart ⁻¹' mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) (2 * rp)
  let poleDiskRoom : Set J := {y | ∀ z : ℂ, ‖z‖ ≤ rad y →
    mixedChartPoleFree S (fastFiberOrder ν) (ratio y) z}
  let falseStageRoom : Set J := regularRoom ∩ (chartRoom ∩ poleDiskRoom)
  let baseRoom : Set J := {y |
    y.2 ∈ Y.ordinaryDomain ∧
      ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ < 2 * ra ∧
      ‖(fastCoefficientPoint Y y.2).2.2.1‖ < 2 * rs ∧
      ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ < 2 * rp ∧
      (∀ t, ‖y.1 t‖ < 2 * r) ∧
      g.ratioUnit E y.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0}
  let coreRoom : Set J := baseRoom ∩ unitBoundRoom

  have hO : IsOpen O := by
    change IsOpen (fun y : J => y.2 ∈ Y.ordinaryDomain)
    exact (fastWide_isOpen_ordinaryDomain Y).preimage continuous_snd
  have hcoeffAt : ∀ y : J, y ∈ O → ContinuousAt coeff y := by
    intro y hy
    change y.2 ∈ Y.ordinaryDomain at hy
    change ContinuousAt (fun z : J => fastCoefficientPoint Y z.2) y
    exact (fastWide_continuousAt_fastCoefficientPoint Y y.2 hy).comp continuousAt_snd
  have hAmpFn : Continuous (fun pt : MixedCoefficientPoint S => fastAmplitudes pt) := by
    fun_prop [fastAmplitudes]
  have hAmpNorm : ContinuousOn (fun y : J => ‖fastAmplitudes (coeff y)‖) O := by
    intro y hy
    exact ((Continuous.continuousAt continuous_norm).comp
      ((Continuous.continuousAt hAmpFn).comp (hcoeffAt y hy))).continuousWithinAt
  have hStateFn : Continuous (fun pt : MixedCoefficientPoint S => pt.2.2.1) := by fun_prop
  have hStateNorm : ContinuousOn (fun y : J => ‖(coeff y).2.2.1‖) O := by
    intro y hy
    exact ((Continuous.continuousAt continuous_norm).comp
      ((Continuous.continuousAt hStateFn).comp (hcoeffAt y hy))).continuousWithinAt
  have hParameterFn : Continuous
      (fun pt : MixedCoefficientPoint S => pt.2.2.2 - complexify S.parameterCenter) := by fun_prop
  have hParameterNorm : ContinuousOn
      (fun y : J => ‖(coeff y).2.2.2 - complexify S.parameterCenter‖) O := by
    intro y hy
    exact ((Continuous.continuousAt continuous_norm).comp
      ((Continuous.continuousAt hParameterFn).comp (hcoeffAt y hy))).continuousWithinAt
  have hAmpOpen : IsOpen (O ∩ ampRoom) := by
    have h := hAmpNorm.isOpen_inter_preimage hO (isOpen_Iio (a := 2 * ra))
    have hset : O ∩ ampRoom = O ∩
        (fun y : J => ‖fastAmplitudes (coeff y)‖) ⁻¹' Set.Iio (2 * ra) := by
      ext y
      simp [ampRoom]
    rw [hset]
    exact h
  have hStateOpen : IsOpen (O ∩ stateRoom) := by
    have h := hStateNorm.isOpen_inter_preimage hO (isOpen_Iio (a := 2 * rs))
    have hset : O ∩ stateRoom = O ∩
        (fun y : J => ‖(coeff y).2.2.1‖) ⁻¹' Set.Iio (2 * rs) := by
      ext y
      simp [stateRoom]
    rw [hset]
    exact h
  have hParameterOpen : IsOpen (O ∩ parameterRoom) := by
    have h := hParameterNorm.isOpen_inter_preimage hO (isOpen_Iio (a := 2 * rp))
    have hset : O ∩ parameterRoom = O ∩
        (fun y : J => ‖(coeff y).2.2.2 - complexify S.parameterCenter‖) ⁻¹' Set.Iio (2 * rp) := by
      ext y
      simp [parameterRoom]
    rw [hset]
    exact h
  have hslotCoord (t : Fin (Fintype.card (FastSlotIndex g))) :
      Continuous (fun y : J => y.1 t) := by
    change Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ComplexSpace n => y.1 t)
    fun_prop
  have hSlotOpen : IsOpen slotRoom := by
    have hset : slotRoom = ⋂ t : Fin (Fintype.card (FastSlotIndex g)),
        {y : J | ‖y.1 t‖ < 2 * r} := by
      ext y
      simp [slotRoom]
    rw [hset]
    exact isOpen_iInter_of_finite fun t =>
      isOpen_lt (continuous_norm.comp (hslotCoord t)) continuous_const
  have hunitAt : ∀ y : J, y ∈ O → ContinuousAt unit y := by
    intro y hy
    change y.2 ∈ Y.ordinaryDomain at hy
    have hyE : y.2 ∈ E.domain := by
      change y.2 ∈ ((E.domain ∩ (Y.clock 0).domain) ∩ (Y.clock 1).domain) ∩
        ⋂ j : Fin a, (Y.bounded j).domain at hy
      exact hy.1.1.1
    change ContinuousAt (fun z : J => g.ratioUnit E z.2) y
    exact (fastWide_continuousAt_ratioUnit g E y.2 hyE).comp continuousAt_snd
  have hnumCorr : Continuous numCorr := by
    change Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t)
    fun_prop [fastPoleRatio]
  have hdenCorr : Continuous denCorr := by
    change Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t)
    fun_prop [fastPoleRatio]
  have hnonzeroVal : ContinuousOn (fun y : J => unit y * numCorr y) O := by
    intro y hy
    exact ((hunitAt y hy).mul ((Continuous.continuousAt hnumCorr))).continuousWithinAt
  have hzeroOpen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hNonzeroOpen : IsOpen (O ∩ nonzeroRoom) := by
    have h := hnonzeroVal.isOpen_inter_preimage hO hzeroOpen
    have hset : O ∩ nonzeroRoom = O ∩ (fun y : J => unit y * numCorr y) ⁻¹' ({0}ᶜ) := by
      ext y
      simp [nonzeroRoom]
    rw [hset]
    exact h
  have hunitNorm : ContinuousOn (fun y : J => ‖unit y‖) O := by
    intro y hy
    exact ((Continuous.continuousAt continuous_norm).comp (hunitAt y hy)).continuousWithinAt
  have hUnitBoundOpen : IsOpen (O ∩ unitBoundRoom) := by
    have h := hunitNorm.isOpen_inter_preimage hO (isOpen_Ioi (a := 2048 * ε))
    have hset : O ∩ unitBoundRoom = O ∩ (fun y : J => ‖unit y‖) ⁻¹' Set.Ioi (2048 * ε) := by
      ext y
      simp [unitBoundRoom]
    rw [hset]
    exact h
  have hinverseVal : Continuous inverseVal := by
    change Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ComplexSpace n => y.1 (fastPoleRatio g E).inverseSlot)
    fun_prop
  have hInvOpen : IsOpen (inverseVal ⁻¹' ({0}ᶜ : Set ℂ)) := hzeroOpen.preimage hinverseVal
  have hDenOpen : IsOpen (denCorr ⁻¹' ({0}ᶜ : Set ℂ)) := hzeroOpen.preimage hdenCorr
  have hregularSet : regularRoom =
      (inverseVal ⁻¹' ({0}ᶜ : Set ℂ)) ∩ (denCorr ⁻¹' ({0}ᶜ : Set ℂ)) := by
    ext y
    simp [regularRoom, RationalPoleRatio.Regular, inverseVal, denCorr, Q]
  have hRegularOpen : IsOpen regularRoom := by
    rw [hregularSet]
    exact hInvOpen.inter hDenOpen
  have hrelCore : IsOpen (
      (O ∩ ampRoom) ∩ (O ∩ stateRoom) ∩ (O ∩ parameterRoom) ∩
        slotRoom ∩ (O ∩ nonzeroRoom) ∩ (O ∩ unitBoundRoom)) := by
    simpa only [Set.inter_assoc] using hAmpOpen.inter (hStateOpen.inter (hParameterOpen.inter
      (hSlotOpen.inter (hNonzeroOpen.inter hUnitBoundOpen))))
  have hcoreSet : coreRoom =
      (O ∩ ampRoom) ∩ (O ∩ stateRoom) ∩ (O ∩ parameterRoom) ∩
        slotRoom ∩ (O ∩ nonzeroRoom) ∩ (O ∩ unitBoundRoom) := by
    ext y
    simp [coreRoom, baseRoom, O, ampRoom, stateRoom, parameterRoom, slotRoom,
      nonzeroRoom, unitBoundRoom, unit, numCorr, Q]
    tauto
  have hCoreOpen : IsOpen coreRoom := by
    rw [hcoreSet]
    exact hrelCore

  let U : Set J := O ∩ regularRoom
  have hU : IsOpen U := hO.inter hRegularOpen
  let ratioNum : J → ℂ := fun y => unit y * numCorr y
  let ratioDen : J → ℂ := fun y => inverseVal y * denCorr y
  have hratioNum : ContinuousOn ratioNum O := by
    exact hnonzeroVal
  have hratioDen : Continuous ratioDen := by
    change Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ComplexSpace n => y.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t))
    fun_prop [fastPoleRatio]
  have hratioDenNe : ∀ y ∈ U, ratioDen y ≠ 0 := by
    intro y hy
    have hreg : Q.Regular y := hy.2
    rcases hreg with ⟨hinv, hden⟩
    exact mul_ne_zero hinv hden
  have hratio : ContinuousOn ratio U := by
    change ContinuousOn (fun y : J => ratioNum y / ratioDen y) U
    have hnumU : ContinuousOn ratioNum U :=
      hratioNum.mono (fun y hy => hy.1)
    exact hnumU.div hratioDen.continuousOn hratioDenNe
  have hparamProj : Continuous (fun pt : MixedCoefficientPoint S => pt.2.2.2) := by fun_prop
  have hchart : ContinuousOn chart U := by
    intro y hy
    have hparamAt := (Continuous.continuousAt hparamProj).comp (hcoeffAt y hy.1)
    change ContinuousWithinAt (fun z : J => (ratio z, (0 : ℂ), (coeff z).2.2.2)) U y
    exact ContinuousWithinAt.prodMk (hratio y hy)
      ((ContinuousAt.prodMk continuousAt_const hparamAt).continuousWithinAt)
  have hdomain : IsOpen
      (mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) (2 * rp)) :=
    isOpen_fastWideMixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) (2 * rp)
  have hchartOpen : IsOpen (U ∩ chartRoom) := by
    change IsOpen (U ∩ chart ⁻¹'
      mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) (2 * rp))
    exact hchart.isOpen_inter_preimage hU hdomain

  have hfastSlot : Continuous
      (fun v : Fin (Fintype.card (FastSlotIndex g)) → ℂ => fastSlotAt g v .shift trivial) := by
    fun_prop [fastSlotAt]
  have hrad : Continuous rad := by
    change Continuous (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ComplexSpace n => ‖fastSlotAt g y.1 .shift trivial‖)
    exact continuous_norm.comp (hfastSlot.comp continuous_fst)
  have hM : 0 < fastFiberOrder ν := by
    exact lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_right _ _)
  let poleLocus : Set ℂ := fastWidePoleLocus S (fastFiberOrder ν)
  let gapFn : J → ℝ := fun y => Metric.infDist (ratio y) poleLocus - rad y
  let gapRoom : Set J := gapFn ⁻¹' Set.Ioi (0 : ℝ)
  have hgap : ContinuousOn gapFn U := by
    intro y hy
    exact ((Continuous.continuousAt (Metric.continuous_infDist_pt poleLocus)).comp_continuousWithinAt
      (hratio y hy)).sub (Continuous.continuousAt hrad).continuousWithinAt
  have hgapOpen : IsOpen (U ∩ gapRoom) := by
    change IsOpen (U ∩ gapFn ⁻¹' Set.Ioi (0 : ℝ))
    exact hgap.isOpen_inter_preimage hU (isOpen_Ioi (a := 0))
  have hdiskEq : poleDiskRoom = gapRoom := by
    ext y
    change (∀ z : ℂ, ‖z‖ ≤ rad y →
      mixedChartPoleFree S (fastFiberOrder ν) (ratio y) z) ↔
        0 < Metric.infDist (ratio y) poleLocus - rad y
    simpa [poleLocus, sub_pos] using
      (fastWidePoleFreeDisk_iff S hM (ratio y) (rad y))
  have hfalseSet : O ∩ falseStageRoom = (U ∩ chartRoom) ∩ (U ∩ gapRoom) := by
    ext y
    change (y ∈ O ∧ (Q.Regular y ∧ (y ∈ chartRoom ∧ y ∈ poleDiskRoom))) ↔
      (((y ∈ O ∧ Q.Regular y) ∧ y ∈ chartRoom) ∧
        ((y ∈ O ∧ Q.Regular y) ∧ y ∈ gapRoom))
    constructor
    · rintro ⟨ho, ⟨hreg, ⟨hchart, hdisk⟩⟩⟩
      have hdist := (fastWidePoleFreeDisk_iff S hM (ratio y) (rad y)).mp hdisk
      have hpos : 0 < gapFn y := by
        dsimp [gapFn]
        exact sub_pos.mpr (by simpa [poleLocus] using hdist)
      have hgap : y ∈ gapRoom := Set.mem_preimage.mpr (Set.mem_Ioi.mpr hpos)
      exact ⟨⟨⟨ho, hreg⟩, hchart⟩, ⟨⟨ho, hreg⟩, hgap⟩⟩
    · rintro ⟨⟨⟨ho, hreg⟩, hchart⟩, ⟨⟨_, _⟩, hgap⟩⟩
      have hpos : 0 < gapFn y := Set.mem_Ioi.mp (Set.mem_preimage.mp hgap)
      have hdist : rad y < Metric.infDist (ratio y) poleLocus := by
        exact sub_pos.mp (by simpa [gapFn] using hpos)
      exact ⟨ho, hreg, hchart,
        (fastWidePoleFreeDisk_iff S hM (ratio y) (rad y)).mpr (by simpa [poleLocus] using hdist)⟩
  have hFalseStageOpen : IsOpen (O ∩ falseStageRoom) := by
    rw [hfalseSet]
    exact hchartOpen.inter hgapOpen
  have hfalseFinal : IsOpen (coreRoom ∩ falseStageRoom) := by
    have h := hCoreOpen.inter hFalseStageOpen
    have hset : coreRoom ∩ falseStageRoom = coreRoom ∩ (O ∩ falseStageRoom) := by
      ext y
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hc, hf⟩
        have ho : y ∈ O := by
          have hc' : y ∈ baseRoom ∧ y ∈ unitBoundRoom := hc
          have hbase : y ∈ baseRoom := hc'.1
          change y.2 ∈ Y.ordinaryDomain ∧ _ at hbase
          change y.2 ∈ Y.ordinaryDomain
          exact hbase.1
        exact ⟨hc, ho, hf⟩
      · rintro ⟨hc, _, hf⟩
        exact ⟨hc, hf⟩
    rw [hset]
    exact h
  cases s with
  | false =>
      have hset : fastPresWideRoom g Y Φ ε r ra rs rp ν false p = coreRoom ∩ falseStageRoom := by
        ext y
        dsimp [fastPresWideRoom]
        simp only [true_implies]
        constructor
        · rintro ⟨ho, hamp, hstate, hparam, hslot, hnonzero, hstage, hfloor⟩
          have hbase : y ∈ baseRoom := ⟨ho, hamp, hstate, hparam, hslot, hnonzero⟩
          have hstageSet : y ∈ falseStageRoom := by
            change Q.Regular y ∧ (y ∈ chartRoom ∧ y ∈ poleDiskRoom)
            exact hstage
          exact ⟨⟨hbase, hfloor⟩, hstageSet⟩
        · rintro ⟨hcore, hstage⟩
          change y ∈ baseRoom ∧ y ∈ unitBoundRoom at hcore
          rcases hcore with ⟨hbase, hfloor⟩
          rcases hbase with ⟨ho, hamp, hstate, hparam, hslot, hnonzero⟩
          change Q.Regular y ∧ (y ∈ chartRoom ∧ y ∈ poleDiskRoom) at hstage
          rcases hstage with ⟨hreg, ⟨hchart, hdisk⟩⟩
          exact ⟨ho, hamp, hstate, hparam, hslot, hnonzero,
            ⟨hreg, ⟨hchart, hdisk⟩⟩, hfloor⟩
      rw [hset]
      exact hfalseFinal
  | true =>
      have hset : fastPresWideRoom g Y Φ ε r ra rs rp ν true p = coreRoom := by
        ext y
        dsimp [fastPresWideRoom]
        constructor
        · rintro ⟨ho, hamp, hstate, hparam, hslot, hnonzero, _, hfloor⟩
          have hbase : y ∈ baseRoom := ⟨ho, hamp, hstate, hparam, hslot, hnonzero⟩
          exact ⟨hbase, hfloor⟩
        · rintro ⟨hbase, hfloor⟩
          rcases hbase with ⟨ho, hamp, hstate, hparam, hslot, hnonzero⟩
          exact ⟨ho, hamp, hstate, hparam, hslot, hnonzero,
            (by intro h; cases h), hfloor⟩
      rw [hset]
      exact hCoreOpen

end Hilbert16.MixedLayers
