import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.PathHorizontalPhase
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AllFreeChartEstimates
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.InterpolatedLogJets
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.Uniform
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
/-! # Assembly of estimates on a selected chart path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- The outstanding estimates on a mixed chart path. The finite angular and
higher-order gap controls share one exponent and constant. The geometry
already controls the first-order upper bounds and the relative adjacent speed.
Source: `02-flags.tex:366–407,426–553,793–835`, `04-calculus.tex:755–784`. -/
structure MixedEstimateBounds {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (D : BandDetermination P) (N : ℕ) (S : ℝ) where
  constant : ℝ
  constant_positive : 0 < constant
  power : ℕ
  error : VanishingModulus
  log_growth : ∀ i u, S < u → P.referenceLog i u / 2 ≤ P.rate i u
  gap_growth : ∀ i l u, i < l → S < u →
    (P.referenceLog i u - P.referenceLog l u) / 2 ≤ P.rate i u - P.rate l u
  gap_jets : ∀ i l u, i < l → S < u →
    JetsAt N constant power (fun v => P.referenceLog i v - P.referenceLog l v) u
  angular_real : ∀ j i z, j ≤ i → z ∈ angularRange P j 4 S →
    |(D.logarithm i z).re - P.referenceLog i z.re| ≤ error.value z.re
  angular_imaginary : ∀ j i z, j ≤ i → z ∈ angularRange P j 4 S →
    |(D.logarithm i z).im - z.im * P.rate i z.re| ≤ error.value z.re * |z.im| * P.rate i z.re
  angular_gap : ∀ j i l z, j ≤ i → i < l → z ∈ angularRange P j 4 S →
    |(D.logarithm i z - D.logarithm l z).im - z.im * (P.rate i z.re - P.rate l z.re)| ≤
      error.value z.re * |z.im| * (P.rate i z.re - P.rate l z.re)
  angular_speed : ∀ j i z, j ≤ i → z ∈ angularRange P j 4 S →
    |fderiv ℝ (fun w => (D.logarithm i w).im) z Complex.I - P.rate i z.re| ≤
      error.value z.re * P.rate i z.re
  vertical_real_speed : ∀ j i z, j ≤ i → z ∈ angularRange P j 4 S →
    |fderiv ℝ (fun w => (D.logarithm i w).re) z Complex.I| ≤ error.value z.re * P.rate i z.re
  vertical_jets : ∀ j i r z, j ≤ i → 1 ≤ r → r ≤ 2 → z ∈ angularRange P j 4 S →
    ‖realJet r (fun v => D.logarithm i ((z.re : ℂ) + Complex.I * v)) z.im‖ ≤
      constant * P.referenceLog i z.re * plog power (P.referenceLog i z.re)
  vertical_gap_jets : ∀ j i l r z, j ≤ i → i < l → 1 ≤ r → r ≤ 2 →
    z ∈ angularRange P j 4 S →
    ‖realJet r (fun v => D.logarithm i ((z.re : ℂ) + Complex.I * v) -
      D.logarithm l ((z.re : ℂ) + Complex.I * v)) z.im‖ ≤
      constant * (P.referenceLog i z.re - P.referenceLog l z.re) *
        plog power (P.referenceLog i z.re - P.referenceLog l z.re)
  free_jets : ∀ j l r z, j ≤ F.freeNode l → r ≤ N → z ∈ angularRange P j 4 S →
    ‖realJet r (fun u => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
      Real.exp (constant * P.referenceLog (F.freeNode l) z.re)
  exceptional_error : ℕ → VanishingModulus
  exceptional : ∀ (j : Fin m) (h : 0 < j.val) (p : ℕ) u, S < u →
    Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤
      constant * P.enteringExceptional j +
        (exceptional_error p).value u * P.scale j u / (1 + P.referenceLog j u) ^ p

/-- The outstanding bounds on a selected member suffice for the canonical
path estimates at any later start. The individual real jets come from the
original triangular formulas. Source: `02-flags.tex:338–407,793–835`,
`04-calculus.tex:755–784`. -/
theorem interpolatedPath_member_of_mixed_bounds
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {ι : Type} (B : ControlledPacketTests F b R ι)
    (i : ι) (I : InterpolatedMember E (B.test i)) (N : ℕ) (S₀ : ℝ)
    (bounds : ∃ S, Nonempty (MixedEstimateBounds (B.test i).path
      (chartDetermination E (B.test i).path I.formula.test.value
        I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic) N S)) :
    ∃ T, S₀ ≤ T ∧ Nonempty (PathEstimates (B.test i).path
      (fun _ _ => chartDetermination E (B.test i).path I.formula.test.value
        I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic) N 4 T) := by
  let t := B.test i
  let P := t.path
  let G := t.geometry
  let D := chartDetermination E P I.formula.test.value I.formula.test.domain
    I.formula.test.domain_open I.formula.test.holomorphic
  obtain ⟨S, ⟨H⟩⟩ := bounds
  obtain ⟨K, p, Knonneg, jets⟩ := interpolatedPath_log_jets E I (B.free_rules i) N
  have largeGaps : ∀ᶠ u in atTop, ∀ j l, j < l → 1 ≤ P.referenceLog j u - P.referenceLog l u := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases h : j < l
    · exact ((G.gap_diverges j l h).eventually_ge_atTop 1).mono fun _ hu _ => hu
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have thin : ∀ᶠ u in atTop, ∀ j, 4 / P.rate j u < 1 := by
    refine eventually_all.mpr fun j => ?_
    exact (tendsto_order.mp (tendsto_const_nhds.div_atTop (G.rate_diverges j))).2 _ one_pos
  obtain ⟨s, ready⟩ := eventually_atTop.mp (jets.and (largeGaps.and thin))
  let T := max S₀ (max S (max G.commonStart s))
  have hs : S ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hg : G.commonStart ≤ T := (le_max_left _ _).trans
    ((le_max_right S _).trans (le_max_right S₀ _))
  have hr : s ≤ T := (le_max_right _ _).trans ((le_max_right S _).trans (le_max_right S₀ _))
  have after (j : Fin m) {u : ℝ} (hu : T < u) : (G.room true j).start < u := by
    rw [G.common_start true j]
    exact hg.trans_lt hu
  have covered {j : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 T) :
      z ∈ angularRange P j 4 S := ⟨hs.trans_lt hz.1, hz.2⟩
  have inStrip {j : Fin m} {z : ℂ} (hz : z ∈ angularRange P j 4 T) :
      z ∈ interpolationStrip 1 := hz.2.trans ((ready _ (hr.trans hz.1.le)).2.2 j)
  have domain : I.formula.test.domain = interpolationStrip 1 :=
    I.formula.domain.trans (congrArg interpolationStrip I.strip_width)
  let L := max H.constant (max G.constant K)
  let q := max H.power (max G.polylogPower p)
  have hL : 0 < L := H.constant_positive.trans_le (le_max_left _ _)
  have widenH {f : ℝ} (hf : 1 ≤ f) :
      H.constant * f * plog H.power f ≤ L * f * plog q f :=
    bound_mono hf (le_max_left _ _) hL.le (le_max_left _ _)
  have widenG {f : ℝ} (hf : 1 ≤ f) :
      G.constant * f * plog G.polylogPower f ≤ L * f * plog q f :=
    bound_mono hf ((le_max_left _ _).trans (le_max_right H.constant _)) hL.le
      ((le_max_left _ _).trans (le_max_right H.power _))
  have widenK {f : ℝ} (hf : 1 ≤ f) :
      K * f * plog p f ≤ L * f * plog q f :=
    bound_mono hf ((le_max_right _ _).trans (le_max_right H.constant _)) hL.le
      ((le_max_right _ _).trans (le_max_right H.power _))
  have smooth (j : Fin m) : Smooth (P.referenceLog j) := fun r =>
    (P.referenceLog_smooth j).of_le (by exact_mod_cast le_top)
  let err : VanishingModulus :=
    ⟨fun u => H.error.value u + G.error.value u,
      fun u => add_nonneg (H.error.nonnegative u) (G.error.nonnegative u),
      by simpa only [add_zero] using H.error.tends_zero.add G.error.tends_zero⟩
  have eh (u : ℝ) : H.error.value u ≤ err.value u :=
    le_add_of_nonneg_right (G.error.nonnegative u)
  have eg (u : ℝ) : G.error.value u ≤ err.value u :=
    le_add_of_nonneg_left (H.error.nonnegative u)
  refine ⟨T, le_max_left _ _, ⟨PathEstimates.ofBase {
    path_domain := fun _ z _ => I.entire.symm ▸ mem_univ z
    determination_domain := fun _ _ z hz =>
      ⟨I.entire.symm ▸ mem_univ z, domain.symm ▸ inStrip hz, I.chart (I.maps (inStrip hz))⟩
    constant := L
    constant_positive := hL
    polylogPower := q
    error := err
    positive := fun j u hu =>
      ⟨G.reference_positive true j j u (after j hu), G.rates_positive true j u (after j hu)⟩
    diverges := G.reference_diverges
    rate_diverges := G.rate_diverges
    gap_diverges := G.gap_diverges
    first_bounds := fun j u hu => ⟨H.log_growth j u (hs.trans_lt hu),
      (G.real_rate_bounds true j j u (after j hu)).2.trans
        (widenG (G.reference_positive true j j u (after j hu)).le)⟩
    gaps := fun j l u hjl hu => ⟨H.gap_growth j l u hjl (hs.trans_lt hu),
      (G.real_gap_bounds true j j l u (after j hu) hjl).2.trans
        (widenG ((ready _ (hr.trans hu.le)).2.1 j l hjl))⟩
    rate_order := fun j l u h hu => G.real_rate_order true j j l u (after j hu) h
    adjacent_speed := fun j hj u hu =>
      (G.relative_gap_speed true j j hj u (after j hu)).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right H.constant _))
        (G.rates_positive true _ u (after _ hu)).le)
    jets := ?_
    gap_jets := ?_
    second_small := fun j u hu => (G.second_rate_small true j j u (after j hu)).trans
      (mul_le_mul_of_nonneg_right (eg u) (sq_nonneg _))
    angular_real := fun _ j l z hjl hz => (H.angular_real j l z hjl (covered hz)).trans (eh _)
    angular_imaginary := fun _ j l z hjl hz =>
      (H.angular_imaginary j l z hjl (covered hz)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (eh _) (abs_nonneg _))
          (G.rates_positive true l z.re (after l hz.1)).le)
    angular_gap := fun _ j l t z hjl hlt hz => (H.angular_gap j l t z hjl hlt (covered hz)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (eh _) (abs_nonneg _))
        (sub_nonneg.mpr (G.real_rate_order true l l t z.re (after l hz.1) hlt).le))
    angular_speed := fun _ j l z hjl hz => (H.angular_speed j l z hjl (covered hz)).trans
      (mul_le_mul_of_nonneg_right (eh _) (G.rates_positive true l z.re (after l hz.1)).le)
    vertical_real_speed := fun _ j l z hjl hz => (H.vertical_real_speed j l z hjl (covered hz)).trans
      (mul_le_mul_of_nonneg_right (eh _) (G.rates_positive true l z.re (after l hz.1)).le)
    vertical_jets := fun _ j l r z hjl h₁ h₂ hz => (H.vertical_jets j l r z hjl h₁ h₂ (covered hz)).trans
      (widenH (G.reference_positive true l l z.re (after l hz.1)).le)
    vertical_gap_jets := fun _ j l a r z hjl hla h₁ h₂ hz =>
      (H.vertical_gap_jets j l a r z hjl hla h₁ h₂ (covered hz)).trans
        (widenH ((ready _ (hr.trans hz.1.le)).2.1 l a hla))
    free_jets := fun j l r z hjl hN hz => (H.free_jets j l r z hjl hN (covered hz)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (zero_le_one.trans (G.reference_positive true j (F.freeNode l) z.re (after j hz.1)).le)))
    exceptional_error := H.exceptional_error
    exceptional := ?_
    exceptional_speed := ?_ } ?_⟩⟩
  · intro j r u h₁ h₂ hu
    rw [realJet_eq_iteratedDeriv, norm_iteratedDeriv_ofReal (smooth j)]
    exact ((ready _ (hr.trans hu.le)).1 j r h₁ h₂).trans
      (widenK (G.reference_positive true j j u (after j hu)).le)
  · intro j l r u hjl h₁ h₂ hu
    rw [realJet_eq_iteratedDeriv, norm_iteratedDeriv_ofReal ((smooth j).sub (smooth l))]
    exact (H.gap_jets j l u hjl (hs.trans_lt hu) r h₁ h₂).trans
      (widenH ((ready _ (hr.trans hu.le)).2.1 j l hjl))
  · intro j hj a u hu
    have nonneg : 0 ≤ P.enteringExceptional j := by
      rw [FreePath.enteringExceptional, dite_eq_left hj, FreePath.exceptional]
      split
      · norm_num
      · rename_i x hx
        exact Real.log_nonneg (by linarith [P.uncapped_positive _ _ hx])
    exact (H.exceptional j hj a u (hs.trans_lt hu)).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg) le_rfl)
  · intro j hj u hu hlarge
    have hGL : G.constant ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    exact (div_le_div_of_nonneg_left (by positivity) G.constant_positive hGL).trans
      (G.exceptional_large_speed true j hj u (after j hu) (hGL.trans_lt hlarge))
  · intro _ _ l
    refine ⟨0, fun z hz => ?_⟩
    exact chartBackground_defect E I.formula.test.value l z (I.chart (I.maps (inStrip hz)))
      (I.formula.test.holomorphic z (domain.symm ▸ inStrip hz))

/-- On a mixed flag, the missing gap, angular, and exceptional bounds suffice.
The individual real jets come from the original triangular formulas.
Source: `02-flags.tex:338–407,793–835`, `04-calculus.tex:755–784`. -/
theorem interpolatedPathEstimates_of_mixed_bounds
    (mixed : ∀ {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
      {R : PacketRequest m n k b} {ι : Type} (B : ControlledPacketTests F b R ι)
      (i : ι) (I : InterpolatedMember E (B.test i)), (∃ j, j ∉ range F.freeNode) →
      ∀ N, ∃ S, Nonempty (MixedEstimateBounds (B.test i).path
        (chartDetermination E (B.test i).path I.formula.test.value
          I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic) N S)) :
    InterpolatedPathEstimates := by
  intro m n k F b C E R ι B i I _ N S₀
  by_cases allFree : ∀ j, j ∈ range F.freeNode
  · exact interpolatedPathEstimates_allFree E B i I allFree N S₀
  · exact interpolatedPath_member_of_mixed_bounds E B i I N S₀
      (mixed E B i I (not_forall.mp allFree) N)

#print axioms interpolatedPath_member_of_mixed_bounds
#print axioms interpolatedPathEstimates_of_mixed_bounds

end Hilbert16.FramePolynomial.ChartRoomAssembly
