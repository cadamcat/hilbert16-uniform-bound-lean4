import Mathlib.Analysis.Complex.AbsMax
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevrey
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.Pending.GevreyGrowthAbsorption
import Hilbert16.MixedLayers.Pending.GevreyParameters
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallOptimalReplacement
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.PrefactorBound
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.SlotShift
import Hilbert16.MixedLayers.Weighted.SmallPresentation
/-!
# Neighbouring truncation degrees of the small-damping values

After the bin transition the values of the bins `p` and `p + 1` differ only in the degree `Q_p ≤ Q_{p+1}` of the
optimal polynomial in the inverse ratio `h`. Both polynomials are bounded by the Gevrey bound on the disk
`|s| ≤ ρ = cut / Q_{p+1}`, and their difference vanishes to order `Q_p + 1` at `s = 0`, so by the maximum principle it is
at most `2 B (|h|/ρ)^{Q_p + 1} ≤ 2 B 4^{-(Q_p + 1)}` where `Q_{p+1} |h| ≤ cut/4`.
Source: `08-mixed.tex:737–768,1166–1183,1197–1210`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The optimal polynomials of the small-damping charges are bounded by the Gevrey bound while their degree times `|h|`
stays below the Gevrey cutoff (the proof of the uniform bound of the stage-true values). -/
theorem smallNeighbour_fullPolynomial_norm_le {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    (ν : ℝ) (hν : 0 ≤ ν) (l : ℕ) (y : ℂ × MixedCoefficientPoint S)
    (hy : y ∈ mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)))
    (h : ℂ) (J : ℕ)
    (hJ : (J : ℝ) * ‖h‖ ≤ geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio) :
    ‖mixedSmallFullPolynomial S ν l J (h, y)‖ ≤
      geometricGevreyBound
        (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) I.disks I.actual ν) := by
  classical
  let lam : ℝ := 64 * mixedContourBase (mixedRoomData S)
  let D := mixedSmallGevreyData G lam I.disks I.actual ν
  let f : MixedSmallActualIndex S → ℂ → ℂ := fun i z => mixedSmallActualTerm S ν l i (z, y)
  let Tcalc : NormalizedTaylorCalculus := normalizedTaylorCalculus
  have hpoly : mixedSmallFullPolynomial S ν l J (h, y) =
      ∑ q ∈ Finset.range (J + 1), (∑' i, gevreyTaylorCoefficient (f i) q) * h ^ q := by
    unfold mixedSmallFullPolynomial
    refine Finset.sum_congr rfl ?_
    intro q _
    have hcoeff := I.actual.coefficient_eq ν hν l q y hy
    have hsum : mixedSmallActualCoefficient S ν l q y =
        ∑' i, gevreyTaylorCoefficient (f i) q := by
      simp [mixedSmallActualCoefficient, gevreyTaylorCoefficient, f]
    rw [← hcoeff, hsum]
  have hcoeffSum : ∀ q, Summable fun i => gevreyTaylorCoefficient (f i) q := by
    intro q
    simpa [f, gevreyTaylorCoefficient] using I.actual.coefficient_summable ν hν l q y hy
  have htermSum : ∀ q, Summable fun i => gevreyTaylorCoefficient (f i) q * h ^ q :=
    fun q => (hcoeffSum q).mul_right (h ^ q)
  have hinter : ∑' i, gevreyTaylorPolynomial (f i) J h =
      ∑ q ∈ Finset.range (J + 1), (∑' i, gevreyTaylorCoefficient (f i) q) * h ^ q := by
    have hswap := Summable.tsum_finsetSum (s := Finset.range (J + 1))
      (f := fun q i => gevreyTaylorCoefficient (f i) q * h ^ q) (fun q _ => htermSum q)
    simp only [gevreyTaylorPolynomial]
    rw [hswap]
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [tsum_mul_right]
  rw [hpoly, ← hinter]
  have hp := geometricGevrey_parameter_facts D
  have hmaj : 0 ≤ ∑' i, D.majorant i := tsum_nonneg D.nonnegative
  by_cases hh : h = 0
  · subst h
    have hpoint : ∀ i, ‖gevreyTaylorPolynomial (f i) J 0‖ ≤ D.majorant i := by
      intro i
      let R : ℝ := D.radius / (1 + (D.mass i : ℝ))
      have hR : 0 < R := div_pos D.radius_positive (by positivity)
      have hcauchy := Tcalc.coefficient (f i) R (D.majorant i) hR (D.nonnegative i)
        (I.actual.term_disk ν hν l i y hy).1 (I.actual.term_disk ν hν l i y hy).2
      have hpol := Tcalc.polynomial (f i) R (D.majorant i) hR (D.nonnegative i) hcauchy J 0
      simpa using hpol
    have hnormSum : Summable fun i => ‖gevreyTaylorPolynomial (f i) J 0‖ :=
      D.summable.of_nonneg_of_le (fun i => norm_nonneg _) hpoint
    calc
      ‖∑' i, gevreyTaylorPolynomial (f i) J 0‖ ≤ ∑' i, ‖gevreyTaylorPolynomial (f i) J 0‖ :=
        norm_tsum_le_tsum_norm hnormSum
      _ ≤ ∑' i, D.majorant i := hnormSum.tsum_le_tsum hpoint D.summable
      _ ≤ geometricGevreyBound D := by
        have hcover := hp.bound_covers
        have hhigh : 0 ≤ 2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
            (1 - Real.sqrt D.ratio) := hp.high_nonnegative
        linarith
  · have ht : 0 < ‖h‖ := by
      have := norm_nonneg h
      exact lt_of_le_of_ne this (by
        intro hz
        exact hh (norm_eq_zero.mp hz.symm))
    let t : ℝ := ‖h‖
    have ht' : 0 < t := ht
    let gM : ℕ → ℝ := fun M => 1 + (1 + (1 + (M : ℝ)) * t / D.radius) ^ J
    have hg0 : ∀ M, 0 ≤ gM M := by
      intro M
      have hbase : 0 ≤ 1 + (1 + (M : ℝ)) * t / D.radius := by
        exact add_nonneg zero_le_one
          (div_nonneg (mul_nonneg (by positivity) ht'.le) D.radius_positive.le)
      dsimp [gM]
      exact add_nonneg zero_le_one (pow_nonneg hbase J)
    have hsqrt_pos : 0 < Real.sqrt D.ratio := Real.sqrt_pos.mpr D.ratio_positive
    have hsqrt_lt : Real.sqrt D.ratio < 1 := by
      calc
        Real.sqrt D.ratio < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (le_of_lt D.ratio_positive) D.ratio_small
        _ = 1 := Real.sqrt_one
    let Kgrow : ℝ := 2 * Real.exp ((-Real.log D.ratio) / 8)
    have hgrow : ∀ M, D.ratio ^ M * gM M ≤ Kgrow * (Real.sqrt D.ratio) ^ M := by
      intro M
      have hJt : (J : ℝ) * t ≤ geometricGevreyCutoff D.radius D.ratio := by
        have hrad : D.radius = mixedSmallRatioRadius S := rfl
        have hrat : D.ratio = G.ratio := rfl
        rw [show t = ‖h‖ from rfl, hrad, hrat]
        exact hJ
      have h := gevrey_high_mass_growth D.radius D.ratio D.radius_positive D.ratio_positive
        D.ratio_small M t ht' J hJt
      simpa [gM, Kgrow, t] using h
    have hgeomSum : Summable fun M : ℕ => (Real.sqrt D.ratio) ^ M :=
      summable_geometric_of_lt_one hsqrt_pos.le hsqrt_lt
    have hcompare : Summable fun M : ℕ => Kgrow * (Real.sqrt D.ratio) ^ M :=
      hgeomSum.mul_left Kgrow
    have hscalar : Summable fun M : ℕ => D.ratio ^ M * gM M :=
      hcompare.of_nonneg_of_le
        (fun M => mul_nonneg (pow_nonneg D.ratio_positive.le _) (hg0 M)) hgrow
    have hweighted := (geometricMassCalculus (I := MixedSmallActualIndex S)).weighted_sum D.mass
      D.majorant D.ratio D.fiberConstant D.nonnegative D.summable D.ratio_positive D.ratio_small
      D.fiberConstant_positive.le D.geometric gM hg0 hscalar
    let u : MixedSmallActualIndex S → ℝ := fun i => D.majorant i * gM (D.mass i)
    have hpoint : ∀ i, ‖gevreyTaylorPolynomial (f i) J h‖ ≤ u i := by
      intro i
      let R : ℝ := D.radius / (1 + (D.mass i : ℝ))
      have hR : 0 < R := div_pos D.radius_positive (by positivity)
      have hcauchy := Tcalc.coefficient (f i) R (D.majorant i) hR (D.nonnegative i)
        (I.actual.term_disk ν hν l i y hy).1 (I.actual.term_disk ν hν l i y hy).2
      have hpol := Tcalc.polynomial (f i) R (D.majorant i) hR (D.nonnegative i) hcauchy J h
      have hRform : 1 + ‖h‖ / R = 1 + (1 + (D.mass i : ℝ)) * t / D.radius := by
        dsimp [R, t]
        field_simp
      have hpow : (1 + ‖h‖ / R) ^ J ≤ gM (D.mass i) := by
        rw [hRform]
        dsimp [gM]
        exact le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)
      calc
        ‖gevreyTaylorPolynomial (f i) J h‖ ≤ D.majorant i * (1 + ‖h‖ / R) ^ J := hpol
        _ ≤ D.majorant i * gM (D.mass i) :=
          mul_le_mul_of_nonneg_left hpow (D.nonnegative i)
        _ = u i := rfl
    have hu : Summable u := hweighted.1
    have hnormSum : Summable fun i => ‖gevreyTaylorPolynomial (f i) J h‖ :=
      hu.of_nonneg_of_le (fun i => norm_nonneg _) hpoint
    have htsum_u : ∑' i, u i ≤ D.fiberConstant * ∑' M : ℕ, D.ratio ^ M * gM M := hweighted.2
    have htail : ∑' M : ℕ, D.ratio ^ M * gM M ≤ Kgrow * ∑' M : ℕ, (Real.sqrt D.ratio) ^ M := by
      calc
        ∑' M, D.ratio ^ M * gM M ≤ ∑' M, Kgrow * (Real.sqrt D.ratio) ^ M :=
          hscalar.tsum_le_tsum hgrow hcompare
        _ = Kgrow * ∑' M, (Real.sqrt D.ratio) ^ M := by rw [tsum_mul_left]
    have hgeo : ∑' M : ℕ, (Real.sqrt D.ratio) ^ M = (1 - Real.sqrt D.ratio)⁻¹ :=
      tsum_geometric_of_lt_one hsqrt_pos.le hsqrt_lt
    have hhigh : D.fiberConstant * ∑' M, D.ratio ^ M * gM M ≤
        2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
          (1 - Real.sqrt D.ratio) := by
      calc
        D.fiberConstant * ∑' M, D.ratio ^ M * gM M ≤
            D.fiberConstant * (Kgrow * ∑' M, (Real.sqrt D.ratio) ^ M) :=
          mul_le_mul_of_nonneg_left htail D.fiberConstant_positive.le
        _ = D.fiberConstant * Kgrow * (1 - Real.sqrt D.ratio)⁻¹ := by
          rw [hgeo]
          ring
        _ = 2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
            (1 - Real.sqrt D.ratio) := by
          dsimp [Kgrow]
          rw [inv_eq_one_div]
          ring
    calc
      ‖∑' i, gevreyTaylorPolynomial (f i) J h‖ ≤ ∑' i, ‖gevreyTaylorPolynomial (f i) J h‖ :=
        norm_tsum_le_tsum_norm hnormSum
      _ ≤ ∑' i, u i := hnormSum.tsum_le_tsum hpoint hu
      _ ≤ D.fiberConstant * ∑' M, D.ratio ^ M * gM M := htsum_u
      _ ≤ 2 * D.fiberConstant * Real.exp ((-Real.log D.ratio) / 8) /
          (1 - Real.sqrt D.ratio) := hhigh
      _ ≤ geometricGevreyBound D := by
        have hcover := hp.bound_covers
        linarith [hmaj]


/-- The difference of two optimal polynomials is the higher one's tail. -/
theorem smallNeighbour_fullPolynomial_tail (ν : ℝ) (l J N : ℕ) (h : ℂ)
    (y : ℂ × MixedCoefficientPoint S) (hN : N ≤ J) :
    mixedSmallFullPolynomial S ν l J (h, y) - mixedSmallFullPolynomial S ν l N (h, y) =
      h ^ (N + 1) * ∑ q ∈ Finset.range (J - N),
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q)) y * h ^ q := by
  unfold mixedSmallFullPolynomial
  have hsplit : J + 1 = (N + 1) + (J - N) := by omega
  rw [hsplit, Finset.sum_range_add]
  rw [add_sub_cancel_left]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [pow_add]
  ring

/-- The Gevrey bound of the small-damping charges is nonnegative. -/
theorem smallNeighbour_gevreyBound_nonneg {G : MixedTreeCoefficients S} (I : MixedSmallInputs G) (ν : ℝ) :
    0 ≤ geometricGevreyBound (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) I.disks I.actual ν) := by
  set Dd := mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) I.disks I.actual ν
  unfold geometricGevreyBound
  have h1 : 0 ≤ ∑' i, Dd.majorant i := tsum_nonneg Dd.nonnegative
  have hs : Real.sqrt Dd.ratio < 1 := by
    calc Real.sqrt Dd.ratio < Real.sqrt 1 := Real.sqrt_lt_sqrt Dd.ratio_positive.le Dd.ratio_small
      _ = 1 := Real.sqrt_one
  have h2 : 0 < 1 - Real.sqrt Dd.ratio := by linarith
  have h3 := Dd.fiberConstant_positive
  positivity

/-- Neighbouring optimal polynomials differ by at most `2 B 4^{-(N+1)}` where the higher degree times `|h|` is at most a
quarter of the Gevrey cutoff (maximum principle for the tail on the disk `|s| ≤ cut / J`).
Source: `08-mixed.tex:737–768,1166–1183`. -/
theorem smallNeighbour_fullPolynomial_diff {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    (ν : ℝ) (hν : 0 ≤ ν) (l : ℕ) (y : ℂ × MixedCoefficientPoint S)
    (hy : y ∈ mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)))
    (N J : ℕ) (hNJ : N ≤ J) (h : ℂ)
    (hJ : (J : ℝ) * ‖h‖ ≤ geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio / 4) :
    ‖mixedSmallFullPolynomial S ν l J (h, y) - mixedSmallFullPolynomial S ν l N (h, y)‖ ≤
      2 * geometricGevreyBound (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) I.disks I.actual ν) *
        (1 / 4) ^ (N + 1) := by
  set gB := geometricGevreyBound (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) I.disks I.actual ν)
    with hgB
  set gcut := geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio with hgcut
  have hgB0 : 0 ≤ gB := smallNeighbour_gevreyBound_nonneg I ν
  have hgcut : 0 < gcut := by
    rw [hgcut]; unfold geometricGevreyCutoff
    have hl := Real.log_neg G.ratio_positive G.ratio_small
    have hr := I.disks.radius_positive
    exact lt_min one_pos (by nlinarith)
  rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
  · have hN0 : N = 0 := by omega
    subst hJ0; subst hN0
    simp only [sub_self, norm_zero]
    positivity
  set ρ : ℝ := gcut / J with hρ
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hρ0 : 0 < ρ := div_pos hgcut hJr
  have hh : ‖h‖ ≤ ρ / 4 := by
    rw [hρ, div_div, le_div_iff₀ (by positivity)]
    linarith
  set c : ℕ → ℂ := fun e => mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν e) y with hc
  set Q : ℂ → ℂ := fun s => ∑ q ∈ Finset.range (J - N), c (N + 1 + q) * s ^ q with hQ
  have htail : ∀ s : ℂ, mixedSmallFullPolynomial S ν l J (s, y) - mixedSmallFullPolynomial S ν l N (s, y) =
      s ^ (N + 1) * Q s := fun s => smallNeighbour_fullPolynomial_tail ν l J N s y hNJ
  have hbound : ∀ s : ℂ, ‖s‖ ≤ ρ →
      ‖mixedSmallFullPolynomial S ν l J (s, y) - mixedSmallFullPolynomial S ν l N (s, y)‖ ≤ 2 * gB := by
    intro s hs
    have hJs : (J : ℝ) * ‖s‖ ≤ gcut := by
      calc (J : ℝ) * ‖s‖ ≤ J * ρ := by gcongr
        _ = gcut := by rw [hρ]; field_simp
    have hNs : (N : ℝ) * ‖s‖ ≤ gcut := by
      have : (N : ℝ) ≤ J := by exact_mod_cast hNJ
      nlinarith [norm_nonneg s]
    have h1 := smallNeighbour_fullPolynomial_norm_le I ν hν l y hy s J hJs
    have h2 := smallNeighbour_fullPolynomial_norm_le I ν hν l y hy s N hNs
    have := norm_sub_le (mixedSmallFullPolynomial S ν l J (s, y)) (mixedSmallFullPolynomial S ν l N (s, y))
    linarith
  have hQdiff : Differentiable ℂ Q := by
    rw [hQ]
    fun_prop
  have hsphere : ∀ s ∈ frontier (Metric.ball (0 : ℂ) ρ), ‖Q s‖ ≤ 2 * gB / ρ ^ (N + 1) := by
    intro s hs
    rw [frontier_ball (0 : ℂ) hρ0.ne'] at hs
    have hsn : ‖s‖ = ρ := by simpa using hs
    have h1 := hbound s hsn.le
    rw [htail s, norm_mul, norm_pow, hsn] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hQdiff.diffContOnCl hsphere
    (z := h) (by
      rw [closure_ball (0 : ℂ) hρ0.ne']
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith)
  rw [htail h, norm_mul, norm_pow]
  calc ‖h‖ ^ (N + 1) * ‖Q h‖ ≤ (ρ / 4) ^ (N + 1) * (2 * gB / ρ ^ (N + 1)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hh _) hmax (norm_nonneg _) (by positivity)
    _ = 2 * gB * ((ρ / 4) ^ (N + 1) / ρ ^ (N + 1)) := by ring
    _ = 2 * gB * (1 / 4) ^ (N + 1) := by
        rw [← div_pow]
        congr 2
        field_simp

/-- The stage-true values of the bins `p` and `p + 1` at a point with slots below `7/4` of the slot radius and a
coefficient point in the coefficient room differ by at most `K 2^{-Q_p}` where `Q_{p+1} |h|` is at most a quarter of
the Gevrey cutoff. Source: `08-mixed.tex:737–768,1166–1183,1197–1210`. -/
theorem smallNeighbour_trueBase_diff {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ Kv : ℝ, 0 ≤ Kv ∧ ∀ (p : ℤ) (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
      (pt : MixedCoefficientPoint S),
      (∀ t, ‖z.1 t‖ ≤ 7 / 4 * κ.slot) →
      pt ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) →
      (fastGevreyDegree κ.gevrey (p + 1) : ℝ) * ‖smallInverseRatio g (fastExtension D) z‖ ≤
        geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio / 4 →
      ‖smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p z pt -
          smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true (p + 1) z pt‖ ≤
        Kv * (1 / 2) ^ fastGevreyDegree κ.gevrey p := by
  classical
  obtain ⟨Kp, hKp0, hKp⟩ := smallClockPrefactor_sum_le g ν
  set gB := geometricGevreyBound (mixedSmallGevreyData G (64 * mixedContourBase (mixedRoomData S)) I.disks I.actual ν)
    with hgB
  have hgB0 : 0 ≤ gB := smallNeighbour_gevreyBound_nonneg I ν
  refine ⟨Kp * (2 * gB), by positivity, ?_⟩
  intro p z pt hz hpt hJ
  by_cases hcharge : ν ∈ smallChargeSet S
  swap
  · simp only [smallBaseValueAt, if_neg hcharge, sub_self, norm_zero]
    positivity
  have hslot := κ.slot_pos
  have hslotle := κ.slot_le
  set h := smallInverseRatio g (fastExtension D) z with hhdef
  set Dv := fastSlotAt g z.1 .shift trivial with hDv
  set N := fastGevreyDegree κ.gevrey p with hN
  set J := fastGevreyDegree κ.gevrey (p + 1) with hJdef
  have hNJ : N ≤ J := by
    rw [hN, hJdef]
    unfold fastGevreyDegree
    apply Nat.floor_le_floor
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) κ.gevrey_pos.le
  have hy : (Dv, pt) ∈ mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) := by
    refine ⟨?_, hpt⟩
    have := hz (fastSlotEquiv g ⟨.shift, trivial⟩)
    show ‖z.1 (fastSlotEquiv g ⟨.shift, trivial⟩)‖ < 1 / 2
    nlinarith
  have hdiff : smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p z pt -
      smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true (p + 1) z pt =
      smallChargeFactor g ν z.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z.1 *
          (mixedSmallFullPolynomial S ν l N (h, (Dv, pt)) - mixedSmallFullPolynomial S ν l J (h, (Dv, pt))) := by
    simp only [smallBaseValueAt, if_pos hcharge, ↓reduceIte, add_sub_add_left_eq_sub]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => (mul_sub _ _ _).symm
  rw [hdiff, norm_mul]
  have hz1 : ∀ t, ‖z.1 t‖ ≤ 1 := fun t => (hz t).trans (by linarith)
  have hθ : ∀ c : Fin 2, ‖smallTheta g c z.1‖ ≤ 1 / 2 := fun c => by
    have h1 := smallStage_theta_le g κ c z.1 hz
    have e : 7 / 4 * κ.slot / (8 * κ.slot) = 7 / 32 := by field_simp; ring
    rw [e] at h1
    linarith
  have hK := hKp z.1 hz1 (hθ 0) (hθ 1)
  have hterm : ∀ l, ‖mixedSmallFullPolynomial S ν l N (h, (Dv, pt)) -
      mixedSmallFullPolynomial S ν l J (h, (Dv, pt))‖ ≤ 2 * gB * (1 / 4) ^ (N + 1) := by
    intro l
    rw [norm_sub_rev]
    exact smallNeighbour_fullPolynomial_diff I ν hν l (Dv, pt) hy N J hNJ h hJ
  have hsum : ‖∑ l ∈ Finset.range (mixedSmallClusterBound S ν), smallClockPrefactor g ν l z.1 *
      (mixedSmallFullPolynomial S ν l N (h, (Dv, pt)) - mixedSmallFullPolynomial S ν l J (h, (Dv, pt)))‖ ≤
      (∑ l ∈ Finset.range (mixedSmallClusterBound S ν), ‖smallClockPrefactor g ν l z.1‖) *
        (2 * gB * (1 / 4) ^ (N + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hterm l) (norm_nonneg _)
  have h4 : (1 / 4 : ℝ) ^ (N + 1) ≤ (1 / 2) ^ N := by
    calc (1 / 4 : ℝ) ^ (N + 1) ≤ (1 / 4) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ (1 / 2) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
  calc ‖smallChargeFactor g ν z.1‖ * ‖∑ l ∈ Finset.range (mixedSmallClusterBound S ν), smallClockPrefactor g ν l z.1 *
        (mixedSmallFullPolynomial S ν l N (h, (Dv, pt)) - mixedSmallFullPolynomial S ν l J (h, (Dv, pt)))‖ ≤
        ‖smallChargeFactor g ν z.1‖ * ((∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          ‖smallClockPrefactor g ν l z.1‖) * (2 * gB * (1 / 4) ^ (N + 1))) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖smallChargeFactor g ν z.1‖ * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          ‖smallClockPrefactor g ν l z.1‖) * (2 * gB * (1 / 4) ^ (N + 1)) := by ring
    _ ≤ Kp * (2 * gB * (1 / 2) ^ N) := by gcongr
    _ = Kp * (2 * gB) * (1 / 2) ^ N := by ring

end Hilbert16.MixedLayers
