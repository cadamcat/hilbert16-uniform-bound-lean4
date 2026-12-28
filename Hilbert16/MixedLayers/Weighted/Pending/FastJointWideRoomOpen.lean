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
open scoped BigOperators Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private def jointOmegaDenominator (S : MixedSpec) : ℕ :=
  (∏ j, (S.left.intercept j).den) * ∏ j, (S.right.intercept j).den

private def jointOmegaIntScale (D : ℕ) (r : ℚ) : ℤ :=
  r.num * ((D / r.den : ℕ) : ℤ)

private theorem jointOmegaIntScale_cast {D : ℕ} {r : ℚ} (h : r.den ∣ D) :
    ((jointOmegaIntScale D r : ℤ) : ℚ) = (D : ℚ) * r := by
  obtain ⟨c, hc⟩ := h
  have hpos : 0 < r.den := r.den_pos
  unfold jointOmegaIntScale
  rw [hc, Nat.mul_div_cancel_left c hpos]
  push_cast
  rw [show (r.den : ℚ) * c * r = c * (r * r.den) by ring, Rat.mul_den_eq_num]
  ring

private theorem jointOmegaDenominator_pos (S : MixedSpec) : 0 < jointOmegaDenominator S := by
  unfold jointOmegaDenominator
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ => (S.left.intercept j).den_pos)
    (Finset.prod_pos fun j _ => (S.right.intercept j).den_pos)

private theorem jointOmegaDenominator_left_dvd (S : MixedSpec) (j : Fin S.left.count) :
    (S.left.intercept j).den ∣ jointOmegaDenominator S := by
  unfold jointOmegaDenominator
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

private theorem jointOmegaDenominator_right_dvd (S : MixedSpec) (j : Fin S.right.count) :
    (S.right.intercept j).den ∣ jointOmegaDenominator S := by
  unfold jointOmegaDenominator
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

private theorem jointOmegaIntScale_right_sum (S : MixedSpec) (μ : MixedFastIndex S) :
    (((∑ j : Fin S.right.count,
      jointOmegaIntScale (jointOmegaDenominator S) (S.right.intercept j) *
        (μ (Fin.natAdd S.left.count j) : ℤ)) : ℤ) : ℚ) =
      (jointOmegaDenominator S : ℚ) * mixedRightCost S false μ := by
  calc
    _ = ∑ j : Fin S.right.count,
        ((jointOmegaIntScale (jointOmegaDenominator S) (S.right.intercept j) : ℤ) : ℚ) *
          (μ (Fin.natAdd S.left.count j) : ℚ) := by simp
    _ = (jointOmegaDenominator S : ℚ) *
        ∑ j : Fin S.right.count, S.right.intercept j *
          (μ (Fin.natAdd S.left.count j) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [jointOmegaIntScale_cast (jointOmegaDenominator_right_dvd S j)]
      ring
    _ = (jointOmegaDenominator S : ℚ) * mixedRightCost S false μ := by
      simp [mixedRightCost]

private theorem jointOmegaIntScale_left_sum (S : MixedSpec) (μ : MixedFastIndex S) :
    (((∑ j : Fin S.left.count,
      jointOmegaIntScale (jointOmegaDenominator S) (S.left.intercept j) *
        (μ (Fin.castAdd S.right.count j) : ℤ)) : ℤ) : ℚ) =
      (jointOmegaDenominator S : ℚ) * mixedLeftCost S false μ := by
  calc
    _ = ∑ j : Fin S.left.count,
        ((jointOmegaIntScale (jointOmegaDenominator S) (S.left.intercept j) : ℤ) : ℚ) *
          (μ (Fin.castAdd S.right.count j) : ℚ) := by simp
    _ = (jointOmegaDenominator S : ℚ) *
        ∑ j : Fin S.left.count, S.left.intercept j *
          (μ (Fin.castAdd S.right.count j) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [jointOmegaIntScale_cast (jointOmegaDenominator_left_dvd S j)]
      ring
    _ = (jointOmegaDenominator S : ℚ) * mixedLeftCost S false μ := by
      simp [mixedLeftCost]

private theorem jointOmega_eq_inv_denominator (S : MixedSpec) :
    fastOmega S = 1 / (jointOmegaDenominator S : ℚ) := by
  simp [fastOmega, jointOmegaDenominator, Nat.cast_mul, Nat.cast_prod]

private theorem jointImbalance_multiple (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ q : ℤ, mixedChartImbalance S μ = fastOmega S * q := by
  let q : ℤ :=
    (∑ j : Fin S.right.count,
      jointOmegaIntScale (jointOmegaDenominator S) (S.right.intercept j) *
        (μ (Fin.natAdd S.left.count j) : ℤ)) -
    ∑ j : Fin S.left.count,
      jointOmegaIntScale (jointOmegaDenominator S) (S.left.intercept j) *
        (μ (Fin.castAdd S.right.count j) : ℤ)
  have hq : (q : ℚ) = (jointOmegaDenominator S : ℚ) * mixedChartImbalance S μ := by
    dsimp [q]
    rw [Int.cast_sub]
    rw [jointOmegaIntScale_right_sum, jointOmegaIntScale_left_sum]
    rw [mixedChartImbalance, mixedChartRightCharge, mixedChartLeftCharge]
    ring
  have hω := jointOmega_eq_inv_denominator S
  have hD : (jointOmegaDenominator S : ℚ) ≠ 0 := by
    exact_mod_cast (jointOmegaDenominator_pos S).ne'
  refine ⟨q, ?_⟩
  rw [hω, hq]
  field_simp [hD]

private theorem joint_norm_intCast_natAbs (l : ℤ) :
    ‖(l : ℂ)‖ = (l.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
  simp

private theorem exists_jointPole_gap {S : MixedSpec} (M : ℕ) (x : ℂ) (R : ℝ)
    (hR : 0 ≤ R)
    (hgap : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      (l.natAbs : ℝ) * R < ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * x‖) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
        δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * x‖ - (l.natAbs : ℝ) * R := by
  classical
  by_cases hM : M = 0
  · subst M
    refine ⟨1, by norm_num, ?_⟩
    intro μ l hl hlM
    have : 0 < l.natAbs := Int.natAbs_pos.mpr hl
    omega
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
    have hωpos : 0 < (fastOmega S : ℝ) := fastOmega_pos S
    let Kbox : ℕ := ⌈((M : ℝ) * (‖x‖ + R) + 1) / (fastOmega S : ℝ)⌉₊ + 1
    let Bfin : Finset (ℤ × ℤ) :=
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0) ×ˢ Finset.Icc (-(Kbox : ℤ)) (Kbox : ℤ)
    let Bfilt : Finset (ℤ × ℤ) :=
      Bfin.filter (fun lq => ∃ μ : MixedFastIndex S,
        mixedChartImbalance S μ = fastOmega S * (lq.2 : ℚ))
    let gapFn : ℤ × ℤ → ℝ := fun lq =>
      ‖((fastOmega S * (lq.2 : ℚ) : ℚ) : ℂ) + (lq.1 : ℂ) * x‖ -
        (lq.1.natAbs : ℝ) * R
    have hpoint : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
        0 < ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * x‖ -
          (l.natAbs : ℝ) * R := by
      intro μ l hl hlM
      linarith [hgap μ l hl hlM]
    have hBnonempty : Bfilt.Nonempty := by
      refine ⟨(1, 0), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · apply Finset.mem_product.mpr
        constructor
        · apply Finset.mem_erase.mpr
          constructor
          · norm_num
          · apply Finset.mem_Icc.mpr
            have : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hMpos
            omega
        · apply Finset.mem_Icc.mpr
          omega
      · refine ⟨0, ?_⟩
        simp [mixedChartImbalance, mixedChartRightCharge, mixedChartLeftCharge,
          mixedRightCost, mixedLeftCost]
    have hgapPos : ∀ lq ∈ Bfilt, 0 < gapFn lq := by
      intro lq hlq
      obtain ⟨hlqfin, μ, hμ⟩ := Finset.mem_filter.mp hlq
      have hlfin := (Finset.mem_product.mp hlqfin).1
      have hlmem := Finset.mem_erase.mp hlfin
      have hl : lq.1 ≠ 0 := hlmem.1
      have hlabs : lq.1.natAbs ≤ M := by
        have habs : |lq.1| ≤ (M : ℤ) := by
          apply abs_le.mpr
          exact (Finset.mem_Icc.mp hlmem.2)
        have habs' : (lq.1.natAbs : ℤ) ≤ (M : ℤ) := by
          rw [Int.natCast_natAbs]
          exact habs
        exact_mod_cast habs'
      have heq := hpoint μ lq.1 hl hlabs
      have hqC : (mixedChartImbalance S μ : ℂ) =
          ((fastOmega S : ℝ) : ℂ) * (lq.2 : ℂ) := by exact_mod_cast hμ
      have hEq : gapFn lq =
          ‖(mixedChartImbalance S μ : ℂ) + (lq.1 : ℂ) * x‖ -
            (lq.1.natAbs : ℝ) * R := by
        simp [gapFn, hqC, Rat.cast_mul, Rat.cast_intCast]
      rw [hEq]
      exact heq
    obtain ⟨lq₀, hlq₀, hmin⟩ := Finset.exists_min_image Bfilt gapFn hBnonempty
    have hδpos : 0 < gapFn lq₀ := hgapPos lq₀ hlq₀
    let δ : ℝ := min 1 (gapFn lq₀)
    refine ⟨δ, ?_, ?_⟩
    · dsimp [δ]
      exact lt_min (by norm_num) hδpos
    · intro μ l hl hlM
      obtain ⟨q, hq⟩ := jointImbalance_multiple S μ
      have hlbounds : -(M : ℤ) ≤ l ∧ l ≤ (M : ℤ) := by
        have hlabs : |l| ≤ (M : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hlM
        exact abs_le.mp hlabs
      have hKge : ((M : ℝ) * (‖x‖ + R) + 1) / (fastOmega S : ℝ) ≤ (Kbox : ℝ) := by
        dsimp [Kbox]
        calc
          _ ≤ (⌈((M : ℝ) * (‖x‖ + R) + 1) / (fastOmega S : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ _ := by simp
      by_cases hqin : |q| ≤ (Kbox : ℤ)
      · have hqmem : q ∈ Finset.Icc (-(Kbox : ℤ)) (Kbox : ℤ) :=
          Finset.mem_Icc.mpr (abs_le.mp hqin)
        have hlmem : l ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 :=
          Finset.mem_erase.mpr ⟨hl, Finset.mem_Icc.mpr hlbounds⟩
        have hmem : (l, q) ∈ Bfilt := by
          apply Finset.mem_filter.mpr
          constructor
          · exact Finset.mem_product.mpr ⟨hlmem, hqmem⟩
          · exact ⟨μ, hq⟩
        have hminle : gapFn lq₀ ≤ gapFn (l, q) := hmin (l, q) hmem
        have hqC : (mixedChartImbalance S μ : ℂ) =
            ((fastOmega S : ℝ) : ℂ) * (q : ℂ) := by exact_mod_cast hq
        have hgapEq : gapFn (l, q) =
            ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * x‖ - (l.natAbs : ℝ) * R := by
          simp [gapFn, hqC, Rat.cast_mul, Rat.cast_intCast]
        have hδle : δ ≤ gapFn (l, q) := by
          dsimp [δ]
          exact (min_le_right _ _).trans hminle
        rw [hgapEq] at hδle
        exact hδle
      · have hqbig : (Kbox : ℤ) < |q| := by omega
        have hqR : (Kbox : ℝ) < (|q| : ℝ) := by exact_mod_cast hqbig
        have hKbox : ((M : ℝ) * (‖x‖ + R) + 1) / (fastOmega S : ℝ) < (|q| : ℝ) :=
          lt_of_le_of_lt hKge hqR
        have hqmul : (M : ℝ) * (‖x‖ + R) + 1 < (fastOmega S : ℝ) * (|q| : ℝ) := by
          simpa [mul_comm] using (div_lt_iff₀ hωpos).mp hKbox
        have hqC : (mixedChartImbalance S μ : ℂ) =
            ((fastOmega S : ℝ) : ℂ) * (q : ℂ) := by exact_mod_cast hq
        have hωnorm : ‖((fastOmega S : ℝ) : ℂ) * (q : ℂ)‖ =
            (fastOmega S : ℝ) * (|q| : ℝ) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hωpos.le,
            Complex.norm_intCast]
        have hlNorm : ‖(l : ℂ) * x‖ ≤ (M : ℝ) * ‖x‖ := by
          rw [norm_mul, joint_norm_intCast_natAbs]
          have hlabs : (l.natAbs : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlM
          exact mul_le_mul_of_nonneg_right hlabs (norm_nonneg x)
        have hrev : ‖((fastOmega S : ℝ) : ℂ) * (q : ℂ)‖ ≤
            ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * x‖ + ‖(l : ℂ) * x‖ := by
          rw [← hqC]
          calc
            ‖(mixedChartImbalance S μ : ℂ)‖ =
                ‖((mixedChartImbalance S μ : ℂ) + (l : ℂ) * x) - (l : ℂ) * x‖ := by congr 1 <;> abel
            _ ≤ _ := norm_sub_le _ _
        have hnorm_lower : (M : ℝ) * R + 1 <
            ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * x‖ := by
          rw [hωnorm] at hrev
          linarith
        have hlR : (l.natAbs : ℝ) * R ≤ (M : ℝ) * R := by
          apply mul_le_mul_of_nonneg_right _ hR
          exact_mod_cast hlM
        have hδle1 : δ ≤ 1 := by dsimp [δ]; exact min_le_left _ _
        have hbound : 1 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * x‖ -
            (l.natAbs : ℝ) * R := by linarith
        exact hδle1.trans hbound

private theorem mixedChartPoleFree_gap {S : MixedSpec} {M : ℕ} {c β : ℂ}
    (hfree : mixedChartPoleFree S M c β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : MixedFastIndex S, ∀ l : ℤ,
      l ≠ 0 → l.natAbs ≤ M → δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - β)‖ := by
  have hgap : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      0 < ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - β)‖ := by
    intro μ l hl hlM
    exact norm_pos_iff.mpr (hfree μ l hl hlM)
  obtain ⟨δ, hδ, hδle⟩ := exists_jointPole_gap M (c - β) 0 (by norm_num) (by
    intro μ l hl hlM
    simpa using hgap μ l hl hlM)
  refine ⟨δ, hδ, ?_⟩
  intro μ l hl hlM
  simpa using hδle μ l hl hlM

private theorem mixedChartPoleFree_of_gap_near {S : MixedSpec} {M : ℕ} {c₀ β₀ c β : ℂ}
    {δ : ℝ}
    (hgap : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c₀ - β₀)‖)
    (hmove : (M : ℝ) * (‖c - c₀‖ + ‖β - β₀‖) < δ) :
    mixedChartPoleFree S M c β := by
  intro μ l hl hlM hzero
  have hlbound : ‖(l : ℂ)‖ ≤ (M : ℝ) := by
    rw [joint_norm_intCast_natAbs]
    exact_mod_cast hlM
  have hdiff : ‖(c₀ - β₀) - (c - β)‖ ≤ ‖c - c₀‖ + ‖β - β₀‖ := by
    calc
      ‖(c₀ - β₀) - (c - β)‖ = ‖(c₀ - c) + (β - β₀)‖ := by congr 1 <;> ring
      _ ≤ ‖c₀ - c‖ + ‖β - β₀‖ := norm_add_le _ _
      _ = ‖c - c₀‖ + ‖β - β₀‖ := by rw [norm_sub_rev]
  have hmove' : ‖(l : ℂ) * ((c₀ - β₀) - (c - β))‖ < δ := by
    calc
      ‖(l : ℂ) * ((c₀ - β₀) - (c - β))‖ =
          ‖(l : ℂ)‖ * ‖(c₀ - β₀) - (c - β)‖ := norm_mul _ _
      _ ≤ (M : ℝ) * (‖c - c₀‖ + ‖β - β₀‖) :=
        mul_le_mul hlbound hdiff (norm_nonneg _) (Nat.cast_nonneg _)
      _ < δ := hmove
  have hrel : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c₀ - β₀) =
      (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - β) +
        (l : ℂ) * ((c₀ - β₀) - (c - β)) := by ring
  rw [hzero, zero_add] at hrel
  have hnorm : ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c₀ - β₀)‖ < δ := by
    rw [hrel]
    exact hmove'
  have hbase := hgap μ l hl hlM
  linarith

private theorem joint_scaled_sum_lt {M δ a b : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (ha : a < δ / (4 * (M + 1))) (hb : b < δ / (4 * (M + 1)))
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) : M * (a + b) < δ := by
  have hsum : a + b < δ / (2 * (M + 1)) := by
    calc
      a + b < δ / (4 * (M + 1)) + δ / (4 * (M + 1)) := add_lt_add ha hb
      _ = δ / (2 * (M + 1)) := by field_simp <;> ring
  have hlast : M * (δ / (2 * (M + 1))) < δ := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  by_cases hMzero : M = 0
  · simp [hMzero]
    exact hδ
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hMzero)
    exact (mul_lt_mul_of_pos_left hsum hMpos).trans hlast

private theorem mixedChartPoleFreeDisc_of_gap_near {S : MixedSpec} {M : ℕ}
    {c₀ D₀ c Dv : ℂ} {δ : ℝ}
    (hgap : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c₀‖ -
        (l.natAbs : ℝ) * ‖D₀‖)
    (hmove : (M : ℝ) * (‖c - c₀‖ + ‖Dv - D₀‖) < δ) :
    ∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z := by
  intro z hz μ l hl hlM hzero
  have hlnorm : ‖(l : ℂ)‖ = (l.natAbs : ℝ) := by
    exact joint_norm_intCast_natAbs l
  have hlbound : ‖(l : ℂ)‖ ≤ (M : ℝ) := by
    rw [hlnorm]
    exact_mod_cast hlM
  have hD : ‖Dv‖ ≤ ‖D₀‖ + ‖Dv - D₀‖ := by
    have h := norm_sub_norm_le Dv D₀
    linarith
  have hbase : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * c = (l : ℂ) * z := by
    calc
      (mixedChartImbalance S μ : ℂ) + (l : ℂ) * c =
          ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z)) + (l : ℂ) * z := by ring
      _ = (l : ℂ) * z := by rw [hzero]; simp
  have hpert : ‖(l : ℂ)‖ * (‖c - c₀‖ + ‖Dv - D₀‖) < δ := by
    calc
      ‖(l : ℂ)‖ * (‖c - c₀‖ + ‖Dv - D₀‖) ≤
          (M : ℝ) * (‖c - c₀‖ + ‖Dv - D₀‖) :=
        mul_le_mul_of_nonneg_right hlbound (by positivity)
      _ < δ := hmove
  have hbaseBound :
      ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c₀‖ ≤
        ‖(l : ℂ)‖ * ‖D₀‖ +
          ‖(l : ℂ)‖ * (‖c - c₀‖ + ‖Dv - D₀‖) := by
    calc
      ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c₀‖ =
          ‖(l : ℂ) * z + (l : ℂ) * (c₀ - c)‖ := by rw [← hbase]; congr 1 <;> ring
      _ ≤ ‖(l : ℂ) * z‖ + ‖(l : ℂ) * (c₀ - c)‖ := norm_add_le _ _
      _ = ‖(l : ℂ)‖ * ‖z‖ + ‖(l : ℂ)‖ * ‖c₀ - c‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖(l : ℂ)‖ * ‖Dv‖ + ‖(l : ℂ)‖ * ‖c - c₀‖ := by
        rw [norm_sub_rev c₀ c]
        gcongr
      _ ≤ ‖(l : ℂ)‖ * (‖D₀‖ + ‖Dv - D₀‖) +
          ‖(l : ℂ)‖ * ‖c - c₀‖ := by gcongr
      _ = ‖(l : ℂ)‖ * ‖D₀‖ +
          ‖(l : ℂ)‖ * (‖c - c₀‖ + ‖Dv - D₀‖) := by ring
  have hbaseBound' :
      ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c₀‖ -
          (l.natAbs : ℝ) * ‖D₀‖ < δ := by
    rw [← hlnorm]
    linarith [hbaseBound, hpert]
  have hgap' := hgap μ l hl hlM
  linarith

private theorem exists_jointDisc_gap {S : MixedSpec} {M : ℕ} {c Dv : ℂ}
    (hfree : ∀ z : ℂ, ‖z‖ ≤ ‖Dv‖ → mixedChartPoleFree S M c z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : MixedFastIndex S, ∀ l : ℤ,
      l ≠ 0 → l.natAbs ≤ M →
        δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ - (l.natAbs : ℝ) * ‖Dv‖ := by
  have hgap : ∀ μ : MixedFastIndex S, ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ M →
      (l.natAbs : ℝ) * ‖Dv‖ < ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ := by
    intro μ l hl hlM
    have hlC : (l : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hl
    let z : ℂ := c + (mixedChartImbalance S μ : ℂ) / (l : ℂ)
    have hzgt : ‖z‖ > ‖Dv‖ := by
      by_contra hz
      have hzle : ‖z‖ ≤ ‖Dv‖ := le_of_not_gt hz
      have hpole := hfree z hzle
      have hzero : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - z) = 0 := by
        dsimp [z]
        field_simp [hlC]
        ring
      exact hpole μ l hl hlM hzero
    have hrel : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * c = (l : ℂ) * z := by
      dsimp [z]
      field_simp [hlC]
      ring
    have hlnorm : ‖(l : ℂ)‖ = (l.natAbs : ℝ) := by
      exact joint_norm_intCast_natAbs l
    rw [hrel, norm_mul, hlnorm]
    have hnatpos : 0 < (l.natAbs : ℝ) := by
      exact_mod_cast (Int.natAbs_pos.mpr hl)
    exact mul_lt_mul_of_pos_left hzgt hnatpos
  obtain ⟨δ, hδ, hδle⟩ := exists_jointPole_gap M c ‖Dv‖ (norm_nonneg Dv) hgap
  exact ⟨δ, hδ, hδle⟩


private theorem continuousAt_ne_mem_nhds {X : Type*} [TopologicalSpace X]
    {x : X} {f : X → ℂ} (hf : ContinuousAt f x) (hne : f x ≠ 0) :
    {y | f y ≠ 0} ∈ 𝓝 x := by
  have hopen : ({0} : Set ℂ)ᶜ ∈ 𝓝 (f x) :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hne)
  have h := hf.preimage_mem_nhds hopen
  exact Filter.mem_of_superset h (by
    intro y hy
    change f y ≠ 0
    simpa only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq] using hy)

private theorem joint_isOpen_mixedChartData_ordinaryDomain
    {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) : IsOpen Y.ordinaryDomain := by
  classical
  unfold MixedChartData.ordinaryDomain
  exact (((E.domain_open.inter (Y.clock 0).domain_open).inter
      (Y.clock 1).domain_open).inter
    (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open))

private theorem isOpen_mixedFastChartDomain_joint (N M : ℕ) (ρ : ℝ) :
    IsOpen (mixedFastChartDomain S N M ρ) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨hlarge, hsector, hstate, hparam, hfreeβ, hfree0⟩
  obtain ⟨δβ, hδβ, hδβle⟩ := mixedChartPoleFree_gap hfreeβ
  obtain ⟨δ0, hδ0, hδ0le⟩ := mixedChartPoleFree_gap hfree0
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  let ηβ : ℝ := δβ / (4 * ((M : ℝ) + 1))
  let η0 : ℝ := δ0 / (4 * ((M : ℝ) + 1))
  have hηβ : 0 < ηβ := by dsimp [ηβ]; positivity
  have hη0 : 0 < η0 := by dsimp [η0]; positivity
  have hc : ContinuousAt (fun y : MixedChartParameter S => y.1) x := by fun_prop
  have hβ : ContinuousAt (fun y : MixedChartParameter S => y.2.1) x := by fun_prop
  have hη : ContinuousAt (fun y : MixedChartParameter S => y.2.2) x := by fun_prop
  have hlargeN : {y : MixedChartParameter S | 64 * ((N : ℝ) + 1) < ‖y.1‖} ∈ 𝓝 x := by
    have h := hc.norm.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlarge)
    exact Filter.mem_of_superset h (by
      intro y hy
      change 64 * ((N : ℝ) + 1) < ‖y.1‖
      simpa only [Set.mem_preimage, Set.mem_Ioi] using hy)
  have hsectorN : {y : MixedChartParameter S | -‖y.1‖ / 2 < y.1.re} ∈ 𝓝 x := by
    have hf : ContinuousAt (fun y : MixedChartParameter S => -‖y.1‖ / 2 - y.1.re) x := by
      fun_prop
    have hmem : -‖x.1‖ / 2 - x.1.re < 0 := by linarith
    have h := hf.preimage_mem_nhds (isOpen_Iio.mem_nhds hmem)
    exact Filter.mem_of_superset h (by
      intro y hy
      change -‖y.1‖ / 2 < y.1.re
      simpa only [Set.mem_preimage, Set.mem_Iio, sub_lt_iff_lt_add, zero_add] using hy)
  have hstateN : {y : MixedChartParameter S | ‖y.2.1‖ < 1} ∈ 𝓝 x := by
    have h := hβ.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hstate)
    exact Filter.mem_of_superset h (by
      intro y hy
      change ‖y.2.1‖ < 1
      simpa only [Set.mem_preimage, Set.mem_Iio] using hy)
  have hparamN : {y : MixedChartParameter S |
      ‖y.2.2 - complexify S.parameterCenter‖ < ρ} ∈ 𝓝 x := by
    have hcsub : ContinuousAt (fun y : MixedChartParameter S =>
        y.2.2 - complexify S.parameterCenter) x := hη.sub continuousAt_const
    have h := hcsub.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hparam)
    exact Filter.mem_of_superset h (by
      intro y hy
      change ‖y.2.2 - complexify S.parameterCenter‖ < ρ
      simpa only [Set.mem_preimage, Set.mem_Iio] using hy)
  have hcβN : {y : MixedChartParameter S | ‖y.1 - x.1‖ < ηβ} ∈ 𝓝 x := by
    have hcsub : ContinuousAt (fun y : MixedChartParameter S => y.1 - x.1) x :=
      hc.sub continuousAt_const
    have hmem : ‖x.1 - x.1‖ < ηβ := by simpa using hηβ
    have h := hcsub.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hmem)
    exact Filter.mem_of_superset h (by
      intro y hy
      change ‖y.1 - x.1‖ < ηβ
      simpa only [Set.mem_preimage, Set.mem_Iio] using hy)
  have hββN : {y : MixedChartParameter S | ‖y.2.1 - x.2.1‖ < ηβ} ∈ 𝓝 x := by
    have hcsub : ContinuousAt (fun y : MixedChartParameter S => y.2.1 - x.2.1) x :=
      hβ.sub continuousAt_const
    have hmem : ‖x.2.1 - x.2.1‖ < ηβ := by simpa using hηβ
    have h := hcsub.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hmem)
    exact Filter.mem_of_superset h (by
      intro y hy
      change ‖y.2.1 - x.2.1‖ < ηβ
      simpa only [Set.mem_preimage, Set.mem_Iio] using hy)
  have hc0N : {y : MixedChartParameter S | ‖y.1 - x.1‖ < η0} ∈ 𝓝 x := by
    have hcsub : ContinuousAt (fun y : MixedChartParameter S => y.1 - x.1) x :=
      hc.sub continuousAt_const
    have hmem : ‖x.1 - x.1‖ < η0 := by simpa using hη0
    have h := hcsub.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hmem)
    exact Filter.mem_of_superset h (by
      intro y hy
      change ‖y.1 - x.1‖ < η0
      simpa only [Set.mem_preimage, Set.mem_Iio] using hy)
  apply Filter.mem_of_superset
    (Filter.inter_mem hlargeN (Filter.inter_mem hsectorN
      (Filter.inter_mem hstateN (Filter.inter_mem hparamN
        (Filter.inter_mem hcβN (Filter.inter_mem hββN hc0N))))))
  intro y hy
  simp only [Set.mem_inter_iff] at hy
  rcases hy with ⟨hlarge', hsector', hstate', hparam', hcβ', hββ', hc0'⟩
  refine ⟨hlarge', hsector', hstate', hparam', ?_, ?_⟩
  · apply mixedChartPoleFree_of_gap_near hδβle
    apply joint_scaled_sum_lt hM hδβ
    · simpa [ηβ] using hcβ'
    · simpa [ηβ] using hββ'
    · exact norm_nonneg _
    · exact norm_nonneg _
  · apply mixedChartPoleFree_of_gap_near hδ0le
    have hmove : (M : ℝ) * (‖y.1 - x.1‖ + ‖(0 : ℂ) - 0‖) < δ0 := by
      have h := joint_scaled_sum_lt hM hδ0 (by simpa [η0] using hc0')
        (show (0 : ℝ) < δ0 / (4 * ((M : ℝ) + 1)) by positivity)
        (norm_nonneg _) (by norm_num)
      simpa using h
    simpa using hmove


/- Proof structure. The ordinary domain and the finite strict coordinate bounds are open. The retained ratio and its
correction factors vary continuously there, so nonvanishing, regularity, and the strict unit floor persist locally. In
the `false` stage, finite charge pole lattices have a positive gap from the ratio at each admissible point; this gap
keeps both the chart domain and the closed detuning disk pole-free under small changes of their centers and radii.
Source: `08-mixed.tex:664–675,791–815`. -/
/-- The joint wide rooms are open. Source: `08-mixed.tex:664–675,1130–1135,1138–1183`. -/
theorem fastJointWideRoom_isOpen {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (Φ : MixedFastChartLibrary S)
    (ε r ra rs rp ν : ℝ) (s : Bool) (p : ℤ) : IsOpen (fastJointWideRoom g Y Φ ε r ra rs rp ν s p) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  rcases hq with ⟨hordinary, hamp, hstate, hparam, hslots, hnonzero, hstage, hfloor⟩
  let J := ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S
  let Q := fastPoleRatio g E
  have hordinaryCoord : ContinuousAt (fun q' : J => q'.1.2) q := by fun_prop
  have hampCoord : ContinuousAt (fun q' : J => fastAmplitudes q'.2) q := by
    fun_prop [fastAmplitudes]
  have hstateCoord : ContinuousAt (fun q' : J => q'.2.2.2.1) q := by fun_prop
  have hparamCoord : ContinuousAt (fun q' : J => q'.2.2.2.2) q := by fun_prop
  have hslotsCoord : ContinuousAt (fun q' : J => q'.1.1) q := by fun_prop
  have hunit : ContinuousAt (fun q' : J => g.ratioUnit E q'.1.2) q := by
    have hE : q.1.2 ∈ E.domain := by
      have hOrdExpanded : q.1.2 ∈ E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩
          (⋂ j, (Y.bounded j).domain) := by
        simpa [MixedChartData.ordinaryDomain] using hordinary
      exact hOrdExpanded.1.1.1
    have hbg₀ : ContinuousAt (fun w : ComplexSpace n => E.background w (g.leadingNode d)) q.1.2 :=
      (E.background_analytic (g.leadingNode d)).continuousOn.continuousAt
        (E.domain_open.mem_nhds hE)
    have hbg₁ : ContinuousAt (fun w : ComplexSpace n =>
        E.background w (g.leadingNode (otherMixedClock d))) q.1.2 :=
      (E.background_analytic (g.leadingNode (otherMixedClock d))).continuousOn.continuousAt
        (E.domain_open.mem_nhds hE)
    have hbg₂ : ContinuousAt (fun w : ComplexSpace n => E.background w g.ratioNode) q.1.2 :=
      (E.background_analytic g.ratioNode).continuousOn.continuousAt
        (E.domain_open.mem_nhds hE)
    have hordPart : ContinuousAt
        (fun w : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => w.2) q.1 := by
      fun_prop
    have hfirst : ContinuousAt
        (fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => w.1) q := by
      fun_prop
    have hbg₀' : ContinuousAt (fun w : J => E.background w.1.2 (g.leadingNode d)) q :=
      (hbg₀.comp hordPart).comp hfirst
    have hbg₁' : ContinuousAt (fun w : J =>
        E.background w.1.2 (g.leadingNode (otherMixedClock d))) q :=
      (hbg₁.comp hordPart).comp hfirst
    have hbg₂' : ContinuousAt (fun w : J => E.background w.1.2 g.ratioNode) q :=
      (hbg₂.comp hordPart).comp hfirst
    have harg : ContinuousAt (fun q' : J =>
        E.background q'.1.2 (g.leadingNode d) -
          E.background q'.1.2 (g.leadingNode (otherMixedClock d)) -
          E.background q'.1.2 g.ratioNode) q := (hbg₀'.sub hbg₁').sub hbg₂'
    change ContinuousAt (fun q' : J =>
      ((g.leadingCoeff d / g.leadingCoeff (otherMixedClock d) : ℝ) : ℂ) *
        Complex.exp (E.background q'.1.2 (g.leadingNode d) -
          E.background q'.1.2 (g.leadingNode (otherMixedClock d)) -
          E.background q'.1.2 g.ratioNode)) q
    exact continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp harg)
  have hnumcorr : ContinuousAt (fun q' : J =>
      1 + ∑ t, Q.numerator t q'.1.2 * q'.1.1 t) q := by
    change ContinuousAt (fun q' : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        ComplexSpace n) × MixedCoefficientPoint S => 1 + ∑ t,
      fastThetaCoeff g d ((fastSlotEquiv g).symm t).1 * q'.1.1 t) q
    fun_prop
  have hdenCorr : ContinuousAt (fun q' : J =>
      1 + ∑ t, Q.denominator t q'.1.2 * q'.1.1 t) q := by
    change ContinuousAt (fun q' : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
        ComplexSpace n) × MixedCoefficientPoint S => 1 + ∑ t,
      fastThetaCoeff g (otherMixedClock d) ((fastSlotEquiv g).symm t).1 * q'.1.1 t) q
    fun_prop
  have hnonzeroCont : ContinuousAt (fun q' : J =>
      g.ratioUnit E q'.1.2 * (1 + ∑ t, Q.numerator t q'.1.2 * q'.1.1 t)) q :=
    hunit.mul hnumcorr
  have hordinaryN : {q' : J | q'.1.2 ∈ Y.ordinaryDomain} ∈ 𝓝 q := by
    exact hordinaryCoord.preimage_mem_nhds
      ((joint_isOpen_mixedChartData_ordinaryDomain Y).mem_nhds hordinary)
  have hampN : {q' : J | ‖fastAmplitudes q'.2‖ < 2 * ra} ∈ 𝓝 q := by
    have h := hampCoord.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hamp)
    exact Filter.mem_of_superset h (by
      intro q' hq'
      change ‖fastAmplitudes q'.2‖ < 2 * ra
      simpa only [Set.mem_preimage, Set.mem_Iio] using hq')
  have hstateN : {q' : J | ‖q'.2.2.2.1‖ < 2 * rs} ∈ 𝓝 q := by
    have h := hstateCoord.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hstate)
    exact Filter.mem_of_superset h (by
      intro q' hq'
      change ‖q'.2.2.2.1‖ < 2 * rs
      simpa only [Set.mem_preimage, Set.mem_Iio] using hq')
  have hparamN : {q' : J | ‖q'.2.2.2.2 - complexify S.parameterCenter‖ < 2 * rp} ∈ 𝓝 q := by
    have hcoord : ContinuousAt (fun q' : J =>
        q'.2.2.2.2 - complexify S.parameterCenter) q := by fun_prop
    have h := hcoord.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hparam)
    exact Filter.mem_of_superset h (by
      intro q' hq'
      change ‖q'.2.2.2.2 - complexify S.parameterCenter‖ < 2 * rp
      simpa only [Set.mem_preimage, Set.mem_Iio] using hq')
  have hslotsN : {q' : J | ∀ t, ‖q'.1.1 t‖ < 2 * r} ∈ 𝓝 q := by
    change ∀ᶠ q' in 𝓝 q, ∀ t, ‖q'.1.1 t‖ < 2 * r
    have hEv : ∀ᶠ q' in 𝓝 q,
        ∀ t ∈ (Finset.univ : Finset (Fin (Fintype.card (FastSlotIndex g)))),
          ‖q'.1.1 t‖ < 2 * r := by
      rw [eventually_all_finset]
      intro t ht
      have hcoord : ContinuousAt
          (fun q' : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => q'.1.1 t) q := by fun_prop
      have hmem : ‖q.1.1 t‖ < 2 * r := hslots t
      have h := hcoord.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hmem)
      exact Filter.mem_of_superset h (by
        intro q' hq'
        change ‖q'.1.1 t‖ < 2 * r
        simpa only [Set.mem_preimage, Set.mem_Iio] using hq')
    exact hEv.mono (by
      intro q' hq' t
      exact hq' t (Finset.mem_univ _))
  have hnonzeroN : {q' : J | g.ratioUnit E q'.1.2 *
      (1 + ∑ t, Q.numerator t q'.1.2 * q'.1.1 t) ≠ 0} ∈ 𝓝 q :=
    continuousAt_ne_mem_nhds hnonzeroCont hnonzero
  have hfloorN : {q' : J | 2048 * ε < ‖g.ratioUnit E q'.1.2‖} ∈ 𝓝 q := by
    have h := hunit.norm.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfloor)
    exact Filter.mem_of_superset h (by
      intro q' hq'
      change 2048 * ε < ‖g.ratioUnit E q'.1.2‖
      simpa only [Set.mem_preimage, Set.mem_Ioi] using hq')
  have hbaseN : {q' : J | q'.1.2 ∈ Y.ordinaryDomain ∧
      ‖fastAmplitudes q'.2‖ < 2 * ra ∧ ‖q'.2.2.2.1‖ < 2 * rs ∧
      ‖q'.2.2.2.2 - complexify S.parameterCenter‖ < 2 * rp ∧
      (∀ t, ‖q'.1.1 t‖ < 2 * r) ∧
      g.ratioUnit E q'.1.2 * (1 + ∑ t, Q.numerator t q'.1.2 * q'.1.1 t) ≠ 0 ∧
      2048 * ε < ‖g.ratioUnit E q'.1.2‖} ∈ 𝓝 q := by
    apply Filter.mem_of_superset
      (Filter.inter_mem hordinaryN (Filter.inter_mem hampN
        (Filter.inter_mem hstateN (Filter.inter_mem hparamN
          (Filter.inter_mem hslotsN (Filter.inter_mem hnonzeroN hfloorN))))))
    intro q' h
    rcases h with ⟨ho, ha, hs, hp, hsl, hn, hf⟩
    change q'.1.2 ∈ Y.ordinaryDomain ∧ ‖fastAmplitudes q'.2‖ < 2 * ra ∧
      ‖q'.2.2.2.1‖ < 2 * rs ∧ ‖q'.2.2.2.2 - complexify S.parameterCenter‖ < 2 * rp ∧
      (∀ t, ‖q'.1.1 t‖ < 2 * r) ∧
      g.ratioUnit E q'.1.2 * (1 + ∑ t, Q.numerator t q'.1.2 * q'.1.1 t) ≠ 0 ∧
      2048 * ε < ‖g.ratioUnit E q'.1.2‖
    exact ⟨ho, ha, hs, hp, hsl, hn, hf⟩
  cases s with
  | true =>
      apply Filter.mem_of_superset hbaseN
      intro q' h
      rcases h with ⟨ho, ha, hs, hp, hsl, hn, hf⟩
      exact ⟨ho, ha, hs, hp, hsl, hn, by simp, hf⟩
  | false =>
      have hfalse := hstage rfl
      rcases hfalse with ⟨hregular, hchart, hdisc⟩
      have hdenValue : 1 + ∑ t, Q.denominator t q.1.2 * q.1.1 t ≠ 0 := hregular.2
      have hinverseValue : q.1.1 Q.inverseSlot ≠ 0 := hregular.1
      have hslotInvCont : ContinuousAt
          (fun q' : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => q'.1.1 Q.inverseSlot) q := by fun_prop
      have hratioValue : ContinuousAt (fun q' : J => Q.value q'.1) q := by
        dsimp [RationalPoleRatio.value]
        exact (hunit.mul hnumcorr).div (hslotInvCont.mul hdenCorr)
          (mul_ne_zero hinverseValue hdenValue)
      have hregularN : {q' : J | Q.Regular q'.1} ∈ 𝓝 q := by
        apply Filter.mem_of_superset
          (Filter.inter_mem
            (continuousAt_ne_mem_nhds hslotInvCont hinverseValue)
            (continuousAt_ne_mem_nhds hdenCorr hdenValue))
        intro q' h
        exact h
      have hchartCont : ContinuousAt (fun q' : J =>
          (Q.value q'.1, (0 : ℂ), q'.2.2.2.2)) q := by
        exact hratioValue.prodMk (continuousAt_const.prodMk hparamCoord)
      have hchartN : {q' : J | (Q.value q'.1, (0 : ℂ), q'.2.2.2.2) ∈
          mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) (2 * rp)} ∈ 𝓝 q :=
        hchartCont.preimage_mem_nhds
          ((isOpen_mixedFastChartDomain_joint _ _ _).mem_nhds hchart)
      let D₀ : ℂ := fastSlotAt g q.1.1 .shift trivial
      let c₀ : ℂ := Q.value q.1
      obtain ⟨δ, hδ, hgap⟩ := exists_jointDisc_gap hdisc
      let η : ℝ := δ / (4 * ((fastFiberOrder ν : ℝ) + 1))
      have hη : 0 < η := by dsimp [η]; positivity
      have hDcont : ContinuousAt
          (fun q' : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => fastSlotAt g q'.1.1 .shift trivial) q := by
        fun_prop [fastSlotAt]
      have hcNear : {q' : J | ‖Q.value q'.1 - c₀‖ < η} ∈ 𝓝 q := by
        have hcsub : ContinuousAt (fun q' : J => Q.value q'.1 - c₀) q :=
          hratioValue.sub continuousAt_const
        have hmem : ‖Q.value q.1 - c₀‖ < η := by
          change ‖c₀ - c₀‖ < η
          simpa using hη
        have h := hcsub.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hmem)
        exact Filter.mem_of_superset h (by
          intro q' hq'
          change ‖Q.value q'.1 - c₀‖ < η
          simpa only [Set.mem_preimage, Set.mem_Iio] using hq')
      have hDNear : {q' : J | ‖fastSlotAt g q'.1.1 .shift trivial - D₀‖ < η} ∈ 𝓝 q := by
        have hDsub : ContinuousAt (fun q' : J =>
            fastSlotAt g q'.1.1 .shift trivial - D₀) q := hDcont.sub continuousAt_const
        have hmem : ‖fastSlotAt g q.1.1 .shift trivial - D₀‖ < η := by
          change ‖D₀ - D₀‖ < η
          simpa using hη
        have h := hDsub.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hmem)
        exact Filter.mem_of_superset h (by
          intro q' hq'
          change ‖fastSlotAt g q'.1.1 .shift trivial - D₀‖ < η
          simpa only [Set.mem_preimage, Set.mem_Iio] using hq')
      have hdiscN : {q' : J | ∀ z : ℂ,
          ‖z‖ ≤ ‖fastSlotAt g q'.1.1 .shift trivial‖ →
          mixedChartPoleFree S (fastFiberOrder ν) (Q.value q'.1) z} ∈ 𝓝 q := by
        apply Filter.mem_of_superset (Filter.inter_mem hcNear hDNear)
        intro q' hq'
        rcases hq' with ⟨hc', hD'⟩
        change ‖Q.value q'.1 - c₀‖ < η at hc'
        change ‖fastSlotAt g q'.1.1 .shift trivial - D₀‖ < η at hD'
        have hmove : (fastFiberOrder ν : ℝ) *
            (‖Q.value q'.1 - c₀‖ +
              ‖fastSlotAt g q'.1.1 .shift trivial - D₀‖) < δ := by
          have h := joint_scaled_sum_lt (Nat.cast_nonneg _) hδ
            (by simpa [η] using hc') (by simpa [η] using hD')
            (norm_nonneg _) (norm_nonneg _)
          simpa [η] using h
        exact mixedChartPoleFreeDisc_of_gap_near hgap hmove
      apply Filter.mem_of_superset
        (Filter.inter_mem hbaseN
          (Filter.inter_mem hregularN (Filter.inter_mem hchartN hdiscN)))
      intro q' hq'
      rcases hq' with ⟨hbase', hstage'⟩
      rcases hbase' with ⟨ho, ha, hs, hp, hsl, hn, hf⟩
      rcases hstage' with ⟨hr, hc, hd⟩
      exact ⟨ho, ha, hs, hp, hsl, hn, (fun _ => ⟨hr, hc, hd⟩), hf⟩

end Hilbert16.MixedLayers
