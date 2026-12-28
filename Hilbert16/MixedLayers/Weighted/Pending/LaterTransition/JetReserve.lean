import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinJetSideWeight
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # The exponent reserve for bin-transition jets -/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private theorem jetReserve_order_bound (d q nw np : ℕ) :
    (nw : ℝ) + q * ((d : ℝ) + 1 + np) ≤
      ((d : ℝ) + 2) * (1 + q) * (1 + nw) * (1 + np) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hnw : (0 : ℝ) ≤ nw := Nat.cast_nonneg _
  have hnp : (0 : ℝ) ≤ np := Nat.cast_nonneg _
  let B : ℝ := (1 + nw) * (1 + np)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnpB : (1 : ℝ) + np ≤ B := by
    dsimp [B]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hnwB : (nw : ℝ) ≤ B := by
    have h : (1 : ℝ) + nw ≤ B := by
      dsimp [B]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hdim : (d : ℝ) + 1 + np ≤ ((d : ℝ) + 2) * (1 + np) := by
    nlinarith [mul_nonneg hd hnp]
  have hdimB : (d : ℝ) + 1 + np ≤ ((d : ℝ) + 2) * B :=
    hdim.trans (mul_le_mul_of_nonneg_left hnpB (by positivity))
  have hfirst : (nw : ℝ) ≤ ((d : ℝ) + 2) * B :=
    hnwB.trans (le_mul_of_one_le_left hB (by linarith))
  have hsecond := mul_le_mul_of_nonneg_left hdimB hq
  calc
    (nw : ℝ) + q * ((d : ℝ) + 1 + np) ≤
        ((d : ℝ) + 2) * B + q * (((d : ℝ) + 2) * B) :=
      add_le_add hfirst hsecond
    _ = ((d : ℝ) + 2) * (1 + q) * (1 + nw) * (1 + np) := by
      dsimp [B]
      ring

private theorem jetReserve_numerical (d q nw np : ℕ) (mass inv side : ℝ)
    (hmass : 0 ≤ mass) (hinv : 0 ≤ inv)
    (hside : (4 * ((d : ℝ) + 2) * (1 + q)) *
      (4 * (1 + nw) * (1 + np) * (1 + mass) * (1 + inv)) ≤ side) :
    16 * ((nw : ℝ) + q * ((d : ℝ) + 1 + np)) * mass ≤ side := by
  have hord := jetReserve_order_bound d q nw np
  have hpay : mass ≤ (1 + mass) * (1 + inv) := by
    nlinarith [mul_nonneg hmass hinv]
  have hbase : 0 ≤ 16 * ((d : ℝ) + 2) * (1 + q) * (1 + nw) * (1 + np) := by
    positivity
  calc
    16 * ((nw : ℝ) + q * ((d : ℝ) + 1 + np)) * mass ≤
        16 * (((d : ℝ) + 2) * (1 + q) * (1 + nw) * (1 + np)) * mass :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hord (by norm_num)) hmass
    _ = (16 * ((d : ℝ) + 2) * (1 + q) * (1 + nw) * (1 + np)) * mass := by ring
    _ ≤ (16 * ((d : ℝ) + 2) * (1 + q) * (1 + nw) * (1 + np)) *
        ((1 + mass) * (1 + inv)) := mul_le_mul_of_nonneg_left hpay hbase
    _ = (4 * ((d : ℝ) + 2) * (1 + q)) *
        (4 * (1 + nw) * (1 + np) * (1 + mass) * (1 + inv)) := by ring
    _ ≤ side := hside

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The enlarged side weight pays the combined bin-value and fixed-order Cauchy exponent.
Source: `02-flags.tex:602–615`; `08-mixed.tex:1132–1134,1138–1225`. -/
theorem MixedWeightedChart.bin_transition_jet_reserve (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {t : TransitionRequest m}
    (ht : t ∈ (X.plan array R').working.transitions) (hν : 0 ≤ X.charge t.prefixValues) :
    16 * (((X.binDegrees t).1 : ℝ) +
      (maxDerivativeLength (X.plan array R').working : ℝ) *
        ((m : ℝ) + 1 + ((X.binDegrees t).2 : ℝ))) *
      (∑ s, ∑ l, |(X.basePres _ hν).exponent s l|) ≤
        (X.plan array R').working.minimumSideWeight := by
  classical
  have hmass : 0 ≤ ∑ s, ∑ l, |(X.basePres _ hν).exponent s l| :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hinv : 0 ≤ ∑ s, if (X.basePres _ hν).Current t.band.val s then
      |(X.basePres _ hν).exponent s t.band|⁻¹ else 0 :=
    Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
  have hreserve := X.bin_jet_sideWeight array R' ht
  unfold MixedWeightedChart.binDegreeWeight at hreserve
  rw [dif_pos hν] at hreserve
  exact jetReserve_numerical m (maxDerivativeLength (X.plan array R').working)
    (X.binDegrees t).1 (X.binDegrees t).2 _ _ _ hmass hinv hreserve

end Hilbert16.MixedLayers
