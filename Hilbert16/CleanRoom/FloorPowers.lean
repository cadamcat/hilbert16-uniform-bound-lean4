import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Power comparison at the selected floor inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V : Endpoint source}
  {R : FloorPlan I} {B : Segment X I V} {δ : NumericalWidth}

private theorem of_log_bound {x y : ℝ} (px : 0 < x) (py : 0 < y)
    (sx : x ≤ 1) (sy : y ≤ 1) {N : ℕ}
    (h : |Real.log y| ≤ (N : ℝ) * |Real.log x|) : x ^ N ≤ y := by
  apply (Real.log_le_log_iff (pow_pos px N) py).mp
  rw [Real.log_pow]
  rw [abs_of_nonpos (Real.log_nonpos py.le sy), abs_of_nonpos (Real.log_nonpos px.le sx),
    mul_neg] at h
  exact neg_le_neg_iff.mp h

/-- After realization each width dominates a fixed positive
power of the other on exactly the chosen subsequence.
Source: `05-elimination.tex:593–605,985–1008`. -/
theorem Realizes.powers (h : R.Realizes B δ) :
    ∃ L N : ℕ, 0 < L ∧ 0 < N ∧ ∀ᶠ a in atTop,
      let t := δ.value (B.clock (R.extension.subsequence a))
      t ^ L ≤ R.value a ∧ R.value a ^ N ≤ t := by
  obtain ⟨lim,c,K,hc,hK,comp⟩ := h
  obtain ⟨L,hL⟩ := exists_nat_gt K
  obtain ⟨N,hN⟩ := exists_nat_gt c⁻¹
  have pos : 0 < (N : ℝ) := (inv_pos.mpr hc).trans hN
  refine ⟨L,N,Nat.cast_pos.mp (hK.trans hL),Nat.cast_pos.mp pos,?_⟩
  filter_upwards [comp, lim.eventually (gt_mem_nhds zero_lt_one)] with a ha small
  have one : 1 ≤ (N : ℝ) * c := (inv_le_iff_one_le_mul₀ hc).mp hN.le
  refine ⟨of_log_bound (δ.positive _) (R.positive a) (δ.small _) small.le
    (ha.2.trans (mul_le_mul_of_nonneg_right hL.le (abs_nonneg _))),
    of_log_bound (R.positive a) (δ.positive _) small.le (δ.small _) ?_⟩
  have lower := mul_le_mul_of_nonneg_left ha.1 pos.le
  rw [← mul_assoc] at lower
  exact (le_mul_of_one_le_left (abs_nonneg _) one).trans lower

/-- A negligible input remains below every power requested on
the realized floor, after the reference records are fixed.
Source: `05-elimination.tex:687–705,870–898`. -/
theorem Realizes.negligible (h : R.Realizes B δ) {v : ℕ → ℝ}
    (small : FloorNegligible δ v) (M : ℕ) :
    ∀ᶠ a in atTop, |v (B.clock (R.extension.subsequence a))| ≤ R.value a ^ M := by
  obtain ⟨L,_,_,_,powers⟩ := h.powers
  have cofinal := (B.clock_strict.comp R.extension.strictMono).tendsto_atTop
  filter_upwards [powers, cofinal.eventually (small (L * M))] with a ha hv
  rw [Real.norm_eq_abs, pow_mul] at hv
  exact hv.trans (pow_le_pow_left₀ (pow_pos (δ.positive _) _).le ha.1 _)

#print axioms Realizes.powers
#print axioms Realizes.negligible

end Hilbert16.CleanRoom.FloorPlan
