import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockSelection
/-! # Actual limiting rates with bounded second mixed clock -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedBoundedWRateData (S : MixedSpec) : Prop :=
  (∀ j, 0 ≤ S.left.intercept j ∧ (S.left.intercept j = 0 → 0 < S.left.slope j)) ∧
  (∀ j, 0 ≤ S.right.intercept j ∧ (S.right.intercept j = 0 → 0 < S.right.slope j)) ∧
  (∀ j ∈ S.left.fast, 0 < S.left.intercept j) ∧
  (∀ j ∈ S.right.fast, 0 < S.right.intercept j)

/-- The original independent rate guards give nonnegative intercepts
and strictly positive intercepts on every designated fast layer when
L diverges and W has a finite limit. Zero-intercept layers have positive
W coefficient and remain ordinary profiles.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
theorem mixed_bounded_W_actual_rates {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W)) :
    Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 0) ∧
      MixedBoundedWRateData S := by
  have hratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using finite.mul (tendsto_inv_atTop_zero.comp large)
  have guards (n : ℕ) := (C.admitted _).mp (admitted n)
  have hlim (R : MixedRateList) (j : Fin R.count) :
      Tendsto (fun n => R.rate ((C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) j)
        atTop (𝓝 (R.intercept j : ℝ)) := by
    simpa only [MixedRateList.rate, mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_const_nhds (x := (R.slope j : ℝ))).mul hratio)
  have hpos (R : MixedRateList) (j : Fin R.count)
      (hrate : ∀ n, 0 < R.rate ((C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) j) :
      0 ≤ R.intercept j ∧ (R.intercept j = 0 → 0 < R.slope j) := by
    have ha : (0 : ℝ) ≤ (R.intercept j : ℝ) :=
      ge_of_tendsto (hlim R j) (Eventually.of_forall fun n => (hrate n).le)
    refine ⟨by exact_mod_cast ha, ?_⟩
    intro hz
    have hc : 0 < (C.layout (sequence 0)).2.1 / (C.layout (sequence 0)).1 :=
      div_pos (guards 0).2.1 (guards 0).1
    have hp : 0 < (R.slope j : ℝ) * ((C.layout (sequence 0)).2.1 / (C.layout (sequence 0)).1) := by
      simpa only [MixedRateList.rate, hz, Rat.cast_zero, zero_add] using hrate 0
    have hb : (0 : ℝ) < (R.slope j : ℝ) := by
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hc.le)) hp
    exact_mod_cast hb
  have hfast (R : MixedRateList) (j : Fin R.count)
      (hrate : ∀ n, S.fastLower / 2 < R.rate ((C.layout (sequence n)).2.1 / (C.layout (sequence n)).1) j) :
      0 < R.intercept j := by
    have hb : S.fastLower / 2 ≤ (R.intercept j : ℝ) :=
      ge_of_tendsto (hlim R j) (Eventually.of_forall fun n => (hrate n).le)
    have hp : (0 : ℝ) < (R.intercept j : ℝ) := (half_pos S.fastLower_positive).trans_le hb
    exact_mod_cast hp
  refine ⟨hratio, ?_, ?_, ?_, ?_⟩
  · exact fun j => hpos S.left j (fun n => (guards n).2.2.2.1 j)
  · exact fun j => hpos S.right j (fun n => (guards n).2.2.2.2.1 j)
  · exact fun j hj => hfast S.left j (fun n => (guards n).2.2.2.2.2.1 j hj)
  · exact fun j hj => hfast S.right j (fun n => (guards n).2.2.2.2.2.2.1 j hj)

end Hilbert16.RawPackets
