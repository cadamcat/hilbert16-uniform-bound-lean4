import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBothLargeRatioData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
/-! # Undamped mixed rate data at the actual selected slope -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The actual ratio-zero limit supplies the intercept classification;
no boundedness assumption on the second clock is used.
Source: 08-mixed.tex:18–39; 10-terminal.tex:973–1029. -/
theorem mixed_zero_ratio_actual_rates {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (hratio : Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 0)) :
    MixedBoundedWRateData S := by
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun j => hpos S.left j (fun n => (guards n).2.2.2.1 j)
  · exact fun j => hpos S.right j (fun n => (guards n).2.2.2.2.1 j)
  · exact fun j hj => hfast S.left j (fun n => (guards n).2.2.2.2.2.1 j hj)
  · exact fun j hj => hfast S.right j (fun n => (guards n).2.2.2.2.2.2.1 j hj)

/-- Rate hypotheses for an undamped source use the actual selected slope,
with the original fast margin reduced by one half. -/
structure MixedUndampedSlopeData (S : MixedSpec) (r : ℝ) : Prop where
  nonnegative : 0 ≤ r
  positive : 0 < r → (∀ j, 0 < S.left.rate r j) ∧ (∀ j, 0 < S.right.rate r j)
  zero : r = 0 →
    (∀ j, 0 ≤ S.left.intercept j ∧ (S.left.intercept j = 0 → 0 < S.left.slope j)) ∧
    (∀ j, 0 ≤ S.right.intercept j ∧ (S.right.intercept j = 0 → 0 < S.right.slope j))
  fast : (∀ j ∈ S.left.fast, S.fastLower/2 ≤ S.left.rate r j) ∧
    (∀ j ∈ S.right.fast, S.fastLower/2 ≤ S.right.rate r j)

/-- The sole remaining finite-slope obstruction is a zero limiting rate
at a positive slope. This witness is retained for a later clock change.
Source: 08-mixed.tex:18–39; 11-counting.tex:724–750. -/
theorem mixed_undamped_actual_slope_alternative {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (r : ℝ) (hr : 0 ≤ r)
    (ratio : Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r)) :
    MixedUndampedSlopeData S r ∨
      (0 < r ∧ ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0)) := by
  classical
  obtain ⟨_,hl,hright,hfl,hfr⟩ := mixed_original_finite_ratio_rates C sequence admitted r ratio
  by_cases hzero : r = 0
  · subst r
    obtain ⟨zl,zr,_,_⟩ := mixed_zero_ratio_actual_rates C sequence admitted ratio
    exact Or.inl ⟨le_rfl,by norm_num,fun _ => ⟨zl,zr⟩,hfl,hfr⟩
  · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hzero)
    by_cases hall : (∀ j, 0 < S.left.rate r j) ∧ (∀ j, 0 < S.right.rate r j)
    · exact Or.inl ⟨hr,fun _ => hall,fun hz => (hzero hz).elim,hfl,hfr⟩
    · apply Or.inr
      refine ⟨hp,?_⟩
      by_cases hleft : ∀ j, 0 < S.left.rate r j
      · have hnot : ¬ ∀ j, 0 < S.right.rate r j := fun hh => hall ⟨hleft,hh⟩
        push_neg at hnot
        obtain ⟨j,hj⟩ := hnot
        exact Or.inr ⟨j,le_antisymm hj (hright j)⟩
      · push_neg at hleft
        obtain ⟨j,hj⟩ := hleft
        exact Or.inl ⟨j,le_antisymm hj (hl j)⟩

end Hilbert16.RawPackets
