import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalClockSelection
/-! # Strict clock margins in the infinite-ratio additive corner -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- An inner clock bounded below by a fixed number greater than one
turns divergence of the clock ratio into divergence of every fixed affine
gap. The inverse ratio tends to zero on the same sequence.
Source: 10-terminal.tex:319–330,517–530; 11-counting.tex:724–750. -/
theorem additive_infinite_ratio_affine_gaps
    (q Q : ℕ → ℝ) (threshold : ℝ) (hthreshold : 1 < threshold)
    (inner : ∀ n, threshold < q n)
    (ratio : Tendsto (fun n => Q n / q n) atTop atTop) :
    (∀ c : ℝ, Tendsto (fun n => Q n - c * q n) atTop atTop) ∧
      Tendsto (fun n => q n / Q n) atTop (𝓝 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ n, 1 + ε ≤ q n := by
  refine ⟨?_, ?_, (threshold - 1) / 2, by linarith, ?_⟩
  · intro c
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [ratio.eventually_ge_atTop (c + max b 0 + 1)] with n hn
    have hq : 0 < q n := by linarith [inner n]
    have hineq := (le_div_iff₀ hq).mp hn
    have hqone : 1 < q n := hthreshold.trans (inner n)
    have hb : b ≤ max b 0 := le_max_left _ _
    have hb0 : 0 ≤ max b 0 := le_max_right _ _
    nlinarith
  · simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp ratio
  · intro n
    linarith [inner n]

/-- A finite selected inner limit retains a strict margin above one.
The original threshold is allowed to be reached in the limit.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–750. -/
theorem additive_selected_inner_clock
    (q : ℕ → ℝ) (threshold : ℝ) (hthreshold : 1 < threshold)
    (inner : ∀ n, threshold < q n)
    (selected : (∃ r : ℝ, 0 ≤ r ∧ Tendsto q atTop (𝓝 r)) ∨ Tendsto q atTop atTop) :
    Tendsto q atTop atTop ∨ ∃ r : ℝ, 1 < r ∧ Tendsto q atTop (𝓝 r) := by
  rcases selected with ⟨r, _, hr⟩ | hlarge
  · exact Or.inr ⟨r, hthreshold.trans_le
      (ge_of_tendsto hr (Eventually.of_forall fun n => (inner n).le)), hr⟩
  · exact Or.inl hlarge

/-- The ratio alone forces the outer clock and action length to diverge;
every stronger fixed ratio guard has a positive affine margin. No new
subsequence is chosen for these margins.
Source: 10-terminal.tex:319–330,517–530,973–1029;
11-counting.tex:724–750. -/
theorem additive_infinite_ratio_clock_margins
    (q Q : ℕ → ℝ) (threshold : ℝ) (hthreshold : 1 < threshold)
    (inner : ∀ n, threshold < q n)
    (ratio : Tendsto (fun n => Q n / q n) atTop atTop) :
    Tendsto Q atTop atTop ∧ Tendsto (fun n => Q n - q n) atTop atTop ∧
      ∀ c : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ Q n - c * q n := by
  have hg := (additive_infinite_ratio_affine_gaps q Q threshold hthreshold inner ratio).1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zero_mul, sub_zero] using hg 0
  · simpa only [one_mul] using hg 1
  · intro c
    exact ⟨1, zero_lt_one, (hg c).eventually_ge_atTop 1⟩

end Hilbert16.RawPackets
