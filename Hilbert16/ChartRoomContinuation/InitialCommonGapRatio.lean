import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
/-! # A vanishing modulus for uniformly diverging logarithmic gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

/-- A set of admissible logarithmic gaps that diverge uniformly in the real
coordinate has one vanishing gap-ratio modulus. The modulus can bound gaps
for every later choice of trial path. Source `02-flags.tex:636–697` and
`04-calculus.tex:46–57`. -/
theorem initialCommon_gapRatio_exists (admitted : ℝ → ℝ → Prop)
    (floors : ∀ G : ℝ, ∃ U : ℝ, ∀ u g, U ≤ u → admitted u g → G ≤ g)
    {C : ℝ} (nonnegative : 0 ≤ C) (p : ℕ) :
    ∃ (E : VanishingModulus) (U : ℝ), ∀ u g, U ≤ u → admitted u g → gapRatio C p g ≤ E.value u := by
  let ratios (u : ℝ) : Set ℝ := insert 0 {r | ∃ g, admitted u g ∧ r = min 1 (gapRatio C p g)}
  have zero_mem (u : ℝ) : 0 ∈ ratios u := mem_insert _ _
  have bounded (u : ℝ) : BddAbove (ratios u) := by
    refine ⟨1, ?_⟩
    intro r hr
    rcases mem_insert_iff.mp hr with zero | ⟨g, _, eq⟩
    · rw [zero]
      exact zero_le_one
    · rw [eq]
      exact min_le_left _ _
  have lower (u : ℝ) : 0 ≤ sSup (ratios u) := le_csSup (bounded u) (zero_mem u)
  let E : VanishingModulus := {
    value := fun u => sSup (ratios u)
    nonnegative := lower
    tends_zero := by
      rw [Metric.tendsto_atTop]
      intro ε εPositive
      obtain ⟨G, small⟩ := eventually_atTop.mp
        ((tendsto_gapRatio nonnegative p).eventually (gt_mem_nhds (half_pos εPositive)))
      obtain ⟨U, lateGap⟩ := floors G
      refine ⟨U, fun u late => ?_⟩
      have upper : sSup (ratios u) ≤ ε / 2 := by
        apply csSup_le ⟨0, zero_mem u⟩
        intro r hr
        rcases mem_insert_iff.mp hr with zero | ⟨g, hg, eq⟩
        · rw [zero]
          exact (half_pos εPositive).le
        · rw [eq]
          exact (min_le_right _ _).trans (small g (lateGap u g late hg)).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (lower u)]
      linarith only [upper, εPositive] }
  obtain ⟨G, small⟩ := eventually_atTop.mp
    ((tendsto_gapRatio nonnegative p).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨U, lateGap⟩ := floors G
  refine ⟨E, U, fun u g late hg => ?_⟩
  have h := le_csSup (bounded u) (mem_insert_of_mem 0
    (show min 1 (gapRatio C p g) ∈ {r | ∃ g, admitted u g ∧ r = min 1 (gapRatio C p g)} from ⟨g, hg, rfl⟩))
  rwa [min_eq_right (small g (lateGap u g late hg)).le] at h

#print axioms initialCommon_gapRatio_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
