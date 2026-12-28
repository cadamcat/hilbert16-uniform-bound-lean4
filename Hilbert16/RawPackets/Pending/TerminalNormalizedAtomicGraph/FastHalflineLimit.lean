import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
/-! # Compatible finite-time limits on a half-line -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric
open scoped Topology

/-- Finite-time limits on the same original sequence glue by uniqueness of
limits. The resulting half-line trajectory keeps the original state bound.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem scalar_fast_halfline_limit (v : ℕ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (r : ℝ)
    (pieces : ∀ A : ℝ, 0 < A → ∃ z : ℝ → ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt z (A * f (A * s) (z s)) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |z s| ≤ r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun n => v n (A * s)) atTop (𝓝 (z s))) :
    ∃ z : ℝ → ℝ, ContinuousOn z (Ici 0) ∧
      (∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt z (f u (z u)) (Ici 0) u) ∧
      (∀ u ∈ Ici (0 : ℝ), |z u| ≤ r) ∧
      ∀ u ∈ Ici (0 : ℝ), Tendsto (fun n => v n u) atTop (𝓝 (z u)) := by
  let z := fun u => limUnder atTop (fun n => v n u)
  have compatible (A : ℝ) (hA : 0 < A) (w : ℝ → ℝ)
      (hw : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun n => v n (A * s)) atTop (𝓝 (w s)))
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) A) : z u = w (u / A) := by
    have hs : u / A ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 hA.le, (div_le_one hA).mpr hu.2⟩
    have heq : A * (u / A) = u := by field_simp
    have h := hw (u / A) hs
    rw [heq] at h
    exact h.limUnder_eq
  have hd (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt z (f u (z u)) (Ici 0) u := by
    let A := u + 1
    have hA : 0 < A := by dsimp [A]; linarith [hu.out]
    have huA : u < A := by dsimp [A]; linarith
    obtain ⟨w, hw, hs, hc⟩ := pieces A hA
    have hmem : u / A ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu hA.le, (div_le_one hA).mpr huA.le⟩
    have hdu := (hw (u / A) hmem).comp u ((hasDerivAt_id u).div_const A)
    have hpoint := compatible A hA w hc u ⟨hu, huA.le⟩
    have heq : A * (u / A) = u := by field_simp
    have hvalue : (A * f (A * (u / A)) (w (u / A))) * (1 / A) = f u (z u) := by
      rw [heq, ← hpoint]
      field_simp
    rw [hvalue] at hdu
    apply hdu.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ hu
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds huA)] with t ht htA
    exact compatible A hA w hc t ⟨ht, htA.le⟩
  refine ⟨z, fun u hu => (hd u hu).continuousWithinAt, hd, ?_, ?_⟩
  · intro u hu
    obtain ⟨w, hw, hs, hc⟩ := pieces (u + 1) (by linarith [hu.out])
    have huA : u ∈ Icc (0 : ℝ) (u + 1) := ⟨hu, by linarith⟩
    rw [compatible (u + 1) (by linarith [hu.out]) w hc u huA]
    exact hs _ ⟨div_nonneg hu (by linarith [hu.out]),
      (div_le_one (by linarith [hu.out])).mpr huA.2⟩
  · intro u hu
    obtain ⟨w, hw, hs, hc⟩ := pieces (u + 1) (by linarith [hu.out])
    have hpos : 0 < u + 1 := by linarith [hu.out]
    have heq : (u + 1) * (u / (u + 1)) = u := by field_simp
    have h := hc (u / (u + 1)) ⟨div_nonneg hu hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    rw [heq, ← compatible (u + 1) hpos w hc u ⟨hu, by linarith⟩] at h
    exact h

end Hilbert16.RawPackets
