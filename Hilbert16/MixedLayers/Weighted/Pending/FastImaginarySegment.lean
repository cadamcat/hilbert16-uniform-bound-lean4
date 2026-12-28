import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.LocallyConnected
/-!
# Uniqueness of holomorphic functions from real agreement along an imaginary segment
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter
open scoped Topology

/- Proof sketch. Put `h ζ := f (x + ζ • y) - g (x + ζ • y)` on `V := {ζ : ℂ | x + ζ • y ∈ O}` (open: preimage of `O` under the
continuous affine map). `h` is analytic on `V` (composition of `hf`, `hg` with the affine map
`ζ ↦ x + ζ • y`, `AnalyticAt.comp`, `analyticAt_const.add (analyticAt_id.smul analyticAt_const)`). Let
`V₀ := connectedComponentIn V 0`; it is open (`IsOpen.connectedComponentIn`, ℂ locally connected) and preconnected
(`isPreconnected_connectedComponentIn`), and contains the segment `{t * I | t ∈ [0,1]}` (the image of `Icc 0 1`
is connected, lies in `V` by `hseg`, contains `0`: `IsPreconnected.subset_connectedComponentIn`). `h` vanishes
frequently in `𝓝[≠] 0`: the real points `(s : ℂ)`, `s ≠ 0`, `s → 0` lie in `𝓝[≠] (0:ℂ)` (`Complex.ofReal` is continuous and
injective) and `h s = 0` there by `hreal`. By `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` `h = 0` on `V₀`,
in particular at `ζ = I` (`t = 1`). -/
/-- Two holomorphic functions on an open set that agree at the real-direction points `x + s y` near `x` agree at
`x + I y`, provided the imaginary segment `x + t I y`, `t ∈ [0,1]`, stays in the set. -/
theorem eq_of_imaginary_segment {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {O : Set P} (hO : IsOpen O)
    {f g : P → ℂ} (hf : AnalyticOnNhd ℂ f O) (hg : AnalyticOnNhd ℂ g O) {x y : P}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + ((t : ℂ) * Complex.I) • y ∈ O)
    (hreal : ∀ᶠ s : ℝ in 𝓝 0, f (x + (s : ℂ) • y) = g (x + (s : ℂ) • y)) :
    f (x + Complex.I • y) = g (x + Complex.I • y) := by
  -- `h` is the difference along the complex line through `x` in the direction `y`.
  let φ : ℂ → P := fun ζ => x + ζ • y
  let h : ℂ → ℂ := (f - g) ∘ φ
  let V : Set ℂ := {ζ | φ ζ ∈ O}
  have hφcont : Continuous φ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hV : IsOpen V := hO.preimage hφcont
  have h0V : (0 : ℂ) ∈ V := by
    have hmem : x + ((0 : ℂ) * Complex.I) • y ∈ O :=
      hseg 0 (left_mem_Icc.mpr zero_le_one)
    simpa [V, φ, zero_mul, zero_smul, add_zero] using hmem
  have hφan : AnalyticOnNhd ℂ φ V := by
    intro ζ _
    exact (analyticAt_const (v := x) (x := ζ)).add
      ((analyticAt_id (𝕜 := ℂ) (z := ζ)).smul (analyticAt_const (v := y) (x := ζ)))
  have hhan : AnalyticOnNhd ℂ h V :=
    (hf.sub hg).comp hφan (fun _ hζ => hζ)
  -- The segment from `0` to `I` lies in `V` and is preconnected, hence in the component of `0`.
  let seg : Set ℂ := (fun t : ℝ => (t : ℂ) * Complex.I) '' Icc (0 : ℝ) 1
  have hseg_sub : seg ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    simpa [V, φ] using hseg t ht
  have hseg_pc : IsPreconnected seg :=
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image (fun t : ℝ => (t : ℂ) * Complex.I)
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have h0seg : (0 : ℂ) ∈ seg := ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
  have hIseg : Complex.I ∈ seg := ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩
  let V₀ := connectedComponentIn V (0 : ℂ)
  have h0V₀ : (0 : ℂ) ∈ V₀ := mem_connectedComponentIn h0V
  have hIV₀ : Complex.I ∈ V₀ :=
    (hseg_pc.subset_connectedComponentIn h0seg hseg_sub) hIseg
  -- Real agreement near `x` makes `h` frequently zero on the punctured complex neighbourhood of `0`.
  -- Openness of `O` puts those real points in `V`.
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), h ζ = 0 := by
    have htend : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall ?_
        intro s hs
        exact Complex.ofReal_ne_zero.mpr (mem_compl_singleton_iff.mp hs)
    have hrealV : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), (s : ℂ) ∈ V :=
      (Complex.continuous_ofReal.tendsto (0 : ℝ)) (hV.mem_nhds h0V)
    have hreal0 : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), h (s : ℂ) = 0 := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [hreal, hrealV] with s hs hsV
      have : h (s : ℂ) = 0 ∧ φ (s : ℂ) ∈ O := by
        simp only [h, φ, Function.comp_apply, Pi.sub_apply]
        exact ⟨sub_eq_zero.mpr hs, hsV⟩
      exact this.1
    exact htend.frequently hreal0.frequently
  have hzero : EqOn h 0 V₀ :=
    (hhan.mono (connectedComponentIn_subset V (0 : ℂ))).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_connectedComponentIn h0V₀ hfreq
  exact sub_eq_zero.mp <| by
    simpa [h, φ, Function.comp_apply, Pi.sub_apply, Pi.zero_apply] using hzero hIV₀

end Hilbert16.MixedLayers
