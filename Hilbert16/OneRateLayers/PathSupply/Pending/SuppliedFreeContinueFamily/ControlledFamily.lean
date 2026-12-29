import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.FlagPaths.ExplicitFamilyCaps
/-! # A controlled ℕ-family of tests from members with common bounds -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- An ordinary test returns, for every open neighbourhood of its germ at infinity, into that
neighbourhood for all sufficiently large real arguments: its real reference eventually lies in
the neighbourhood, because the real parts of the holomorphic values converge to the germ on the
real axis, where the values agree with the real reference. -/
private theorem ordinary_return_into_open {n : ℕ} {b : Space n} {N : ℕ}
    (T : OrdinaryTest n b N) (W : Set (Space n)) (hW : IsOpen W) (hb : b ∈ W) :
    ∃ start : ℝ, ∀ u, start ≤ u → T.real_reference u ∈ W := by
  let realPart := fun x : ComplexSpace n => fun j => (x j).re
  have hcontinuous : Continuous realPart := continuous_pi fun j =>
    Complex.continuous_re.comp (continuous_apply j)
  have hreturn : Tendsto (fun u : ℝ => realPart (T.value u)) atTop (𝓝 b) := by
    simpa [realPart, Function.comp_def] using
      hcontinuous.continuousAt.tendsto.comp T.return_to_germ
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    (hreturn.eventually (hW.mem_nhds hb))
  refine ⟨max (T.start + 1) s, ?_⟩
  intro u hu
  have hsu : s ≤ u := (le_max_right _ _).trans hu
  have hstart : T.start < u := by
    have hle : T.start + 1 ≤ u := (le_max_left _ _).trans hu
    linarith
  have hdomain : (u : ℂ) ∈ T.domain :=
    T.forward_domain (u : ℂ) (by simpa using hstart)
      (by simpa using T.halfWidth_positive)
  have hagreement := T.real_agreement u hdomain
  have hreal : realPart (T.value u) = T.real_reference u := by
    funext j
    rw [hagreement]
    simp [realPart]
  rw [← hreal]
  exact hs u hsu

end Hilbert16.OneRateLayers.PathSupply
