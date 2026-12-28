import Hilbert16.TerminalModels.StateCoordinateInverse
import Hilbert16.TerminalModels.StateCoordinateLinear
import Hilbert16.TerminalModels.StateEuler
/-! # Actual analytic moving roots with independent ordinary arguments -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter
open scoped Topology

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}

/-- A simple root of the actual joint analytic field extends to an analytic
moving root. The root ignores the proposed state argument; the zero equation,
its local uniqueness and regularity are retained on a joint neighborhood.
Source: 10-terminal.tex:199–211. -/
theorem analytic_moving_root (f : (Fin n → 𝕜) → 𝕜)
    (j : Fin n) (c : Fin n → 𝕜) (hf : AnalyticAt 𝕜 f c) (hfc : f c = 0)
    (hstate : fderiv 𝕜 f c (Pi.single j 1) ≠ 0) :
    ∃ root : (Fin n → 𝕜) → 𝕜, AnalyticAt 𝕜 root c ∧ root c = c j ∧
      (∀ x, root (zeroState j x) = root x) ∧
      ∀ᶠ x in 𝓝 c,
        f (Function.update x j (root x)) = 0 ∧
        fderiv 𝕜 f (Function.update x j (root x)) (Pi.single j 1) ≠ 0 ∧
        (f x = 0 ↔ x j = root x) := by
  obtain ⟨G, hG, hGc, hleft, hright⟩ := analytic_state_coordinate_inverse f j c hf hstate
  have hb : replaceState j f c = zeroStateLinear j c := by
    simp [replaceState, zeroState, hfc]
  rw [hb] at hG hGc hright
  let graph := fun x => G (zeroStateLinear j x)
  let root := fun x => graph x j
  have hlin : AnalyticAt 𝕜 (zeroStateLinear (𝕜 := 𝕜) j) c :=
    (zeroStateLinear (𝕜 := 𝕜) j).analyticAt c
  have hgraph : AnalyticAt 𝕜 graph c := hG.comp hlin
  have hroot : AnalyticAt 𝕜 root c :=
    ((ContinuousLinearMap.proj j : (Fin n → 𝕜) →L[𝕜] 𝕜).analyticAt _).comp hgraph
  have hgraphc : graph c = c := hGc
  have ht : Tendsto graph (𝓝 c) (𝓝 c) := by
    simpa only [hgraphc] using hgraph.continuousAt.tendsto
  have hdu : ContinuousAt (fun x => fderiv 𝕜 f x (Pi.single j 1)) c :=
    hf.fderiv.continuousAt.clm_apply continuousAt_const
  have hregular : ∀ᶠ x in 𝓝 c, fderiv 𝕜 f (graph x) (Pi.single j 1) ≠ 0 :=
    ht.eventually (hdu.eventually_ne hstate)
  have hzero_tendsto := (zeroStateLinear (𝕜 := 𝕜) j).continuous.continuousAt.tendsto (x := c)
  have hgraphid : ∀ᶠ x in 𝓝 c,
      graph x = Function.update x j (root x) ∧ f (graph x) = 0 := by
    filter_upwards [hzero_tendsto.eventually hright] with x hx
    have hfield := congrFun hx.1 j
    refine ⟨?_, ?_⟩
    · classical
      ext i
      by_cases hi : i = j
      · subst i; simp [root]
      · simpa [graph, zeroState, hi] using hx.2 i hi
    · simpa [replaceState, zeroState, graph] using hfield
  refine ⟨root, hroot, congrFun hgraphc j, ?_, ?_⟩
  · intro x
    have hidem : zeroStateLinear j (zeroState j x) = zeroStateLinear j x := by
      simp [zeroState]
    simp only [root, graph, hidem]
  · filter_upwards [hgraphid, hregular, hleft] with x hx hreg hleftx
    refine ⟨hx.1 ▸ hx.2, hx.1 ▸ hreg, ?_⟩
    constructor
    · intro hfx
      have hmap : replaceState j f x = zeroStateLinear j x := by
        simp [replaceState, zeroState, hfx]
      rw [hmap] at hleftx
      exact (congrFun hleftx j).symm
    · intro hxroot
      have heq : Function.update x j (root x) = x := by
        rw [← hxroot, Function.update_eq_self]
      simpa only [hx.1, heq] using hx.2

#print axioms analytic_moving_root

end Hilbert16.TerminalModels
