import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
/-! # Finite mixed trajectory limits beyond the old admitted input box -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- A retained working-state interval suffices for a finite mixed limit.
The initial-state box may be larger than the old kernel's admitted box.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem mixed_finite_extended_trajectory {S : MixedSpec}
    (M N α β σ r : ℝ) (hα : α < S.profileRadius) (hσ : σ < S.parameterRadius)
    (hr : 0 ≤ r) (hrS : r < S.stateRadius)
    (p : ℕ → MixedFiniteParameters S) (p₀ : MixedFiniteParameters S)
    (inside : ∀ n, p n ∈ mixedFiniteParameterBox S M N α β σ)
    (converges : Tendsto p atTop (𝓝 p₀)) (z : ℕ → ℝ → ℝ)
    (initial : ∀ n, z n 0 = (p n).2.2.2.2.1-S.stateCenter)
    (derivative : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (z n) (mixedFiniteField S (p n,t,z n t)) t)
    (state : ∀ n t, t ∈ Icc (0 : ℝ) 1 → |z n t| ≤ r) :
    ∃ z₀ : ℝ → ℝ, z₀ 0 = p₀.2.2.2.2.1-S.stateCenter ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z₀ (mixedFiniteField S (p₀,t,z₀ t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (p₀,t,z₀ t) ∈ mixedFiniteDomain S := by
  let R := (r+S.stateRadius)/2
  have hrR : r < R := by dsimp only [R]; linarith
  have hRS : R < S.stateRadius := by dsimp only [R]; linarith
  have hp₀ : p₀ ∈ mixedFiniteParameterBox S M N α β σ :=
    (mixedFiniteParameterBox_compact S M N α β σ).isClosed.mem_of_tendsto converges
      (Eventually.of_forall inside)
  have hi : Tendsto (fun n => z n 0) atTop (𝓝 (p₀.2.2.2.2.1-S.stateCenter)) := by
    simp_rw [initial]
    exact converges.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds.sub_const S.stateCenter
  obtain ⟨L,B,hB,hL,hbound⟩ := mixedFiniteField_bounds S M N α β σ R hα hσ hRS
  obtain ⟨z₀,hz₀,hd₀,hs₀,_⟩ := scalar_compact_trajectory_limit
    (mixedFiniteField S) (mixedFiniteParameterBox S M N α β σ) L B r R hr hrR hB hL hbound
    p p₀ inside hp₀ converges z _ hi derivative state
  refine ⟨z₀,hz₀,hd₀,?_⟩
  intro t ht
  exact mixedFiniteBox_subset S M N α β σ R hα hσ hRS
    ⟨hp₀,ht,abs_le.mp ((hs₀ t ht).trans hrR.le)⟩

end Hilbert16.RawPackets
