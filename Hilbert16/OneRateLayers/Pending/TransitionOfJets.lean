import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
/-!
# Uniform transitions from eventual jet bounds of their evaluations
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Take `K₀, H₀` from `hjet`; for `K ≥ K₀` and `H ⊇ H₀` the structure `UniformTransition` is
`{ truncation := Q, evaluation := ev restricted to the admitted fringe, estimate := hjet' K H … }`
(PacketBounds.lean); window points are fringe points with ready threshold, and the truncation
equation is `rfl`. -/
/-- A fixed truncation with formula evaluations whose jets decay at the budget from one constant and one
threshold on gives uniform transitions with that truncation. -/
theorem eventually_uniformTransition_of_jets {Tag : Type} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (T.test i)) (t : TransitionRequest m)
    (Q : PrefixTruncation C.tree t.sign t.band t.prefixValues t.budget)
    (hQ : ∀ a ∈ Q.terms, a < max 0 t.budget + 1)
    (ev : ∀ i, FormulaEvaluation (E i)
      (PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList)
      ((T.test i).geometry.room t.sign t.band).fringe)
    (hjet : EventuallyInThreshold T fun K H => ∀ i word, word ∈ R.derivatives → ∀ z,
      z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖(ev i).jet word z‖ ≤ K * Real.exp
          (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    EventuallyInThreshold T fun K H => ∃ U : UniformTransition T E t H K, U.truncation = Q := by
  unfold EventuallyInThreshold at hjet ⊢
  obtain ⟨K₀, H₀, hH₀, hP⟩ := hjet
  refine ⟨K₀, H₀, hH₀, fun K H hK hH => ?_⟩
  exact ⟨{ truncation := Q
           truncation_terms := hQ
           evaluation := fun i => (ev i).restrict fun _ hz => hz.1
           estimate := fun i word hword z hz => hP K H hK hH i word hword z hz.1 hz.2.2 }, rfl⟩

end Hilbert16.OneRateLayers
