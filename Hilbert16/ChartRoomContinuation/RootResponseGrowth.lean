import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.ChartRoomContinuation.ResponseGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
/-! # Growth on the inward portion of the root room -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology

/-- At an input covered by both evaluations, retaining its lift preserves
every independent jet. Source: `04-calculus.tex:93–109,223–229`. -/
theorem jet_eq_of_same_input_lift {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {S S' : Set ℂ} {input input' : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g S input) (E' : LiftedEvaluation g S' input') {z : ℂ}
    (hz : z ∈ S) (hz' : z ∈ S') (same : input z = input' z) (lift : E.lift = E'.lift)
    (word : List (ComplexDerivativeSlot d)) : E.jet word z = E'.jet word z := by
  obtain ⟨r, hr⟩ := E.sample_representative hz
  obtain ⟨s, hs⟩ := E'.sample_representative hz'
  let s' : RepresentativeAt g E.lift (input z) :=
    ⟨s.representative, same.symm ▸ s.contains, s.same_lift.trans lift.symm⟩
  have localEq := complexIndependentJet_eventuallyEq (RepresentativeAt.same_germ_SourceTuples r s') word
  calc
    E.jet word z = complexIndependentJet word (g.value r.representative) (input z) := hr word
    _ = complexIndependentJet word (g.value s.representative) (input z) := localEq.eq_of_nhds
    _ = complexIndependentJet word (g.value s.representative) (input' z) :=
      congrArg (complexIndependentJet word (g.value s.representative)) same
    _ = E'.jet word z := (hs word).symm

end Hilbert16.OneRateLayers
