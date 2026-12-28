import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
/-!
# Evaluations from actual local coverage

Local coverage of a fixed lifted function determines all its independent
jets. Matching representatives give the same ambient jet by equality on an
open neighborhood, so no path differentiation is used in this construction.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {d : ℕ}

/-- All ambient jets agree for two representatives at the same lifted point. -/
theorem representative_jet_eq (g : LiftedFunction Tag d) {lift : Tag}
    {x : ComplexSpace d} (r s : RepresentativeAt g lift x)
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (g.value r.representative) x =
      complexIndependentJet word (g.value s.representative) x := by
  have h : g.value r.representative =ᶠ[𝓝 x] g.value s.representative := by
    filter_upwards [(g.domain_open r.representative).mem_nhds r.contains,
      (g.domain_open s.representative).mem_nhds s.contains] with y hyr hys
    exact g.overlap r.representative s.representative
      (r.same_lift.trans s.same_lift.symm) ⟨hyr, hys⟩
  exact (complexIndependentJet_eventuallyEq h word).self_of_nhds

/-- An existing evaluation agrees with any representative of the same
retained determination, for every independent derivative word. -/
theorem evaluation_jet_at_representative {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input)
    {z : ℂ} (hz : z ∈ D) (r : RepresentativeAt g E.lift (input z))
    (word : List (ComplexDerivativeSlot d)) :
    E.jet word z = complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, s, _, hWz, htag, hlocal⟩ := E.locally_represented z hz
  exact ((hlocal z ⟨hWz, hz⟩).2 word).trans
    (representative_jet_eq g ⟨s, (hlocal z ⟨hWz, hz⟩).1, htag⟩ r word)

/-- Actual local representative coverage constructs a full evaluation. Its
jets are ambient independent derivatives of the fixed lifted function.
Source: 04-calculus.tex:90–109. -/
def evaluationOfLocalCoverage (g : LiftedFunction Tag d) (D : Set ℂ)
    (input : ℂ → ComplexSpace d) (lift : Tag)
    (cover : ∀ z ∈ D, ∃ (W : Set ℂ) (r : g.Representative),
      IsOpen W ∧ z ∈ W ∧ g.tag r = lift ∧
        ∀ w ∈ W ∩ D, input w ∈ g.domain r) : LiftedEvaluation g D input := by
  classical
  choose W r hW hanchor htag hcoverage using cover
  let sample : ∀ z ∈ D, RepresentativeAt g lift (input z) := fun z hz =>
    ⟨r z hz, hcoverage z hz z ⟨hanchor z hz, hz⟩, htag z hz⟩
  refine {
    lift := lift
    jet := fun word z => if hz : z ∈ D then
      complexIndependentJet word (g.value (sample z hz).representative) (input z) else 0
    locally_represented := ?_ }
  intro z hz
  refine ⟨W z hz, r z hz, hW z hz, hanchor z hz, htag z hz, ?_⟩
  intro w hw
  refine ⟨hcoverage z hz w hw, ?_⟩
  intro word
  simp only [dite_eq_left hw.2]
  exact representative_jet_eq g (sample w hw.2)
    ⟨r z hz, hcoverage z hz w hw, htag z hz⟩ word

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.representative_jet_eq
#print axioms Hilbert16.PacketCalculus.evaluation_jet_at_representative
#print axioms Hilbert16.PacketCalculus.evaluationOfLocalCoverage
