import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # A covering evaluation at the common retained cutoff determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {d : ℕ} {ι : Type}
  {g : LiftedFunction Tag d} {input : ℂ → ComplexSpace d}

/-- At one retained determination, the original seed representatives
cover their union. It suffices that the input be continuous there, since
each representative's independent-input domain is open.
Source: 03-separation.tex:106–109; 04-calculus.tex:95–109,115–118. -/
theorem cutoff_cover_on_continuous_inputs (domain : ι → Set ℂ)
    (seed : ∀ i, LiftedEvaluation g (domain i) input) (retained : Tag)
    (determination : ∀ i, (seed i).lift = retained)
    (continuous : ∀ i z, z ∈ domain i → ContinuousAt input z) :
    ∃ U : LiftedEvaluation g (⋃ i, domain i) input,
      U.lift = retained ∧ ∀ i word z, z ∈ domain i → U.jet word z = (seed i).jet word z := by
  let joined := ⋃ i, domain i
  have coverage (z : ℂ) (hz : z ∈ joined) :
      ∃ (W : Set ℂ) (r : g.Representative), IsOpen W ∧ z ∈ W ∧ g.tag r = retained ∧
        ∀ w ∈ W ∩ joined, input w ∈ g.domain r := by
    obtain ⟨i, inside⟩ := mem_iUnion.mp hz
    obtain ⟨V, r, _, inV, tag, lives⟩ := (seed i).locally_represented z inside
    have inRoom := (lives z ⟨inV, inside⟩).1
    have near : input ⁻¹' g.domain r ∈ 𝓝 z :=
      (continuous i z inside).preimage_mem_nhds ((g.domain_open r).mem_nhds inRoom)
    obtain ⟨W, contained, openW, atZ⟩ := mem_nhds_iff.mp near
    exact ⟨W, r, openW, atZ, tag.trans (determination i), fun w hw => contained hw.1⟩
  let U := evaluationOfLocalCoverage g joined input retained coverage
  refine ⟨U, rfl, fun i word z hz => ?_⟩
  obtain ⟨W, r, _, inW, tag, lives⟩ := coverage z (mem_iUnion_of_mem i hz)
  have inside := lives z ⟨inW, mem_iUnion_of_mem i hz⟩
  exact (evaluation_jet_at_representative U (mem_iUnion_of_mem i hz) ⟨r, inside, tag⟩ word).trans
    (evaluation_jet_at_representative (seed i) hz ⟨r, inside, tag.trans (determination i).symm⟩ word).symm

/-- At one retained determination, open seed domains also suffice without
any continuity assumption on the test outside those domains.
Source: 03-separation.tex:106–109; 04-calculus.tex:95–109,115–118. -/
theorem cutoff_cover_on_open_domains (domain : ι → Set ℂ)
    (seed : ∀ i, LiftedEvaluation g (domain i) input) (retained : Tag)
    (determination : ∀ i, (seed i).lift = retained) (opens : ∀ i, IsOpen (domain i)) :
    ∃ U : LiftedEvaluation g (⋃ i, domain i) input,
      U.lift = retained ∧ ∀ i word z, z ∈ domain i → U.jet word z = (seed i).jet word z := by
  let joined := ⋃ i, domain i
  have coverage (z : ℂ) (hz : z ∈ joined) :
      ∃ (W : Set ℂ) (r : g.Representative), IsOpen W ∧ z ∈ W ∧ g.tag r = retained ∧
        ∀ w ∈ W ∩ joined, input w ∈ g.domain r := by
    obtain ⟨i, inside⟩ := mem_iUnion.mp hz
    obtain ⟨V, r, openV, inV, tag, lives⟩ := (seed i).locally_represented z inside
    exact ⟨V ∩ domain i, r, openV.inter (opens i), ⟨inV, inside⟩, tag.trans (determination i),
      fun w hw => (lives w hw.1).1⟩
  let U := evaluationOfLocalCoverage g joined input retained coverage
  refine ⟨U, rfl, fun i word z hz => ?_⟩
  obtain ⟨W, r, _, inW, tag, lives⟩ := coverage z (mem_iUnion_of_mem i hz)
  have inside := lives z ⟨inW, mem_iUnion_of_mem i hz⟩
  exact (evaluation_jet_at_representative U (mem_iUnion_of_mem i hz) ⟨r, inside, tag⟩ word).trans
    (evaluation_jet_at_representative (seed i) hz ⟨r, inside, tag.trans (determination i).symm⟩ word).symm

#print axioms cutoff_cover_on_continuous_inputs
#print axioms cutoff_cover_on_open_domains

end Hilbert16.CleanRoom.JointGrowth
