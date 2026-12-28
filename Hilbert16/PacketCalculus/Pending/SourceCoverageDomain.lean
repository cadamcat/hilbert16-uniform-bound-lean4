import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.LiftedEvaluation
noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The part of an open input domain covered at one retained determination
is open. Source: 04-calculus.tex:95–109,245–313.
Use `isOpen_iff_mem_nhds`. At a covered point choose its representative;
continuity on the open input domain makes the preimage of its open room
a neighborhood. Intersect with the input domain and reuse that same
representative at every point of the intersection. -/
theorem sourceCoverageDomain_open {Tag : Type} {d : ℕ}
    (g : LiftedFunction Tag d) (U : Set ℂ) (hU : IsOpen U)
    (input : ℂ → ComplexSpace d) (hinput : ContinuousOn input U) (lift : Tag) :
    IsOpen {z | z ∈ U ∧ Nonempty (RepresentativeAt g lift (input z))} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨hzU, ⟨r⟩⟩ := hz
  have hW_open : IsOpen (U ∩ input ⁻¹' (g.domain r.representative)) :=
    hinput.isOpen_inter_preimage hU (g.domain_open r.representative)
  have hzW : z ∈ U ∩ input ⁻¹' (g.domain r.representative) :=
    ⟨hzU, r.contains⟩
  filter_upwards [hW_open.mem_nhds hzW] with w hw
  exact ⟨hw.1, ⟨⟨r.representative, hw.2, r.same_lift⟩⟩⟩

end Hilbert16.PacketCalculus
