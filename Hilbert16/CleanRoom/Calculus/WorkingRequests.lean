import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Finite working requests with angular and Taylor margin -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {b : Space n}

/-- The extra ordinary requirements of a demand are neighborhoods of its ordinary germ.
The preparation can put a smaller compact box inside their finite intersection.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–50,110–114`. -/
def OrdinaryRequirementsAtGerm (R : PacketRequest m n k b) : Prop :=
  ∀ U ∈ R.ordinaryDomainRequirements, U ∈ 𝓝 (fun j => (b j : ℂ))

/-- A working request preserves the earlier calculation and has an ordinary box with spare
room in the argument domains specified by the demand.
Source: `03-separation.tex:91–112,132–147,191–204`; `04-calculus.tex:34–50,223–231`. -/
def WorkingRequest (demand working : PacketRequest m n k b) : Prop :=
  LaterRequestExtension demand working ∧
    ∀ U ∈ working.ordinaryDomainRequirements, closure working.ordinary.larger ⊆ U

/-- Raising the minimum side weight and the auxiliary real and Taylor orders preserves the
finite demands and the already selected join data. The ordinary box can shrink at the same
step. Source: `03-separation.tex:91–109,132–147`; `04-calculus.tex:809–854`. -/
def workingRequestIn (R : PacketRequest m n k b) (room : OrdinaryRoom n b)
    (side : ℝ) (jetOrder taylorOrder : ℕ) : PacketRequest m n k b :=
  { R with
    ordinary := room
    minimumSideWeight := max R.minimumSideWeight side
    minimumSideWeight_positive := R.minimumSideWeight_positive.trans_le (le_max_left _ _)
    jetOrder := max R.jetOrder jetOrder
    taylorOrder := max R.taylorOrder taylorOrder }

/-- This choice preserves every original finite use, derivative word, and selected join.
Source: `03-separation.tex:91–109,132–147,191–204`; `04-calculus.tex:34–50`. -/
theorem workingRequestIn_working (R : PacketRequest m n k b) {room : OrdinaryRoom n b}
    (small : room.smaller ⊆ R.ordinary.smaller) (large : room.larger ⊆ R.ordinary.larger)
    (inside : ∀ U ∈ R.ordinaryDomainRequirements, closure room.larger ⊆ U)
    (side : ℝ) (jetOrder taylorOrder : ℕ) :
    WorkingRequest R (workingRequestIn R room side jetOrder taylorOrder) := by
  refine ⟨⟨?_, fun _ _ => le_rfl, fun _ h => h, le_rfl, le_rfl, ?_, fun _ h _ => h⟩, inside⟩
  · exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h,
      le_max_left _ _, fun _ => le_rfl, fun _ h => h, Finset.Subset.rfl,
      le_max_left _ _, le_max_left _ _, le_rfl, small, large, fun _ h => h⟩
  · intro _ h notOld
    exact (notOld h).elim

/-- Select exactly the left-finite children below the chosen cutoff. One demanded
transition precision can use any deeper finite cutoff.
Source: `03-separation.tex:132–147`; `04-calculus.tex:1018–1048,1049–1072`. -/
def truncationAt {T : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val}
    {budget cutoff : ℝ} (deeper : budget < cutoff) : PrefixTruncation T sign j α budget := by
  classical
  have finite : (T.children sign j α ∩ Iio cutoff).Finite :=
    (T.children_left_finite sign j α cutoff).subset fun a h =>
      ⟨h.1, mem_Iic.mpr (le_of_lt (show a < cutoff from h.2))⟩
  exact ⟨cutoff, deeper, finite.toFinset, fun a => by
    simp only [Set.Finite.mem_toFinset, mem_inter_iff, mem_Iio]⟩

#print axioms workingRequestIn_working
#print axioms truncationAt

end Hilbert16.CleanRoom
