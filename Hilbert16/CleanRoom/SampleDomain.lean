import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.PaidSamples
/-! # The open evaluation domain of a paid sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R}

theorem Seed.domain_open (g : LiftedFunction Tag d) (input : ℂ → ComplexSpace d) (t : Tag) :
    IsOpen (domain g input t) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨r,tag,inside⟩
  filter_upwards [eventually_eventually_nhds.mpr inside] with y hy
  exact ⟨r,tag,hy⟩

namespace Refinement.Paid

variable {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : Paid T sign α z)

include h in
theorem at_owner : ∃ j, z ∈ (T.geometry.room sign j).domain := by
  rcases h with ⟨_,j,_,inside⟩ | ⟨u,_,_,rfl,_,_,inside⟩
  · exact ⟨j,BandRoom.belowSide_subset_domain _ inside⟩
  · exact ⟨u.owner,T.ownerRegion_subset_domain _ _ _ inside⟩

include h in
theorem input_continuous : ContinuousAt T.input z := by
  obtain ⟨j,inside⟩ := h.at_owner
  have ord := (T.ordinary.holomorphic z (T.room_ordinary_range inside).1).continuousAt
  have free := (T.path.freeLog_analytic z (T.geometry.path_domain sign j inside)).continuousAt
  apply continuousAt_pi.mpr
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [PacketTest.input,Fin.append_left]
    exact continuousAt_pi.mp ord i
  | right i =>
    simp only [PacketTest.input,Fin.append_right]
    exact Complex.continuous_exp.continuousAt.comp (continuousAt_pi.mp free i)

include h in
theorem ordinary : T.ordinary.value z ∈ R.ordinary.larger := by
  obtain ⟨j,inside⟩ := h.at_owner
  exact (T.room_ordinary_range inside).2

include h in
theorem along {g : LiftedFunction Tag (n+k)} {t : Tag}
    (present : Nonempty (RepresentativeAt g t (T.input z))) :
    z ∈ Seed.domain g T.input t := by
  obtain ⟨r⟩ := present
  exact Seed.mem_domain h.input_continuous r

#print axioms at_owner
#print axioms input_continuous
#print axioms along

end Refinement.Paid

end Hilbert16.CleanRoom
