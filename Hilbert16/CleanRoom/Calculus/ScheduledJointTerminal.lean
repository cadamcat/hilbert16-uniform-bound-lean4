import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularScheduledRoomTransport
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalFit
import Hilbert16.CleanRoom.Calculus.ScheduledTerminalInventory
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
/-! # The joint window of a finite collection of terminal visits

Every occurrence uses its own recorded continuations. Their
initial working strip, angular cap and reserve are common.
Source: `03-separation.tex:91–112,142–172,1065–1166,1335–1354`,
`04-calculus.tex:34–77,223–241,356–402,505–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K}
  {W : PacketRequest m n k b} {reserve : ℝ} {ι : Type} [Finite ι]
  {core : ι → PacketCore Tag F n b} {leaves : ι → Set (Space m)}

theorem jointTerminalWindow (M : ∀ i, ScheduledTerminalLeaves V (core i) W reserve (leaves i))
    (base : ι) (finite : ∀ i, (leaves i).Finite) (joins : W.retainedJoins = ∅) (ten : 10 ≤ W.taylorOrder)
    (zero : ∀ i, ∀ ell ∈ leaves i, ∀ p c, c < ell p →
      ZeroSubtree (core i).tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (service : ChartWindowService V) :
    ∃ (R : PacketRequest m n k b) (area : Set (ComplexSpace n)),
      R.retainedJoins = ∅ ∧ 10 ≤ R.taylorOrder ∧ R.ordinary.larger ⊆ area ∧
      RealNeighbourhood V.chart area ∧ WindowBackgroundsIn V.chart area V.order ∧
      Nonempty (∀ i, FittedTerminalMember V (core i) R reserve (leaves i) area) := by
  classical
  choose U B maxAngle real within positive bg fit using
    fun i => (M i).fit (finite i) joins (zero i) service
  let area := ⋂ i, (B i).smaller
  have opened : IsOpen area := isOpen_iInter_of_finite fun i => (B i).smaller_open
  have centre : Blueprint.complexify b ∈ area := Set.mem_iInter.mpr fun i => (B i).contains_germ
  have sub (i : ι) : area ⊆ (B i).smaller := iInter_subset (fun j => (B j).smaller) i
  have large (i : ι) : area ⊆ (B i).larger := (sub i).trans (subset_closure.trans (B i).closure_inside)
  have sup (i : ι) : area ⊆ U i := (large i).trans (within i)
  have realArea : RealNeighbourhood V.chart area :=
    ⟨opened, centre, fun x hx => (real base).real x (sup base hx)⟩
  obtain ⟨O, _, covered, _⟩ := W.ordinary.bounded_refinement_within area opened centre
  have small : O.smaller ⊆ area := (subset_closure.trans O.closure_inside).trans covered
  choose cap pos below using fun j =>
    exists_pos_le_on (Set.finite_univ (α := ι)) (fun i => maxAngle i j) (fun i _ => positive i j)
  refine ⟨scheduledWindowRequest O cap pos W, area, joins, ten, covered, realArea,
    (bg base).on_subset (sup base), ⟨fun i => ?_⟩⟩
  exact Classical.choice (fit i area (sup i) realArea O (small.trans (sub i)) (covered.trans (large i))
    covered cap pos (fun j => below j i (Set.mem_univ _)))

#print axioms jointTerminalWindow

end Hilbert16.CleanRoom.Route
