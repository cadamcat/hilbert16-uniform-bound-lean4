import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.LiftedRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.TransferAlgebra
/-! # Transport of a finite analytic tuple between determinations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Transfers

open Set Filter Hilbert16.Blueprint Hilbert16.AnalyticOperations
open scoped Topology

variable {T : Type} {n s : ℕ} {Y : Fin s → LiftedFunction T n}
  {a b : T} {x : ComplexSpace n} {U : Set (ComplexSpace s)}

/-- A common germ neighborhood for a finite set of transfers.
Membership in the operation domain is checked using exactly the
same tuple value at the selected point.
Source: `04-calculus.tex:95–109,223–241,623–652`. -/
theorem analytic_tuple (op : IsOpen U) (pay : ∀ i, Transfers (Y i) x a b)
    (r : AnalyticLiftedRepresentative Y) (old : r.lift = a) (inside : x ∈ r.room U) :
    ∃ t : AnalyticLiftedRepresentative Y, t.lift = b ∧ x ∈ t.room U ∧
      r.tuple =ᶠ[𝓝 x] t.tuple := by
  let input (i) : RepresentativeAt (Y i) a x :=
    ⟨r.input i,mem_iInter.mp (interior_subset inside).1 i,(r.same_lift i).trans old⟩
  let output (i) := (pay i (input i)).choose
  let t : AnalyticLiftedRepresentative Y :=
    ⟨b,fun i => (output i).representative,fun i => (output i).same_lift⟩
  have same : r.tuple =ᶠ[𝓝 x] t.tuple := by
    filter_upwards [eventually_all.mpr fun i => (pay i (input i)).choose_spec] with y hy
    exact funext hy
  refine ⟨t,rfl,?_,same⟩
  rw [t.room_eq U op]
  refine ⟨mem_iInter.mpr fun i => (output i).contains,?_⟩
  change t.tuple x ∈ U
  rw [← same.self_of_nhds]
  exact (interior_subset inside).2

theorem analytic (op : IsOpen U) (f : ComplexSpace s → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (pay : ∀ i, Transfers (Y i) x a b) :
    Transfers (analyticLifted Y U f hf) x a b := by
  intro r
  obtain ⟨t,tag,inside,same⟩ := analytic_tuple op pay r.representative r.same_lift r.contains
  refine ⟨⟨t,inside,tag⟩,?_⟩
  filter_upwards [same] with y hy
  exact congrArg f hy

#print axioms analytic_tuple
#print axioms analytic

end Hilbert16.CleanRoom.Transfers
