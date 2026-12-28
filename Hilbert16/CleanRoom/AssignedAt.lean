import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonBudget
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedStart
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ProductSites
import Hilbert16.CleanRoom.ProductStart
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SlotOrder
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.TrackedRegime
/-! # The estimates retained at the current pair of positions

The polynomial list is fixed at the opening. The initial
slots and every monomial are read directly from this list.
Each later slot is read from the increasing assignment of the
actual stores. Keep both tests even between the insertion of
the unknowns and the solve.
Source: `05-elimination.tex:233–245,264–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B depth budget cnt small : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {slot time : ℕ → ℕ} {γ : Fin cnt → Space U.m}
  {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}

structure assignedAt (R : LiftRequest X I L) (h : I.Earlier E) (dim : I.k = E.k)
    (old : J.Earlier U) (after : U.Earlier D) (p : CommonInputs U E R.mode.fresh)
    (proj : CommonInputs J I 1) (time slot : ℕ → ℕ) (pw B budget depth : ℕ) : Prop where
  power : 1 ≤ pw
  reserve : budget ≤ depth
  mono : StrictMono slot
  row : R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget
    (Fin.elim0 : Fin 0 → Space U.m)
  inside : R.interiorPowers h dim pw
  equation : R.openingEquation h time
  stored : R.storedReverse h depth C.reverseExponents.get
  inverse : R.storedProduct h depth C.reverseExponents.get
  ordinary : R.ordinaryBudget h old p proj B budget
  generated : R.generated E
  assigned : R.assignedSlots h dim p slot pw B budget

theorem comparedAt.without_list
    (row : R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget γ) :
    R.comparedAt h dim old after p proj time R.ambientReferenceTransverse pw budget
      (Fin.elim0 : Fin 0 → Space U.m) := by
  obtain ⟨strict, clock, keep, lower, align, lim, units, ⟨τ, _, tr, room, sub, slots, _⟩, inputs⟩ := row
  exact ⟨strict, clock, keep, lower, align, lim, units,
    ⟨τ, Fin.elim0, tr, room, sub, slots, fun _ _ _ i => i.elim0⟩, inputs⟩

theorem assignedAt.weaken (prev : R.assignedAt h dim old after p proj time slot pw B budget depth)
    (le : small ≤ budget) : R.assignedAt h dim old after p proj time slot pw B small depth := by
  obtain ⟨power, avail, mono, ⟨strict, clock, keep, lower, align, lim, units, slots, inputs⟩,
    inside, equation, stored, saved, ordinary, made, initial, later⟩ := prev
  refine ⟨power, le.trans avail, mono, ⟨strict, clock, keep, lower, align, lim, units,
    slots.mono le, fun o a fit => inputs o a (fit.trans le)⟩, inside, equation, stored, saved,
    fun o a fit => ordinary o a (fit.trans le), made, initial, ?_⟩
  intro i hi
  obtain ⟨j, same, readings⟩ := later i hi
  exact ⟨j, same, fun o a fit => readings o a (fit.trans le)⟩

set_option maxHeartbeats 2200000 in
theorem assigned_start (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers order)
    (budget accuracy pw B : ℕ) (large : powers.availableSource ≤ pw)
    (one : 1 ≤ pw) (enough : 2 ≤ budget) :
    Reached source fun E =>
      ∃ (V : Segment X I E) (time : ℕ → ℕ)
        (p : CommonInputs J E R.mode.fresh) (proj : CommonInputs J I 1),
        V.retention = R.retention ∧ V.clock = R.clock ∧ R.startingSites V ∧
        R.liftedThrough V V.sameFree time R.ambientReferenceTransverse pw order accuracy 0 ∧
        R.assignedAt V.earlier V.sameFree (Or.inl rfl : J.Earlier J) C.earlier
          p proj time (fun i => I.d + 1 + i) pw B budget (2 * budget + 2) := by
  obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj, lift, made, sites, stored, saved, read, row⟩ :=
    product_start calculus moderate C.reverseExponents.get C.reverse_nonnegative
      budget accuracy pw large one
  have equation := lift.2.2.2.2.2.2.2.2.1
  exact ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj, row.1, row.2.1, sites, lift,
    one, by omega, fun _ _ h => Nat.add_lt_add_left h _, row.interior.without_list,
    row.interior_powers calculus equation enough one, equation, stored, saved,
    fun _ _ _ => ordinaryInputJets.start calculus equation p proj read, made, assignedSlots.start p⟩

#print axioms comparedAt.without_list
#print axioms assignedAt.weaken
#print axioms assigned_start

end Hilbert16.CleanRoom.LiftRequest
