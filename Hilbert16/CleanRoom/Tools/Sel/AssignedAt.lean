import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonBudget
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.GeneratedSteps
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ProductSites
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
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredReverse
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.InteriorPowers
import Hilbert16.CleanRoom.Tools.Sel.LiftedStart
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.ProductStart
import Hilbert16.CleanRoom.Tools.Sel.SlotOrder
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # The estimates retained at the current pair of positions, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,264–332,439–493`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

structure assignedAtSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (h : I.Earlier E) (dim : I.k = E.k)
    (old : J.Earlier U) (after : U.Earlier D) (p : CommonInputs U E R.mode.fresh)
    (proj : CommonInputs J I 1) (time slot : ℕ → ℕ) (pw B budget depth : ℕ) : Prop where
  power : 1 ≤ pw
  reserve : budget ≤ depth
  mono : StrictMono slot
  row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget
    (Fin.elim0 : Fin 0 → Space U.m)
  inside : R.interiorPowersSel fr h dim pw
  equation : R.openingEquation h time
  stored : R.storedReverse h depth C.reverseExponents.get
  inverse : R.storedProduct h depth C.reverseExponents.get
  ordinary : R.ordinaryBudget h old p proj B budget
  generated : R.generated E
  assigned : R.assignedSlotsSel fr h dim p slot pw B budget

theorem comparedAtSel.without_list
    (row : R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget γ) :
    R.comparedAtSel fr h dim old after p proj time R.ambientReferenceTransverse pw budget
      (Fin.elim0 : Fin 0 → Space U.m) := by
  obtain ⟨strict, clock, keep, lower, align, lim, units, ⟨τ, _, tr, room, sub, slots, _⟩, inputs⟩ := row
  exact ⟨strict, clock, keep, lower, align, lim, units,
    ⟨τ, Fin.elim0, tr, room, sub, slots, fun _ _ _ i => i.elim0⟩, inputs⟩

theorem assignedAtSel.weaken (prev : R.assignedAtSel fr h dim old after p proj time slot pw B budget depth)
    (le : small ≤ budget) : R.assignedAtSel fr h dim old after p proj time slot pw B small depth := by
  obtain ⟨power, avail, mono, ⟨strict, clock, keep, lower, align, lim, units, slots, inputs⟩,
    inside, equation, stored, saved, ordinary, made, initial, later⟩ := prev
  refine ⟨power, le.trans avail, mono, ⟨strict, clock, keep, lower, align, lim, units,
    slots.mono le, fun o a fit => inputs o a (fit.trans le)⟩, inside, equation, stored, saved,
    fun o a fit => ordinary o a (fit.trans le), made, initial, ?_⟩
  intro i hi
  obtain ⟨j, same, readings⟩ := later i hi
  exact ⟨j, same, fun o a fit => readings o a (fit.trans le)⟩

set_option maxHeartbeats 2200000 in

theorem assigned_start_sel (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers order) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (budget accuracy pw B : ℕ) (large : powers.availableSource ≤ pw)
    (one : 1 ≤ pw) (enough : 2 ≤ budget) :
    Reached source fun E =>
      ∃ (V : Segment X I E) (time : ℕ → ℕ)
        (p : CommonInputs J E R.mode.fresh) (proj : CommonInputs J I 1),
        V.retention = R.retention ∧ V.clock = R.clock ∧ R.startingSites V ∧
        R.liftedThroughSel fr V V.sameFree time R.ambientReferenceTransverse pw order accuracy 0 ∧
        R.assignedAtSel fr V.earlier V.sameFree (Or.inl rfl : J.Earlier J) C.earlier
          p proj time (fun i => I.d + 1 + i) pw B budget (2 * budget + 2) := by
  obtain ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj, lift, made, sites, stored, saved, read, row⟩ :=
    product_start_sel (fr := fr) calculus moderate C.reverseExponents.get C.reverse_nonnegative
      budget accuracy pw large one
  have equation := lift.2.2.2.2.2.2.2.2.1
  exact ⟨T', m', k', n', d', F', b', Y', B', H, V, time, p, proj, row.1, row.2.1, sites, lift,
    one, by omega, fun _ _ h => Nat.add_lt_add_left h _, row.interior.without_list,
    row.interior_powers calculus equation enough one, equation, stored, saved,
    fun _ _ _ => ordinaryInputJets.start calculus equation p proj read, made, assignedSlotsSel.start p⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.without_list
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.weaken
#print axioms Hilbert16.CleanRoom.LiftRequest.assigned_start_sel
