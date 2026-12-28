import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ThicknessCaseAssembly
/-! # The common placement of the lower accuracy family

The lower assertion fixes its chart and width before accuracy. Each
member has exactly the same number of exogenous inputs, since they
are the complement of the prescribed retention. Its retention and
initial clock are fixed by the retained active block.
Source: `05-elimination.tex:636–673,891–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J E E' : Endpoint source} {i : Fin (X.d+1)} {count e e' : ℕ}
  {B : Segment X I V} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
  {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
  {C : Segment X J E} {C' : Segment X J E'} {L : Layout C e count}
  {D : PrefixData J} {M order accuracy : ℕ}

/-- The extra count in each member is determined by the prescribed
matched initial retention. -/
theorem MeasuredMember.exogenousCount (member : MeasuredMember i B plan refs p s w M order accuracy D C L) :
    e = p.addedCount := by
  classical
  obtain ⟨_,_,_,_,extra,_,_,_⟩ := member
  have rangeEq : range L.exogenous = {j | j ∉ range p.position} := Set.ext extra
  let equiv : Fin e ≃ {j : Fin (J.n+J.k) // j ∉ range p.position} :=
    (Equiv.ofInjective L.exogenous L.exogenous.injective).trans (Set.equivOfEq rangeEq)
  have eq := Fintype.card_congr (equiv.trans p.addedPositions.symm)
  simpa only [Fintype.card_fin] using eq

/-- Two realizations of the same completed active block on the chosen
chart have the same retention and initial clock. -/
theorem KeepsActive.fixed_start (a : KeepsActive B plan p s w C) (b : KeepsActive B plan p s w C') :
    C.retention = C'.retention ∧ C.clock = C'.clock := by
  have nodes : C.retention.node = C'.retention.node := by
    ext j
    exact congrArg Fin.val ((a.2.1 j).trans (b.2.1 j).symm)
  have free : C.retention.free = C'.retention.free := by
    ext j
    exact congrArg Fin.val ((a.2.2.1 j).trans (b.2.2.1 j).symm)
  have ord : C.retention.ordinary = C'.retention.ordinary := by
    ext j
    exact congrArg Fin.val ((a.2.2.2.1 j).trans (b.2.2.2.1 j).symm)
  have slots : C.retention.slot = C'.retention.slot := by
    ext j
    exact congrArg Fin.val ((a.2.2.2.2.1 j).trans (b.2.2.2.2.1 j).symm)
  refine ⟨?_,a.1.trans b.1.symm⟩
  generalize C.retention = q at nodes free ord slots ⊢
  generalize C'.retention = q' at nodes free ord slots ⊢
  cases q
  cases q'
  cases nodes
  cases free
  cases ord
  cases slots
  rfl

/-- Choose the lower histories as one family of a fixed layout type.
This selection makes no further choices of width, exogenous count,
active history or derivative profile when accuracy increases. -/
theorem fixed_center_family {cs : List (ActiveCenter source)} (family : CenterRequests cs)
    (members : ∀ a : ℕ, Reached source fun E =>
      ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e count),
        CoarseMember i B plan family refs p s w M order a D C L) :
    ∃ (E : ℕ → Endpoint source) (C : ∀ a, Segment X J (E a))
      (L : ∀ a, Layout (C a) p.addedCount count),
      (∀ a, CoarseMember i B plan family refs p s w M order a D (C a) (L a)) ∧
      (∀ a, (C a).retention = (C 0).retention ∧ (C a).clock = (C 0).clock) := by
  classical
  have each (a : ℕ) : ∃ (E : Endpoint source) (C : Segment X J E) (L : Layout C p.addedCount count),
      CoarseMember i B plan family refs p s w M order a D C L := by
    apply Reached.elim (members a)
    intro E hE
    obtain ⟨C,e,L,h⟩ := hE
    have eq := h.1.exogenousCount
    subst e
    exact ⟨E,C,L,h⟩
  choose E C L valid using each
  refine ⟨E,C,L,valid,fun a => ?_⟩
  obtain ⟨_,ha,_,_,_,_,_,_⟩ := (valid a).1
  obtain ⟨_,h₀,_,_,_,_,_,_⟩ := (valid 0).1
  exact ha.fixed_start h₀

/-- The fixed profile bounds supplied by the lower family can forget
record derivative accuracy when used in the lift conditioning. -/
theorem MeasuredMember.controlled_unmeasured {st : ℕ}
    (h : MeasuredMember i B plan refs p s w M order accuracy D C L st) :
    L.Regular ∧ L.Controlled D (w.current J ∘ J.anchors.point) order none := by
  obtain ⟨regular,_,_,_,_,_,controlled,_⟩ := h
  exact ⟨regular,controlled.1,controlled.2.1,controlled.2.2.1,controlled.2.2.2.1,controlled.2.2.2.2.forgetAccuracy⟩

#print axioms MeasuredMember.exogenousCount
#print axioms KeepsActive.fixed_start
#print axioms fixed_center_family
#print axioms MeasuredMember.controlled_unmeasured

end Hilbert16.CleanRoom
