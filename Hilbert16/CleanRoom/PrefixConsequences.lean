import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Reading the ordered profiles at actual positions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E E' : Endpoint source}
  {C : Segment X I E} {C' : Segment X I E'} {D : PrefixData I}

/-- The same argument germs occur on both members. Each ordinal
is read from the actual chronological list of its own member.
Source: `05-elimination.tex:408–418,475–493`. -/
theorem PrefixData.agrees.same_sites (h : D.agrees C) (h' : D.agrees C') (i : ℕ)
    (j : Fin (C.sites i).length) (used : ¬ ((C.sites i).get j).identityCall) :
    ∃ k : Fin (C'.sites i).length,
      ((C.sites i).get j).profile = ((C'.sites i).get k).profile := by
  obtain ⟨a,ha,eq⟩ := ((h.2.2.1 i).2 _ (List.get_mem _ j)).resolve_left used
  obtain ⟨k,matchArg⟩ := (h'.2.2.1 i).1 a ha
  exact ⟨k,eq.trans matchArg.symm⟩

theorem PrefixData.agrees.at_call (h : D.agrees C) {i j : ℕ} {a : AnalyticProfile}
    (ha : (D.arguments i)[j]? = some a) :
    ∃ k : ℕ, ∃ hk : k < (C.sites i).length,
      ((C.sites i)[k]'hk).profile = some a ∧ ((C.sites i)[k]'hk).ordinaryRoom := by
  obtain ⟨k,eq⟩ := (h.2.2.1 i).1 a (List.mem_of_getElem? ha)
  exact ⟨k.val,k.isLt,eq,(h.2.2.2.1 i _ (List.get_mem _ k)).2⟩

/-- The signed limiting argument germs are the actual zero
coefficients of the calculated argument packets.
Source: `05-elimination.tex:408–418,475–493`. -/
theorem AnalyticSite.profile_signature {s : AnalyticSite source} {a : AnalyticProfile}
    (h : s.profile = some a) :
    s.call.arity = a.arity ∧ s.before.n = a.n ∧ HEq s.before.b a.b := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl,rfl,HEq.rfl⟩

/-- The layout and the physical hit use the same suffix. -/
theorem Segment.Completed.through {j order : ℕ} {ρ : ℕ → ℝ}
    (h : C.Completed j ρ order D) :
    ∃ B : Segment X I (C.stage j),
      B.retention = C.retention ∧ B.clock = C.clock ∧
      B.changes = C.changes.take j ∧ C.throughPrefix B := by
  obtain ⟨B, tail, retain, clock, steps, through, _⟩ := h
  exact ⟨B, retain, clock, steps, tail, through⟩

/-- The suffix of the actual final corrected hit is admitted by
each prefix and returns the very same physical anchor.
Source: `05-elimination.tex:383–400,660–673`. -/
theorem Segment.throughPrefix.hit {Z : Endpoint source} {B : Segment X I Z}
    (h : C.throughPrefix B) (hits : C.Hits) :
    ∃ hZ : Z.Earlier E, ∀ a,
      B.input (Z.inputAt E hZ (E.anchors.point a)) = X.anchors.point (C.index a) := by
  obtain ⟨hZ, onPrefix⟩ := h
  exact ⟨hZ, fun a => (onPrefix a).2.trans (hits.exact_hit a)⟩

#print axioms PrefixData.agrees.at_call
#print axioms Segment.Completed.through
#print axioms Segment.throughPrefix.hit

end Hilbert16.CleanRoom
