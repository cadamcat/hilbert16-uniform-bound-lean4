import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontSpecial
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PlacedCalls
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Additional analytic arguments in a structural interval

The common denominator is inverted at the beginning of the
replay. A promotion uses the whole tuple immediately before
the change. These two types of tuples are fixed by the
transverse base, the starting chart and the structural list.
Source: `05-elimination.tex:264–281,295–317,408–423,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r t i : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {c : Change J.m J.k} {u : ℝ}

def Endpoint.unitProfiles (J : Endpoint source) (u : ℝ) (i : ℕ) : List AnalyticProfile :=
  if i = 0 then [AnalyticProfile.unit (Fin.cons u J.b)] else []

def Endpoint.replayProfiles (J : Endpoint source) (u : ℝ) (xs : List (Shape J.m J.k)) (i : ℕ) :=
  J.unitProfiles u i ++ xs[i]?.toList.flatMap (Shape.extraProfiles u)

def Segment.prefixProfiles (C : Segment Y J D) (u : ℝ) (t i : ℕ) :=
  J.replayProfiles u ((C.changes.take t).filterMap Change.shape) i

theorem Segment.prefixProfiles_zero (C : Segment Y J D) (u : ℝ) (i : ℕ) :
    C.prefixProfiles u 0 i = J.unitProfiles u i := by
  simp [prefixProfiles, Endpoint.replayProfiles]

theorem Segment.prefixProfiles_last (C : Segment Y J D) (u : ℝ) (i : ℕ) :
    C.prefixProfiles u C.changes.length i = J.replayProfiles u C.shape i := by
  rw [prefixProfiles, List.take_length, shape]

theorem Segment.prefixProfiles_skip (hc : C.changes[t]? = some c) (inactive : c.shape = none) :
    C.prefixProfiles u (t + 1) i = C.prefixProfiles u t i := by
  simp only [prefixProfiles, List.take_add_one, hc, Option.toList_some, List.filterMap_append,
    List.filterMap_cons, inactive, List.filterMap_nil, List.append_nil]

theorem Segment.prefixProfiles_here (hc : C.changes[t]? = some c) :
    C.prefixProfiles u (t + 1) (C.structuralIndex t) =
      C.prefixProfiles u t (C.structuralIndex t) ++ c.extraProfiles u := by
  let xs := (C.changes.take t).filterMap Change.shape
  have move : (C.changes.take (t + 1)).filterMap Change.shape = xs ++ c.shape.toList := by
    rw [List.take_add_one, hc, Option.toList_some, List.filterMap_append]
    cases h : c.shape <;> simp [h, xs]
  rw [prefixProfiles, prefixProfiles, move, Endpoint.replayProfiles, Endpoint.replayProfiles,
    structuralIndex, List.getElem?_eq_none (le_refl _), Option.toList_none, List.flatMap_nil,
    List.append_nil]
  change _ ++ (xs ++ c.shape.toList)[xs.length]?.toList.flatMap _ = _
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  cases h : c.shape <;> simp [Change.extraProfiles, h]

theorem Segment.prefixProfiles_elsewhere (hc : C.changes[t]? = some c)
    (other : C.structuralIndex t ≠ i) :
    C.prefixProfiles u (t + 1) i = C.prefixProfiles u t i := by
  let xs := (C.changes.take t).filterMap Change.shape
  have move : (C.changes.take (t + 1)).filterMap Change.shape = xs ++ c.shape.toList := by
    rw [List.take_add_one, hc, Option.toList_some, List.filterMap_append]
    cases h : c.shape <;> simp [h, xs]
  have same : (xs ++ c.shape.toList)[i]? = xs[i]? := by
    change xs.length ≠ i at other
    rcases lt_or_ge i xs.length with earlier | later
    · exact List.getElem?_append_left earlier
    have short : c.shape.toList.length ≤ 1 := by cases c.shape <;> simp
    rw [List.getElem?_eq_none (by rw [List.length_append]; omega), List.getElem?_eq_none later]
  rw [prefixProfiles, prefixProfiles, move, Endpoint.replayProfiles, same]
  rfl

#print axioms Segment.prefixProfiles_skip
#print axioms Segment.prefixProfiles_here
#print axioms Segment.prefixProfiles_elsewhere

end Hilbert16.CleanRoom
