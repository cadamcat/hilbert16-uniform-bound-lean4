import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticStores
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Analytic sites at the end of a structural interval

If preceding stores in the interval use only arithmetic,
all the analytic operations in that interval occur in the
structural change itself. A subsequent change has a strictly
larger structural index.
Source: `05-elimination.tex:233–245,254–281,408–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k j : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {V : Segment X I E} {c : Change I.m I.k}

theorem sites_at_change (hc : V.changes[j]? = some c) (active : c.shape.isSome)
    (earlier : ∀ i < j, V.structuralIndex i = V.structuralIndex j →
      ∀ d, V.changes[i]? = some d → ∀ u ∈ d.instructions, u.arithmetic)
    (s : AnalyticSite source) :
    s ∈ V.sites (V.structuralIndex j) ↔ s ∈ (V.inside j).flatMap Position.sites := by
  have lt := (List.getElem?_eq_some_iff.mp hc).choose
  constructor
  · intro hs
    obtain ⟨q, hq, seen⟩ := List.mem_flatMap.mp hs
    obtain ⟨i, index, inside⟩ := List.mem_flatMap.mp hq
    obtain ⟨inRange, same⟩ := List.mem_filter.mp index
    have eq := beq_iff_eq.mp same
    rcases lt_trichotomy i j with before | rfl | after
    · have item := List.getElem?_eq_getElem (List.mem_range.mp inRange)
      have read := earlier _ before eq _ item q.instruction (by
        rw [← V.inside_instructions item]
        exact List.mem_map_of_mem inside)
      rw [q.arithmetic_sites read] at seen
      cases seen
    · exact List.mem_flatMap.mpr ⟨q, inside, seen⟩
    · have inc := (V.boundaries_mono after).2
      rw [V.structuralIndex_succ hc active] at inc
      omega
  · intro hs
    obtain ⟨q, hq, seen⟩ := List.mem_flatMap.mp hs
    exact List.mem_flatMap.mpr ⟨q, V.inside_interval lt hq, seen⟩

theorem no_sites_of_arithmetic (hc : V.changes[j]? = some c)
    (all : ∀ u ∈ c.instructions, u.arithmetic) :
    (V.inside j).flatMap Position.sites = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro s hs
  obtain ⟨q, hq, seen⟩ := List.mem_flatMap.mp hs
  have read := all q.instruction (by
    rw [← V.inside_instructions hc]
    exact List.mem_map_of_mem hq)
  rw [q.arithmetic_sites read] at seen
  cases seen

#print axioms sites_at_change
#print axioms no_sites_of_arithmetic

end Hilbert16.CleanRoom.Segment
