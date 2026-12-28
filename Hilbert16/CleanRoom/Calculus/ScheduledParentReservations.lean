import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledRawAnnouncements
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBandPaid
import Hilbert16.Retest.PrefixSupport
/-! # Reserving the factors of a listed parent on its own band

A listed label announces the projected raw factors of its descendants
on that label's band. The fixed zero prefixes are served at the start.
This reservation adds no transitions, terminal labels, or room demands.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,141–158,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (FlagExponent)

variable {m q n k v : ℕ} {b : Space n}

open Classical in
def parentUses (T : Finset (OldItem m q)) (depth : Set ℕ) : List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun l => (rawLabels T).toList.flatMap fun x =>
    if x.1 = .main then
      ((Finset.univ : Finset (Bool × Fin m)).filter fun y => y.2.val ∈ depth).toList.map
        fun y => bandUse l y.1 y.2 (prefixOf y.2.castSucc x.2)
    else []

open Classical in
def parentLabels (T : Finset (OldItem m q)) (depth : Set ℕ) (e : Fin v) (equation : Fin q → Fin v)
    (x : Fin v) : Finset (Bool × PacketLabel m) :=
  ((if x = e then factorLabels T .main else ∅) ∪
    (Finset.univ.filter fun r => equation r = x).biUnion fun r => factorLabels T (.equation r)).filter
      fun y => y.2.1.val ∈ depth

open Classical in
def ItemSet.reserveParents (I : ItemSet m) (T : Finset (OldItem m q)) (depth : Set ℕ)
    (e : Fin v) (equation : Fin q → Fin v) (x : Fin v) : ItemSet m :=
  { I with
    labels := I.labels ∪ parentLabels T depth e equation x
    uses := I.uses ++ if x = e then parentUses T depth else [] }

variable {I : ItemSet m} {T : Finset (OldItem m q)} {depth : Set ℕ} {e : Fin v}
  {equation : Fin q → Fin v} {x : Fin v} {Q : PacketRequest m n k b}

theorem ItemSet.In.of_parents (h : (I.reserveParents T depth e equation x).In Q) : I.In Q :=
  ⟨Finset.subset_union_left.trans h.labels, fun _ mem => h.uses _ (List.mem_append_left _ mem),
    h.transitions, h.radii⟩

theorem mem_parentUses_iff {w : PacketDomainUse m} :
    w ∈ parentUses T depth ↔ ∃ ν, OldItem.raw .main ν ∈ T ∧
      ∃ (l : Fin m) (sign : Bool) (j : Fin m), j.val ∈ depth ∧
        w = bandUse l sign j (prefixOf j.castSucc ν) := by
  classical
  constructor
  · intro h
    obtain ⟨l, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨s, ν⟩, raw, h⟩ := List.mem_flatMap.mp h
    split_ifs at h with hs
    · change s = Source.main at hs
      subst s
      obtain ⟨⟨sign, j⟩, member, rfl⟩ := List.mem_map.mp h
      exact ⟨ν, raw_mem_of_mem_rawLabels (Finset.mem_toList.mp raw), l, sign, j,
        (Finset.mem_filter.mp (Finset.mem_toList.mp member)).2, rfl⟩
    · exact (List.not_mem_nil h).elim
  · rintro ⟨ν, raw, l, sign, j, hj, rfl⟩
    refine List.mem_flatMap.mpr ⟨l, List.mem_finRange l, List.mem_flatMap.mpr
      ⟨(.main, ν), Finset.mem_toList.mpr (mem_rawLabels raw), ?_⟩⟩
    rw [ite_eq_left rfl]
    exact List.mem_map.mpr ⟨(sign, j),
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩), rfl⟩

theorem mem_parentLabels_iff {y : Bool × PacketLabel m} :
    y ∈ parentLabels T depth e equation x ↔ y.2.1.val ∈ depth ∧
      ((x = e ∧ y ∈ factorLabels T .main) ∨ ∃ r, equation r = x ∧ y ∈ factorLabels T (.equation r)) := by
  classical
  by_cases same : x = e <;> simp [parentLabels, same, and_comm]

theorem parentLabels_nonterminal {y : Bool × PacketLabel m} (h : y ∈ parentLabels T depth e equation x) :
    y.2.1.val < m := by
  rcases (mem_parentLabels_iff.mp h).2 with ⟨_, main⟩ | ⟨r, _, eq⟩
  · obtain ⟨_, _, _, j, rfl⟩ := mem_factorLabels_iff.mp main
    exact j.isLt
  · obtain ⟨_, _, _, j, rfl⟩ := mem_factorLabels_iff.mp eq
    exact j.isLt

#print axioms ItemSet.In.of_parents
#print axioms mem_parentUses_iff
#print axioms mem_parentLabels_iff
#print axioms parentLabels_nonterminal

end Hilbert16.CleanRoom.Series
