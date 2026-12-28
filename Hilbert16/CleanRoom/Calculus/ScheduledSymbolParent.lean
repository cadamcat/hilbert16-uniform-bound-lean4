import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.AtlasReads
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledMemberEntry
import Hilbert16.CleanRoom.Calculus.ScheduledNestedCuts
import Hilbert16.CleanRoom.Calculus.ScheduledRawAnnouncements
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.Retest.PrefixSupport
/-! # The finite symbol request of a parent label

A tail starts at its owning band. Before that band every relevant
exponent has zero prefix. At a later parent, include the old symbol
labels already read up to its depth, and the projections of the old
symbol factors on that band. This announcement has no transitions.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols
open Hilbert16.Retest (FlagExponent)

variable {m q : ℕ} {j : Fin m} {i : Fin q} {im : Bool} {r : ℕ} {ν : FlagExponent m}

theorem symbol_cut_first (h : ν ∈ firstExponents j) (r : ℕ) :
    cut r ν ∈ firstExponents j := by
  obtain ⟨zero, pos⟩ := (show cut j.val ν = 0 ∧ 0 ≤ exponentCoordinates m ν j from h)
  constructor
  · rcases le_total j.val r with le | le
    · rwa [cut_of_later le]
    · have eq : cut r ν = 0 := by rw [← cut_of_later le, zero, cut_zero]
      rw [eq, cut_zero]
  · rw [cut_coordinates]
    split_ifs
    · exact pos
    · exact le_rfl

theorem symbol_cut_zero (h : ν ∈ firstExponents j) (le : r ≤ j.val) :
    cut r ν = 0 := by
  have zero := (show cut j.val ν = 0 ∧ 0 ≤ exponentCoordinates m ν j from h).1
  rw [← cut_of_later le, zero, cut_zero]

open Classical in
def zeroPair (j : Fin m) : Finset (Bool × PacketLabel m) :=
  Finset.univ.image fun sign => (sign, (⟨j.castSucc, 0⟩ : PacketLabel m))

theorem mem_zeroPair (sign : Bool) (j : Fin m) :
    (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ zeroPair j := by
  classical
  exact Finset.mem_image.mpr ⟨sign, Finset.mem_univ _, rfl⟩

variable {Tag : Type} {n k : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (C : PacketCore Tag F (n + q) (Fin.append b u))
  (clean : Bool) (T : Finset (OldItem m q))

open Classical in
def symbolParentLabels (r : ℕ) (j : Fin m) (i : Fin q) (im : Bool) : Finset (Bool × PacketLabel m) :=
  if h : j.val < r ∧ r < m then
    zeroPair j ∪ zeroPair ⟨r, h.2⟩ ∪
      ((partSymbolLabels symbols C clean T j i im).filter fun y => y.2.1.val ≤ r) ∪
      ((factorLabels (firstItems j T) (.symbol j i im)).filter fun y => y.2.1.val = r)
  else zeroPair j

/-- The selected join just before the entry depth, when there is one. -/
def entryJoin (m p : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun z => z.val + 1 = p

abbrev symbolParentRequest (r : ℕ) (j : Fin m) (i : Fin q) (im : Bool) :
    PacketRequest m (n + q) k (Fin.append b u) :=
  { partTailRequest (symbolParentLabels symbols C clean T r j i im) [] 0 with
    retainedJoins := entryJoin m (max r j.val) }

theorem symbolParent_tail (r : ℕ) (j : Fin m) (i : Fin q) (im : Bool) :
    TailRequest j (symbolParentRequest symbols C clean T r j i im) := by
  classical
  refine partTailRequest_tail (c := Fin.append b u) (k := k)
    (symbolParentLabels symbols C clean T r j i im) [] ?_ ?_ 0
  · intro y mem
    unfold symbolParentLabels at mem
    split_ifs at mem with active
    · rcases Finset.mem_union.mp mem with prev | projected
      · rcases Finset.mem_union.mp prev with zero | present
        · rcases Finset.mem_union.mp zero with here | there
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp here
            exact le_rfl
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp there
            exact active.1.le
        · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp present).1
          exact (band_lt_of_mem_itemLabels symbols hs).le
      · rw [(Finset.mem_filter.mp projected).2]
        exact active.1.le
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp mem
      exact le_rfl
  · simp

theorem symbolParent_root (r : ℕ) (j : Fin m) (i : Fin q) (im sign : Bool) :
    (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ symbolParentLabels symbols C clean T r j i im := by
  classical
  unfold symbolParentLabels
  split_ifs
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_zeroPair _ _)))
  · exact mem_zeroPair _ _

theorem symbolParent_zero (r : ℕ) (j : Fin m) (i : Fin q) (im sign : Bool)
    (lt : j.val < r) (small : r < m) :
    (sign, (⟨(⟨r, small⟩ : Fin m).castSucc, 0⟩ : PacketLabel m)) ∈
      symbolParentLabels symbols C clean T r j i im := by
  classical
  rw [symbolParentLabels, dif_pos ⟨lt, small⟩]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_zeroPair _ _)))

#print axioms symbol_cut_first
#print axioms symbolParent_tail
#print axioms symbolParent_zero

end Hilbert16.CleanRoom.Series
