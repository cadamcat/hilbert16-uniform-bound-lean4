import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledNestedCuts
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedBandPaid
import Hilbert16.Retest.PrefixSupport
/-! # Announcements for projected raw items

At each nonterminal band list the signed prefix of a raw factor.
A transition at that prefix can then use its parent even when the
factor was obtained in a different atlas. The background uses have
the band of the signed prefix as their owner.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,141–158,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint
open Hilbert16.Retest (FlagExponent)

variable {m q : ℕ}

theorem prefixOf_cut_later (j : Fin m) {r : ℕ} (le : j.val ≤ r) (ν : FlagExponent m) :
    prefixOf j.castSucc (cut r ν) = prefixOf j.castSucc ν := by
  funext l
  rw [prefixOf, cut_coordinates, ite_eq_left (l.isLt.trans_le le)]
  rfl

open Classical in
def factorLabels (T : Finset (OldItem m q)) (src : Source m q) : Finset (Bool × PacketLabel m) :=
  (rawLabels T).biUnion fun x => if x.1 = src then
    (Finset.univ : Finset (Bool × Fin m)).image
      fun y => (y.1, ⟨y.2.castSucc, prefixOf y.2.castSucc x.2⟩) else ∅

variable {T : Finset (OldItem m q)} {src : Source m q} {ν : FlagExponent m}

theorem mem_factorLabels (h : OldItem.raw src ν ∈ T) (sign : Bool) (j : Fin m) :
    (sign, (⟨j.castSucc, prefixOf j.castSucc ν⟩ : PacketLabel m)) ∈ factorLabels T src := by
  classical
  refine Finset.mem_biUnion.mpr ⟨(src, ν), mem_rawLabels h, ?_⟩
  rw [ite_eq_left rfl]
  exact Finset.mem_image.mpr ⟨(sign, j), Finset.mem_univ _, rfl⟩

theorem mem_factorLabels_iff {y : Bool × PacketLabel m} :
    y ∈ factorLabels T src ↔ ∃ ν, OldItem.raw src ν ∈ T ∧
      ∃ (sign : Bool) (j : Fin m), y = (sign, ⟨j.castSucc, prefixOf j.castSucc ν⟩) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨s, ν⟩, hx, mem⟩ := Finset.mem_biUnion.mp h
    split_ifs at mem with hs
    · obtain ⟨⟨sign, j⟩, _, rfl⟩ := Finset.mem_image.mp mem
      change s = src at hs
      subst s
      exact ⟨ν, raw_mem_of_mem_rawLabels hx, sign, j, rfl⟩
    · exact (Finset.notMem_empty _ mem).elim
  · rintro ⟨ν, h, sign, j, rfl⟩
    exact mem_factorLabels h sign j

theorem itemLabels_subset_factorLabels {Tag : Type} {n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
    {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} :
    itemLabels symbols A clean T src ⊆ factorLabels T src := by
  classical
  intro y h
  obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp h
  refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
  split_ifs at hy ⊢
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
  · exact hy

/-- A raw item's projection gives the identical announcement at
each earlier band. -/
theorem mem_factorLabels_of_projected {r : ℕ} (h : OldItem.raw src (cut r ν) ∈ T)
    (sign : Bool) (j : Fin m) (le : j.val ≤ r) :
    (sign, (⟨j.castSucc, prefixOf j.castSucc ν⟩ : PacketLabel m)) ∈ factorLabels T src := by
  have mem := mem_factorLabels h sign j
  rwa [prefixOf_cut_later j le] at mem

#print axioms mem_factorLabels_of_projected
#print axioms prefixOf_cut_later
#print axioms mem_factorLabels_iff
#print axioms itemLabels_subset_factorLabels

end Hilbert16.CleanRoom.Series
