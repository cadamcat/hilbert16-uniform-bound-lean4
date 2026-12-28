import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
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
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFactors
import Hilbert16.CleanRoom.Calculus.ScheduledNestedCuts
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledRawAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolParent
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.Retest.PrefixSupport
/-! # Projecting a symbol factor to an earlier announcement

The prefix of a symbol at the depth of its own band is zero.
Beyond its band use the projected raw factor. A fixed factor can
also be projected directly, without changing its old item.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m q n k : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (C : PacketCore Tag F (n + q) (Fin.append b u))
  (clean : Bool) {T T₀ T₁ : Finset (OldItem m q)} {r : ℕ} {j : Fin m} {i : Fin q} {im : Bool}
  {ν : FlagExponent m}

theorem symbolParent_projection (sign : Bool) (d : Fin m) (le : max r j.val ≤ d.val)
    (first : ν ∈ firstExponents j)
    (mem : OldItem.raw (.symbol j i im) ν ∈ T ∨ OldItem.raw (.symbol j i im) (cut r ν) ∈ T) :
    ListedPrefix (symbolParentRequest symbols C clean T r j i im) (max r j.val)
      (sign, ⟨d.castSucc, prefixOf d.castSucc ν⟩) := by
  classical
  by_cases lt : j.val < r
  · rw [max_eq_left lt.le] at le ⊢
    let a : Fin m := ⟨r, le.trans_lt d.isLt⟩
    refine ⟨(sign, ⟨a.castSucc, prefixOf a.castSucc ν⟩), ?_, rfl, rfl, le, ?_⟩
    · change _ ∈ symbolParentLabels symbols C clean T r j i im
      rw [symbolParentLabels, dif_pos ⟨lt, le.trans_lt d.isLt⟩]
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, rfl⟩)
      rcases mem with fixed | projected
      · exact mem_factorLabels (T := firstItems j T) (Finset.mem_filter.mpr ⟨fixed, first⟩) sign a
      · exact mem_factorLabels_of_projected (T := firstItems j T)
          (Finset.mem_filter.mpr ⟨projected, symbol_cut_first first r⟩) sign a le_rfl
    · change cut r (ofPrefix d.castSucc (prefixOf d.castSucc ν)) =
        ofPrefix a.castSucc (prefixOf a.castSucc ν)
      rw [ofPrefix_prefixOf, ofPrefix_prefixOf, cut_of_later (show r ≤ d.castSucc.val from le)]
      rfl
  · rw [max_eq_right (le_of_not_gt lt)] at le ⊢
    refine ⟨(sign, ⟨j.castSucc, 0⟩), symbolParent_root symbols C clean T r j i im sign, rfl, rfl, le, ?_⟩
    change cut j.val (ofPrefix d.castSucc (prefixOf d.castSucc ν)) = ofPrefix j.castSucc 0
    rw [ofPrefix_prefixOf, ofPrefix_zero, cut_of_later (show j.val ≤ d.castSucc.val from le)]
    exact symbol_cut_zero first le_rfl

theorem symbolParent_zero_projection (sign : Bool) (d : Fin m) (le : max r j.val ≤ d.val) :
    ListedPrefix (symbolParentRequest symbols C clean T r j i im) (max r j.val)
      (sign, ⟨d.castSucc, 0⟩) := by
  by_cases lt : j.val < r
  · rw [max_eq_left lt.le] at le ⊢
    let a : Fin m := ⟨r, le.trans_lt d.isLt⟩
    refine ⟨(sign, ⟨a.castSucc, 0⟩), symbolParent_zero symbols C clean T r j i im sign lt a.isLt,
      rfl, rfl, le, ?_⟩
    simp only [ofPrefix_zero, cut_zero]
  · rw [max_eq_right (le_of_not_gt lt)] at le ⊢
    refine ⟨(sign, ⟨j.castSucc, 0⟩), symbolParent_root symbols C clean T r j i im sign, rfl, rfl, le, ?_⟩
    simp only [ofPrefix_zero, cut_zero]

variable {symbols C clean}

theorem symbol_label_origin {y : Bool × PacketLabel m} (mem : y ∈ partSymbolLabels symbols C clean T j i im) :
    ∃ ν, OldItem.raw (.symbol j i im) ν ∈ T ∧ ν ∈ firstExponents j ∧
      ∃ (sign : Bool) (d : Fin m), y = (sign, ⟨d.castSucc, prefixOf d.castSucc ν⟩) := by
  classical
  obtain ⟨s, _, used⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨ν, raw, sign, d, rfl⟩ := mem_factorLabels_iff.mp (itemLabels_subset_factorLabels used)
  obtain ⟨μ, active, _, read, eq⟩ := exists_of_mem_itemLabels used
  exact ⟨μ, active, read.2, sign, d, by rw [eq]⟩

theorem symbol_label_earlier {y : Bool × PacketLabel m}
    (mem : y ∈ partSymbolLabels symbols C clean T j i im)
    (h : ∀ o ∈ T, o ∈ T₀ ∨ o.rawPrefix r ∈ T₀ ∨ o.rawPrefix r ∈ T₁)
    (bound : r < m) (le : y.2.1.val ≤ max r j.val ∨ y.2.1.val = m) :
    y ∈ (symbolParentRequest symbols C clean (T₀ ∪ T₁) r j i im).labels := by
  classical
  obtain ⟨s, _, used⟩ := Finset.mem_biUnion.mp mem
  have above := band_lt_of_mem_itemLabels symbols used
  have below : y.2.1.val < m := by
    obtain ⟨_, _, _, d, rfl⟩ := mem_factorLabels_iff.mp (itemLabels_subset_factorLabels used)
    exact d.isLt
  have small : y.2.1.val ≤ r := by omega
  change y ∈ symbolParentLabels symbols C clean (T₀ ∪ T₁) r j i im
  rw [symbolParentLabels, dif_pos ⟨above.trans_le small, bound⟩]
  refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, ?_⟩, small⟩))
  obtain ⟨o, ho, one⟩ := exists_mem_itemLabels used
  rcases h o ho with fixed | projected
  · exact itemLabels_mono ((Finset.singleton_subset_iff.mpr fixed).trans Finset.subset_union_left) _ one
  · have step : ProjectsInto {o} r T₀ T₁ := by
      intro z hz
      rwa [Finset.mem_singleton.mp hz]
    rcases step.label one (Or.inl small) with base | parent
    · exact itemLabels_mono Finset.subset_union_left _ base
    · exact itemLabels_mono Finset.subset_union_right _ parent

#print axioms symbolParent_projection
#print axioms symbolParent_zero_projection
#print axioms symbol_label_origin
#print axioms symbol_label_earlier

end Hilbert16.CleanRoom.Series
