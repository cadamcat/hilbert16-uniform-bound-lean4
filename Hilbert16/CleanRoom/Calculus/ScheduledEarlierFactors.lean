import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledMemberPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledParentReservations
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
import Hilbert16.CleanRoom.Calculus.SolvedBandPaid
import Hilbert16.CleanRoom.Calculus.SolvedLabelSets
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.Retest.PrefixSupport
/-! # Earlier raw labels of a projected inventory

A raw factor which is read on a band has no coordinates after it.
Hence an item projected to the entering band gives the identical
factor on any earlier band on which that item is read.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.Retest (FlagExponent)

variable {m q : ℕ} {d r : ℕ} {ν : FlagExponent m}

theorem cut_of_reached_earlier (le : d ≤ r) (same : cut d ν = ν) : cut r ν = ν := by
  refine coordinates_ext fun i => ?_
  by_cases h : i.val < r
  · rw [cut_coordinates, ite_eq_left h]
  · have zero := cut_coordinates d ν i
    rw [same, ite_eq_right (by omega)] at zero
    rw [cut_coordinates, ite_eq_right h, zero]

def ProjectsInto (T : Finset (OldItem m q)) (r : ℕ) (T₀ T₁ : Finset (OldItem m q)) : Prop :=
  ∀ o ∈ T, o.rawPrefix r ∈ T₀ ∨ o.rawPrefix r ∈ T₁

variable {T T₀ T₁ : Finset (OldItem m q)}
  {Tag : Type} {n k : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)}
  {clean sign : Bool} {src : Source m q} {y : Bool × PacketLabel m}

theorem ProjectsInto.raw (h : ProjectsInto T r T₀ T₁) (le : d ≤ r)
    (read : ν ∈ readLabels symbols A clean sign src d) (mem : OldItem.raw src ν ∈ T) :
    OldItem.raw src ν ∈ T₀ ∨ OldItem.raw src ν ∈ T₁ := by
  have taken := h _ mem
  rwa [OldItem.rawPrefix, cut_of_reached_earlier le read.1.1] at taken

theorem ProjectsInto.label (h : ProjectsInto T r T₀ T₁)
    (mem : y ∈ itemLabels symbols A clean T src)
    (early : y.2.1.val ≤ r ∨ y.2.1.val = m) :
    y ∈ itemLabels symbols A clean T₀ src ∨ y ∈ itemLabels symbols A clean T₁ src := by
  classical
  obtain ⟨⟨s, ν⟩, raw, mem⟩ := Finset.mem_biUnion.mp mem
  split_ifs at mem with same
  · change s = src at same
    subst s
    obtain ⟨⟨sign, j⟩, active, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨_, present, read⟩ := Finset.mem_filter.mp active
    have le : j.val ≤ r := early.resolve_right j.isLt.ne
    rcases h.raw le read (raw_mem_of_mem_rawLabels raw) with base | announced
    · exact Or.inl (mem_itemLabels base present read)
    · exact Or.inr (mem_itemLabels announced present read)
  · exact (Finset.notMem_empty _ mem).elim

namespace OldItemsOf.AnnouncesPrefixes

variable {O : OldItemsOf m q} (h : O.AnnouncesPrefixes)
include h

theorem of_label {x : Bool × PacketLabel m} (ext : LabelExtension x y) :
    ProjectsInto (O.label y) x.2.1.val O.base (O.label x) :=
  fun o mem => Or.inr (h.label x y ext o mem)

theorem of_use {x : Bool × PacketLabel m} {w : PacketDomainUse m}
    (ext : LabelExtension x (w.sign, memberUseLabel w)) :
    ProjectsInto (O.use w) x.2.1.val O.base (O.label x) :=
  fun o mem => Or.inr (h.use x w ext o mem)

theorem of_transition {x : Bool × PacketLabel m} {t : TransitionRequest m}
    (ext : LabelExtension x (signedParent t)) :
    ProjectsInto (O.transition t) x.2.1.val O.base (O.label x) :=
  h.transition x t ext

end OldItemsOf.AnnouncesPrefixes

#print axioms ProjectsInto.raw
#print axioms ProjectsInto.label

end Hilbert16.CleanRoom.Series
