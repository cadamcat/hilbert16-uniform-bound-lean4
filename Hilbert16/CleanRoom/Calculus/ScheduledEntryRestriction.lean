import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.Retest.PrefixSupport
/-! # Restriction from a symbol's first band to an earlier depth

Before a symbol starts, its root demand is fixed. Include the
prefixes of these finitely many labels at the start. Then the old
labels at the symbol's band also give every earlier prefix needed
for a request with no transitions before that band.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint

variable {m n k N : ℕ} {b : Space n} {c : Space N}
  {L : PacketRequest m n k b} {Q : PacketRequest m N k c} {r t : ℕ} {I : ItemSet m}

def signedAt (y : Bool × PacketLabel m) (p : Fin (m + 1)) : Bool × PacketLabel m :=
  (y.1, ⟨p, prefixOf p (ofPrefix y.2.1 y.2.2)⟩)

theorem signedAt_ext (y : Bool × PacketLabel m) (p : Fin (m + 1)) (le : p.val ≤ y.2.1.val) :
    LabelExtension (signedAt y p) y :=
  ⟨rfl, le, (ofPrefix_prefixOf p _).symm⟩

open Classical in
def prefixClosure (Y : Finset (Bool × PacketLabel m)) : Finset (Bool × PacketLabel m) :=
  Y.biUnion fun y => (Finset.univ.filter fun p : Fin (m + 1) => p.val ≤ y.2.1.val).image (signedAt y)

/-- It suffices to add the earlier prefixes of the fixed root demand. -/
structure EarlierReserve (L : PacketRequest m n k b) (Q : PacketRequest m N k c) (r t : ℕ) : Prop where
  labels : L.labels ⊆ Q.labels
  uses : ∀ w ∈ L.domainUses, w ∈ Q.domainUses
  transitions : ∀ z ∈ L.transitions, z ∈ Q.transitions
  earlier : r < t → prefixClosure L.labels ⊆ Q.labels

namespace EarlierReserve

variable (R : EarlierReserve L Q r t)
include R

theorem project {y : Bool × PacketLabel m} {a d : ℕ} (h : ListedPrefix L d y) (le : a ≤ d)
    (strict : a < d → r < t) : ListedPrefix Q a y := by
  classical
  obtain ⟨z, mem, depth, ext⟩ := h
  rcases le.eq_or_lt with same | lt
  · exact ⟨z, R.labels mem, depth.trans same.symm, ext⟩
  · let p : Fin (m + 1) := ⟨a, by have hz := z.2.1.isLt; omega⟩
    have low : p.val ≤ z.2.1.val := le.trans_eq depth.symm
    refine ⟨signedAt z p, R.earlier (strict lt) ?_, rfl, (signedAt_ext z p low).trans ext⟩
    exact Finset.mem_biUnion.mpr ⟨z, mem,
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, low⟩, rfl⟩⟩

theorem projectZero {y : Bool × PacketLabel m} {a d : ℕ}
    (h : ListedPrefix (withZeroLabels L) d y) (le : a ≤ d) (strict : a < d → r < t) :
    ListedPrefix (withZeroLabels Q) a y := by
  obtain ⟨z, mem, depth, ext⟩ := h
  rcases mem_withZeroLabels.mp mem with old | zero
  · exact (R.project (y := y) ⟨z, old, depth, ext⟩ le strict).zeroed
  · obtain ⟨w, hw, eq, sub⟩ := listed_zero_prefix Q z (le.trans_eq depth.symm) zero
    exact ⟨w, hw, eq, sub.trans ext⟩

theorem atEntry (le : r ≤ t) (h : I.AtEntry L t)
    (later : ∀ z ∈ I.transitions, t ≤ z.band.val) : I.AtEntry Q r := by
  refine ⟨fun y mem bound => R.labels (h.labels y mem (bound.imp_left (·.trans le))),
    ?_, ?_, ?_, ?_⟩
  · intro w mem bound
    refine R.uses w (h.uses w mem ?_)
    rcases bound with lt | ⟨eq, band⟩
    · exact Or.inl (lt.trans_le le)
    · rcases (eq.le.trans le).lt_or_eq with earlier | same
      · exact Or.inl earlier
      · exact Or.inr ⟨same, band⟩
  · intro y mem fresh _
    have new : y ∉ L.labels := fun old => fresh (R.labels old)
    have deep : t < y.2.1.val := lt_of_not_ge fun prev => new (h.labels _ mem (Or.inl prev))
    exact R.project (h.laterLabels y mem new deep) le id
  · intro w mem fresh _ owned
    have new : w ∉ L.domainUses := fun old => fresh (R.uses w old)
    have deep : t ≤ w.owner.val := le_of_not_gt fun prev => new (h.uses _ mem (Or.inl prev))
    refine R.projectZero (h.laterUses _ mem new deep owned) (min_le_min le_rfl le) ?_
    intro strict
    exact lt_of_not_ge fun rev => (not_le_of_gt strict) (min_le_min le_rfl rev)
  · intro z mem fresh _
    have new : z ∉ L.transitions := fun old => fresh (R.transitions z old)
    exact R.project (h.transitions z mem new (later _ mem)) le id

#print axioms project
#print axioms atEntry

end EarlierReserve

end Hilbert16.CleanRoom.Series
