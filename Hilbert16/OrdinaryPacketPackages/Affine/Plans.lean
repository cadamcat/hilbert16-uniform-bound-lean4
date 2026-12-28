import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RequirementMapLeftInverse
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Differentiated
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-!
# Plans and request extensions under an affine ordinary change

A new request is planned by planning its push and pulling the working request
back; truncations are unchanged because the child sets are. A later extension
of a pulled request is realized by an old extension whose words contain both the
old words and the expansions of the new words, and whose room is the pushed
new room.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

theorem refines_trans {b' : Space n} {R O Q : PacketRequest m n k b'} (hRO : R.Refines O)
    (hOQ : O.Refines Q) : R.Refines Q := by
  rcases hRO with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hreq⟩
  rcases hOQ with ⟨hl', hj', hd', hu', hw', he', ht', hn', hjet', hTaylor', hb', hs', hg', hreq'⟩
  exact ⟨hl.trans hl', hj.trans hj', hd.trans hd', fun u h => hu' u (hu u h), hw.trans hw',
    fun j => (he' j).trans (he j), fun t h => ht' t (ht t h), hn.trans hn',
    hjet.trans hjet', hTaylor.trans hTaylor', hb.trans hb', hs'.trans hs, hg'.trans hg,
    fun U h => hreq' U (hreq U h)⟩

variable (b c : Space n) (L : Space n ≃L[ℝ] Space n)

/-- The old request realizing a later extension of a pulled request. -/
def joinRequest (R : PacketRequest m n k b) (R' : PacketRequest m n k c) : PacketRequest m n k b :=
  { pushRequest b c L R' with
    derivatives := R.derivatives ∪ pushWords L R'.derivatives
    derivatives_sublist := by
      intro w hw v hv
      rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union_left _ (R.derivatives_sublist w h v hv)
      · exact Finset.mem_union_right _
          (pushWords_sublistClosed L R'.derivatives_sublist w h v hv) }

theorem refines_joinRequest {R : PacketRequest m n k b} {R' : PacketRequest m n k c}
    (h : (pullRequest b c L R).Refines R') : R.Refines (joinRequest b c L R R') := by
  rcases h with ⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩
  refine ⟨h1, h2, Finset.subset_union_left, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_,
    requirements_mem_map_preimage_of_leftInverse (complexAffineOrdinary c b L.symm)
      (complexAffineOrdinary b c L) (complexAffineOrdinary_right_inv b c L) hreq⟩
  · intro z hz
    have := hs hz
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈ R.ordinary.smaller
      at this
    rwa [complexAffineOrdinary_right_inv] at this
  · intro z hz
    have := hl hz
    change complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) ∈ R.ordinary.larger
      at this
    rwa [complexAffineOrdinary_right_inv] at this

theorem laterExtension_joinRequest {R : PacketRequest m n k b} {R' : PacketRequest m n k c}
    (h : LaterRequestExtension (pullRequest b c L R) R') :
    LaterRequestExtension R (joinRequest b c L R R') := by
  obtain ⟨href, hjoin, hbuf, hsafe, hcollar, hnorm⟩ := h
  exact ⟨refines_joinRequest b c L href, hjoin, hbuf, hsafe, hcollar, hnorm⟩

theorem refines_pull_joinRequest (R : PacketRequest m n k b) (R' : PacketRequest m n k c) :
    R'.Refines (pullRequest b c L (joinRequest b c L R R')) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩ :=
    refines_pull_push (b := b) (L := L) R'
  exact ⟨h1, h2, (subset_pullWords_pushWords L R'.derivatives).trans
    (pullWords_mono L Finset.subset_union_right), h4, h5, h6, h7, h8, h9, h10, h11, hs, hl, hreq⟩

theorem laterExtension_pull {R R' : PacketRequest m n k b} (h : LaterRequestExtension R R') :
    LaterRequestExtension (pullRequest b c L R) (pullRequest b c L R') := by
  obtain ⟨href, hjoin, hbuf, hsafe, hcollar, hnorm⟩ := h
  exact ⟨pullRequest_refines href, hjoin, hbuf, hsafe, hcollar, hnorm⟩

variable {C : PacketCore Tag F n b}

/-- A truncation of a tree is a truncation of its affine pullback. -/
def affineTruncation {T : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (P : PrefixTruncation T sign j α M) : PrefixTruncation (affineTree b c L T) sign j α M :=
  ⟨P.cutoff, P.deeper, P.terms, P.exact_terms⟩

/-- Plan a new request through the plan of its push. -/
def pullPlan {R : PacketRequest m n k c} (Pl : PlannedPacketRequest C (pushRequest b c L R)) :
    PlannedPacketRequest (affineCore b c L C) R where
  working := pullRequest b c L Pl.working
  refines := refines_trans (refines_pull_push R) (pullRequest_refines Pl.refines)
  comparisons := Pl.comparisons
  comparisons_clockFree := Pl.comparisons_clockFree
  buffer_requests := Pl.buffer_requests
  safe_interval := Pl.safe_interval
  collar_window := Pl.collar_window
  truncation t ht := affineTruncation b c L (Pl.truncation t ht)
  truncation_terms := Pl.truncation_terms
  child_use := Pl.child_use
  backgroundTruncation l sign j t ht matchAt := affineTruncation b c L (Pl.backgroundTruncation l sign j t ht matchAt)
  backgroundTruncation_terms := Pl.backgroundTruncation_terms
  background_child_use := Pl.background_child_use

end Hilbert16.OrdinaryPacketPackages
