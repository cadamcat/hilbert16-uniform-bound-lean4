import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoordinateFamily
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeFirstSelectedIsolation
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeSelectedChildIsolation
import Hilbert16.Retest.PrefixSupport
/-!
# Advancing a common selected-coordinate family

The root uses the first-band construction. Every positive coordinate uses
the finite earlier-child induction on the same chosen family.
Source: 03-separation.tex:1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Choose the next common family together with its matching full records. -/
theorem exists_probe_coordinate_successor
    (ν : Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (p : Fin m) (hp : p.val + 1 < m) (X : ProbeCoordinateFamily D ν p) :
    ∃ Y : ProbeCoordinateFamily D ν ⟨p.val + 1, hp⟩, ProbeCoordinateTransition hp X Y := by
  classical
  by_cases hroot : p = C.firstBand
  · subst p
    rcases X with ⟨R, S, G, Q, P, offset, hvalid⟩
    rcases hvalid with ⟨hcert, hexact, _, _, hjoins, hwindow, hitems, hannounced, hclock, hoffset, hP⟩
    obtain ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hj,
      hx, hf, hrel, hexpr, hc, hphase, hcert', hgrowth, hoffset', hi,
      hconstant, hfar, hP', hloss, hsource, earlier, Ki, ci, hKi, hci, records⟩ :=
      probe_native_first_selected_isolation ν first hp S hcert Q P hexact
        (fun q => (hP q).1) (fun q => (hP q).2.1) hjoins hwindow hitems hannounced hclock offset hoffset
    have hj' : ∀ j ∈ R'.retainedJoins, j < (⟨C.firstBand.val + 1, hp⟩ : Fin m) := by
      intro j h
      rw [hj] at h
      have hs : C.firstBand < (⟨C.firstBand.val + 1, hp⟩ : Fin m) := Nat.lt_succ_self _
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hs
      · exact (hjoins j h).trans hs
    let Y : ProbeCoordinateFamily D ν ⟨C.firstBand.val + 1, hp⟩ :=
      ⟨R', S', G', Q', P', offset + shift,
        hcert', hx, hf, hphase, hj', Q'.collar_window (Nat.succ_pos _), hi,
        hannounced.trans hext.1.1, hc, hoffset', hP'⟩
    refine ⟨Y, ε, hε, shift, hshift, href, hext, hj, hrel, hexpr, hgrowth,
      rfl, hconstant, hfar, hloss, ?_, earlier, Ki, ci, hKi, hci, records⟩
    intro _
    exact hsource
  · have positive : 0 < p.val := by
      have hz := C.firstBand_zero
      by_contra h
      have heq : p = C.firstBand := Fin.ext (by omega)
      exact hroot heq
    rcases X with ⟨R, S, G, Q, P, offset, hvalid⟩
    rcases hvalid with ⟨hcert, hexact, _, _, hjoins, _, hitems, hannounced, hclock, hoffset, hP⟩
    obtain ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hj,
      hx, hf, hrel, hexpr, hc, hphase, hcert', hgrowth, hoffset', hi,
      hconstant, hfar, hP', hloss, earlier, Ki, ci, hKi, hci, records⟩ :=
      probe_native_selected_child_isolation ν first p hp positive S hcert Q P hexact
        (fun q => (hP q).1) (fun q => (hP q).2.1) hjoins hitems hannounced hclock offset hoffset
    have hj' : ∀ j ∈ R'.retainedJoins, j < (⟨p.val + 1, hp⟩ : Fin m) := by
      intro j h
      rw [hj] at h
      have hs : p < (⟨p.val + 1, hp⟩ : Fin m) := Nat.lt_succ_self _
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hs
      · exact (hjoins j h).trans hs
    let Y : ProbeCoordinateFamily D ν ⟨p.val + 1, hp⟩ :=
      ⟨R', S', G', Q', P', offset + shift,
        hcert', hx, hf, hphase, hj', Q'.collar_window (Nat.succ_pos _), hi,
        hannounced.trans hext.1.1, hc, hoffset', hP'⟩
    refine ⟨Y, ε, hε, shift, hshift, href, hext, hj, hrel, hexpr, hgrowth,
      rfl, hconstant, hfar, hloss, ?_, earlier, Ki, ci, hKi, hci, records⟩
    exact fun h => (hroot h).elim

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
