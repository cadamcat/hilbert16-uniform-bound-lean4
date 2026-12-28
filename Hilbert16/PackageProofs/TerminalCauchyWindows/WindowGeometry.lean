import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalCauchyWindows.ClosedValue
import Hilbert16.PackageProofs.TerminalCauchyWindows.DomainRegularity
import Hilbert16.PackageProofs.TerminalCauchyWindows.InnerDomainSlice
import Hilbert16.PackageProofs.TerminalCauchyWindows.StripWindowTopology
/-!
# The terminal window's frontier and lateral boundaries

The exact inner-domain slice identifies every frontier point as an end or a
point of a last good contour. Both good contours belong to the closed window,
including their endpoints. The last free logarithm is real on the real ray.
Source: 03-separation.tex:1118–1147,1168–1197.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G a}

/-- The last free logarithm is real on the real ray past the chosen left edge.
Source: 03-separation.tex:1168–1197; 02-flags.tex:288–364. -/
theorem terminal_coordinate_real (I : TerminalIsolation G a last earlier)
    {left u : ℝ} (hleft : I.left < left) (hu : left < u) :
    (I.next.test.path.freeLog u I.lastFree).im = 0 :=
  I.next.test.path.freeLog_real u (I.left_after_start.trans (hleft.trans hu)) I.lastFree

/-- The window has exactly its two end columns and its two lateral good contours
as frontier possibilities, and both lateral curves belong to its closure.
Source: 03-separation.tex:1118–1147,1168–1197. -/
theorem terminal_window_geometry (I : TerminalIsolation G a last earlier)
    {left anchor : ℝ} (hleft : I.left < left) (hanchor : left + 2 ≤ anchor) :
    (∀ z ∈ frontier (terminalInnerDomain I left ∩ {z | |z.re - anchor| < 1}),
      |z.re - anchor| = 1 ∨ ∃ sign,
        z = atHeight sign z.re ((I.narrowing.geometry.room sign p).good z.re)) ∧
    (∀ sign u, |u - anchor| ≤ 1 →
      atHeight sign u ((I.narrowing.geometry.room sign p).good u) ∈
        closure (terminalInnerDomain I left ∩ {z | |z.re - anchor| < 1})) := by
  let N := I.narrowing.geometry
  have hdom : terminalInnerDomain I left =
      {z : ℂ | left < z.re ∧ -(N.room false p).good z.re < z.im ∧
        z.im < (N.room true p).good z.re} := by
    ext z
    exact terminal_inner_domain_slice I hleft z
  have hgap : ∀ u, left < u → -(N.room false p).good u < (N.room true p).good u := by
    intro u hu
    have hstart := (terminal_commonStart_lt_left I hleft).trans hu
    have hgood (sign : Bool) : 0 < (N.room sign p).good u :=
      ((N.room sign p).collar_small u (by rw [N.common_start]; exact hstart)).1
    linarith [hgood true, hgood false]
  have htopology := strip_window_topology (N.room false p).continuous_good
    (N.room true p).continuous_good (l := left) (a := anchor) (by linarith) hgap
  rw [hdom]
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases htopology.2.2.2.1 z hz with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨true, ?_⟩
      apply Complex.ext <;> simp [atHeight, lateralSign, h, N]
    · refine Or.inr ⟨false, ?_⟩
      apply Complex.ext <;> simp [atHeight, lateralSign, h, N]
  · intro sign u hu
    have hpair := htopology.2.2.2.2.1 u hu
    cases sign
    · have hpoint : atHeight false u ((N.room false p).good u) =
          (⟨u, -(N.room false p).good u⟩ : ℂ) := by
        apply Complex.ext <;> simp [atHeight, lateralSign]
      rw [hpoint]
      exact hpair.2
    · have hpoint : atHeight true u ((N.room true p).good u) =
          (⟨u, (N.room true p).good u⟩ : ℂ) := by
        apply Complex.ext <;> simp [atHeight, lateralSign]
      rw [hpoint]
      exact hpair.1

end Hilbert16.PackageProofs.TerminalCauchyWindows
