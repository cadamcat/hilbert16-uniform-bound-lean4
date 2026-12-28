import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProbeGeometry
import Hilbert16.PackageProofs.TerminalCauchyWindows.ClosedValue
import Hilbert16.PackageProofs.TerminalCauchyWindows.DomainRegularity
/-!
# Strip bounds and ordinary ranges in terminal windows

The terminal inner closure is covered by actual coupled band domains.
Their original rate and width bounds give a common strip, and their
ordinary ranges remain in the prescribed compact coefficient room.
Source: 03-separation.tex:1128–1166,1335–1374; 02-flags.tex:581–634.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.PackageProofs.TerminalCauchyWindows
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Every actual coupled band fits in the square of its angular constant. -/
theorem probe_coupled_domain_im_bound {P : FreePath F} (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) {z : ℂ} (hz : z ∈ coupledDomain geometry sign p) :
    |z.im| ≤ geometry.constant ^ 2 := by
  obtain ⟨j, _, hroom, _⟩ := hz
  have hrateLower : 1 / geometry.constant ≤ P.rate j z.re :=
    (div_le_div_of_nonneg_right
      (geometry.reference_positive sign j j z.re hroom.1).le
      geometry.constant_positive.le).trans
        (geometry.real_rate_bounds sign j j z.re hroom.1).1
  have hwidth : geometry.constant / P.rate j z.re ≤ geometry.constant ^ 2 := by
    calc
      _ ≤ geometry.constant / (1 / geometry.constant) :=
        div_le_div_of_nonneg_left geometry.constant_positive.le
          (div_pos one_pos geometry.constant_positive) hrateLower
      _ = _ := by field_simp
  exact (geometry.angular_width sign j z hroom).trans hwidth

/-- A closed terminal side past the left column still lies in an actual
band, so its ordinary value stays in any common enclosing compact room. -/
theorem probe_terminal_inner_ordinary_range {p : Fin m} {ell : Space m} {a : ℝ}
    {last : p.val + 1 = m} {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G a} (I : TerminalIsolation G a last earlier)
    {left : ℝ} (hleft : I.left < left) {K : Set (ComplexSpace n)}
    (room : I.next.request.ordinary.larger ⊆ K) (sign : Bool) {z : ℂ}
    (hz : z ∈ closure (terminalInnerSide I sign)) (hu : left < z.re) :
    I.next.test.ordinary.value z ∈ K := by
  have hopen : IsOpen {w : ℂ | left < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hclosed : z ∈ closure (terminalInnerDomain I left) := by
    apply closure_mono (show terminalInnerSide I sign ∩ {w : ℂ | left < w.re} ⊆
      terminalInnerDomain I left from fun w hw => ⟨⟨sign, hw.1⟩, hw.2⟩)
    exact hopen.closure_inter ⟨hz, hu⟩
  obtain ⟨_, side, hside⟩ := terminal_inner_closure_mem_coupled I hleft hclosed
  obtain ⟨j, _, hroom, _⟩ := I.narrowing.coupled_subset side hside.1
  exact room ((I.next.test.room_ordinary_range hroom).2)

/-- The forward real ray lies in the pure first piece of every coupled
prefix, including the prefix consisting only of the first band. -/
theorem probe_root_ray_mem_interior {P : FreePath F} (geometry : AngularGeometry P)
    (root p : Fin m) (hroot : root.val = 0) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) : (u : ℂ) ∈ coupledInterior geometry sign root p := by
  have hstart : (geometry.room sign root).start < u := by
    rwa [geometry.common_start]
  refine ⟨geometry.root_ray root hroot sign u hstart, ?_, ?_⟩
  · intro hpos
    omega
  · intro _
    have hsmall := (geometry.room sign root).collar_small u hstart
    have hheight : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
    simp only [Complex.ofReal_re, hheight]
    linarith

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
