import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
/-!
# Regularity of the normalized terminal value

The inner domain is open, contains the forward real ray, and retains the
smooth local lateral representatives of the normalized value.
Source: 03-separation.tex:1118–1147.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G a}

/-- The terminal inner region stops at the last good contour.
Source: 03-separation.tex:1118–1147. -/
def terminalInnerRegion (I : TerminalIsolation G a last earlier) (sign : Bool) : Set ℂ :=
  terminalCoupledDomain I.narrowing.geometry sign p ∩
    {z | signedHeight sign z < (I.narrowing.geometry.room sign p).good z.re}

/-- The two inner lateral regions past a chosen left column.
Source: 03-separation.tex:1128–1147. -/
def terminalInnerDomain (I : TerminalIsolation G a last earlier) (left : ℝ) : Set ℂ :=
  {z | (∃ sign, z ∈ terminalInnerRegion I sign) ∧ left < z.re}

/-- The inner terminal domain is open because its good contours are continuous.
Source: 03-separation.tex:1118–1147. -/
theorem terminal_inner_domain_isOpen (I : TerminalIsolation G a last earlier) (left : ℝ) :
    IsOpen (terminalInnerDomain I left) := by
  have hregion : ∀ sign, IsOpen (terminalInnerRegion I sign) := by
    intro sign
    exact (I.domain_open sign).inter (isOpen_lt
      (continuous_const.mul Complex.continuous_im)
      ((I.narrowing.geometry.room sign p).continuous_good.comp Complex.continuous_re))
  have hunion : {z | ∃ sign, z ∈ terminalInnerRegion I sign} =
      ⋃ sign, terminalInnerRegion I sign := by ext z; simp
  change IsOpen ({z | ∃ sign, z ∈ terminalInnerRegion I sign} ∩ {z | left < z.re})
  rw [hunion]
  exact (isOpen_iUnion hregion).inter (isOpen_lt continuous_const Complex.continuous_re)

/-- Every real point past the chosen left column belongs to the inner domain.
Source: 03-separation.tex:1118–1147. -/
theorem terminal_inner_domain_ray (I : TerminalIsolation G a last earlier)
    {left u : ℝ} (hleft : I.left < left) (hu : left < u) :
    (u : ℂ) ∈ terminalInnerDomain I left := by
  have hray := I.ray_covered true u (hleft.trans hu)
  have hstart : (I.narrowing.geometry.room true p).start < u := by
    obtain ⟨j, _, hroom, _⟩ := hray.1
    simpa only [I.narrowing.geometry.common_start, Complex.ofReal_re] using hroom.1
  have hgood := ((I.narrowing.geometry.room true p).collar_small u hstart).1
  refine ⟨⟨true, hray, ?_⟩, hu⟩
  simpa only [mem_ofPred_eq, signedHeight, Complex.ofReal_im, mul_zero,
    Complex.ofReal_re] using hgood

/-- Gluing matching terminal representatives preserves smoothness on the inner domain.
Source: 03-separation.tex:1118–1147. -/
theorem terminal_inner_value_smooth (I : TerminalIsolation G a last earlier) (left : ℝ) :
    ContDiffOn ℝ 1
      (lateralGlue (fun sign => terminalCoupledDomain I.narrowing.geometry sign p) I.value)
      (terminalInnerDomain I left) := by
  apply (contDiffOn_lateralGlue I.domain_open I.overlap I.smooth).mono
  rintro z ⟨⟨sign, hz⟩, _⟩
  exact ⟨sign, hz.1⟩

end Hilbert16.PackageProofs.TerminalCauchyWindows
