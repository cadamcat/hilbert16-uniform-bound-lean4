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
/-!
# The last free logarithm on the terminal closure

The actual last free coordinate is the same logarithm in every lateral band.
Its real part differs from the exponential reference logarithm by the
angular geometry error. Closed windows retain their horizontal and vertical
bounds without any injectivity assumption on this coordinate.
Source: 03-separation.tex:1168–1197; 02-flags.tex:288–364.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

theorem atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

/-- A good contour lies strictly inside its original band.
Source: 02-flags.tex:581–634. -/
theorem good_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.good u) ∈ room.domain := by
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  have hheight : signedHeight sign (atHeight sign u (room.good u)) = room.good u := by
    cases sign <;> simp [signedHeight, atHeight, lateralSign]
  change room.start < (atHeight sign u (room.good u)).re ∧
    room.lower (atHeight sign u (room.good u)).re <
      signedHeight sign (atHeight sign u (room.good u)) ∧
    signedHeight sign (atHeight sign u (room.good u)) <
      room.upper (atHeight sign u (room.good u)).re
  rw [atHeight_re, hheight]
  exact ⟨hu, by linarith, by linarith⟩

/-- The real part of any closed window lies in its closed horizontal interval.
Source: 03-separation.tex:1168–1197. -/
theorem terminal_window_re_bound (domain : Set ℂ) (anchor : ℝ) {z : ℂ}
    (hz : z ∈ closure (domain ∩ {z | |z.re - anchor| < 1})) :
    |z.re - anchor| ≤ 1 := by
  have hsub : domain ∩ {z | |z.re - anchor| < 1} ⊆ {z | |z.re - anchor| ≤ 1} := by
    intro w hw
    have hw2 : |w.re - anchor| < 1 := hw.2
    exact le_of_lt hw2
  have hclosed : IsClosed {z : ℂ | |z.re - anchor| ≤ 1} :=
    isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const
  exact closure_minimal hsub hclosed hz

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G a}

/-- The actual last free coordinate agrees with a band logarithm at every
point of the closed inner domain.
Source: 03-separation.tex:1168–1197. -/
theorem terminal_coordinate_eq_logarithm (I : TerminalIsolation G a last earlier)
    {left : ℝ} (hleft : I.left < left) {z : ℂ}
    (hz : z ∈ closure (terminalInnerDomain I left)) :
    ∃ (sign : Bool) (j : Fin m), j ≤ p ∧
      z ∈ (I.narrowing.geometry.room sign j).domain ∧
      I.next.test.path.freeLog z I.lastFree =
        (I.narrowing.geometry.determination sign j).logarithm p z := by
  obtain ⟨_, sign, hterm⟩ := terminal_inner_closure_mem_coupled I hleft hz
  obtain ⟨j, hj, hroom, _⟩ := hterm.1
  have hinside := I.narrowing.geometry.domain_inside sign j hroom
  have hid := (I.narrowing.geometry.determination sign j).free_identity z hinside I.lastFree
  rw [I.last_free] at hid
  exact ⟨sign, j, hj, hroom, hid.symm⟩

/-- The last coordinate retains the exponential reference real part on the
closed inner domain, up to its actual geometry error.
Source: 03-separation.tex:1168–1171; 02-flags.tex:288–364. -/
theorem terminal_coordinate_re_sub_exp_le (I : TerminalIsolation G a last earlier)
    {left : ℝ} (hleft : I.left < left) {z : ℂ}
    (hz : z ∈ closure (terminalInnerDomain I left)) :
    |(I.next.test.path.freeLog z I.lastFree).re - Real.exp z.re| ≤
      I.narrowing.geometry.error.value z.re := by
  obtain ⟨sign, j, hj, hroom, heq⟩ := terminal_coordinate_eq_logarithm I hleft hz
  have hleftz := (terminal_inner_closure_mem_coupled I hleft hz).1
  have hstart : I.next.test.path.start < z.re := I.left_after_start.trans hleftz
  have hnode : I.next.test.path.smallestNode = p := by
    apply Fin.ext
    have := I.next.test.path.smallest_last
    omega
  have href : I.next.test.path.referenceLog p z.re = Real.exp z.re := by
    simpa only [hnode] using I.next.test.path.smallest_log z.re hstart
  rw [heq, ← href]
  exact I.narrowing.geometry.angular_real sign j p z hj hroom

/-- The last real rate is exactly the exponential past the isolation's left edge.
Source: 02-flags.tex:288–364. -/
theorem terminal_last_rate_eq_exp (I : TerminalIsolation G a last earlier)
    {u : ℝ} (hu : I.left < u) : I.next.test.path.rate p u = Real.exp u := by
  have hnode : I.next.test.path.smallestNode = p := by
    apply Fin.ext
    have := I.next.test.path.smallest_last
    omega
  unfold FreePath.rate
  have heq : I.next.test.path.referenceLog p =ᶠ[𝓝 u] Real.exp := by
    filter_upwards [Ioi_mem_nhds (I.left_after_start.trans hu)] with v hv
    simpa only [hnode] using I.next.test.path.smallest_log v hv
  rw [heq.deriv_eq, Real.deriv_exp]

/-- The closed inner domain retains the last good-contour height bounds.
Source: 03-separation.tex:1118–1147,1168–1197. -/
theorem terminal_inner_im_bound (I : TerminalIsolation G a last earlier)
    (left : ℝ) {z : ℂ} (hz : z ∈ closure (terminalInnerDomain I left)) :
    |z.im| ≤ max ((I.narrowing.geometry.room true p).good z.re)
      ((I.narrowing.geometry.room false p).good z.re) := by
  obtain ⟨_, hlo, hhi⟩ := terminal_inner_closure_box I left hz
  rw [abs_le]
  constructor
  · have := le_max_right ((I.narrowing.geometry.room true p).good z.re)
      ((I.narrowing.geometry.room false p).good z.re)
    linarith
  · exact hhi.trans (le_max_left _ _)

end Hilbert16.PackageProofs.TerminalCauchyWindows
