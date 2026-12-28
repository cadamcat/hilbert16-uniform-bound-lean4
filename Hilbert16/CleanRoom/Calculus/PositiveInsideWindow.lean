import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveTerminalShift
import Hilbert16.Separation.Pending.ConvergentRealSubsequence
import Hilbert16.Separation.Pending.FirstLeafExtractedWindow
import Hilbert16.Separation.Pending.TerminalCauchyWindowsExist
import Hilbert16.Separation.Pending.TerminalDomainBounds
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalComparisonPackage
/-! # The ordinary window of a terminal family carried by slow tests

A terminal family whose next tests are on the paths of tests slow on a strip past their working anchors, with anchors
at least its backstep past those working anchors, has along a subsequence a real limit of its ordinary values at the
anchors (the
ordinary values at real points are real, and lie in the compact ordinary room), the ordinary window at that limit (the
domains of the family lie right of its left edges, at most its backstep before the anchors, so the slow strip bounds
the variation on every window about the anchors inside them), and hence the terminal window limits there. The
tests of a family of selected histories slow on strips are slow, and slowness passes to reindexings.
Source: `03-separation.tex:1128–1209,1288–1299,1410–1427`; `04-calculus.tex:704–790`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Tests slow on one strip past their working anchors: on a horizontal strip of fixed width from the working anchor on,
every ordinary value is defined and its complex derivative is at most `slope q`, with `slope q → 0`. -/
def SlowTests {R₀ : PacketRequest m n k b} (Tt : ℕ → PacketTest F n b R₀) : Prop :=
  ∃ (width : ℝ) (slope : ℕ → ℝ), 0 < width ∧ Tendsto slope atTop (𝓝 0) ∧
    ∀ q (z : ℂ), (Tt q).workingAnchor ≤ z.re → |z.im| < width →
      z ∈ (Tt q).ordinary.domain ∧ ‖deriv (Tt q).ordinary.value z‖ ≤ slope q

/-- The tests of a family of selected histories slow on strips are slow. -/
theorem SlowTests.of_slowStrips {Tag' : Type} {C' : PacketCore Tag' F n b} {D' : PacketData C'}
    {R₀ : PacketRequest m n k b} {S : ControlledHistoryFamily D' R₀} (h : S.SlowStrips) :
    SlowTests (fun q => S.family.test q) := by
  obtain ⟨width, slope, hwidth, hslope, hs⟩ := h 0 R₀.backstep_nonnegative
  exact ⟨width, slope, hwidth, hslope, fun q z hz him => hs q z (by linarith) him⟩

/-- Slowness passes to reindexings. -/
theorem SlowTests.comp {R₀ : PacketRequest m n k b} {Tt : ℕ → PacketTest F n b R₀} (h : SlowTests Tt)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : SlowTests (fun q => Tt (σ q)) := by
  obtain ⟨width, slope, hwidth, hslope, hs⟩ := h
  exact ⟨width, fun q => slope (σ q), hwidth, hslope.comp hσ, fun q z hz him => hs (σ q) z hz him⟩

/-- A terminal family carried by slow tests: its next tests are on the paths of tests slow on a strip, and its anchors
lie at least its backstep past their working anchors. -/
def SlowCarried {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'} {p : Fin m} {ell : Space m} {a : ℝ}
    {last : p.val + 1 = m} (T : ControlledTerminalFamily V p ell a last) : Prop :=
  ∃ (R₀ : PacketRequest m n k b) (Tt : ℕ → PacketTest F n b R₀), SlowTests Tt ∧
    (∀ q, SamePacketPath (Tt q) (T.isolated q).next.test) ∧
    ∀ q, (Tt q).workingAnchor + T.backstep ≤ T.anchor q

/-- Being carried by slow tests passes to reindexings. -/
theorem SlowCarried.reindex {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m} {T : ControlledTerminalFamily V p ell a last}
    (h : SlowCarried T) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) : SlowCarried (ControlledTerminalFamily.reindex T σ hσ) := by
  obtain ⟨R₀, Tt, slow, same, behind⟩ := h
  exact ⟨R₀, fun q => Tt (σ q), slow.comp hσ, fun q => same (σ q), fun q => behind (σ q)⟩

private theorem convex_strip_halfplane' (x0 width : ℝ) :
    Convex ℝ {w : ℂ | x0 ≤ w.re ∧ |w.im| < width} := by
  have h1 : Convex ℝ (Complex.reLm ⁻¹' (Ici x0)) :=
    (convex_Ici x0).linear_preimage Complex.reLm
  have h2 : Convex ℝ (Complex.imLm ⁻¹' (Ioo (-width) width)) :=
    (convex_Ioo (-width) width).linear_preimage Complex.imLm
  have heq : {w : ℂ | x0 ≤ w.re ∧ |w.im| < width} =
      Complex.reLm ⁻¹' (Ici x0) ∩ Complex.imLm ⁻¹' (Ioo (-width) width) := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioo,
      Complex.reLm_coe, Complex.imLm_coe, abs_lt]
    rfl
  rw [heq]
  exact h1.inter h2

private theorem norm_sub_real_le' (z : ℂ) (x : ℝ) :
    ‖z - (x : ℂ)‖ ≤ |z.re - x| + |z.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im (z - (x : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    sub_zero] at h
  exact h

/-- Convergence at the anchors and one slow strip from the backstep before the anchors give the ordinary window: the
closed domains of the family lie right of its left edges, which lie at most the backstep before the anchors, so every
window about the anchors inside them lies in the strip. -/
theorem terminal_ordinary_window_of_backstep_strip {C' : PacketCore Tag F n b} {D' : PacketData C'}
    {V : PacketPathSupply C' D'} {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    (T : ControlledTerminalFamily V p ell a last) (t : Space n)
    (room : (fun j => (t j : ℂ)) ∈ T.ordinaryCompact)
    (heights : ∀ q z, z ∈ closure (T.domain q) → |z.im| ≤ T.bound ^ 2 * Real.exp (-z.re))
    (anchor_limit : Tendsto (fun q => (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ))
      atTop (𝓝 (fun j => (t j : ℂ))))
    (width : ℝ) (slope : ℕ → ℝ) (hwidth : 0 < width) (hslope_zero : Tendsto slope atTop (𝓝 0))
    (hstrip : ∀ᶠ q in atTop, ∀ z : ℂ, T.anchor q - T.backstep ≤ z.re → |z.im| < width →
      DifferentiableAt ℂ (T.isolated q).next.test.ordinary.value z ∧
        ‖deriv (T.isolated q).next.test.ordinary.value z‖ ≤ slope q) :
    TerminalOrdinaryWindow T t := by
  refine ⟨room, fun r ε hr hε => ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have h_anchors : Tendsto (fun q => T.anchor q - r) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-r) T.anchors_far
  have h_exp_lim : Tendsto (fun q => T.bound ^ 2 * Real.exp (-(T.anchor q - r))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q => Real.exp (-(T.anchor q - r))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h_anchors
    have h2 := h1.const_mul (T.bound ^ 2)
    simpa only [mul_zero] using h2
  have h_ev1 : ∀ᶠ q in atTop, T.bound ^ 2 * Real.exp (-(T.anchor q - r)) < width :=
    h_exp_lim.eventually (Iio_mem_nhds hwidth)
  have h_slope_abs : Tendsto (fun q => |slope q|) atTop (𝓝 0) := by
    have h := (continuous_abs.tendsto 0).comp hslope_zero
    rw [abs_zero] at h
    exact h
  have h_slope_lim : Tendsto (fun q => |slope q| * (r + width)) atTop (𝓝 0) := by
    have h := h_slope_abs.mul_const (r + width)
    simpa only [zero_mul] using h
  have h_ev2 : ∀ᶠ q in atTop, |slope q| * (r + width) < ε / 2 :=
    h_slope_lim.eventually (Iio_mem_nhds hε2)
  have h_anc_norm : Tendsto (fun q => ‖(T.isolated q).next.test.ordinary.value (T.anchor q : ℂ) -
      (fun j => (t j : ℂ))‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp anchor_limit
  have h_ev3 : ∀ᶠ q in atTop, ‖(T.isolated q).next.test.ordinary.value (T.anchor q : ℂ) -
      (fun j => (t j : ℂ))‖ < ε / 2 :=
    h_anc_norm.eventually (Iio_mem_nhds hε2)
  filter_upwards [h_ev1, h_ev2, h_ev3, hstrip] with q hq_exp hq_slope hq_anc onStrip z hz hz_re
  have hz_re_ge : T.anchor q - r ≤ z.re := by
    have := (abs_le.mp hz_re).1
    linarith
  have hz_left : T.left q ≤ z.re := by
    have hc : closure (T.domain q) ⊆ {w : ℂ | T.left q ≤ w.re} :=
      closure_minimal (fun w hw => le_of_lt hw.2) (isClosed_le continuous_const Complex.continuous_re)
    exact hc hz
  have hz_back : T.anchor q - T.backstep ≤ z.re := (T.left_backstep q).trans hz_left
  have hz_exp_le : Real.exp (-z.re) ≤ Real.exp (-(T.anchor q - r)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hz_im_bound : |z.im| ≤ T.bound ^ 2 * Real.exp (-(T.anchor q - r)) := by
    have h_height := heights q z hz
    have h_mul := mul_le_mul_of_nonneg_left hz_exp_le (sq_nonneg T.bound)
    exact h_height.trans h_mul
  have hz_im_lt : |z.im| < width := hz_im_bound.trans_lt hq_exp
  set U := {w : ℂ | T.anchor q - T.backstep ≤ w.re ∧ |w.im| < width} with hU
  have hU_conv : Convex ℝ U := convex_strip_halfplane' (T.anchor q - T.backstep) width
  have hx_mem : (T.anchor q : ℂ) ∈ U := by
    refine ⟨by simp only [Complex.ofReal_re]; linarith [T.backstep_positive], ?_⟩
    simp only [Complex.ofReal_im, abs_zero]
    exact hwidth
  have hz_mem : z ∈ U := ⟨hz_back, hz_im_lt⟩
  have hdiff : ∀ w ∈ U, DifferentiableAt ℂ (T.isolated q).next.test.ordinary.value w :=
    fun w hw => (onStrip w hw.1 hw.2).1
  have hderiv : ∀ w ∈ U, ‖deriv (T.isolated q).next.test.ordinary.value w‖ ≤ slope q :=
    fun w hw => (onStrip w hw.1 hw.2).2
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv hU_conv hx_mem hz_mem
  have hdist : ‖z - (T.anchor q : ℂ)‖ ≤ r + width := by
    have hnorm := norm_sub_real_le' z (T.anchor q)
    linarith [hz_re, hz_im_lt.le]
  have h0 : 0 ≤ slope q := (norm_nonneg _).trans (hderiv _ hx_mem)
  have h_prod : slope q * ‖z - (T.anchor q : ℂ)‖ ≤ |slope q| * (r + width) := by
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hdist h0
  have h_step1 : ‖(T.isolated q).next.test.ordinary.value z -
      (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ)‖ < ε / 2 :=
    hmvt.trans_lt (h_prod.trans_lt hq_slope)
  have h_total : ‖(T.isolated q).next.test.ordinary.value z - (fun j => (t j : ℂ))‖ ≤
      ‖(T.isolated q).next.test.ordinary.value z - (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ)‖ +
      ‖(T.isolated q).next.test.ordinary.value (T.anchor q : ℂ) - (fun j => (t j : ℂ))‖ := by
    have := norm_add_le
      ((T.isolated q).next.test.ordinary.value z - (T.isolated q).next.test.ordinary.value (T.anchor q : ℂ))
      ((T.isolated q).next.test.ordinary.value (T.anchor q : ℂ) - (fun j => (t j : ℂ)))
    simpa only [sub_add_sub_cancel] using this
  exact h_total.trans_lt (by linarith [h_step1, hq_anc])

/-- A terminal family carried by slow tests has, along a subsequence, a real limit with the ordinary window and the
terminal window limits there. -/
theorem SlowCarried.exists_window {C' : PacketCore Tag F n b} {D' : PacketData C'} {V : PacketPathSupply C' D'}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m} {T : ControlledTerminalFamily V p ell a last}
    (h : SlowCarried T) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ) (t : Space n),
      TerminalOrdinaryWindow (ControlledTerminalFamily.reindex T σ hσ.tendsto_atTop) t ∧
      TerminalWindowLimits (ControlledTerminalFamily.reindex T σ hσ.tendsto_atTop) t := by
  classical
  obtain ⟨R₀, Tt, slow, same, behind⟩ := h
  obtain ⟨width₀, slope₀, hwidth₀, hslope₀, hslow₀⟩ := slow
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ q, N₁ ≤ q → 0 ≤ T.anchor q - (Tt q).workingAnchor :=
    ⟨0, fun q _ => by linarith [behind q, T.backstep_positive]⟩
  obtain ⟨B⟩ := exists_terminalCauchyWindows T
  have dom : ∀ q, N₁ ≤ q → ((T.anchor q : ℝ) : ℂ) ∈ (Tt q).ordinary.domain := by
    intro q hq
    have h0 : 0 ≤ T.anchor q - (Tt q).workingAnchor := hN₁ q hq
    refine (hslow₀ q (T.anchor q : ℂ) ?_ ?_).1
    · rw [Complex.ofReal_re]
      linarith
    · rw [Complex.ofReal_im, abs_zero]
      exact hwidth₀
  let x : ℕ → Space n := fun q => (Tt (q + N₁)).ordinary.real_reference (T.anchor (q + N₁))
  have hval : ∀ q, (T.isolated (q + N₁)).next.test.ordinary.value (T.anchor (q + N₁) : ℂ) =
      fun j => (x q j : ℂ) := by
    intro q
    rw [← (same (q + N₁)).2.2.2.2.2]
    exact (Tt (q + N₁)).ordinary.real_agreement _ (dom (q + N₁) (Nat.le_add_left _ _))
  have hx : ∀ q, (fun j => (x q j : ℂ)) ∈ T.ordinaryCompact := by
    intro q
    rw [← hval q]
    have hleft : T.left (q + N₁) < T.anchor (q + N₁) := by linarith [T.window_room (q + N₁)]
    obtain ⟨⟨sign, hside⟩, hleft'⟩ := B.ray_covered (q + N₁) (T.anchor (q + N₁)) hleft
    exact T.ordinary_range (q + N₁) sign _ (subset_closure hside) hleft'
  obtain ⟨σ', t, hσ', ht, hconv⟩ := exists_convergent_real_subsequence x T.ordinaryCompact T.ordinary_compact hx
  let σ : ℕ → ℕ := fun q => σ' q + N₁
  have hσ : StrictMono σ := fun _ _ h => Nat.add_lt_add_right (hσ' h) N₁
  set T' := ControlledTerminalFamily.reindex T σ hσ.tendsto_atTop with hT'
  have anchor_limit : Tendsto (fun q => (T'.isolated q).next.test.ordinary.value (T'.anchor q : ℂ)) atTop
      (𝓝 (fun j => (t j : ℂ))) := by
    refine hconv.congr (fun q => ?_)
    exact (hval (σ' q)).symm
  have strip : ∀ᶠ q in atTop, ∀ z : ℂ, T'.anchor q - T'.backstep ≤ z.re → |z.im| < width₀ →
      DifferentiableAt ℂ (T'.isolated q).next.test.ordinary.value z ∧
        ‖deriv (T'.isolated q).next.test.ordinary.value z‖ ≤ slope₀ (σ q) := by
    refine Filter.Eventually.of_forall fun q z hre him => ?_
    have hval' : (T'.isolated q).next.test.ordinary.value = (Tt (σ q)).ordinary.value :=
      (same (σ q)).2.2.2.2.2.symm
    rw [hval']
    have hre' : T.anchor (σ q) - T.backstep ≤ z.re := hre
    obtain ⟨hdom, hder⟩ := hslow₀ (σ q) z (by linarith [behind (σ q), hre']) him
    exact ⟨((Tt (σ q)).ordinary.holomorphic z hdom).differentiableAt, hder⟩
  have window : TerminalOrdinaryWindow T' t :=
    terminal_ordinary_window_of_backstep_strip T' t ht (fun q z hz => terminal_domain_closure_bounds T' q hz)
      anchor_limit width₀ (fun q => slope₀ (σ q)) hwidth₀ (hslope₀.comp hσ.tendsto_atTop) strip
  obtain ⟨B'⟩ := exists_terminalCauchyWindows T'
  exact ⟨σ, hσ, t, window, Hilbert16.Blueprint.Packages.separation_terminal_window_limits_proof T' B' t window⟩

#print axioms SlowTests
#print axioms SlowTests.of_slowStrips
#print axioms SlowTests.comp
#print axioms SlowCarried
#print axioms SlowCarried.reindex
#print axioms terminal_ordinary_window_of_backstep_strip
#print axioms SlowCarried.exists_window

end Hilbert16.CleanRoom
