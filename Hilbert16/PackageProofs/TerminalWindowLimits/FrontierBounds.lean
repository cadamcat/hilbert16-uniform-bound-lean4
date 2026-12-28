import Hilbert16.PackageProofs.TerminalWindowLimits.WindowBarrier
/-!
# Four boundary bounds on an anchored window

The actual frontier consists of two end columns and two lateral curves.
Their angle, value and coordinate-distance bounds supply the four cases
of the logarithmic window estimate. The coordinate need not be injective.
Source: 03-separation.tex:1168–1197,1410–1427.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalWindowLimits

open Set Filter Bornology
open scoped Topology

/-- A finite horizontal window in a fixed strip is bounded.
Source: 03-separation.tex:1168–1197. -/
theorem bounded_strip_window (domain : Set ℂ) (anchor height : ℝ)
    (hstrip : ∀ z ∈ domain, |z.im| ≤ height) :
    IsBounded (domain ∩ {z | |z.re - anchor| < 1}) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1 + |anchor| + height, ?_⟩
  intro z hz
  have hre : |z.re| ≤ 1 + |anchor| := by
    have heq : z.re = (z.re - anchor) + anchor := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add hz.2.le le_rfl)
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre (hstrip z hz.1))

/-- Frontier, lateral-angle and end-distance data give the four logarithmic
boundary inequalities relative to any point on the anchor's vertical.
Source: 03-separation.tex:1168–1197. -/
theorem window_frontier_bounds {W : Set ℂ} (f ζ : ℂ → ℂ)
    (lateral : Bool → ℝ → ℂ) {anchor δ distance ηp ηm M : ℝ}
    (hre : ∀ z ∈ closure W, |z.re - anchor| ≤ 1)
    (hbound : ∀ z ∈ closure W, ‖f z‖ ≤ M)
    (hfront : ∀ z ∈ frontier W,
      |z.re - anchor| = 1 ∨ ∃ sign, z = lateral sign z.re)
    (hvalues : ∀ sign u, |u - anchor| ≤ 1 →
      ‖f (lateral sign u)‖ ≤ if sign then ηp else ηm)
    (hangles : ∀ sign u, |u - anchor| ≤ 1 →
      |(ζ (lateral sign u)).im - (if sign then Real.pi / 2 else -(Real.pi / 2))| ≤ δ)
    (hleft : ∀ z ∈ closure W, z.re = anchor - 1 →
      ∀ w ∈ closure W, w.re = anchor → distance ≤ (ζ w).re - (ζ z).re)
    (hright : ∀ z ∈ closure W, z.re = anchor + 1 →
      ∀ w ∈ closure W, w.re = anchor → distance ≤ (ζ z).re - (ζ w).re)
    {w : ℂ} (hw : w ∈ closure W) (hwre : w.re = anchor) :
    ∀ z ∈ frontier W,
      (Real.pi / 2 - δ ≤ (ζ z).im ∧ ‖f z‖ ≤ ηp) ∨
      ((ζ z).im ≤ -(Real.pi / 2 - δ) ∧ ‖f z‖ ≤ ηm) ∨
      ((ζ z).re ≤ (ζ w).re - distance ∧ ‖f z‖ ≤ M) ∨
      ((ζ w).re + distance ≤ (ζ z).re ∧ ‖f z‖ ≤ M) := by
  intro z hz
  have hzcl := frontier_subset_closure hz
  have hzre := hre z hzcl
  have hb := hbound z hzcl
  rcases hfront z hz with hend | ⟨sign, heq⟩
  · obtain h | h : z.re - anchor = 1 ∨ z.re - anchor = -1 :=
      sq_eq_one_iff.mp (by rw [← sq_abs, hend, one_pow])
    · have hzr : z.re = anchor + 1 := by linarith
      have hd := hright z hzcl hzr w hw hwre
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, hb⟩))
    · have hzr : z.re = anchor - 1 := by linarith
      have hd := hleft z hzcl hzr w hw hwre
      exact Or.inr (Or.inr (Or.inl ⟨by linarith, hb⟩))
  · have ha := hangles sign z.re hzre
    have hv := hvalues sign z.re hzre
    rw [← heq] at ha hv
    cases sign with
    | false =>
      change |(ζ z).im - -(Real.pi / 2)| ≤ δ at ha
      change ‖f z‖ ≤ ηm at hv
      have := (abs_le.mp ha).2
      exact Or.inr (Or.inl ⟨by linarith, hv⟩)
    | true =>
      change |(ζ z).im - Real.pi / 2| ≤ δ at ha
      change ‖f z‖ ≤ ηp at hv
      have := (abs_le.mp ha).1
      exact Or.inl ⟨by linarith, hv⟩

/-- The actual four frontier descriptions imply the logarithmic majorant
at every point of the closed window on its anchor's vertical.
Source: 03-separation.tex:1168–1197,1410–1427. -/
theorem anchored_window_bound {W : Set ℂ} (hW : IsBounded W)
    {f ζ : ℂ → ℂ} (hf : DiffContOnCl ℂ f W) (hζ : DiffContOnCl ℂ ζ W)
    (lateral : Bool → ℝ → ℂ) {anchor δ κ distance ηp ηm M : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 4) (hκ : 0 < κ)
    (hκδ : κ * (Real.pi / 2 + δ) < Real.pi / 2)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hM : 0 < M)
    (hangle : ∀ z ∈ closure W, |(ζ z).im| ≤ Real.pi / 2 + δ)
    (hre : ∀ z ∈ closure W, |z.re - anchor| ≤ 1)
    (hbound : ∀ z ∈ closure W, ‖f z‖ ≤ M)
    (hfront : ∀ z ∈ frontier W,
      |z.re - anchor| = 1 ∨ ∃ sign, z = lateral sign z.re)
    (hvalues : ∀ sign u, |u - anchor| ≤ 1 →
      ‖f (lateral sign u)‖ ≤ if sign then ηp else ηm)
    (hangles : ∀ sign u, |u - anchor| ≤ 1 →
      |(ζ (lateral sign u)).im - (if sign then Real.pi / 2 else -(Real.pi / 2))| ≤ δ)
    (hleft : ∀ z ∈ closure W, z.re = anchor - 1 →
      ∀ w ∈ closure W, w.re = anchor → distance ≤ (ζ w).re - (ζ z).re)
    (hright : ∀ z ∈ closure W, z.re = anchor + 1 →
      ∀ w ∈ closure W, w.re = anchor → distance ≤ (ζ z).re - (ζ w).re)
    {w : ℂ} (hw : w ∈ closure W) (hwre : w.re = anchor) :
    ‖f w‖ ≤ Real.exp (windowMajorant δ κ ηp ηm M
      ((ζ w).re - distance) ((ζ w).re + distance) (ζ w)) := by
  have hcases := window_frontier_bounds f ζ lateral hre hbound hfront hvalues
    hangles hleft hright hw hwre
  exact window_barrier_bound hW hf hζ hδ hδπ hκ hκδ hηp hηm hM hangle hcases w hw

end Hilbert16.PackageProofs.TerminalWindowLimits
