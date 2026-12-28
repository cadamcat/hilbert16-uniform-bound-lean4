import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.TaylorPoly
/-! # A first vertical derivative from finite Taylor controls -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- A first Taylor comparison gives a common vertical derivative bound on every room.
Source: `03-separation.tex:91–105`; `04-calculus.tex:46–70`.
Use comparison at order one and the common reference-jet bound, with the
finite Taylor-polynomial derivative estimate on the unit vertical interval.
The comparison error costs one common bound and the polynomial costs `N+1`.
The explicit Taylor-order premise is required before this comparison is used. -/
theorem controlled_background_first_vertical_bound
    (T : ControlledPacketTests F b R ι) (hTaylor : 1 ≤ R.taylorOrder)
    (i : ι) (sign : Bool) (j r : Fin m) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hf : (T.test i).workingAnchor - R.backstep ≤ z.re) (him : |z.im| ≤ 1) :
    ‖realJet 1 (fun v : ℝ => (T.backgroundControl i sign j r).value
      ((z.re : ℂ) + Complex.I * (v : ℂ))) z.im‖ ≤
        (R.taylorOrder + 2 : ℝ) * T.commonBound := by
  set B := T.backgroundControl i sign j r
  have hzEq : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have hdom : (z.re : ℂ) + Complex.I * z.im ∈ B.domain := by
    rw [hzEq]
    exact T.background_domain i sign j r ⟨hz, hf⟩
  have hcmp := B.comparison 1 hTaylor z.re z.im hdom
  have hjet : ∀ h : ℕ, h ≤ R.taylorOrder → ‖realJet h B.reference z.re‖ ≤ B.constant :=
    fun h hh => B.real_jet_bound h (by omega) z.re ⟨z.im, hdom⟩
  have hPoly :=
    Hilbert16.FlagPaths.norm_realJet_realTaylor_le R.taylorOrder B.reference z.re 1 him hjet
  have hpow : |z.im| ^ (R.taylorOrder + 1 - 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) him
  have herr :
      ‖realJet 1 (fun w : ℝ => B.value ((z.re : ℂ) + Complex.I * w)) z.im -
          realJet 1 (realTaylor R.taylorOrder B.reference z.re) z.im‖ ≤
        B.constant :=
    hcmp.trans (mul_le_of_le_one_right B.constant_positive.le hpow)
  have hline : (fun v : ℝ => B.value ((z.re : ℂ) + Complex.I * (v : ℂ))) =
      fun w : ℝ => B.value ((z.re : ℂ) + Complex.I * w) := by
    funext v; rfl
  rw [hline]
  have htri :
      ‖realJet 1 (fun w : ℝ => B.value ((z.re : ℂ) + Complex.I * w)) z.im‖ ≤
        B.constant + (R.taylorOrder + 1) * B.constant := by
    calc ‖realJet 1 (fun w : ℝ => B.value ((z.re : ℂ) + Complex.I * w)) z.im‖
        = ‖(realJet 1 (fun w : ℝ => B.value ((z.re : ℂ) + Complex.I * w)) z.im -
            realJet 1 (realTaylor R.taylorOrder B.reference z.re) z.im) +
          realJet 1 (realTaylor R.taylorOrder B.reference z.re) z.im‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖realJet 1 (fun w : ℝ => B.value ((z.re : ℂ) + Complex.I * w)) z.im -
            realJet 1 (realTaylor R.taylorOrder B.reference z.re) z.im‖ +
          ‖realJet 1 (realTaylor R.taylorOrder B.reference z.re) z.im‖ :=
          norm_add_le _ _
      _ ≤ B.constant + (R.taylorOrder + 1) * B.constant := add_le_add herr hPoly
  have hsum : B.constant + (R.taylorOrder + 1) * B.constant ≤
      (R.taylorOrder + 2 : ℝ) * B.constant := by
    have hsmul : (R.taylorOrder + 1) * B.constant =
        (R.taylorOrder + 1 : ℝ) * B.constant := by simp
    rw [hsmul]
    have hcoeff : (1 : ℝ) + (R.taylorOrder + 1 : ℝ) = (R.taylorOrder + 2 : ℝ) := by
      norm_cast
      omega
    have hfactor : B.constant + (R.taylorOrder + 1 : ℝ) * B.constant =
        ((1 : ℝ) + (R.taylorOrder + 1 : ℝ)) * B.constant := by ring
    rw [hfactor, hcoeff]
  exact (htri.trans hsum).trans
    (mul_le_mul_of_nonneg_left (T.background_bound i sign j r) (by positivity))

end Hilbert16.OneRateLayers
