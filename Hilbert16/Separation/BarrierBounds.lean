import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.ProxyPhaseStrip
import Hilbert16.Separation.SourceEscape
import Hilbert16.Separation.TargetComparisons
/-!
Upper bounds for the positive proxy barrier `x = Re L_p`. Inside the phase
strip the inward fractional-power term has real part at least
`|log Z_p|^{-K} Re Z_p`, so `x` is at most the positive part of `Re Z_p`
up to the absolute later-rate errors. Source: §3, lines 556–573, 640–700.
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

/-- `|arcsin y| ≤ (π/2)|y|` on `[-1, 1]`. -/
theorem abs_arcsin_le {y : ℝ} (hy : |y| ≤ 1) : |Real.arcsin y| ≤ Real.pi / 2 * |y| := by
  have hπ := Real.pi_pos
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.arcsin t ≤ Real.pi / 2 * t := by
    intro t ht0 ht1
    have ha0 := Real.arcsin_nonneg.mpr ht0
    have ha1 := Real.arcsin_le_pi_div_two t
    have hsin := Real.sin_arcsin (by linarith) ht1
    have h := Real.mul_le_sin ha0 ha1
    rw [hsin] at h
    have : Real.arcsin t = Real.pi / 2 * (2 / Real.pi * Real.arcsin t) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0, abs_of_nonneg (Real.arcsin_nonneg.mpr hy0)]
    exact key y hy0 (by rw [abs_of_nonneg hy0] at hy; exact hy)
  · rw [abs_of_neg hy0, abs_of_nonpos (Real.arcsin_nonpos.mpr hy0.le), ← Real.arcsin_neg]
    exact key (-y) (by linarith) (by rw [abs_of_neg hy0] at hy; exact hy)

/-- Inside the phase strip, rotating by a bounded multiple of the argument
does not decrease the cosine. -/
theorem cos_le_cos_sub_mul_arg {w : ℂ} {K : ℝ} (hK0 : 0 ≤ K)
    (hw : K * Real.pi / 4 ≤ ‖w‖) (hre : 0 ≤ w.re) (him : |w.im| ≤ Real.pi) :
    Real.cos w.im ≤ Real.cos (w.im - K * Complex.arg w) := by
  have hπ := Real.pi_pos
  by_cases hw0 : w = 0
  · simp [hw0]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [Complex.arg_of_re_nonneg hre]
  set θ := w.im with hθ
  set y := θ / ‖w‖ with hy
  have hy1 : |y| ≤ 1 := by
    rw [hy, abs_div, abs_norm, div_le_one hn]; exact Complex.abs_im_le_norm w
  have harc := abs_arcsin_le hy1
  have hKα : |K * Real.arcsin y| ≤ 2 * |θ| := by
    rw [abs_mul, abs_of_nonneg hK0]
    have h1 := mul_le_mul_of_nonneg_left harc hK0
    have h2 : K * (Real.pi / 2 * |y|) = K * Real.pi / 2 / ‖w‖ * |θ| := by
      rw [hy, abs_div, abs_norm]; field_simp
    have h3 : K * Real.pi / 2 / ‖w‖ ≤ 2 := by
      rw [div_le_iff₀ hn]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg θ)
    linarith
  have hsame : |θ - K * Real.arcsin y| ≤ |θ| := by
    rcases le_or_gt 0 θ with hθ0 | hθ0
    · have hy0 : 0 ≤ y := div_nonneg hθ0 hn.le
      have hα0 : 0 ≤ K * Real.arcsin y := mul_nonneg hK0 (Real.arcsin_nonneg.mpr hy0)
      rw [abs_of_nonneg hα0, abs_of_nonneg hθ0] at hKα
      rw [abs_of_nonneg hθ0, abs_le]
      constructor <;> linarith
    · have hy0 : y ≤ 0 := div_nonpos_of_nonpos_of_nonneg hθ0.le hn.le
      have hα0 : K * Real.arcsin y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK0 (Real.arcsin_nonpos.mpr hy0)
      rw [abs_of_nonpos hα0, abs_of_neg hθ0] at hKα
      rw [abs_of_neg hθ0, abs_le]
      constructor <;> linarith
  rw [← Real.cos_abs θ, ← Real.cos_abs (θ - K * Real.arcsin y)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) him hsame

/-- The inward fractional-power term has real part at least the scaled real
part of the scale itself. -/
theorem re_exp_div_exp_mul_log_ge {w : ℂ} {K : ℝ} (hK0 : 0 ≤ K)
    (hw : K * Real.pi / 4 ≤ ‖w‖) (hre : 0 ≤ w.re) (him : |w.im| ≤ Real.pi) :
    Real.exp (-(K * Real.log ‖w‖)) * (Complex.exp w).re ≤
      (Complex.exp w / Complex.exp ((K : ℂ) * Complex.log w)).re := by
  rw [← Complex.exp_sub, Complex.exp_re, Complex.exp_re, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.log_re, Complex.log_im]
  have hcos := cos_le_cos_sub_mul_arg hK0 hw hre him
  have hpos : 0 < Real.exp w.re * Real.exp (-(K * Real.log ‖w‖)) := by positivity
  calc Real.exp (-(K * Real.log ‖w‖)) * (Real.exp w.re * Real.cos w.im) =
      Real.exp w.re * Real.exp (-(K * Real.log ‖w‖)) * Real.cos w.im := by ring
    _ ≤ Real.exp w.re * Real.exp (-(K * Real.log ‖w‖)) *
        Real.cos (w.im - K * Complex.arg w) := mul_le_mul_of_nonneg_left hcos hpos.le
    _ = Real.exp (w.re - K * Real.log ‖w‖) * Real.cos (w.im - K * Complex.arg w) := by
        rw [show w.re - K * Real.log ‖w‖ = w.re + -(K * Real.log ‖w‖) by ring, Real.exp_add]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every retained proxy scale has real part at least minus its absolute
error: the actual pieces and their real interpolations have positive real
parts. -/
theorem proxy_scale_re_ge_neg_error (B : CoupledProxyFamily G) {i : ι} {l : Fin m}
    (hpl : p ≤ l) {z : ℂ} (hz : z ∈ B.domain i) :
    -B.error.value z.re ≤ (B.scale i l z).re := by
  have hcont : ContinuousOn (fun w => (B.scale i l w).re) (B.domain i) :=
    Complex.continuous_re.comp_continuousOn
      ((B.scale_holomorphic i l hpl).continuousOn.mono subset_closure)
  apply le_of_named_proxy_pieces B hcont hz
  intro w sign hw hreal hnamed
  have hwo := (B.narrowing i).coupled_subset sign hw
  have happrox := B.scale_approximation i l w hpl ⟨sign, hw⟩
  rw [B.rate_on i sign l hpl hw] at happrox
  have hpos : 0 < ((G.packet i sign).rate l w).re := by
    rcases hnamed with ⟨j, hjp, hpiece⟩ | ⟨j, hjp, hcollar⟩
    · rw [(G.packet i sign).rate_piece j hjp l w hpl hpiece hwo]
      exact scale_re_pos_on_band _ (hjp.trans hpl) hpiece.1
    · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hjp; omega
      let next : Fin m := ⟨j.val + 1, hjnext⟩
      have hnext : 0 < next.val := by dsimp only [next]; omega
      have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
        apply Fin.ext
        dsimp only [next]
        omega
      have hnextBand : w ∈ ((A.test i).geometry.room sign next).domain := by
        apply (A.test i).geometry.entering_overlap sign next hnext
        simpa only [hprev] using hcollar
      have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hjp
      have ha := scale_re_pos_on_band (A.test i).geometry (sign := sign) (hjp.le.trans hpl) hcollar.1
      have hb := scale_re_pos_on_band (A.test i).geometry (sign := sign) (hnextp.trans hpl) hnextBand
      obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hjp).real_range w hcollar
      rw [(G.packet i sign).rate_interpolation j hjp l w hpl hcollar hwo, ← heq]
      exact lt_of_lt_of_le (lt_min ha hb)
        (interpolation_re_ge _ _ hθ (min_le_left _ _) (min_le_right _ _))
  have hre : |(B.scale i l w - (G.packet i sign).rate l w).re| ≤ B.error.value w.re :=
    (Complex.abs_re_le_norm _).trans happrox
  rw [Complex.sub_re] at hre
  rw [← hreal]
  linarith [(abs_le.mp hre).1]

/-- The positive proxy barrier is at most the positive part of the outer
proxy scale, up to the absolute later-rate errors. -/
theorem proxy_barrier_le_pos_part (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ B.domain i) (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (herrB : B.error.value z.re ≤ 1) (hfp : 6 ≤ (A.test i).path.referenceLog p z.re) :
    B.x i z ≤ max (B.scale i p z).re 0 + |B.sideWeight| * (m : ℝ) * B.error.value z.re := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  set w := B.logarithm i p z with hwdef
  have hSp : B.scale i p z = Complex.exp w := (B.lifted_identity i p z le_rfl hz).symm
  have hwre : 4 ≤ w.re := by
    have := proxy_logarithm_re_lower B le_rfl hz
    linarith
  have hwnorm : 4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  set K := (B.narrowing i).geometry.sidePower with hK
  have hK2 := (B.narrowing i).geometry.sidePower_lower
  have hK4 := (B.narrowing i).geometry.sidePower_upper
  have hKw : K * Real.pi / 4 ≤ ‖w‖ := by nlinarith
  have him : |w.im| ≤ Real.pi := by
    have h := abs_proxy_logarithm_im_le B le_rfl hz herr
    have : Real.pi / 2 + 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    linarith
  have hthird := re_exp_div_exp_mul_log_ge (by linarith) hKw (by linarith) him
  rw [← hSp] at hthird
  set t := Real.exp (-(K * Real.log ‖w‖)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := by
    rw [ht, Real.exp_le_one_iff]
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ ‖w‖)
    nlinarith
  set W := (B.narrowing i).geometry.sideWeight with hWdef
  have hW0 : 0 ≤ W := (B.narrowing i).geometry.sideWeight_positive.le
  have hWW : W ≤ |B.sideWeight| := (B.side_weight_bound i).trans (le_abs_self _)
  set S := Finset.univ.filter (p < ·) with hSdef
  have hxeq : B.x i z = (B.scale i p z).re - W * ∑ l ∈ S, (B.scale i l z).re -
      (B.scale i p z / Complex.exp ((K : ℂ) * Complex.log w)).re := by
    change (B.scale i p z - (W : ℂ) * ∑ l ∈ S, B.scale i l z -
      B.scale i p z / Complex.exp ((K : ℂ) * Complex.log w)).re = _
    rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  have hsum : -(∑ l ∈ S, (B.scale i l z).re) ≤ (S.card : ℝ) * B.error.value z.re := by
    have := Finset.card_nsmul_le_sum S (fun l => (B.scale i l z).re) (-B.error.value z.re)
      (fun l hl => proxy_scale_re_ge_neg_error B (Finset.mem_filter.mp hl).2.le hz)
    rw [nsmul_eq_mul] at this; linarith
  have hcard : (S.card : ℝ) ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have heB0 := B.error.nonnegative z.re
  have hlater : -(W * ∑ l ∈ S, (B.scale i l z).re) ≤ |B.sideWeight| * (m : ℝ) * B.error.value z.re := by
    have h1 : -(W * ∑ l ∈ S, (B.scale i l z).re) ≤ W * ((S.card : ℝ) * B.error.value z.re) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hsum hW0
    have h2 : W * ((S.card : ℝ) * B.error.value z.re) ≤
        |B.sideWeight| * ((m : ℝ) * B.error.value z.re) :=
      mul_le_mul hWW (mul_le_mul_of_nonneg_right hcard heB0)
        (mul_nonneg (Nat.cast_nonneg _) heB0) (abs_nonneg _)
    linarith
  have hlead : (B.scale i p z).re - t * (B.scale i p z).re ≤ max (B.scale i p z).re 0 := by
    rcases le_or_gt 0 (B.scale i p z).re with h0 | h0
    · have := mul_nonneg ht0.le h0
      linarith [le_max_left (B.scale i p z).re 0]
    · have : (B.scale i p z).re * (1 - t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0.le (by linarith)
      linarith [le_max_right (B.scale i p z).re 0]
  rw [hxeq]
  linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.re_exp_div_exp_mul_log_ge
#print axioms Hilbert16.Separation.proxy_barrier_le_pos_part
