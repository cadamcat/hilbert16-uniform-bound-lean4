import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.CapBound
import Hilbert16.FlagPaths.EntireCap
import Hilbert16.FlagPaths.EntireCapDefs
import Hilbert16.FlagPaths.Pending.CapSector
import Hilbert16.FlagPaths.Pending.CapThreshold
import Hilbert16.FlagPaths.Pending.CapVerticalConversion
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.Rules
import Hilbert16.FlagPaths.TowerCompare
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxCapAux
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxDependent
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxFree
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxGood
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxSetup
import Hilbert16.OneRateLayers.PathSupply.OnPath.CxValues
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealCapped
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealDependent
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealFree
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealGood
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealPaths
import Hilbert16.OneRateLayers.PathSupply.OnPath.Tail
/-!
# Vertical control at capped free nodes

On the band segments the entire cap `Y (1 - e^(-X/Y))` has controlled jets:
when `|X|` is small against `|Y|` it is `X φ(X/Y)` with `φ` entire; otherwise
the cap value is comparable to the cap, the child's rate is negligible against
the node's rate, and the ratio `X/Y` stays in a sector around the positive
axis, where `e^(-X/Y)` is bounded. Source: 02-flags.tex:521–533.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply.OnPath

open Hilbert16.FlagPaths

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- The pointwise comparison in the comparable regime. -/
theorem cap_im_small {x y η g fi Λi Λc fc W w C : ℝ} {P : ℕ} (_hx : 0 < x) (hy : 0 < y)
    (hηlow : y * Real.exp (-(1 / 2)) ≤ η) (hηup : η ≤ y * Real.exp (1 / 2))
    (hc1 : x / 2 < η) (hc2 : η < 2 * x) (hg : min x y / 2 ≤ g) (hfi : g ≤ fi)
    (hΛi : fi / 2 ≤ Λi) (hw : |w| ≤ W / Λi) (hW : 0 < W) (hΛc : Λc ≤ C * fc * plog P fc)
    (hthr : 32 * W * (C * fc * plog P fc) ≤ y) (_hΛc0 : 0 ≤ Λc) : |w| * Λc ≤ 1 / 2 := by
  have he1 : Real.exp (1 / 2) ≤ 2 := exp_half_le_two
  have he2 : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg]; rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  have hy4 : y < 4 * x := by nlinarith
  have hx4 : x < 4 * y := by nlinarith
  have hmin : y / 4 ≤ min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hΛ : y / 16 ≤ Λi := by linarith
  have hΛpos : 0 < Λi := by linarith
  have h1 : |w| * Λi ≤ W := by rwa [le_div_iff₀ hΛpos] at hw
  have h2 : |w| * (y / 16) ≤ W := le_trans (mul_le_mul_of_nonneg_left hΛ (abs_nonneg w)) h1
  set D := C * fc * plog P fc
  have h3 : |w| * Λc ≤ |w| * D := mul_le_mul_of_nonneg_left hΛc (abs_nonneg w)
  have h5 : |w| * (32 * W * D) ≤ |w| * y := mul_le_mul_of_nonneg_left hthr (abs_nonneg w)
  have h6 : |w| * y ≤ 16 * W := by linarith
  have h7 : W * (32 * (|w| * D)) ≤ W * 16 := by nlinarith
  have h8 : 32 * (|w| * D) ≤ 16 := le_of_mul_le_mul_left h7 hW
  linarith

/-- Vertical jets of a cap `(1/X + 1/Y)⁻¹` under non-cancellation. -/
theorem cap_vjets {U : Set ℝ} (hU : IsOpen U) {Xv Yv : ℝ → ℂ} {x y L : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hL : 0 ≤ L) (hXs : VSm (fun w => (Xv w)⁻¹) U) (hYs : VSm (fun w => (Yv w)⁻¹) U)
    (hX0 : ∀ w ∈ U, Xv w ≠ 0) (hY0 : ∀ w ∈ U, Yv w ≠ 0)
    (hXn : ∀ w ∈ U, ‖Xv w‖ = x)
    (hYlow : ∀ w ∈ U, y * Real.exp (-(1 / 2)) ≤ ‖Yv w‖) (hYup : ∀ w ∈ U, ‖Yv w‖ ≤ y * Real.exp (1 / 2))
    (hNC : ∀ w ∈ U, 1 / 3 * (‖Xv w‖⁻¹ + ‖Yv w‖⁻¹) ≤ ‖(Xv w)⁻¹ + (Yv w)⁻¹‖)
    (hXd : ∀ w ∈ U, ∀ t, 1 ≤ t → t ≤ S → ‖iteratedDeriv t (fun w => (Xv w)⁻¹) w‖ ≤ ‖(Xv w)⁻¹‖)
    (hYd : ∀ w ∈ U, ∀ t, 1 ≤ t → t ≤ S →
      ‖iteratedDeriv t (fun w => (Yv w)⁻¹) w‖ ≤ ‖(Yv w)⁻¹‖ * L) :
    VJ S (6 * min x y * ((S.factorial : ℝ) * 4 ^ S * (1 + (3 + 6 * min 1 (x / y) * L)) ^ S))
      (fun w => ((Xv w)⁻¹ + (Yv w)⁻¹)⁻¹) U := by
  have he1 : Real.exp (1 / 2) ≤ 2 := exp_half_le_two
  have he0 := Real.exp_pos (1 / 2)
  set H : ℝ → ℂ := fun w => (Xv w)⁻¹ + (Yv w)⁻¹
  have hHs : VSm H U := hXs.add hYs
  have hYpos : ∀ w ∈ U, 0 < ‖Yv w‖ := fun w hw => norm_pos_iff.2 (hY0 w hw)
  have hHpos : ∀ w ∈ U, 1 / 3 * (x⁻¹ + ‖Yv w‖⁻¹) ≤ ‖H w‖ := fun w hw => by
    have := hNC w hw; rwa [hXn w hw] at this
  have hHne : ∀ w ∈ U, H w ≠ 0 := by
    intro w hw h0
    have := hHpos w hw
    rw [h0, norm_zero] at this
    have : 0 < 1 / 3 * (x⁻¹ + ‖Yv w‖⁻¹) := by have := hYpos w hw; positivity
    linarith
  have hmin1 : 0 ≤ min 1 (x / y) := le_min zero_le_one (by positivity)
  have hM0 : 0 ≤ 3 + 6 * min 1 (x / y) * L := by positivity
  apply VJ.inv hU hHs hHne hM0
  · intro w hw t h1 h2
    have hYw := hYpos w hw
    rw [show H = (fun w => (Xv w)⁻¹) + (fun w => (Yv w)⁻¹) from rfl,
      iteratedDeriv_add (hXs.contDiffAt hU hw t) (hYs.contDiffAt hU hw t)]
    have hb := hHpos w hw
    have hXinv : ‖(Xv w)⁻¹‖ = x⁻¹ := by rw [norm_inv, hXn w hw]
    have hYinv : ‖(Yv w)⁻¹‖ = ‖Yv w‖⁻¹ := norm_inv _
    -- `‖1/Y‖ ≤ 6 min(1, x/y) ‖H‖`
    have hY1 : ‖Yv w‖⁻¹ ≤ 3 * ‖H w‖ := by
      have : 0 ≤ x⁻¹ := by positivity
      linarith
    have hY2 : ‖Yv w‖⁻¹ ≤ 6 * (x / y) * ‖H w‖ := by
      have hx1 : x⁻¹ ≤ 3 * ‖H w‖ := by
        have : 0 ≤ ‖Yv w‖⁻¹ := by positivity
        linarith
      have hratio : ‖Yv w‖⁻¹ ≤ 2 * (x / y) * x⁻¹ := by
        rw [show 2 * (x / y) * x⁻¹ = 2 / y by field_simp]
        rw [inv_le_comm₀ hYw (by positivity)]
        have := hYlow w hw
        have he2 : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
          rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
        rw [inv_div]
        nlinarith
      have : 0 ≤ 2 * (x / y) := by positivity
      nlinarith
    have hYm : ‖Yv w‖⁻¹ ≤ 6 * min 1 (x / y) * ‖H w‖ := by
      rcases le_total 1 (x / y) with h | h
      · rw [min_eq_left h]; nlinarith [norm_nonneg (H w)]
      · rw [min_eq_right h]; exact hY2
    calc ‖iteratedDeriv t (fun w => (Xv w)⁻¹) w + iteratedDeriv t (fun w => (Yv w)⁻¹) w‖
        ≤ ‖(Xv w)⁻¹‖ + ‖(Yv w)⁻¹‖ * L :=
          (norm_add_le _ _).trans (add_le_add (hXd w hw t h1 h2) (hYd w hw t h1 h2))
      _ ≤ 3 * ‖H w‖ + 6 * min 1 (x / y) * ‖H w‖ * L := by
          rw [hXinv, hYinv]
          have : x⁻¹ ≤ 3 * ‖H w‖ := by
            have : 0 ≤ ‖Yv w‖⁻¹ := by positivity
            linarith
          have := mul_le_mul_of_nonneg_right hYm hL
          linarith
      _ = (3 + 6 * min 1 (x / y) * L) * ‖H w‖ := by ring
  · intro w hw
    have hb := hHpos w hw
    have hYw := hYpos w hw
    have hpos : 0 < 1 / 3 * (x⁻¹ + ‖Yv w‖⁻¹) := by positivity
    have h1 : ‖H w‖⁻¹ ≤ (1 / 3 * (x⁻¹ + ‖Yv w‖⁻¹))⁻¹ := inv_anti₀ hpos hb
    refine h1.trans ?_
    rw [inv_le_comm₀ hpos (by positivity)]
    have hYup' : ‖Yv w‖ ≤ 2 * y := le_trans (hYup w hw) (by nlinarith)
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      have : (6 * x)⁻¹ ≤ 1 / 3 * x⁻¹ := by
        rw [mul_inv]; nlinarith [inv_pos.2 hx]
      have : 0 ≤ ‖Yv w‖⁻¹ := by positivity
      linarith
    · rw [min_eq_right h]
      have h2 : (2 * y)⁻¹ ≤ ‖Yv w‖⁻¹ := inv_anti₀ hYw hYup'
      have : (6 * y)⁻¹ = 1 / 3 * (2 * y)⁻¹ := by field_simp; ring
      have : 0 ≤ x⁻¹ := by positivity
      nlinarith

/-- The threshold making the child's rate negligible against the cap value. -/
theorem eventually_cap_threshold (W C : ℝ) (P : ℕ) :
    ∃ T₀ : ℝ, ∀ f, T₀ ≤ f → 32 * W * (C * f * plog P f) ≤ Real.exp (3 / 4 * f) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_poly_le_exp (32 * |W| * |C| * 2 ^ (P + 1)) (P + 1))
  refine ⟨max (4 / 3 * t₀) 1, fun f hf => ?_⟩
  have hf1 : 1 ≤ f := (le_max_right _ _).trans hf
  have ht : t₀ ≤ 3 / 4 * f := by have := le_max_left (4 / 3 * t₀) 1; linarith
  have h := ht₀ (3 / 4 * f) ht
  have h1 := mul_plog_le hf1 P
  have h2 : (1 + f) ^ (P + 1) ≤ 2 ^ (P + 1) * (1 + 3 / 4 * f) ^ (P + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hpl := plog_nonneg hf1 P
  have e1 : 32 * W * (C * f * plog P f) ≤ 32 * |W| * |C| * (f * plog P f) := by
    have : 32 * W * (C * f * plog P f) = 32 * (W * C) * (f * plog P f) := by ring
    rw [this]
    have : W * C ≤ |W| * |C| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ f) hpl]
  have e2 : 32 * |W| * |C| * (f * plog P f) ≤ 32 * |W| * |C| * (2 ^ (P + 1) * (1 + 3 / 4 * f) ^ (P + 1)) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  linarith

theorem cgood_capped (hall : ∀ i, Good V S i) (hJ : 1 ≤ J) (hS2 : 2 ≤ S) {l next : Fin k}
    (hnext : (F.freeNode next).val = (F.freeNode l).val + 1) {d : Fin m} {c : Fin k}
    (hcap : CapOwner A (F.freeNode l) d c) (hn : CGood V S (F.freeNode next))
    (hcc : CGood V S (F.freeNode c)) : CGood V S (F.freeNode l) := by
  have h : (F.freeNode l).val + 1 < m := by have := (F.freeNode next).isLt; omega
  have hsn : succNode (F.freeNode l) h = F.freeNode next := Fin.ext (by simp [succNode, hnext])
  set i := F.freeNode l with hi_def
  set n := F.freeNode next with hn_def
  set ch := F.freeNode c with hch_def
  have hlt : i < n := by rw [← hsn]; exact succNode_lt _ h
  have hnch : n ≤ ch := by
    have := hcap.2.2.1
    rw [← hsn]; exact succNode_le_of_lt h this
  have hich : i < ch := lt_of_lt_of_le hlt hnch
  have hrule : ∀ q, CappedRule A (X.subsequence q) (X.path q) B (X.tuning q) l next c :=
    fun q => rule_capped (X.rules q l) hnext hcap
  set gap : ℕ → ℝ := fun q => gapAt A (X.subsequence q) i n with hgap
  set τ : ℕ → ℝ := fun q => X.tuning q l with hτ_def
  set x0 : ℕ → ℝ := fun q => capInput (gap q) (τ q * A.scale (X.subsequence q) ch) with hx0
  have hτpos : ∀ q, 0 < τ q := fun q => (hrule q).tuning_pos
  have hx0pos : ∀ q, 0 < x0 q := fun q => (hrule q).input_pos
  have hx0ge : ∀ q, gap q ≤ x0 q := fun q => capInput_ge (hrule q).gap_pos (hrule q).gap_lt
  have hf : ∀ q u, startOf V q < u → pathLog V q i u = pathLog V q n u +
      capFun (x0 q) (anchorOf V q) (τ q) (pathLog V q ch) u :=
    fun q u hu => pathLog_capped V hnext hcap hu
  have hfloor : Tail (startOf V) (fun q u => Real.exp (-(pathLog V q ch u) / 4) ≤ τ q) := by
    refine (pathLog_ge_start (hall ch)).mono fun q u hu hmono => ?_
    have h1 := (hrule q).tuning_floor
    have h2 : (X.path q).scale ch ((X.path q).anchor - B) =
        Real.exp (pathLog V q ch (startOf V q)) := by
      unfold FreePath.scale
      rw [show (X.path q).anchor - B = startOf V q by rw [startOf, V.same_anchor q],
        X_referenceLog_free q c le_rfl]
    rw [h2, rpow_exp_neg_quarter] at h1
    exact le_trans (Real.exp_le_exp.2 (by linarith)) h1
  have hy34 : Tail (startOf V) (fun q u =>
      Real.exp (3 / 4 * pathLog V q ch u) ≤ τ q * Real.exp (pathLog V q ch u)) := by
    refine hfloor.mono fun q u _ hfl => ?_
    have : Real.exp (3 / 4 * pathLog V q ch u) =
        Real.exp (-(pathLog V q ch u) / 4) * Real.exp (pathLog V q ch u) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right hfl (Real.exp_pos _).le
  -- notation
  set Xv : ℕ → ℝ → ℝ → ℂ := fun q u => vexp (x0 q) (u - anchorOf V q) with hXv
  set Yv : ℕ → Bool → Fin m → ℝ → ℝ → ℂ :=
    fun q sign j u w => (τ q : ℂ) * Complex.exp (vfun V q sign j ch u w) with hYv
  have hW : 0 < V.width := by have := V.width_large; linarith
  obtain ⟨Cr, Pr, hCr, hjr⟩ := (hall ch).jets
  obtain ⟨T₀, hT₀⟩ := eventually_cap_threshold_sector V.width Cr Pr
  -- the pointwise data
  have hrates0 : ∀ j : Fin m, Tail (startOf V) (fun q u => j ≤ i →
      deriv (pathLog V q i) u ≤ deriv (pathLog V q j) u) := by
    intro j
    by_cases hj : j ≤ i
    · exact (rate_le_of_le hj (hall j)).mono fun _ _ _ h _ => h
    · exact Tail.of_forall fun _ _ _ h => absurd h hj
  have hdata : Tail (startOf V) (fun q u =>
      2 ≤ expGap (x0 q) (anchorOf V q) u ∧ max T₀ 2 ≤ pathLog V q ch u ∧
      Real.exp (3 / 4 * pathLog V q ch u) ≤ τ q * Real.exp (pathLog V q ch u) ∧
      (∀ sign j, j ≤ ch → ∀ w ∈ segOf V q j u,
        |(vfun V q sign j ch u w).re - pathLog V q ch u| ≤ 1 / 4 ∧
        |(vfun V q sign j ch u w).im - w * deriv (pathLog V q ch) u| ≤ 1 / 4 ∧
        ‖deriv (vfun V q sign j ch u) w - Complex.I * deriv (pathLog V q ch) u‖ ≤
          1 / 4 * deriv (pathLog V q ch) u) ∧
      (∀ j, j ≤ i → ∀ w ∈ segOf V q j u, |w| ≤ 1) ∧
      (∀ j : Fin m, j ≤ i → deriv (pathLog V q i) u ≤ deriv (pathLog V q j) u) ∧
      0 < deriv (pathLog V q i) u ∧
      pathLog V q i u / 2 ≤ deriv (pathLog V q i) u ∧ 0 ≤ pathLog V q n u ∧
      0 ≤ deriv (pathLog V q ch) u ∧
      JetsAt S Cr Pr (pathLog V q ch) u) := by
    have hbig : Tail (startOf V) (fun q u => max T₀ 2 ≤ pathLog V q ch u) :=
      ((hall ch).exp_le.and (Tail.start_ge (tendsto_startOf V) (max T₀ 2))).mono
        fun q u _ ⟨h1, h2⟩ => by have := Real.add_one_le_exp u; linarith
    refine (((((((((((expGap_large hx0pos 2).and hbig).and hy34).and
      (cgood_close hall hJ hS2 hcc (by norm_num : (0:ℝ) < 1 / 4))).and (seg_small hall i)).and
      (Tail.all hrates0)).and (rate_pos (hall i))).and (hall i).growth).and
      (pathLog_nonneg (hall n))).and (rate_pos (hall ch))).and hjr).mono
      fun q u _ ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩ =>
        ⟨a1, a2, a3, a4, a5, fun j hj => a6 j hj, a7, a8, a9, a10.le, a11⟩
  -- the sector condition and the size of the cap value
  have hSec : Tail (startOf V) (fun q u => ∀ sign j, j ≤ i → ∀ w ∈ segOf V q j u,
      (‖Yv q sign j u w‖ ≤ 2 * ‖Xv q u w‖ →
        ‖Xv q u w / Yv q sign j u w‖ / 2 ≤ (Xv q u w / Yv q sign j u w).re) ∧
      τ q * Real.exp (pathLog V q ch u) * Real.exp (-(1 / 2)) ≤ ‖Yv q sign j u w‖ ∧
      ‖Yv q sign j u w‖ ≤ τ q * Real.exp (pathLog V q ch u) * Real.exp (1 / 2)) := by
    refine hdata.mono fun q u hu ⟨hx2, hfc, hyc, hcl, hsm, hrt, hipos, higr, hn0, hc0, hjc⟩
      sign j hj w hw => ?_
    obtain ⟨cre, cim, _⟩ := hcl sign j (hj.trans hich.le) w hw
    set x := expGap (x0 q) (anchorOf V q) u
    set y := τ q * Real.exp (pathLog V q ch u)
    have hxpos : 0 < x := expGap_pos (hx0pos q) _ u
    have hypos : 0 < y := mul_pos (hτpos q) (Real.exp_pos _)
    have hXn : ‖Xv q u w‖ = x := by
      simp only [hXv]; rw [norm_vexp, abs_of_pos (hx0pos q)]; simp [x, expGap]
    have hYn : ‖Yv q sign j u w‖ = τ q * Real.exp ((vfun V q sign j ch u w).re) := by
      simp only [hYv]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hτpos q), Complex.norm_exp]
    have hYlow : y * Real.exp (-(1 / 2)) ≤ ‖Yv q sign j u w‖ := by
      rw [hYn, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        have := neg_abs_le ((vfun V q sign j ch u w).re - pathLog V q ch u); linarith))
        (hτpos q).le
    have hYup : ‖Yv q sign j u w‖ ≤ y * Real.exp (1 / 2) := by
      rw [hYn, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        have := le_abs_self ((vfun V q sign j ch u w).re - pathLog V q ch u); linarith))
        (hτpos q).le
    refine ⟨fun hs2 => ?_, hYlow, hYup⟩
    rw [hXn] at hs2
    have hwle : |w| ≤ V.width / deriv (pathLog V q i) u := abs_le_of_seg hw (hrt j hj) hipos
    have hglow := capFun_lower (a := anchorOf V q) (f := pathLog V q ch) (hx0pos q) (hτpos q) u
    have hfi : capFun (x0 q) (anchorOf V q) (τ q) (pathLog V q ch) u ≤ pathLog V q i u := by
      rw [hf q u hu]; linarith
    have hfc1 : 1 ≤ pathLog V q ch u := le_trans (by norm_num) (le_trans (le_max_right _ _) hfc)
    have hΛc : deriv (pathLog V q ch) u ≤ Cr * pathLog V q ch u * plog Pr (pathLog V q ch u) := by
      have := hjc 1 le_rfl (by omega)
      rw [iteratedDeriv_one] at this
      exact (le_abs_self _).trans this
    have hthr : 64 * V.width * (1 + Cr * pathLog V q ch u * plog Pr (pathLog V q ch u)) ≤ y :=
      (hT₀ _ ((le_max_left _ _).trans hfc)).trans hyc
    have harg := cap_sector_bound hypos hYlow hs2 hglow hfi higr hwle hW hΛc hthr hc0 cim
    have hτc : (τ q : ℂ) ≠ 0 := by exact_mod_cast (hτpos q).ne'
    have hζ : Xv q u w / Yv q sign j u w = ((x0 q / τ q : ℝ) : ℂ) *
        Complex.exp ((((u - anchorOf V q : ℝ) : ℂ) + Complex.I * w) - vfun V q sign j ch u w) := by
      simp only [hXv, hYv, vexp]
      rw [Complex.exp_sub]
      push_cast
      field_simp
    rw [hζ]
    apply re_ge_of_im _ (div_pos (hx0pos q) (hτpos q))
    simpa using harg
  -- the vertical identity
  have hsegOf : ∀ {q : ℕ} {j : Fin m} {z : ℂ}, z ∈ rangeOf V q j → z.im ∈ segOf V q j z.re :=
    fun hz => abs_lt.1 hz.2
  have hreOf : ∀ {q : ℕ} {j : Fin m} {z : ℂ}, z ∈ rangeOf V q j → startOf V q < z.re := fun hz => hz.1
  have hNCr := hSec.and (ratePos hall)
  have hid : Tail (startOf V) (fun q u => ∀ sign j, j ≤ i → ∀ w ∈ segOf V q j u,
      vfun V q sign j i u w = vfun V q sign j n u w +
        Yv q sign j u w * (1 - Complex.exp (-(Xv q u w / Yv q sign j u w)))) := by
    intro q
    obtain ⟨M, hM⟩ := hNCr q
    refine ⟨M, fun u hu hMu sign j hj w hw => ?_⟩
    obtain ⟨s₀, hs₀, hs₀u, hpos₀⟩ := (hM u hu hMu).2
    set s' := max s₀ M with hs'_def
    have hs' : startOf V q ≤ s' := hs₀.trans (le_max_left _ _)
    have hsu : s' < u := max_lt hs₀u hMu
    have hpos : ∀ j : Fin m, ∀ u, s' < u → 0 < (V.path q).rate j u :=
      fun j u' hu' => hpos₀ j u' ((le_max_left _ _).trans_lt hu')
    set xz : ℂ → ℂ := fun z => (x0 q : ℂ) * Complex.exp (z - (anchorOf V q : ℂ))
    set yz : ℂ → ℂ := fun z => (τ q : ℂ) * Complex.exp ((V.path q).freeLog z c)
    have hxz : ∀ {u' w' : ℝ}, xz ((u' : ℂ) + Complex.I * w') = Xv q u' w' := by
      intro u' w'; simp only [xz, hXv, vexp]; congr 2; push_cast; ring
    have hyz : ∀ {u' w' : ℝ}, w' ∈ segOf V q j u' → startOf V q < u' →
        yz ((u' : ℂ) + Complex.I * w') = Yv q sign j u' w' := by
      intro u' w' hw' hu'
      simp only [yz, hYv, vfun]
      rw [logarithm_free (mem_rangeOf hu' hw')]
    have hyz0 : ∀ z, yz z ≠ 0 := fun z =>
      mul_ne_zero (by exact_mod_cast (hτpos q).ne') (Complex.exp_ne_zero _)
    have hE : AnalyticOnNhd ℂ (fun z => (V.path q).freeLog z next +
        yz z * (1 - Complex.exp (-(xz z / yz z)))) (rangeOf V q j ∩ {z | s' < z.re}) := by
      intro z hz
      have hxa : AnalyticAt ℂ xz z :=
        analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_id.sub analyticAt_const))
      have hya : AnalyticAt ℂ yz z :=
        analyticAt_const.mul (analyticAt_cexp.comp (freeLog_analyticAt c hz.1))
      exact (freeLog_analyticAt next hz.1).add (hya.mul (analyticAt_const.sub
        (analyticAt_cexp.comp ((hxa.div hya (hyz0 z)).neg))))
    have hX : ∀ z ∈ (X.path q).domain, (V.path q).freeLog z l =
        (V.path q).freeLog z next + yz z * (1 - Complex.exp (-(xz z / yz z))) := by
      intro z hz
      have := (hrule q).formula z hz
      rw [freeLog_X] at this
      rw [this]
      simp only [xz, yz, anchorOf_eq]
      rfl
    have hz := mem_rangeOf hu hw
    have heq := freeLog_eqOn_range hs' (hpos j) hE hX _ hz (by rw [point_re]; exact hsu)
    rw [vfun, logarithm_free hz, heq, vfun, logarithm_free hz, hxz, hyz hw hu]
  -- jets of the cap along band segments
  obtain ⟨Kc, Pc, hKc, hjc⟩ := hcc.vjets
  set N := (Pc + 1) * S
  set K₁ := capConst S Kc Pc
  have hK₁ : 0 ≤ K₁ := capConst_nonneg S hKc Pc
  set Kcap : ℝ := 4 * capCoreConst S * (1 + 2 * K₁) ^ S
  have hKcap : 0 ≤ Kcap := by have := capCoreConst_nonneg S; positivity
  set gq : ℕ → ℝ → ℝ := fun q u => capFun (x0 q) (anchorOf V q) (τ q) (pathLog V q ch) u
  have hcapj : Tail (startOf V) (fun q u => ∀ sign j, j ≤ i →
      VJ S (Kcap * gq q u * plog (N * S) (gq q u))
        (fun w => Yv q sign j u w * (1 - Complex.exp (-(Xv q u w / Yv q sign j u w))))
        (segOf V q j u)) := by
    refine ((hdata.and hSec).and hjc).mono fun q u hu ⟨⟨hd, hsec⟩, hjv⟩ sign j hj => ?_
    obtain ⟨hx2, hfc, hyc, _, _, _, _, _, _, _, _⟩ := hd
    set x := expGap (x0 q) (anchorOf V q) u
    set y := τ q * Real.exp (pathLog V q ch u)
    set fc := pathLog V q ch u
    have hfc2 : 2 ≤ fc := le_trans (le_max_right _ _) hfc
    have hxpos : 0 < x := by linarith
    have hypos : 0 < y := mul_pos (hτpos q) (Real.exp_pos _)
    have hy2 : 2 ≤ y := by
      refine le_trans ?_ hyc
      have := Real.add_one_le_exp (3 / 4 * fc)
      linarith
    have hlogy : 3 / 4 * fc ≤ Real.log y := by
      rw [← Real.log_exp (3 / 4 * fc)]; exact Real.log_le_log (Real.exp_pos _) hyc
    set M := Kc * fc * plog Pc fc
    have hM0 : 0 ≤ M := by have := plog_nonneg (show (1:ℝ) ≤ fc by linarith) Pc; positivity
    have hU := isOpen_segOf (V := V) q j u
    have hjch := hjv sign j (hj.trans hich.le)
    have hglow := capFun_lower (a := anchorOf V q) (f := pathLog V q ch) (hx0pos q) (hτpos q) u
    have hmin2 : 2 ≤ min x y := le_min hx2 hy2
    have hg1 : 1 ≤ gq q u := by simp only [gq]; linarith
    have hgxy : min x y ≤ 2 * gq q u := by simp only [gq]; linarith
    have hcm := cap_min_bound (S := S) (P := Pc) (C := Kc) (by linarith : (1:ℝ) ≤ x) hy2
      (by linarith : (1:ℝ) ≤ fc) hKc hlogy hg1 hgxy
    have hpl := one_le_plog hg1 N
    intro w hw r hr1 hrS
    have hXn : ‖Xv q u w‖ = x := by
      simp only [hXv]; rw [norm_vexp, abs_of_pos (hx0pos q)]; simp [x, expGap]
    have hcore := entireCap_jets hU (c := (τ q : ℂ)) (by exact_mod_cast (hτpos q).ne')
      (vexp_smooth (x0 q) (u - anchorOf V q) _) (vfun_smooth sign ch hu) hw hM0
      (fun t _ => by
        rw [iteratedDeriv_vexp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul])
      (fun t ht1 htS => hjch w hw t ht1 htS) (fun h => (hsec sign j hj w hw).1 h) r hr1 hrS
    rw [hXn] at hcore
    have hconv := cap_vertical_conversion (η := ‖Yv q sign j u w‖) (g := gq q u)
      (K := capCoreConst S) (Λ := capLambda S M) (p := plog N (gq q u)) hxpos hypos
      (hsec sign j hj w hw).2.1 (hsec sign j hj w hw).2.2 (capCoreConst_nonneg S)
      ((zero_le_one).trans (capLambda_one_le S hM0)) hK₁ hgxy hpl
      (by simpa [capLambda] using hcm) hrS
    refine hcore.trans (hconv.trans (le_of_eq ?_))
    simp only [Kcap]
    rw [plog_mul N S]
  have hcs : ∀ q u sign j, startOf V q < u →
      VSm (fun w => Yv q sign j u w * (1 - Complex.exp (-(Xv q u w / Yv q sign j u w))))
        (segOf V q j u) := by
    intro q u sign j hu
    have hY : VSm (fun w => Yv q sign j u w) (segOf V q j u) :=
      (vfun_smooth sign ch hu).cexp.const_mul (τ q : ℂ)
    have hYi : VSm (fun w => (Yv q sign j u w)⁻¹) (segOf V q j u) :=
      hY.inv (fun w _ => mul_ne_zero (by exact_mod_cast (hτpos q).ne') (Complex.exp_ne_zero _))
    have hR : VSm (fun w => Xv q u w / Yv q sign j u w) (segOf V q j u) := by
      have := (vexp_smooth (x0 q) (u - anchorOf V q) (segOf V q j u)).mul hYi
      simpa [div_eq_mul_inv] using this
    exact hY.mul ((VSm.const 1).sub (VSm.cexp (fun n => (hR n).neg)))
  have hg1 : Tail (startOf V) (fun q u => 1 ≤ gq q u) := by
    refine hdata.mono fun q u _ hd => ?_
    obtain ⟨hx2, hfc, hyc, _⟩ := hd
    have hy2 : 2 ≤ τ q * Real.exp (pathLog V q ch u) := by
      refine le_trans ?_ hyc
      have := Real.add_one_le_exp (3 / 4 * pathLog V q ch u)
      have := le_trans (le_max_right T₀ 2) hfc
      linarith
    have hglow := capFun_lower (a := anchorOf V q) (f := pathLog V q ch) (hx0pos q) (hτpos q) u
    have : 2 ≤ min (expGap (x0 q) (anchorOf V q) u) (τ q * Real.exp (pathLog V q ch u)) :=
      le_min hx2 hy2
    simp only [gq]; linarith
  obtain ⟨Kn, Pn, hKn, hjn⟩ := hn.vjets
  have hgf : ∀ q u, startOf V q < u → gapFun V q i n u = gq q u := by
    intro q u hu; simp only [gapFun, gq]; rw [hf q u hu]; ring
  refine ⟨⟨Kn + Kcap, max Pn (N * S), by positivity, (((hjn.and hcapj).and hid).and
      (((hall n).exp_le.and (Tail.start_ge (tendsto_startOf V) 0)).and hg1)).mono
      fun q u hu ⟨⟨⟨hv, hc⟩, hi⟩, ⟨he, hu0⟩, hgq⟩ sign j hj => ?_⟩, ?_⟩
  · have hsum := (hv sign j (hj.trans hlt.le)).add (isOpen_segOf (V := V) q j u) (hc sign j hj)
      (vfun_smooth sign n hu) (hcs q u sign j hu)
    refine (hsum.congr (isOpen_segOf (V := V) q j u) (fun w hw => hi sign j hj w hw)).mono ?_
    have hn1 : 1 ≤ pathLog V q n u := (Real.one_le_exp hu0.le).trans he
    have hfi : pathLog V q i u = pathLog V q n u + gq q u := hf q u hu
    rw [hfi]
    have hs1 : 1 ≤ pathLog V q n u + gq q u := by linarith
    have e1 := plog_mono hn1 (show pathLog V q n u ≤ pathLog V q n u + gq q u by linarith) Pn
    have e2 := plog_mono hgq (show gq q u ≤ pathLog V q n u + gq q u by linarith) (N * S)
    have e3 := plog_mono_pow hs1 (le_max_left Pn (N * S))
    have e4 := plog_mono_pow hs1 (le_max_right Pn (N * S))
    have := plog_nonneg hn1 Pn
    have := plog_nonneg hgq (N * S)
    nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (show pathLog V q n u ≤
        pathLog V q n u + gq q u by linarith) hKn) (e1.trans e3) (by positivity) (by positivity),
      mul_le_mul (mul_le_mul_of_nonneg_left (show gq q u ≤
        pathLog V q n u + gq q u by linarith) hKcap) (e2.trans e4) (by positivity) (by positivity)]
  · have hadj : ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j,
        j ≤ i → VJ S (K * gapFun V q i (succNode i h) u * plog P (gapFun V q i (succNode i h) u))
          (vgap V q sign j i (succNode i h) u) (segOf V q j u)) := by
      refine ⟨Kcap, N * S, hKcap, (hcapj.and hid).mono fun q u hu ⟨hc, hi⟩ sign j hj => ?_⟩
      rw [hsn, hgf q u hu]
      refine (hc sign j hj).congr (isOpen_segOf (V := V) q j u) (fun w hw => ?_)
      simp only [vgap]
      rw [hi sign j hj w hw]; ring
    exact cgaps_of_adjacent h (hall i) (by rw [hsn]; exact hn) hadj (hall _)

end Hilbert16.OneRateLayers.PathSupply.OnPath
