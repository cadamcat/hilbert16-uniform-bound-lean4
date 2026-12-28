import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.ColDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.TailDefs
/-!
# The tail constant of one tree as an exponential of the logarithmic loss
-/

noncomputable section

namespace Hilbert16.MixedLayers

/-- The modulus of `-a - c z` for real `a`, `c` and complex `z`. -/
private lemma norm_neg_sub_mul_le' (a c : ℝ) (z : ℂ) :
    ‖-(a : ℂ) - (c : ℂ) * z‖ ≤ |a| + |c| * ‖z‖ := by
  calc ‖-(a : ℂ) - (c : ℂ) * z‖ ≤ ‖-(a : ℂ)‖ + ‖(c : ℂ) * z‖ := norm_sub_le _ _
    _ = |a| + |c| * ‖z‖ := by simp [Real.norm_eq_abs]

/-- The near-pole constant is nonnegative. -/
private lemma smallPoleConst_nonneg' {f lam μ Y S : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hS : 0 ≤ S) :
    0 ≤ smallPoleConst f lam μ Y S := by
  unfold smallPoleConst
  apply mul_nonneg
  · have h1 : 0 ≤ 2 / (9 * (S + 1)) := div_nonneg (by norm_num) (by linarith)
    have h2 : 0 ≤ 1 / (lam * μ) := div_nonneg zero_le_one (mul_nonneg hlam.le hμ.le)
    linarith
  · exact (Real.exp_pos _).le

/-- The exponent rate of the tail constant is nonnegative. -/
private lemma stColExpB_nonneg' {f A₀ Cmax : ℝ} (hf : 0 < f) (hA₀ : 0 ≤ A₀) (hCmax : 0 ≤ Cmax) :
    0 ≤ stColExpB f A₀ Cmax := by
  have hS : 0 ≤ stColSmax A₀ Cmax := by unfold stColSmax; linarith
  unfold stColExpB
  have h1 : 0 ≤ 16 * (stColSmax A₀ Cmax + 1) / f := div_nonneg (by linarith) hf.le
  have h2 : 0 ≤ 4 * (8 * (A₀ + Cmax + 4)) / f := div_nonneg (by linarith) hf.le
  linarith

/-- Multiplicative bookkeeping: a product of an exponential with a reciprocal of an exponential
rearranges to a single exponential, which is monotone in the exponent. -/
private lemma exp_mul_chain {G lam X Z a b X₀ : ℝ} (hG : 0 ≤ G) (hXe : Real.exp X = 1 / lam)
    (hsum : X + Z ≤ a + b * X₀) :
    G * (1 / lam) * Real.exp Z ≤ G * Real.exp a * Real.exp (b * X₀) := by
  have h1 : G * (1 / lam) * Real.exp Z = G * Real.exp (X + Z) := by
    rw [Real.exp_add, hXe]; ring
  have h2 : G * Real.exp (X + Z) ≤ G * Real.exp (a + b * X₀) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hG
  have h3 : G * Real.exp (a + b * X₀) = G * Real.exp a * Real.exp (b * X₀) := by
    rw [Real.exp_add]; ring
  rw [h1]
  rw [← h3]
  exact h2

/-- The near-pole constant at a modulus `S ≤ stColSmax A₀ Cmax`, with the reciprocal `1 / lam`
written as `exp X`, is bounded by a constant times `exp (stColExpB · X₀)`. -/
private lemma smallPoleConst_le_stColExp {f lam μ A₀ Cmax S X X₀ : ℝ} (hf : 0 < f) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (hμ : 0 < μ) (hA₀ : 0 ≤ A₀) (hCmax : 0 ≤ Cmax) (hS : 0 ≤ S)
    (hSm : S ≤ stColSmax A₀ Cmax) (hXe : Real.exp X = 1 / lam) (hXX₀ : X ≤ X₀) :
    smallPoleConst f lam μ (8 * (A₀ + Cmax + 4)) S ≤
      (2 / 9 + 1 / μ) * Real.exp (stColExpA f μ A₀ Cmax) * Real.exp (stColExpB f A₀ Cmax * X₀) := by
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hu : 1 ≤ 1 / lam := one_le_one_div hlam hlam1
  have hSmnn : 0 ≤ stColSmax A₀ Cmax := by unfold stColSmax; linarith
  have hc1 : 0 ≤ 16 * (stColSmax A₀ Cmax + 1) / f + 1 := by
    have : 0 ≤ 16 * (stColSmax A₀ Cmax + 1) / f := div_nonneg (by linarith) hf.le
    linarith
  have hc2 : 0 ≤ 4 * (8 * (A₀ + Cmax + 4)) / f + 1 := by
    have : 0 ≤ 4 * (8 * (A₀ + Cmax + 4)) / f := div_nonneg (by linarith) hf.le
    linarith
  have hb : 0 ≤ stColExpB f A₀ Cmax := stColExpB_nonneg' hf hA₀ hCmax
  have hc1S : 16 * (S + 1) / f + 1 ≤ 16 * (stColSmax A₀ Cmax + 1) / f + 1 := by
    have : 16 * (S + 1) / f ≤ 16 * (stColSmax A₀ Cmax + 1) / f :=
      div_le_div_of_nonneg_right (by linarith) hf.le
    linarith
  -- logarithm of the first maximum: at most `1 + X`
  have hℓ1 : Real.log (max 1 (9 / (8 * lam))) ≤ 1 + X := by
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left 1 (9 / (8 * lam)))),
      Real.exp_add, hXe]
    apply max_le
    · have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith
    · have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have h3 : 9 / (8 * lam) = 9 / 8 * (1 / lam) := by ring
      rw [h3]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp 1 - 9 / 8)
        (by linarith : (0 : ℝ) ≤ 1 / lam)]
  -- logarithm of the second maximum: at most the logarithm of the `μ`-maximum plus `X`
  have hℓ2 : Real.log (max 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * lam * μ))) ≤
      Real.log (max 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * μ))) + X := by
    have hM : 0 < max 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * μ)) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    have hV : 9 * (8 * (A₀ + Cmax + 4)) / (8 * lam * μ) =
        9 * (8 * (A₀ + Cmax + 4)) / (8 * μ) * (1 / lam) := by
      ring
    rw [Real.log_le_iff_le_exp
        (lt_of_lt_of_le one_pos (le_max_left 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * lam * μ)))),
      Real.exp_add, Real.exp_log hM, hXe, hV]
    apply max_le
    · nlinarith [le_max_left 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * μ))]
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  -- the exponent of the near-pole constant
  have hE1 : (16 * (S + 1) / f + 1) * Real.log (max 1 (9 / (8 * lam))) +
      (4 * (8 * (A₀ + Cmax + 4)) / f + 1) *
        Real.log (max 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * lam * μ))) ≤
      (16 * (stColSmax A₀ Cmax + 1) / f + 1) * (1 + X) +
        (4 * (8 * (A₀ + Cmax + 4)) / f + 1) *
          (Real.log (max 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * μ))) + X) := by
    have hl1nn : 0 ≤ Real.log (max 1 (9 / (8 * lam))) := Real.log_nonneg (le_max_left _ _)
    have t1 : (16 * (S + 1) / f + 1) * Real.log (max 1 (9 / (8 * lam))) ≤
        (16 * (stColSmax A₀ Cmax + 1) / f + 1) * (1 + X) :=
      le_trans (mul_le_mul_of_nonneg_right hc1S hl1nn) (mul_le_mul_of_nonneg_left hℓ1 hc1)
    have t2 : (4 * (8 * (A₀ + Cmax + 4)) / f + 1) *
        Real.log (max 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * lam * μ))) ≤
        (4 * (8 * (A₀ + Cmax + 4)) / f + 1) *
          (Real.log (max 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * μ))) + X) :=
      mul_le_mul_of_nonneg_left hℓ2 hc2
    linarith
  -- the first factor
  have hG : 0 ≤ 2 / 9 + 1 / μ := by
    have := one_div_pos.mpr hμ
    linarith
  have hF : 2 / (9 * (S + 1)) + 1 / (lam * μ) ≤ (2 / 9 + 1 / μ) * (1 / lam) := by
    have h1 : 2 / (9 * (S + 1)) ≤ 2 / 9 := by
      apply div_le_div_of_nonneg_left <;> linarith
    have h2 : 1 / (lam * μ) = 1 / μ * (1 / lam) := by ring
    have h3 : 2 / 9 ≤ 2 / 9 * (1 / lam) := by linarith
    rw [h2, add_mul]
    linarith
  have hnn : 0 ≤ (2 / 9 + 1 / μ) * (1 / lam) := mul_nonneg hG (by linarith)
  unfold smallPoleConst
  refine le_trans (mul_le_mul hF (Real.exp_le_exp.mpr hE1) (Real.exp_nonneg _) hnn)
    (exp_mul_chain hG hXe ?_)
  have hid : X + ((16 * (stColSmax A₀ Cmax + 1) / f + 1) * (1 + X) +
        (4 * (8 * (A₀ + Cmax + 4)) / f + 1) *
          (Real.log (max 1 (9 * (8 * (A₀ + Cmax + 4)) / (8 * μ))) + X)) =
      stColExpA f μ A₀ Cmax + stColExpB f A₀ Cmax * X := by
    unfold stColExpA stColExpB
    ring
  rw [hid]
  linarith [mul_le_mul_of_nonneg_left hXX₀ hb]

/- Proof sketch. Put `X₀ := Real.log (4 / |h.im|)`, `b := stColExpB f A₀ Cmax ≥ 0`, `a := stColExpA f μ A₀ Cmax`,
`P := (2/9 + 1/μ) e^a e^{b X₀}`. Facts: `0 < ‖h‖`, `|h.im| ≤ ‖h‖ ≤ 1` (`Complex.abs_im_le_norm`), so both `lam`
arguments `|h.im| / ‖h‖ / 2` and `|h.im| / 4` lie in `(0, 1]` and are `≥ |h.im| / 4`, hence `Real.log (1 / lam) ≤ X₀`
(`Real.log_le_log`); `X₀ ≥ Real.log 4 ≥ 0`. Every modulus argument of `smallPoleConst` in `stColTPart` and `stColPart` is
at most `stColSmax A₀ Cmax = A₀ + Cmax + 3`: `‖-α - β h‖ ≤ |α| + |β| ‖h‖`, `|βT| ‖h‖ ≤ Cmax` (`hβT`, `hh1`),
`|C (k/q)| ‖h‖ ≤ Cmax` (`hC`), `|k/q ∓ 1/(2q)| ≤ A₀ + 1` for `k < ⌈q A₀⌉₊` (`Nat.lt_ceil`), `stTailR₀ μ h ≤ 1`,
`1/q ≤ 1`. By `smallPoleConst_le_exp_log` (with `Smax := stColSmax A₀ Cmax`, `Y₀ = stColY₀ A₀ Cmax h = 8 (A₀ + Cmax + 4)`)
and `Real.exp_le_exp` (exponent `a + b log (1/lam) ≤ a + b X₀`), each `smallPoleConst` term is `≤ P`. The prefactors:
`2 / ((h * L).re / ‖h‖) ≤ 2` (`hWh`), `2 / (L.re / 4) ≤ 2` (`hL4`), `stTailR₀ μ h ≤ 1`, the column width is `1/q ≤ 1`.
So `stColTPart ≤ (4 + π) P + 2π` and `stColPart … k ≤ (5 + 2π) P + 4π`; the number of columns is
`⌈q A₀⌉₊ ≤ q A₀ + 1` (`Nat.ceil_lt_add_one`). Divide by `2π` and use `1 ≤ e^{b X₀}` for the constant terms; unfold
`stColK`. -/
/-- The tail constant of one tree is at most a constant times `exp (stColExpB · log (4 / |Im h|))`. -/
theorem stColConst_le_exp_log {f μ A₀ βT Cmax : ℝ} {q : ℕ} {C : ℝ → ℝ} {h L : ℂ} (hf : 0 < f) (hμ : 0 < μ)
    (hA₀ : 0 ≤ A₀) (hCmax : 0 ≤ Cmax) (hq : 0 < q) (hβT : |βT| ≤ Cmax)
    (hC : ∀ k < ⌈(q : ℝ) * A₀⌉₊, |C ((k : ℝ) / q)| * ‖h‖ ≤ Cmax) (hh1 : ‖h‖ ≤ 1) (hhim : h.im ≠ 0)
    (hWh : ‖h‖ ≤ (h * L).re) (hL4 : 4 ≤ L.re) :
    stColConst f μ A₀ βT Cmax q C h L ≤
      stColK f μ A₀ Cmax q * Real.exp (stColExpB f A₀ Cmax * Real.log (4 / |h.im|)) := by
  have hhim_pos : 0 < |h.im| := abs_pos.mpr hhim
  have him_le : |h.im| ≤ ‖h‖ := Complex.abs_im_le_norm h
  have hh0 : 0 < ‖h‖ := lt_of_lt_of_le hhim_pos him_le
  have him1 : |h.im| ≤ 1 := le_trans him_le hh1
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hX₀ : 0 ≤ Real.log (4 / |h.im|) :=
    Real.log_nonneg ((one_le_div hhim_pos).mpr (by linarith))
  have hb : 0 ≤ stColExpB f A₀ Cmax := stColExpB_nonneg' hf hA₀ hCmax
  have hE1 : 1 ≤ Real.exp (stColExpB f A₀ Cmax * Real.log (4 / |h.im|)) :=
    Real.one_le_exp (mul_nonneg hb hX₀)
  set E := Real.exp (stColExpB f A₀ Cmax * Real.log (4 / |h.im|)) with hEdef
  have hG : 0 ≤ 2 / 9 + 1 / μ := by
    have := one_div_pos.mpr hμ
    linarith
  set P := (2 / 9 + 1 / μ) * Real.exp (stColExpA f μ A₀ Cmax) * E with hPdef
  have hPnn : 0 ≤ P := mul_nonneg (mul_nonneg hG (Real.exp_nonneg _)) (by linarith)
  -- the logarithm of `1 / lam` is at most `log (4 / |Im h|)` once `lam ≥ |Im h| / 4`
  have hlog : ∀ lam : ℝ, 0 < lam → |h.im| / 4 ≤ lam → Real.log (1 / lam) ≤ Real.log (4 / |h.im|) := by
    intro lam hl hl4
    apply Real.log_le_log (one_div_pos.mpr hl)
    have := one_div_le_one_div_of_le (div_pos hhim_pos (by norm_num : (0 : ℝ) < 4)) hl4
    rwa [one_div_div] at this
  -- the pole constant, specialized to the tail constant
  have hPole : ∀ lam S : ℝ, 0 < lam → lam ≤ 1 → |h.im| / 4 ≤ lam → 0 ≤ S → S ≤ stColSmax A₀ Cmax →
      smallPoleConst f lam μ (stColY₀ A₀ Cmax h) S ≤ P := by
    intro lam S hl hl1 hl4 hS hSm
    exact smallPoleConst_le_stColExp hf hl hl1 hμ hA₀ hCmax hS hSm
      (Real.exp_log (one_div_pos.mpr hl)) (hlog lam hl hl4)
  have hPoleNN : ∀ lam S : ℝ, 0 < lam → 0 ≤ S → 0 ≤ smallPoleConst f lam μ (stColY₀ A₀ Cmax h) S :=
    fun lam S hl hS => smallPoleConst_nonneg' hl hμ hS
  have hSmdef : stColSmax A₀ Cmax = A₀ + Cmax + 3 := rfl
  have hr0 : 0 ≤ stTailR₀ μ h := by
    unfold stTailR₀
    exact le_min zero_le_one (div_nonneg (mul_nonneg hμ.le (abs_nonneg _)) (by norm_num))
  have hr1 : stTailR₀ μ h ≤ 1 := min_le_left _ _
  -- the two radii `lam`
  have hx1 : |h.im| ≤ |h.im| / ‖h‖ := by
    rw [le_div_iff₀ hh0]
    nlinarith [mul_le_mul_of_nonneg_left hh1 (abs_nonneg h.im)]
  have hx2 : |h.im| / ‖h‖ ≤ 1 := (div_le_one hh0).mpr him_le
  have hlam1pos : 0 < |h.im| / ‖h‖ / 2 := div_pos (div_pos hhim_pos hh0) (by norm_num)
  have hlam1le : |h.im| / ‖h‖ / 2 ≤ 1 := by linarith
  have hlam1ge : |h.im| / 4 ≤ |h.im| / ‖h‖ / 2 := by linarith
  have hlam2pos : 0 < |h.im| / 4 := div_pos hhim_pos (by norm_num)
  have hlam2le : |h.im| / 4 ≤ 1 := by linarith
  -- the modulus of the apex `-A₀ - βT h`
  have hmodA : ‖-(A₀ : ℂ) - (βT : ℂ) * h‖ ≤ A₀ + Cmax := by
    have h1 := norm_neg_sub_mul_le' A₀ βT h
    have h2 : |βT| * ‖h‖ ≤ Cmax := le_trans (mul_le_of_le_one_right (abs_nonneg _) hh1) hβT
    rw [abs_of_nonneg hA₀] at h1
    linarith
  have hmodA_s : ‖-(A₀ : ℂ) - (βT : ℂ) * h‖ ≤ stColSmax A₀ Cmax := by
    rw [hSmdef]; linarith
  have hmodA_r : ‖-(A₀ : ℂ) - (βT : ℂ) * h‖ + stTailR₀ μ h ≤ stColSmax A₀ Cmax := by
    rw [hSmdef]; linarith
  -- prefactors
  have hp1 : 1 ≤ (h * L).re / ‖h‖ := (one_le_div hh0).mpr hWh
  have hp1le : 2 / ((h * L).re / ‖h‖) ≤ 2 := div_le_self (by norm_num) hp1
  have hp2 : 1 ≤ L.re / 4 := by linarith
  have hp2le : 2 / (L.re / 4) ≤ 2 := div_le_self (by norm_num) hp2
  -- the tail part
  have hT : stColTPart f μ A₀ βT Cmax h L ≤ (4 + Real.pi) * P + 2 * Real.pi := by
    unfold stColTPart
    have s1 := hPole (|h.im| / ‖h‖ / 2) _ hlam1pos hlam1le hlam1ge (norm_nonneg _) hmodA_s
    have s2 := hPole (|h.im| / 4) _ hlam2pos hlam2le le_rfl (norm_nonneg _) hmodA_s
    have s4 := hPole (|h.im| / 4) _ hlam2pos hlam2le le_rfl (add_nonneg (norm_nonneg _) hr0) hmodA_r
    have b1 := mul_le_mul hp1le s1 (hPoleNN _ _ hlam1pos (norm_nonneg _)) (by norm_num)
    have b2 := mul_le_mul hp2le s2 (hPoleNN _ _ hlam2pos (norm_nonneg _)) (by norm_num)
    have b4 := mul_le_mul hr1 s4 (hPoleNN _ _ hlam2pos (add_nonneg (norm_nonneg _) hr0)) zero_le_one
    linarith [mul_le_mul_of_nonneg_left b4 Real.pi_pos.le, b1, b2, Real.pi_pos]
  -- one column of the tail constant
  have hpart : ∀ k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊, stColPart f μ A₀ Cmax q C h L k ≤
      (5 + 2 * Real.pi) * P + 4 * Real.pi := by
    intro k hk
    have hk' : k < ⌈(q : ℝ) * A₀⌉₊ := Finset.mem_range.mp hk
    have hkA : (k : ℝ) < (q : ℝ) * A₀ := Nat.lt_ceil.mp hk'
    have h2 : |C ((k : ℝ) / q)| * ‖h‖ ≤ Cmax := hC k hk'
    unfold stColPart
    set x : ℝ := (k : ℝ) / q with hx
    set d : ℝ := 1 / (2 * (q : ℝ)) with hd
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hxA : x < A₀ := by rw [hx, div_lt_iff₀ hqpos]; linarith
    have hdpos : 0 < d := by rw [hd]; exact div_pos one_pos (by linarith)
    have hd1 : d ≤ 1 / 2 := by
      rw [hd]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hδ0 : 0 ≤ x + d - (x - d) := by linarith
    have hδ1 : x + d - (x - d) ≤ 1 := by linarith
    have habs1 : |x - d| ≤ A₀ + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs2 : |x + d| ≤ A₀ + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hMa : ‖-((x - d : ℝ) : ℂ) - (C x : ℂ) * h‖ ≤ A₀ + 1 + Cmax := by
      have := norm_neg_sub_mul_le' (x - d) (C x) h
      linarith
    have hMb : ‖-((x + d : ℝ) : ℂ) - (C x : ℂ) * h‖ ≤ A₀ + 1 + Cmax := by
      have := norm_neg_sub_mul_le' (x + d) (C x) h
      linarith
    have hMa_s : ‖-((x - d : ℝ) : ℂ) - (C x : ℂ) * h‖ ≤ stColSmax A₀ Cmax := by
      rw [hSmdef]; linarith
    have hMb_s : ‖-((x + d : ℝ) : ℂ) - (C x : ℂ) * h‖ ≤ stColSmax A₀ Cmax := by
      rw [hSmdef]; linarith
    have hMa_r : ‖-((x - d : ℝ) : ℂ) - (C x : ℂ) * h‖ + stTailR₀ μ h ≤ stColSmax A₀ Cmax := by
      rw [hSmdef]; linarith
    have hMb_r : ‖-((x + d : ℝ) : ℂ) - (C x : ℂ) * h‖ + stTailR₀ μ h ≤ stColSmax A₀ Cmax := by
      rw [hSmdef]; linarith
    have hMa_rd : ‖-((x - d : ℝ) : ℂ) - (C x : ℂ) * h‖ + (stTailR₀ μ h + (x + d - (x - d))) ≤
        stColSmax A₀ Cmax := by
      rw [hSmdef]; linarith
    have s1 := hPole (|h.im| / ‖h‖ / 2) _ hlam1pos hlam1le hlam1ge (norm_nonneg _) hMa_s
    have s2 := hPole (|h.im| / ‖h‖ / 2) _ hlam1pos hlam1le hlam1ge (norm_nonneg _) hMb_s
    have s3 := hPole (|h.im| / 4) _ hlam2pos hlam2le le_rfl
      (add_nonneg (norm_nonneg _) (add_nonneg hr0 hδ0)) hMa_rd
    have s4 := hPole (|h.im| / 4) _ hlam2pos hlam2le le_rfl (add_nonneg (norm_nonneg _) hr0) hMa_r
    have s5 := hPole (|h.im| / 4) _ hlam2pos hlam2le le_rfl (add_nonneg (norm_nonneg _) hr0) hMb_r
    have b1 := mul_le_mul hp1le (add_le_add s1 s2)
      (add_nonneg (hPoleNN _ _ hlam1pos (norm_nonneg _)) (hPoleNN _ _ hlam1pos (norm_nonneg _)))
      (by norm_num)
    have b2 := mul_le_mul hδ1 s3
      (hPoleNN _ _ hlam2pos (add_nonneg (norm_nonneg _) (add_nonneg hr0 hδ0))) zero_le_one
    have b4 := mul_le_mul hr1 (add_le_add s4 s5)
      (add_nonneg (hPoleNN _ _ hlam2pos (add_nonneg (norm_nonneg _) hr0))
        (hPoleNN _ _ hlam2pos (add_nonneg (norm_nonneg _) hr0))) zero_le_one
    linarith [mul_le_mul_of_nonneg_left b4 Real.pi_pos.le, b1, b2, Real.pi_pos]
  -- the column sum
  have hS : ∑ k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊, stColPart f μ A₀ Cmax q C h L k ≤
      ((q : ℝ) * A₀ + 1) * ((5 + 2 * Real.pi) * P + 4 * Real.pi) := by
    have hNM : ((⌈(q : ℝ) * A₀⌉₊ : ℕ) : ℝ) ≤ (q : ℝ) * A₀ + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hA₀)).le
    have hXnn : 0 ≤ (5 + 2 * Real.pi) * P + 4 * Real.pi :=
      add_nonneg (mul_nonneg (by linarith [Real.pi_pos]) hPnn) (by linarith [Real.pi_pos])
    calc ∑ k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊, stColPart f μ A₀ Cmax q C h L k
        ≤ ∑ _k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊, ((5 + 2 * Real.pi) * P + 4 * Real.pi) :=
          Finset.sum_le_sum hpart
      _ = ((⌈(q : ℝ) * A₀⌉₊ : ℕ) : ℝ) * ((5 + 2 * Real.pi) * P + 4 * Real.pi) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((q : ℝ) * A₀ + 1) * ((5 + 2 * Real.pi) * P + 4 * Real.pi) :=
          mul_le_mul_of_nonneg_right hNM hXnn
  -- assembling the bound
  have hM0 : 0 ≤ (q : ℝ) * A₀ + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hA₀
    linarith
  have hc0 : 0 ≤ (2 * Real.pi + ((q : ℝ) * A₀ + 1) * (4 * Real.pi)) * (E - 1) :=
    mul_nonneg (add_nonneg (by linarith [Real.pi_pos])
      (mul_nonneg hM0 (by linarith [Real.pi_pos]))) (by linarith)
  have hXE : (((4 + Real.pi) + ((q : ℝ) * A₀ + 1) * (5 + 2 * Real.pi)) *
        ((2 / 9 + 1 / μ) * Real.exp (stColExpA f μ A₀ Cmax)) + 2 * Real.pi +
        ((q : ℝ) * A₀ + 1) * (4 * Real.pi)) * E =
      ((4 + Real.pi) + ((q : ℝ) * A₀ + 1) * (5 + 2 * Real.pi)) * P +
        (2 * Real.pi + ((q : ℝ) * A₀ + 1) * (4 * Real.pi)) * E := by
    rw [hPdef]; ring
  have hfin : stColTPart f μ A₀ βT Cmax h L +
      ∑ k ∈ Finset.range ⌈(q : ℝ) * A₀⌉₊, stColPart f μ A₀ Cmax q C h L k ≤
      (((4 + Real.pi) + ((q : ℝ) * A₀ + 1) * (5 + 2 * Real.pi)) *
        ((2 / 9 + 1 / μ) * Real.exp (stColExpA f μ A₀ Cmax)) + 2 * Real.pi +
        ((q : ℝ) * A₀ + 1) * (4 * Real.pi)) * E := by
    rw [hXE]
    nlinarith [hT, hS, hc0]
  unfold stColConst stColK
  rw [div_mul_eq_mul_div]
  gcongr

end Hilbert16.MixedLayers
