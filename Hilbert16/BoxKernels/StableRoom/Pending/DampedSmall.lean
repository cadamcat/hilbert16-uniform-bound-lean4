import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.TerminalModels.BoundedScalarExistence
import Hilbert16.TerminalModels.StableScalarExistence
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.TerminalModels
open Set Metric
open scoped NNReal

/- Proof sketch (template: `Hilbert16.TerminalModels.exists_stable_scalar_solution`,
TerminalModels/StableScalarExistence.lean). Truncate: `cv = scalarClamp (-r) r`, `ct = scalarClamp 0 1`,
`f t v = -q * cv v + h (ct t, cv v)`, globally Lipschitz (constant `|q| + L`) and bounded by
`|q| r + G`; `exists_scalar_solution_on_unit_interval` gives `v` with `v 0 = v₀` solving `v' = f t v` on
`[0,1]`. Comparison: for `ε > 0` the barrier `B t = (|v₀| + ε + G t) * Real.exp (t / 2)` satisfies
`B' t = G e^{t/2} + B t / 2 > -q B t + G` whenever `B t ≤ r` (as `-q ≤ 1/2`), so
`image_le_of_deriv_right_lt_deriv_boundary` applied to `v` and to `-v` (while `|v| ≤ r`, `cv v = v`)
keeps `|v t| < B t ≤ e^{1/2} (|v₀| + ε + G) < r` for small `ε` (`Real.exp_one_lt_d9` or
`Real.exp_half_lt`, e^{1/2} < 2); let `ε → 0` or pick `ε` with `e^{1/2}(|v₀| + G + ε) ≤ 2(|v₀| + G)`
when `|v₀| + G > 0` (otherwise `v ≡ 0`). On `|v| < r` and `t ∈ [0,1]` the truncation is inactive, so
`v` solves the original equation. -/
/-- A scalar equation `v' = -q v + h(t, v)` with damping `q ≥ -1/2` and a small
forcing `|h| ≤ G` on `[0,1] × [-r, r]` has a solution on `[0, 1]` from every small
input, staying within `2 (|v₀| + G)`, uniformly in the damping. -/
private lemma exp_half_lt_two : Real.exp ((1 : ℝ) / 2) < 2 := by
  calc
    Real.exp ((1 : ℝ) / 2) < (1 : ℝ) / (1 - (1 : ℝ) / 2) :=
      Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
    _ = 2 := by norm_num

theorem exists_damped_small_solution (h : ℝ × ℝ → ℝ) (r G q : ℝ) (hr : 0 < r) (hG : 0 ≤ G)
    (hq : -(1 / 2) ≤ q) (L : ℝ≥0) (hLip : LipschitzOnWith L h (Icc (0, -r) (1, r)))
    (hbound : ∀ x ∈ Icc (0, -r) (1, r), |h x| ≤ G) (v₀ : ℝ) (hv₀ : 2 * (|v₀| + G) < r) :
    ∃ v : ℝ → ℝ, v 0 = v₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-q * v t + h (t, v t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |v t| ≤ 2 * (|v₀| + G) := by
  -- Globally Lipschitz truncation of the time-state rectangle.
  let cv := scalarClamp (-r) r (by linarith only [hr])
  let ct := scalarClamp (0 : ℝ) 1 zero_le_one
  have hcv : LipschitzWith 1 cv := scalarClamp_lipschitz _ _ _
  have hct : LipschitzWith 1 ct := scalarClamp_lipschitz _ _ _
  have hcv_mem (v : ℝ) : cv v ∈ Icc (-r) r := scalarClamp_mem _ _ _ v
  have hct_mem (t : ℝ) : ct t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem _ _ _ t
  have hbox (t v : ℝ) : (ct t, cv v) ∈ Icc (0, -r) (1, r) :=
    ⟨⟨(hct_mem t).1, (hcv_mem v).1⟩, ⟨(hct_mem t).2, (hcv_mem v).2⟩⟩
  let f : ℝ → ℝ → ℝ := fun t v => -q * cv v + h (ct t, cv v)
  let Q : ℝ≥0 := ⟨|q|, abs_nonneg q⟩
  have hslow (t : ℝ) : LipschitzWith L (fun v => h (ct t, cv v)) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    calc
      dist (h (ct t, cv v)) (h (ct t, cv w)) ≤ L * dist (ct t, cv v) (ct t, cv w) :=
        hLip.dist_le_mul _ (hbox t v) _ (hbox t w)
      _ = L * dist (cv v) (cv w) := by
        simp only [Prod.dist_eq, dist_self]
        congr 1
        exact max_eq_right dist_nonneg
      _ ≤ L * dist v w := mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one, one_mul] using hcv.dist_le_mul v w) L.coe_nonneg
  have hfLip (t : ℝ) : LipschitzWith (Q + L) (f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    have hlin : dist (-q * cv v) (-q * cv w) ≤ |q| * dist v w := by
      rw [Real.dist_eq]
      have hsub : (-q * cv v) - (-q * cv w) = -q * (cv v - cv w) := by ring
      rw [hsub, abs_mul, abs_neg, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one, one_mul] using hcv.dist_le_mul v w) (abs_nonneg q)
    have hadd := dist_add_add_le (-q * cv v) (h (ct t, cv v))
      (-q * cv w) (h (ct t, cv w))
    have hslow' := (hslow t).dist_le_mul v w
    change dist (f t v) (f t w) ≤ (|q| + (L : ℝ)) * dist v w
    dsimp only [f] at *
    nlinarith only [hadd, hlin, hslow']
  have hfcont (v : ℝ) : Continuous (fun t => f t v) := by
    have hmap : Continuous (fun t : ℝ => (ct t, cv v)) :=
      hct.continuous.prodMk continuous_const
    exact continuous_const.add (hLip.continuousOn.comp_continuous hmap (fun t => hbox t v))
  have hfbound (t v : ℝ) : |f t v| ≤ |q| * r + G := by
    have hv := abs_le.mpr (hcv_mem v)
    have hg := hbound _ (hbox t v)
    calc
      |f t v| ≤ |-q * cv v| + |h (ct t, cv v)| := abs_add_le _ _
      _ = |q| * |cv v| + |h (ct t, cv v)| := by rw [abs_mul, abs_neg]
      _ ≤ |q| * r + G := add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg q)) hg
  let F : ℝ≥0 := ⟨|q| * r + G, add_nonneg (mul_nonneg (abs_nonneg q) hr.le) hG⟩
  obtain ⟨v, hinitial, hv⟩ := exists_scalar_solution_on_unit_interval f F (Q + L)
    (fun t _ => hfLip t) (fun v => (hfcont v).continuousOn) (fun t _ => hfbound t) v₀
  have hfexact (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) (hz : z ∈ Icc (-r) r) :
      f t z = -q * z + h (t, z) := by
    have hcvt : cv z = z := scalarClamp_eq_self _ _ _ hz
    have hctt : ct t = t := scalarClamp_eq_self _ _ _ ht
    simp only [f, hcvt, hctt]
  -- Barrier `(|v₀| + G t) exp(t/2)`, enlarged by a slack so the derivative gap is strict.
  let Bf : ℝ → ℝ := fun s => (|v₀| + G * s) * Real.exp (s / 2)
  have hBf : ∀ s, HasDerivAt Bf (G * Real.exp (s / 2) + Bf s / 2) s := by
    intro s
    have hu := (hasDerivAt_const s |v₀|).add ((hasDerivAt_id s).const_mul G)
    simp only [Pi.add_def, id_eq, mul_one, zero_add] at hu
    have he := (Real.hasDerivAt_exp (s / 2)).comp s ((hasDerivAt_id s).div_const 2)
    simp only [Function.comp_def, id_eq] at he
    have hmul := hu.mul he
    simp only [Pi.mul_def] at hmul
    have hder : G * Real.exp (s / 2) + (|v₀| + G * s) * (Real.exp (s / 2) * ((1 : ℝ) / 2)) =
        G * Real.exp (s / 2) + Bf s / 2 := by
      simp only [Bf]
      ring
    rw [hder] at hmul
    exact hmul
  have hBf0 : Bf 0 = |v₀| := by
    simp only [Bf]
    rw [mul_zero, add_zero, show (0 : ℝ) / 2 = 0 by norm_num, Real.exp_zero, mul_one]
  have hBf1 : Bf 1 = (|v₀| + G) * Real.exp ((1 : ℝ) / 2) := by
    simp only [Bf]
    ring
  have hBf_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Bf s :=
    mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hG hs)) (Real.exp_pos _).le
  have hBf_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : Bf s ≤ Bf 1 := by
    have hcoef : |v₀| + G * s ≤ |v₀| + G := by
      have := mul_le_mul_of_nonneg_left hs.2 hG
      linarith
    have hexp : Real.exp (s / 2) ≤ Real.exp ((1 : ℝ) / 2) :=
      Real.exp_le_exp.mpr (by linarith [hs.2])
    have hright : 0 ≤ Real.exp (s / 2) := (Real.exp_pos _).le
    have hA : 0 ≤ |v₀| + G := add_nonneg (abs_nonneg _) hG
    calc
      Bf s = (|v₀| + G * s) * Real.exp (s / 2) := rfl
      _ ≤ (|v₀| + G) * Real.exp (s / 2) := mul_le_mul_of_nonneg_right hcoef hright
      _ ≤ (|v₀| + G) * Real.exp ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hexp hA
      _ = Bf 1 := hBf1.symm
  have hBf1_lt : Bf 1 < r := by
    rw [hBf1]
    rcases eq_or_lt_of_le (add_nonneg (abs_nonneg v₀) hG) with h0 | hpos
    · rw [← h0, zero_mul]
      exact hr
    · calc
        (|v₀| + G) * Real.exp ((1 : ℝ) / 2) < (|v₀| + G) * 2 :=
          mul_lt_mul_of_pos_left exp_half_lt_two hpos
        _ = 2 * (|v₀| + G) := by ring
        _ < r := hv₀
  have hstrict (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
      -q * (Bf s + δ * (1 + s)) + G < G * Real.exp (s / 2) + Bf s / 2 + δ := by
    set C : ℝ := Bf s + δ * (1 + s)
    have hC0 : 0 ≤ C :=
      add_nonneg (hBf_nonneg (by linarith [hs.1])) (mul_nonneg hδ.le (by linarith [hs.1]))
    have hqC : -(1 / 2) * C ≤ q * C := mul_le_mul_of_nonneg_right hq hC0
    have hGexp : 0 ≤ G * (Real.exp (s / 2) - 1) := by
      have hs0 : (0 : ℝ) ≤ s / 2 := by linarith [hs.1]
      have hexp1 : (1 : ℝ) ≤ Real.exp (s / 2) := by simpa using Real.exp_le_exp.mpr hs0
      exact mul_nonneg hG (sub_nonneg.mpr hexp1)
    have hident : Bf s / 2 + (-(1 / 2)) * C + δ = δ * ((1 - s) / 2) := by
      simp only [C]
      ring
    have hpos : 0 < δ * ((1 - s) / 2) :=
      mul_pos hδ (div_pos (by linarith [hs.2]) (by norm_num))
    have hlow : δ * ((1 - s) / 2) ≤
        G * (Real.exp (s / 2) - 1) + Bf s / 2 + q * C + δ := by
      linarith [hident, hqC, hGexp]
    linarith [hlow, hpos]
  have key : ∀ δ : ℝ, 0 < δ → (∀ s ∈ Icc (0 : ℝ) 1, Bf s + δ * (1 + s) ≤ r) →
      ∀ t ∈ Icc (0 : ℝ) 1, |v t| ≤ Bf t + δ * (1 + t) := by
    intro δ hδ hcap
    let C : ℝ → ℝ := fun s => Bf s + δ * (1 + s)
    have hCd : ∀ s, HasDerivAt C (G * Real.exp (s / 2) + Bf s / 2 + δ) s := by
      intro s
      have hlin : HasDerivAt (fun u => δ * (1 + u)) δ s := by
        simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).const_mul δ
      exact (hBf s).add hlin
    have hyc : ContinuousOn v (Icc (0 : ℝ) 1) :=
      fun s hs => (hv s hs).continuousAt.continuousWithinAt
    have hupper := image_le_of_deriv_right_lt_deriv_boundary hyc
      (fun s hs => (hv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by
        rw [hinitial]
        have hC0 : C 0 = |v₀| + δ := by simp only [C, hBf0]; ring
        linarith [le_abs_self v₀, hδ.le, hC0])
      hCd
      (fun s hs heq => by
        have hsI : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        have hCs : C s ≤ r := by simpa [C] using hcap s hsI
        have hCs0 : 0 ≤ C s := by
          simp only [C]
          exact add_nonneg (hBf_nonneg hsI.1) (mul_nonneg hδ.le (by linarith [hsI.1]))
        have hz : v s ∈ Icc (-r) r := by
          rw [heq]
          exact ⟨by linarith [hr, hCs0], hCs⟩
        have hg := hbound (s, v s) ⟨⟨hsI.1, hz.1⟩, ⟨hsI.2, hz.2⟩⟩
        have hh : h (s, C s) ≤ G := by
          rw [← heq]
          exact (abs_le.mp hg).2
        have hle : f s (v s) ≤ -q * C s + G := by
          rw [hfexact s hsI (v s) hz, heq]
          linarith [hh]
        have hCeq : C s = Bf s + δ * (1 + s) := rfl
        have hlt := hstrict s hs δ hδ
        linarith [hle, hlt, hCeq])
    have hlower := image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -v s)
      (f' := fun s => -(f s (v s))) hyc.neg
      (fun s hs => (hv s (Ico_subset_Icc_self hs)).neg.hasDerivWithinAt)
      (by
        rw [hinitial]
        have hC0 : C 0 = |v₀| + δ := by simp only [C, hBf0]; ring
        linarith [neg_le_abs v₀, hδ.le, hC0])
      hCd
      (fun s hs heq => by
        have hsI : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        have hvs : v s = -C s := neg_eq_iff_eq_neg.mp heq
        have hCs : C s ≤ r := by simpa [C] using hcap s hsI
        have hCs0 : 0 ≤ C s := by
          simp only [C]
          exact add_nonneg (hBf_nonneg hsI.1) (mul_nonneg hδ.le (by linarith [hsI.1]))
        have hz : v s ∈ Icc (-r) r := by
          rw [hvs]
          exact ⟨by linarith [hCs], by linarith [hr, hCs0]⟩
        have hg := hbound (s, v s) ⟨⟨hsI.1, hz.1⟩, ⟨hsI.2, hz.2⟩⟩
        have hcomp : -(f s (v s)) = -q * C s - h (s, v s) := by
          rw [hfexact s hsI (v s) hz, hvs]
          ring
        have hh : -h (s, v s) ≤ G := by
          have := (abs_le.mp hg).1
          linarith
        have hCeq : C s = Bf s + δ * (1 + s) := rfl
        have hlt := hstrict s hs δ hδ
        rw [hcomp]
        linarith [hh, hlt, hCeq])
    intro t ht
    rw [abs_le]
    exact ⟨by linarith [hlower ht], hupper ht⟩
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, |v t| ≤ Bf t := by
    intro t ht
    by_contra hcon
    have hgt : Bf t < |v t| := not_le.mp hcon
    set gap : ℝ := |v t| - Bf t
    have hgap0 : 0 < gap := sub_pos.mpr hgt
    set δ : ℝ := min (gap / 4) ((r - Bf 1) / 4)
    have hδ0 : 0 < δ :=
      lt_min (div_pos hgap0 (by norm_num)) (div_pos (sub_pos.mpr hBf1_lt) (by norm_num))
    have hδ_gap : δ ≤ gap / 4 := min_le_left _ _
    have hδ_room : δ ≤ (r - Bf 1) / 4 := min_le_right _ _
    have hcap : ∀ s ∈ Icc (0 : ℝ) 1, Bf s + δ * (1 + s) ≤ r := by
      intro s hs
      have h1 : Bf s ≤ Bf 1 := hBf_le s hs
      have h2 : δ * (1 + s) ≤ 2 * δ := by
        have h12 : (1 : ℝ) + s ≤ 2 := by linarith [hs.2]
        have := mul_le_mul_of_nonneg_left h12 hδ0.le
        linarith
      have h4 : Bf 1 + 2 * δ ≤ r := by
        have : 2 * δ ≤ (r - Bf 1) / 2 := by linarith [hδ_room]
        linarith [hBf1_lt]
      linarith [h1, h2, h4]
    have hk := key δ hδ0 hcap t ht
    have hsmall : δ * (1 + t) < gap := by
      have h2 : δ * (1 + t) ≤ 2 * δ := by
        have h12 : (1 : ℝ) + t ≤ 2 := by linarith [ht.2]
        have := mul_le_mul_of_nonneg_left h12 hδ0.le
        linarith
      have : 2 * δ ≤ gap / 2 := by linarith [hδ_gap]
      linarith [hgap0]
    linarith [hk, hsmall, hgap0]
  have hstate : ∀ t ∈ Icc (0 : ℝ) 1, |v t| ≤ 2 * (|v₀| + G) := by
    intro t ht
    have h1 : |v t| ≤ Bf t := hle t ht
    have h2 : Bf t ≤ Bf 1 := hBf_le t ht
    have h3 : Bf 1 ≤ 2 * (|v₀| + G) := by
      rw [hBf1]
      calc
        (|v₀| + G) * Real.exp ((1 : ℝ) / 2) ≤ (|v₀| + G) * 2 :=
          mul_le_mul_of_nonneg_left exp_half_lt_two.le (add_nonneg (abs_nonneg _) hG)
        _ = 2 * (|v₀| + G) := by ring
    linarith
  refine ⟨v, hinitial, ?_, hstate⟩
  intro t ht
  have hz : v t ∈ Icc (-r) r :=
    abs_le.mp (le_of_lt (lt_of_le_of_lt (hstate t ht) hv₀))
  have hder := hv t ht
  rw [hfexact t ht (v t) hz] at hder
  exact hder

end Hilbert16.BoxKernels
