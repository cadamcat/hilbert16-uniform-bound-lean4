import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Pending.LaterFringeGeometry
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.PrefixSupport
set_option maxHeartbeats 1600000

/-!
# Small arguments and one-degree transitions after the leading band

Every small argument whose first index is at least the band `j` has modulus
`exp (-∑_l ν_l Re Z_l)` times its factor, and on the fringe of band `j` side
dominance and the later ratios make `∑_l ν_l Re Z_l` at least three quarters of
`ν_f Re Z_f` at its first index `f`. With the later arguments small, the layer
value of one charge and one inverse-clock degree is bounded on a fixed polydisc
about the evaluation point of band `j + 1`, so the transition of its first-index
extraction is bounded by the dropped monomials.

Source: `07-regular.tex:478–509`; `02-flags.tex:581–634`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-! ### First indices -/

theorem flagFirstIndex_eq_find {q : ℕ} {ν : Space q} (h : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

/-- Entries before the first index vanish. -/
theorem exponent_eq_zero_of_lt_flagFirstIndex {q : ℕ} {ν : Space q} (l : Fin q)
    (h : l.val < flagFirstIndex ν) : ν l = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < q, ν ⟨l', hl'⟩ ≠ 0 := ⟨l.val, l.isLt, hne⟩
  rw [flagFirstIndex_eq_find hex] at h
  exact Nat.find_min hex h ⟨l.isLt, hne⟩

/-- A positive exponent has its first index below the dimension. -/
theorem flagFirstIndex_lt_of_pos {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) : flagFirstIndex ν < q := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra hne
    have hzero : ν = 0 := by
      funext l
      by_contra hl
      exact hne ⟨l.val, l.isLt, hl⟩
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  rw [flagFirstIndex_eq_find hex]
  exact (Nat.find_spec hex).1

private theorem exponent_neg_of_leading : ∀ (q : ℕ) (ν : Space q) (j : Fin q),
    ν j < 0 → (∀ l : Fin q, l < j → ν l = 0) → exponentOfCoordinates q ν < 0
  | 0, _, j, _, _ => Fin.elim0 j
  | q + 1, ν, j, hν, hzero => by
    rw [← exponentOfCoordinates_zero (q + 1)]
    change toLex (ν 0, exponentOfCoordinates q (Fin.tail ν)) <
      toLex (0, exponentOfCoordinates q 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hν)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hhead : ν 0 = 0 := hzero 0 (by simpa using hjpos)
      let j' : Fin q := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simpa [hhead]
      · rw [exponentOfCoordinates_zero q]
        exact exponent_neg_of_leading q (Fin.tail ν) j' (by simpa only [Fin.tail, hj'] using hν) (by
          intro l hl
          apply hzero l.succ
          rw [← hj']
          exact Fin.succ_lt_succ_iff.mpr hl)

/-- The entry of a positive exponent at its first index is positive. -/
theorem exponent_pos_at_flagFirstIndex {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) :
    0 < ν ⟨flagFirstIndex ν, flagFirstIndex_lt_of_pos hpos⟩ := by
  classical
  set f : Fin q := ⟨flagFirstIndex ν, flagFirstIndex_lt_of_pos hpos⟩ with hf
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    have hν : ν = 0 := funext fun l => h l.val l.isLt
    rw [hν, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hnz : ν f ≠ 0 := by
    have hfe : f = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := Fin.ext (flagFirstIndex_eq_find hex)
    rw [hfe]
    exact (Nat.find_spec hex).2
  have hzero : ∀ l : Fin q, l < f → ν l = 0 := fun l hl =>
    exponent_eq_zero_of_lt_flagFirstIndex l hl
  rcases lt_or_gt_of_ne hnz with hneg | hgt
  · exact absurd hpos (not_lt.mpr (exponent_neg_of_leading q ν f hneg hzero).le)
  · exact hgt

/-! ### The real exponent sum on a fringe -/

/-- **Exponent sum on a fringe.** Let `ν` have first index `f ≥ j` with `ν_f > 0`, and let the
real scales `r` from `j` on be nonnegative, dominated at `j` by side dominance with weight
`sW`, and with every later one at most `ε` times every earlier later one. If the side weight
of `ν` (`4 ∑_{l ≠ f} |ν_l / ν_f|`) is at most `sP ≤ sW` and `ε sP ≤ 1`, then
`∑_l ν_l r_l ≥ (3/4) ν_f r_f`. -/
theorem exponent_sum_lower {m : ℕ} (ν r : Fin m → ℝ) (j f : Fin m) (hjf : j ≤ f)
    (hzero : ∀ l : Fin m, l < f → ν l = 0) (hνf : 0 < ν f) (sP sW ε : ℝ)
    (hsP : 4 * ∑ l, |if l = f then 0 else ν l / ν f| ≤ sP) (hsPW : sP ≤ sW) (hsW : 0 < sW)
    (hr0 : ∀ l, j ≤ l → 0 ≤ r l)
    (hside : sW * ∑ q ∈ Finset.univ.filter (j < ·), r q ≤ r j)
    (hratio : ∀ f' l : Fin m, j < f' → f' < l → r l ≤ ε * r f')
    (hε : 0 ≤ ε) (hεP : ε * sP ≤ 1) :
    (3 / 4) * (ν f * r f) ≤ ∑ l, ν l * r l := by
  classical
  set Kb : ℝ := if f = j then r j / sW else ε * r f with hKb
  have hrf0 : 0 ≤ r f := hr0 f hjf
  have hrK : ∀ l, f < l → r l ≤ Kb := by
    intro l hfl
    rw [hKb]
    split_ifs with hfj
    · have hjl : j < l := hfj ▸ hfl
      have hsum0 : ∀ q ∈ Finset.univ.filter (j < ·), 0 ≤ r q :=
        fun q hq => hr0 q (le_of_lt (Finset.mem_filter.mp hq).2)
      have hle : r l ≤ ∑ q ∈ Finset.univ.filter (j < ·), r q :=
        Finset.single_le_sum hsum0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩)
      rw [le_div_iff₀ hsW]
      calc r l * sW = sW * r l := mul_comm _ _
        _ ≤ sW * ∑ q ∈ Finset.univ.filter (j < ·), r q := mul_le_mul_of_nonneg_left hle hsW.le
        _ ≤ r j := hside
    · have hjf' : j < f := lt_of_le_of_ne hjf (fun h => hfj h.symm)
      exact hratio f l hjf' hfl
  set Sν : ℝ := ∑ l, |if l = f then 0 else ν l| with hSν
  have hSν_eq : Sν = ν f * ∑ l, |if l = f then 0 else ν l / ν f| := by
    rw [hSν, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hνf0 : ν f ≠ 0 := hνf.ne'
    split_ifs
    · simp
    · rw [abs_div, abs_of_pos hνf]
      field_simp
  have hsP0 : 0 ≤ sP := le_trans (by positivity) hsP
  have hSν_le : Sν ≤ ν f * (sP / 4) := by
    rw [hSν_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) hνf.le
  have hKS : Kb * Sν ≤ (1 / 4) * (ν f * r f) := by
    rw [hKb]
    split_ifs with hfj
    · have hrjf : r j = r f := by rw [hfj]
      have hrj0 : 0 ≤ r j := hr0 j le_rfl
      calc r j / sW * Sν ≤ r j / sW * (ν f * (sP / 4)) :=
            mul_le_mul_of_nonneg_left hSν_le (div_nonneg hrj0 hsW.le)
        _ = (1 / 4) * (ν f * r f) * (sP / sW) := by rw [hrjf]; ring
        _ ≤ (1 / 4) * (ν f * r f) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (mul_nonneg hνf.le hrf0))
            rw [div_le_one hsW]
            exact hsPW
        _ = (1 / 4) * (ν f * r f) := by ring
    · calc ε * r f * Sν ≤ ε * r f * (ν f * (sP / 4)) :=
            mul_le_mul_of_nonneg_left hSν_le (mul_nonneg hε hrf0)
        _ = (1 / 4) * (ν f * r f) * (ε * sP) := by ring
        _ ≤ (1 / 4) * (ν f * r f) * 1 :=
            mul_le_mul_of_nonneg_left hεP (mul_nonneg (by norm_num) (mul_nonneg hνf.le hrf0))
        _ = (1 / 4) * (ν f * r f) := by ring
  have hpt : ∀ l, (if l = f then ν f * r f else 0) - |if l = f then 0 else ν l| * Kb ≤
      ν l * r l := by
    intro l
    by_cases hlf : l = f
    · subst hlf
      simp
    · simp only [hlf, if_false, zero_sub]
      rcases lt_or_gt_of_ne hlf with hlt | hgt
      · rw [hzero l hlt]
        simp
      · have hrl0 : 0 ≤ r l := hr0 l (le_trans hjf hgt.le)
        have h1 : -(|ν l| * r l) ≤ ν l * r l := by
          have h := neg_abs_le (ν l)
          nlinarith [abs_nonneg (ν l)]
        have h2 : |ν l| * r l ≤ |ν l| * Kb := mul_le_mul_of_nonneg_left (hrK l hgt) (abs_nonneg _)
        linarith
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) => hpt l
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  have hmul : ∑ l, |if l = f then 0 else ν l| * Kb = Kb * Sν := by
    rw [hSν, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [hmul] at hsum
  linarith

/-! ### Moduli of small arguments -/

/-- The modulus of a flag shift is the exponential of minus the real-part sum of its exponents
over the shifted nodes. -/
theorem norm_flagShiftFrom_eq (E : FlagChartExtension D) (j : ℕ) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    ‖flagShiftFrom E j ν x‖ =
      Real.exp (-(∑ l : Fin m, if j ≤ l.val then ν l * (flagScales E x l).re else 0)) := by
  unfold flagShiftFrom
  rw [Complex.norm_exp]
  congr 1
  rw [Complex.neg_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [Complex.re_ofReal_mul]
  · simp

/-- A small argument whose real exponent sum is at least `L` and whose factor is at most `Kf`
has modulus at most `Kf exp (-L)`. -/
theorem FlagPresentation.norm_argument_le {E : FlagChartExtension D} (P : FlagPresentation E)
    (t : Fin P.count) (x : ComplexSpace (n + k)) (Kf L : ℝ)
    (hfac : ‖P.factor t (complexOrdinaryPart x)‖ ≤ Kf)
    (hL : L ≤ ∑ l : Fin m, P.exponent t l * (flagScales E x l).re) :
    ‖P.argument t x‖ ≤ Kf * Real.exp (-L) := by
  unfold FlagPresentation.argument
  rw [norm_mul, norm_flagShiftFrom_eq]
  have hsum : (∑ l : Fin m, if 0 ≤ l.val then P.exponent t l * (flagScales E x l).re else 0) =
      ∑ l : Fin m, P.exponent t l * (flagScales E x l).re :=
    Finset.sum_congr rfl fun l _ => if_pos (Nat.zero_le _)
  rw [hsum]
  have hKf : 0 ≤ Kf := le_trans (norm_nonneg _) hfac
  calc Real.exp (-∑ l : Fin m, P.exponent t l * (flagScales E x l).re) *
        ‖P.factor t (complexOrdinaryPart x)‖
      ≤ Real.exp (-L) * Kf :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hfac (norm_nonneg _) (Real.exp_pos _).le
    _ = Kf * Real.exp (-L) := mul_comm _ _

/-! ### The layer value on a polydisc -/

/-- The layer value of charge `κ` and inverse-clock degree `d` at a point with the bounded
arguments in the enlarged box, `|ζ|, |Z_i ζ| ≤ 1` and `|Θ| ≤ 1/4`: at most
`(κ + 1) (1 + 2 A₀)^κ G^{d+1} d! ((4/3) |h₀|)^d`, `G` the Gevrey constant of the derived
coefficients on the enlarged box. Source: `07-regular.tex:436–476`. -/
theorem layerValue_norm_le (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {E : FlagChartExtension D} {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (κ d : ℕ) (y : (Fin (m + 3) → ℂ) × ComplexSpace n)
    (hbox : layerBoundedPointAt Y y.2 ∈ layerBoundedBox S (3 / 2 * B.amplitude)
      (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius))
    (h0 : ‖y.1 0‖ ≤ 1) (h1 : ‖y.1 1‖ ≤ 1) (hΘ : ‖layerTheta Y y‖ ≤ 1 / 4) :
    ‖layerValue X C word Y κ d y‖ ≤
      (κ + 1 : ℝ) * (1 + 2 * layerLeadCoeff A) ^ κ *
        ((exists_layerJetCoefficient_gevrey_wide X C word κ).choose ^ (d + 1) * (d.factorial : ℝ)) *
          ((4 / 3) * ‖y.1 2‖) ^ d := by
  classical
  set G := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose with hGdef
  have hG0 : 0 < G := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  have hG := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.2
  have hA0 : 0 < layerLeadCoeff A := layerLeadCoeff_pos A
  set Θ := layerTheta Y y with hΘdef
  have hθ1 : 3 / 4 ≤ ‖1 + Θ‖ := by
    have e := norm_sub_le (1 + Θ) Θ
    simp only [add_sub_cancel_right, norm_one] at e
    linarith
  have hθ2 : ‖1 + Θ‖ ≤ 5 / 4 := by
    have := norm_add_le (1 : ℂ) Θ
    rw [norm_one] at this
    linarith
  have hinv : ‖(1 + Θ)⁻¹‖ ≤ 4 / 3 := by
    rw [norm_inv]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hθ1
    linarith [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
  have hQ1 : (1 : ℝ) ≤ 1 + 2 * layerLeadCoeff A := by linarith
  have hbound : ∀ ℓ ∈ Finset.range (κ + 1),
      ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2) *
          y.1 0 ^ (κ - ℓ) * ((layerLeadCoeff A : ℂ) * y.1 1 * (1 + Θ)) ^ ℓ *
          (y.1 2 * (1 + Θ)⁻¹) ^ d‖ ≤
        (1 + 2 * layerLeadCoeff A) ^ κ * (G ^ (d + 1) * (d.factorial : ℝ)) *
          ((4 / 3) * ‖y.1 2‖) ^ d := by
    intro ℓ hℓ
    have hκℓ : ℓ ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hc : ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ ≤
        G ^ (d + 1) * (d.factorial : ℝ) := hG κ le_rfl ℓ d _ hbox
    have hp0 : ‖y.1 0 ^ (κ - ℓ)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) h0
    have hpL : ‖((layerLeadCoeff A : ℂ) * y.1 1 * (1 + Θ)) ^ ℓ‖ ≤
        (1 + 2 * layerLeadCoeff A) ^ κ := by
      rw [norm_pow]
      have hbase : ‖(layerLeadCoeff A : ℂ) * y.1 1 * (1 + Θ)‖ ≤ 1 + 2 * layerLeadCoeff A := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
        calc layerLeadCoeff A * ‖y.1 1‖ * ‖1 + Θ‖ ≤ layerLeadCoeff A * 1 * (5 / 4) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hA0.le) hθ2 (norm_nonneg _)
              exact mul_nonneg hA0.le zero_le_one
          _ ≤ 1 + 2 * layerLeadCoeff A := by linarith
      calc ‖(layerLeadCoeff A : ℂ) * y.1 1 * (1 + Θ)‖ ^ ℓ ≤ (1 + 2 * layerLeadCoeff A) ^ ℓ :=
            pow_le_pow_left₀ (norm_nonneg _) hbase ℓ
        _ ≤ (1 + 2 * layerLeadCoeff A) ^ κ := pow_le_pow_right₀ hQ1 hκℓ
    have hpd : ‖(y.1 2 * (1 + Θ)⁻¹) ^ d‖ ≤ ((4 / 3) * ‖y.1 2‖) ^ d := by
      rw [norm_pow, norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_comm (4 / 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
    rw [norm_mul, norm_mul, norm_mul]
    have hcn : 0 ≤ G ^ (d + 1) * (d.factorial : ℝ) := mul_nonneg (pow_nonneg hG0.le _) (Nat.cast_nonneg _)
    calc ‖layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2)‖ *
          ‖y.1 0 ^ (κ - ℓ)‖ * ‖((layerLeadCoeff A : ℂ) * y.1 1 * (1 + Θ)) ^ ℓ‖ *
          ‖(y.1 2 * (1 + Θ)⁻¹) ^ d‖
        ≤ (G ^ (d + 1) * (d.factorial : ℝ)) * 1 * (1 + 2 * layerLeadCoeff A) ^ κ *
            ((4 / 3) * ‖y.1 2‖) ^ d := by
          apply mul_le_mul (mul_le_mul (mul_le_mul hc hp0 (norm_nonneg _) hcn) hpL
            (norm_nonneg _) (mul_nonneg hcn zero_le_one)) hpd (norm_nonneg _)
            (mul_nonneg (mul_nonneg hcn zero_le_one) (pow_nonneg (by linarith) _))
      _ = (1 + 2 * layerLeadCoeff A) ^ κ * (G ^ (d + 1) * (d.factorial : ℝ)) *
            ((4 / 3) * ‖y.1 2‖) ^ d := by ring
  unfold layerValue
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply le_of_eq
  push_cast
  ring

/-- The relative clock correction is bounded by the size of the ratio arguments and of `h₀`. -/
theorem norm_layerTheta_le {E : FlagChartExtension D} {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) (δ K₀ : ℝ) (hδ : ∀ t, ‖y.1 t‖ ≤ δ)
    (hK : ‖Y.clock.value y.2‖ ≤ K₀) :
    ‖layerTheta Y y‖ ≤ (∑ l, |layerRatioCoeff A l| + K₀) * δ := by
  unfold layerTheta
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ 0)
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∑ l : Fin m, (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)‖ ≤
      ∑ l, |layerRatioCoeff A l| * δ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hδ _) (abs_nonneg _)
  have h2 : ‖Y.clock.value y.2 * y.1 2‖ ≤ K₀ * δ := by
    rw [norm_mul]
    exact mul_le_mul hK (hδ 2) (norm_nonneg _) (le_trans (norm_nonneg _) hK)
  rw [add_mul, Finset.sum_mul]
  linarith

/-! ### One degree of a transition on the base chart -/

/-- The presentation of charge `κ` and inverse-clock degree `d` on the base chart data; its
extractions agree with those on the restricted chart data. -/
abbrev layerBasePres (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) (κ d : ℕ) : FlagPresentation (layerBaseExtension D) :=
  layerPresentation X C word (layerBaseChartData A) κ d

/-- **One-degree transition bound.** At points whose ordinary part lies in the base chart
within twice the chart radius, with bounded arguments in the enlarged box, all arguments not
extracted at band `j + 1` at most `ρ`, the current arguments at most `ρ / 4` and the shifted
arguments at most `W`, the transition of the band-`j` extraction of one charge and one degree
is bounded by its dropped monomials, with fixed `Cst, ρ, M`. Source: `07-regular.tex:478–509`. -/
theorem layer_degreeTransition_bound (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (j : ℕ) (hj : j < m)
    (α : Space j) (κ d : ℕ) (cut : ℝ) :
    ∃ Cst ρ M : ℝ, 0 ≤ Cst ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 ≤ M ∧
      ∀ (terms : Finset ℝ), (∀ a ∈ terms, a < cut) →
        (∀ a, a < cut → (∃ β, (layerBasePres X C word A κ d).Matches (j + 1) hj (Fin.snoc α a) β) →
          a ∈ terms) →
        ∀ (x : ComplexSpace (n + k)) (W : ℝ), 1 ≤ W →
          complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain →
          complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * layerChartRadius A) →
          layerBoundedPointAt (layerBaseChartData A) (complexOrdinaryPart x) ∈
            layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
          (∀ t, ¬ (layerBasePres X C word A κ d).Early (j + 1) t →
            ‖(layerBasePres X C word A κ d).argument t x‖ ≤ ρ) →
          (∀ t, (layerBasePres X C word A κ d).Current j t →
            ‖(layerBasePres X C word A κ d).argument t x‖ ≤ ρ / 4) →
          (∀ t, ‖(layerBasePres X C word A κ d).shifted (j + 1) t x‖ ≤ W) →
          ‖(layerBasePres X C word A κ d).extract j hj.le α x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales (layerBaseExtension D) x ⟨j, hj⟩) *
                (layerBasePres X C word A κ d).extract (j + 1) hj (Fin.snoc α a) x‖ ≤
            Cst * M * (W / ρ) ^ ((layerBasePres X C word A κ d).matchDegree j hj.le α +
                (layerBasePres X C word A κ d).transitionDegree j hj α cut + 1) *
              ∑ p ∈ (layerBasePres X C word A κ d).droppedPairs j hj α cut
                  ((layerBasePres X C word A κ d).transitionDegree j hj α cut),
                ‖Complex.exp (-((layerBasePres X C word A κ d).nodeExponent j hj (p.1 + p.2) : ℂ) *
                  flagScales (layerBaseExtension D) x ⟨j, hj⟩)‖ := by
  classical
  set P := layerBasePres X C word A κ d with hPdef
  obtain ⟨-, Cst, hCst, htrans⟩ := FlagPresentation.extract_transition_bound P j hj α cut
  have hρc : 0 < layerChartRadius A := layerChartRadius_pos A
  have h2ρc : 0 < 2 * layerChartRadius A := by linarith
  have hball : Metric.ball (complexify b) (2 * (2 * layerChartRadius A)) ⊆
      (layerBaseChartData A).ordinaryDomain := by
    rw [show 2 * (2 * layerChartRadius A) = 4 * layerChartRadius A by ring]
    exact ball_layerChartRadius A
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound (layerBaseChartData A) h2ρc hball
  set K₀' : ℝ := max K₀ 0 with hK₀'
  set Sr : ℝ := ∑ l, |layerRatioCoeff A l| with hSr
  have hSr0 : 0 ≤ Sr := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ρ : ℝ := min (1 / 2) (1 / (16 * (Sr + K₀' + 1))) with hρdef
  have hK₀'0 : 0 ≤ K₀' := le_max_right _ _
  have hden : 0 < 16 * (Sr + K₀' + 1) := by linarith
  have hρpos : 0 < ρ := lt_min (by norm_num) (div_pos one_pos hden)
  have hρhalf : ρ ≤ 1 / 2 := min_le_left _ _
  have hρsmall : ρ ≤ 1 / (16 * (Sr + K₀' + 1)) := min_le_right _ _
  set G := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose with hGdef
  have hG0 : 0 < G := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  set M : ℝ := (κ + 1 : ℝ) * (1 + 2 * layerLeadCoeff A) ^ κ * (G ^ (d + 1) * (d.factorial : ℝ)) *
    ((4 / 3) * 1) ^ d with hMdef
  have hA0 : 0 < layerLeadCoeff A := layerLeadCoeff_pos A
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
    (mul_nonneg (pow_nonneg hG0.le _) (Nat.cast_nonneg _))) (pow_nonneg (by norm_num) _)
  refine ⟨Cst, ρ, M, hCst, hρpos, by linarith, hM0, ?_⟩
  intro terms hterms hcover x W hW hord hordb hbox harg hcur hsh
  have hclock : ‖(layerBaseChartData A).clock.value (complexOrdinaryPart x)‖ ≤ K₀' :=
    (hK₀ _ (LayerChartData.mem_restrict_ordinaryDomain (layerBaseChartData A) _ h2ρc hord hordb)).trans
      (le_max_left _ _)
  have hpt : ∀ t, ‖(P.pointAt (j + 1) x).1 t‖ ≤ ρ := by
    intro t
    unfold FlagPresentation.pointAt
    by_cases hE : P.Early (j + 1) t
    · simp only [hE, if_true, norm_zero]
      exact hρpos.le
    · simp only [hE, if_false]
      exact harg t hE
  have hpoly : ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
      (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) → y ∈ P.room ∧ ‖P.value y‖ ≤ M := by
    intro y hy2 hy1
    have hy2' : y.2 = complexOrdinaryPart x := hy2
    have hyt : ∀ t : Fin (m + 3), ‖y.1 t‖ ≤ 2 * ρ := by
      intro t
      have := norm_le_insert' (y.1 t) ((P.pointAt (j + 1) x).1 t)
      linarith [hy1 t, hpt t]
    have hΘ : ‖layerTheta (layerBaseChartData A) y‖ ≤ 1 / 8 := by
      have h := norm_layerTheta_le (layerBaseChartData A) y (2 * ρ) K₀' hyt (by rw [hy2']; exact hclock)
      rw [← hSr] at h
      have hprod : (Sr + K₀') * (2 * ρ) ≤ 1 / 8 := by
        have h1 : (Sr + K₀') * ρ ≤ (Sr + K₀' + 1) * ρ :=
          mul_le_mul_of_nonneg_right (by linarith) hρpos.le
        have h2 : (Sr + K₀' + 1) * ρ ≤ (Sr + K₀' + 1) * (1 / (16 * (Sr + K₀' + 1))) :=
          mul_le_mul_of_nonneg_left hρsmall (by linarith)
        have hne : Sr + K₀' + 1 ≠ 0 := ne_of_gt (by linarith)
        have h3 : (Sr + K₀' + 1) * (1 / (16 * (Sr + K₀' + 1))) = 1 / 16 := by
          field_simp
        nlinarith
      exact h.trans hprod
    have hbox2 : layerBoundedPointAt (layerBaseChartData A) y.2 ∈ layerBoundedBox S (2 * B.amplitude)
        (2 * B.inputRadius) (2 * B.parameterRadius) := by
      rw [hy2']
      obtain ⟨g1, g2, g3, g4⟩ := hbox
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [norm_nonneg (layerBoundedPointAt (layerBaseChartData A) (complexOrdinaryPart x)).1]
      · linarith [norm_nonneg (layerBoundedPointAt (layerBaseChartData A) (complexOrdinaryPart x)).2.1]
      · linarith [norm_nonneg ((layerBoundedPointAt (layerBaseChartData A)
          (complexOrdinaryPart x)).2.2.1 - (S.base.stateCenter : ℂ))]
      · linarith [norm_nonneg ((layerBoundedPointAt (layerBaseChartData A)
          (complexOrdinaryPart x)).2.2.2 - complexify S.base.parameterCenter)]
    refine ⟨⟨by rw [hy2']; exact hord, hbox2, by linarith⟩, ?_⟩
    have hval := layerValue_norm_le X C word (layerBaseChartData A) κ d y (by rw [hy2']; exact hbox)
      ((hyt 0).trans (by linarith)) ((hyt 1).trans (by linarith)) (by linarith)
    have h2 : ‖y.1 (2 : Fin (m + 3))‖ ≤ 1 := (hyt 2).trans (by linarith)
    refine hval.trans ?_
    rw [hMdef]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
      (mul_nonneg (pow_nonneg hG0.le _) (Nat.cast_nonneg _)))
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h := htrans P.value P.analytic terms hterms hcover x M ρ W hρpos (by linarith) hW hpoly hcur hsh
  exact h

/-! ### Small arguments near a fringe point -/

/-- **Small arguments near a fringe point.** For a band `j` and a size `δ > 0` there are a
motion constant `C₀`, a radius share `ε₁ ≤ 1`, a real level `Rr`, a later ratio `ε` and bounds
`Kc, Wc` such that at every point `x₀` with the fringe facts of `layer_bandFringe` for `Rr` and
`ε` (side dominance with a weight `sW` at least the plan's) and every `x` with
`‖x - x₀‖ < ε₁ / (C₀ (Re Z_j)^2)^{m+1}`: the ordinary part of `x` lies in the base chart within
twice the chart radius, its bounded arguments lie in the enlarged box, the clock remainder is at
most `Kc`, the scales from `j` on move by at most `ε₁`, every small argument whose first index is
at least `j` has modulus at most `δ`, and every shifted argument from `j + 1` on is at most
`Wc exp (θ Re Z_j(x₀))` with `θ` the exponent mass over the plan's side weight.
Source: `07-regular.tex:478–509,535–557`; `02-flags.tex:581–634`. -/
theorem layer_fringeBall (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (j : Fin m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₀ ε₁ Rr ε Kc Wc : ℝ, 1 ≤ C₀ ∧ 0 < ε₁ ∧ ε₁ ≤ 1 ∧ 2 ≤ Rr ∧ 0 < ε ∧ 0 ≤ Kc ∧ 1 ≤ Wc ∧
      ∀ (x₀ : ComplexSpace (n + k)) (sW : ℝ),
        (layerRequestPlan X C hC A word R').working.minimumSideWeight ≤ sW →
        (∀ q, j ≤ q → Rr ≤ (flagScales (layerChartExtension A) x₀ q).re) →
        sW * (∑ q ∈ Finset.univ.filter (j < ·), (flagScales (layerChartExtension A) x₀ q).re) ≤
          (flagScales (layerChartExtension A) x₀ j).re →
        (∀ f l : Fin m, j < f → f < l →
          (flagScales (layerChartExtension A) x₀ l).re ≤ ε * (flagScales (layerChartExtension A) x₀ f).re) →
        (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤
          (flagScales (layerChartExtension A) x₀ j).re ^ 2) →
        complexOrdinaryPart x₀ ∈ layerInitialPlanRoom X C hC A word R' →
        ∀ x, ‖x - x₀‖ < ε₁ / (C₀ * (flagScales (layerChartExtension A) x₀ j).re ^ 2) ^ (m + 1) →
          complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain ∧
          complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * layerChartRadius A) ∧
          layerBoundedPointAt (layerBaseChartData A) (complexOrdinaryPart x) ∈
            layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
          ‖(layerBaseChartData A).clock.value (complexOrdinaryPart x)‖ ≤ Kc ∧
          (∀ l, j ≤ l → ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖ ≤ ε₁) ∧
          (∀ s : Fin (m + 3), j.val ≤ flagFirstIndex (layerExponent A s) →
            ‖(layerBasePres X C word A 0 0).argument s x‖ ≤ δ) ∧
          (∀ s : Fin (m + 3), ‖(layerBasePres X C word A 0 0).shifted (j.val + 1) s x‖ ≤
            Wc * Real.exp ((∑ t : Fin (m + 3), ∑ l, |layerExponent A t l|) /
              (layerRequestPlan X C hC A word R').working.minimumSideWeight *
                (flagScales (layerChartExtension A) x₀ j).re)) := by
  classical
  set Yb := layerBaseChartData A with hYb
  have hρc : 0 < layerChartRadius A := layerChartRadius_pos A
  have h2ρc : 0 < 2 * layerChartRadius A := by linarith
  have hball : Metric.ball (complexify b) (2 * (2 * layerChartRadius A)) ⊆ Yb.ordinaryDomain := by
    rw [show 2 * (2 * layerChartRadius A) = 4 * layerChartRadius A by ring]
    exact ball_layerChartRadius A
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound Yb h2ρc hball
  obtain ⟨Kf, hKf⟩ := exists_layerFactor_restrict_bound Yb h2ρc hball
  obtain ⟨C₀, hC₀, hmot⟩ := layerLatePoint_motion (D := D) A
  set mass : ℝ := ∑ t : Fin (m + 3), ∑ l, |layerExponent A t l| with hmass
  have hmass0 : 0 ≤ mass := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpos : ∀ s : Fin (m + 3), 0 < exponentOfCoordinates m (layerExponent A s) :=
    layerExponent_positive A
  set coord : Fin (m + 3) → ℝ := fun s =>
    layerExponent A s ⟨flagFirstIndex (layerExponent A s), flagFirstIndex_lt_of_pos (hpos s)⟩ with hcoord
  have hcoord_pos : ∀ s, 0 < coord s := fun s => exponent_pos_at_flagFirstIndex (hpos s)
  have hne : (Finset.univ : Finset (Fin (m + 3))).Nonempty := Finset.univ_nonempty
  set μ : ℝ := Finset.univ.inf' hne coord with hμ
  have hμpos : 0 < μ := (Finset.lt_inf'_iff hne).mpr fun s _ => hcoord_pos s
  have hμle : ∀ s, μ ≤ coord s := fun s => Finset.inf'_le coord (Finset.mem_univ s)
  set sP : ℝ := layerPresentationSideWeight A with hsP
  have hsP0 : 0 ≤ sP := layerPresentationSideWeight_nonneg A
  set ε : ℝ := 1 / (sP + 1) with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; exact div_pos one_pos (by linarith)
  have hεP : ε * sP ≤ 1 := by
    rw [hεdef, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  set Kf' : ℝ := max Kf 0 with hKf'
  have hKf'0 : 0 ≤ Kf' := le_max_right _ _
  set L₀ : ℝ := max 0 (Real.log ((Kf' + 1) / δ)) with hL₀
  have hL₀0 : 0 ≤ L₀ := le_max_left _ _
  have hL₀small : (Kf' + 1) * Real.exp (-L₀) ≤ δ := by
    have hq : 0 < (Kf' + 1) / δ := div_pos (by linarith) hδ
    have hne : Kf' + 1 ≠ 0 := ne_of_gt (by linarith)
    have h1 : Real.exp (-L₀) ≤ δ / (Kf' + 1) := by
      calc Real.exp (-L₀) ≤ Real.exp (-Real.log ((Kf' + 1) / δ)) :=
            Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
        _ = δ / (Kf' + 1) := by rw [Real.exp_neg, Real.exp_log hq, inv_div]
    calc (Kf' + 1) * Real.exp (-L₀) ≤ (Kf' + 1) * (δ / (Kf' + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = δ := by field_simp
  set Rr : ℝ := max 2 ((4 / 3) * (mass + L₀) / μ) with hRr
  have hRr2 : 2 ≤ Rr := le_max_left _ _
  have hRrμ : mass + L₀ ≤ (3 / 4) * (μ * Rr) := by
    have h := le_max_right 2 ((4 / 3) * (mass + L₀) / μ)
    rw [← hRr] at h
    have h' : (4 / 3) * (mass + L₀) ≤ Rr * μ := (div_le_iff₀ hμpos).mp h
    have hc : Rr * μ = μ * Rr := mul_comm _ _
    linarith
  set ε₁ : ℝ := min 1 (min B.amplitude (min B.inputRadius B.parameterRadius) / 2) with hε₁
  have hε₁pos : 0 < ε₁ :=
    lt_min one_pos (div_pos (lt_min B.amplitude_positive (lt_min B.input_positive B.parameter_positive))
      two_pos)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁a : ε₁ ≤ B.amplitude / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hε₁i : ε₁ ≤ B.inputRadius / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
  have hε₁p : ε₁ ≤ B.parameterRadius / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
  set Wc : ℝ := max 1 (Kf' * Real.exp mass) with hWc
  refine ⟨C₀, ε₁, Rr, ε, max K₀ 0, Wc, hC₀, hε₁pos, hε₁1, hRr2, hεpos, le_max_right _ _,
    le_max_left _ _, ?_⟩
  intro x₀ sW hsW hReGe hside hratio hnorm hplan x hx
  set Z₀ := flagScales (layerChartExtension A) x₀ with hZ₀
  set Rej : ℝ := (Z₀ j).re with hRej
  have hRej2 : 2 ≤ Rej := (hRr2.trans (hReGe j le_rfl))
  have hW1 : 1 ≤ Rej ^ 2 := by nlinarith
  have hswPlan : 0 < (layerRequestPlan X C hC A word R').working.minimumSideWeight :=
    (layerRequestPlan X C hC A word R').working.minimumSideWeight_positive
  have hsWpos : 0 < sW := lt_of_lt_of_le hswPlan hsW
  -- the ordinary part of `x₀`
  have hbox0 : complexOrdinaryPart x₀ ∈ layerBoxRoom B (layerChartData A) := hplan.1
  have hdom0 := (LayerChartData.restrict_ordinaryDomain (layerBaseChartData A) (layerChartRadius A) hρc) hbox0.1
  obtain ⟨hdom, hball2, hbmove, -, -, hsmove, hfmove⟩ :=
    hmot j (Rej ^ 2) ε₁ hW1 hε₁pos hε₁1 x₀ x hdom0.2 (fun l hl => hnorm l hl) hx
  have hordR : complexOrdinaryPart x ∈ (Yb.restrict (2 * layerChartRadius A) h2ρc).ordinaryDomain :=
    LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρc hdom hball2
  have hfac : ∀ s, ‖layerFactor Yb s (complexOrdinaryPart x)‖ ≤ Kf' :=
    fun s => (hKf _ hordR s).trans (le_max_left _ _)
  -- the bounded point
  have hbox32 : layerBoundedPointAt Yb (complexOrdinaryPart x) ∈
      layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
    have hm0 : 0 ≤ layerBoxMargin B A := le_max_left 0 _
    obtain ⟨g1, g2, g3, g4⟩ := hbox0.2
    set w := layerBoundedPointAt Yb (complexOrdinaryPart x) with hw
    set w₀ := layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀) with hw₀
    have hww : ‖w - w₀‖ ≤ ε₁ := hbmove
    have e1 : ‖w.1 - w₀.1‖ ≤ ε₁ := (norm_fst_le (w - w₀)).trans hww
    have e2 : ‖w.2.1 - w₀.2.1‖ ≤ ε₁ :=
      ((norm_fst_le (w - w₀).2).trans (norm_snd_le (w - w₀))).trans hww
    have e3 : ‖w.2.2.1 - w₀.2.2.1‖ ≤ ε₁ :=
      (((norm_fst_le (w - w₀).2.2).trans (norm_snd_le (w - w₀).2)).trans (norm_snd_le (w - w₀))).trans hww
    have e4 : ‖w.2.2.2 - w₀.2.2.2‖ ≤ ε₁ :=
      (((norm_snd_le (w - w₀).2.2).trans (norm_snd_le (w - w₀).2)).trans (norm_snd_le (w - w₀))).trans hww
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := norm_le_insert' w.1 w₀.1
      linarith
    · have := norm_le_insert' w.2.1 w₀.2.1
      linarith
    · have h := norm_add_le (w.2.2.1 - w₀.2.2.1) (w₀.2.2.1 - (S.base.stateCenter : ℂ))
      rw [sub_add_sub_cancel] at h
      linarith
    · have h := norm_add_le (w.2.2.2 - w₀.2.2.2) (w₀.2.2.2 - complexify S.base.parameterCenter)
      rw [sub_add_sub_cancel] at h
      linarith
  -- real parts of the scales from `j` on at `x`
  have hRe : ∀ l, j ≤ l → |(flagScales (layerBaseExtension D) x l).re - (Z₀ l).re| ≤ ε₁ := by
    intro l hl
    have h := hsmove l hl
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h
  refine ⟨hdom, hball2, hbox32, (hK₀ _ hordR).trans (le_max_left _ _), hsmove, ?_, ?_⟩
  · -- small arguments
    intro s hs
    have hsP' := le_layerPresentationSideWeight A s (flagFirstIndex_lt_of_pos (hpos s))
    rw [← hsP] at hsP'
    have hνf : 0 < layerExponent A s
        ⟨flagFirstIndex (layerExponent A s), flagFirstIndex_lt_of_pos (hpos s)⟩ := hcoord_pos s
    have hμf : μ ≤ layerExponent A s
        ⟨flagFirstIndex (layerExponent A s), flagFirstIndex_lt_of_pos (hpos s)⟩ := hμle s
    have hmassν : ∑ l, |layerExponent A s l| ≤ mass :=
      Finset.single_le_sum (f := fun t => ∑ l, |layerExponent A t l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    have hsPW : sP ≤ sW := by
      have h := layerRequestPlan_sideWeight X C hC A word R'
      rw [← hsP] at h
      have h0 := layerPlanSideWeight_nonneg A
      linarith
    set ν := layerExponent A s with hν
    set f : Fin m := ⟨flagFirstIndex ν, flagFirstIndex_lt_of_pos (hpos s)⟩ with hf
    have hjf : j ≤ f := Fin.le_def.mpr hs
    have hzero : ∀ l : Fin m, l < f → ν l = 0 := fun l hl => exponent_eq_zero_of_lt_flagFirstIndex l hl
    have hsPs : 4 * ∑ l, |if l = f then 0 else ν l / ν f| ≤ sP := by linarith
    have hlow := exponent_sum_lower ν (fun l => (Z₀ l).re) j f hjf hzero hνf sP sW ε hsPs hsPW hsWpos
      (fun l hl => le_trans (by linarith) (hReGe l hl)) hside hratio hεpos.le hεP
    beta_reduce at hlow
    have hpert : ∑ l, ν l * (Z₀ l).re - mass * ε₁ ≤ ∑ l, ν l * (flagScales (layerBaseExtension D) x l).re := by
      have hterm : ∀ l, ν l * (Z₀ l).re - |ν l| * ε₁ ≤ ν l * (flagScales (layerBaseExtension D) x l).re := by
        intro l
        by_cases hl : l < f
        · rw [hzero l hl]
          simp
        · have hjl : j ≤ l := le_trans hjf (not_lt.mp hl)
          have h := hRe l hjl
          have h2 : |ν l * ((flagScales (layerBaseExtension D) x l).re - (Z₀ l).re)| ≤ |ν l| * ε₁ := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
          have h3 := neg_abs_le (ν l * ((flagScales (layerBaseExtension D) x l).re - (Z₀ l).re))
          nlinarith
      have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) => hterm l
      have hrw : ∑ l, (ν l * (Z₀ l).re - |ν l| * ε₁) = ∑ l, ν l * (Z₀ l).re - (∑ l, |ν l|) * ε₁ := by
        rw [Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hrw] at hsum
      have : (∑ l, |ν l|) * ε₁ ≤ mass * ε₁ := mul_le_mul_of_nonneg_right hmassν hε₁pos.le
      linarith
    have hfRe : Rr ≤ (Z₀ f).re := hReGe f hjf
    have hL : L₀ ≤ ∑ l, ν l * (flagScales (layerBaseExtension D) x l).re := by
      have h1 : μ * Rr ≤ ν f * (Z₀ f).re :=
        mul_le_mul hμf hfRe (by linarith) hνf.le
      have h2 : mass * ε₁ ≤ mass := by nlinarith
      linarith
    have harg := FlagPresentation.norm_argument_le (layerBasePres X C word A 0 0) s x (Kf' + 1) L₀
      ((hfac s).trans (by linarith)) hL
    exact harg.trans hL₀small
  · -- shifted arguments
    intro s
    have hmassν : ∑ l, |layerExponent A s l| ≤ mass :=
      Finset.single_le_sum (f := fun t => ∑ l, |layerExponent A t l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    set ν := layerExponent A s with hν
    set Splus : ℝ := ∑ q ∈ Finset.univ.filter (j < ·), (Z₀ q).re with hSplus
    have hSplus0 : 0 ≤ Splus :=
      Finset.sum_nonneg fun q hq => le_trans (by linarith) (hReGe q (le_of_lt (Finset.mem_filter.mp hq).2))
    have hSplusLe : Splus ≤ Rej / (layerRequestPlan X C hC A word R').working.minimumSideWeight := by
      rw [le_div_iff₀ hswPlan]
      have h1 : Splus * (layerRequestPlan X C hC A word R').working.minimumSideWeight ≤ Splus * sW :=
        mul_le_mul_of_nonneg_left hsW hSplus0
      linarith [mul_comm sW Splus]
    have hterm : ∀ l : Fin m, -(|ν l| * Splus) - |ν l| * ε₁ ≤
        (if j.val + 1 ≤ l.val then ν l * (flagScales (layerBaseExtension D) x l).re else 0) := by
      intro l
      by_cases hl : j.val + 1 ≤ l.val
      · rw [if_pos hl]
        have hjl : j < l := Fin.lt_def.mpr (by omega)
        have hl0 : 0 ≤ (Z₀ l).re := le_trans (by linarith) (hReGe l hjl.le)
        have hlS : (Z₀ l).re ≤ Splus :=
          Finset.single_le_sum (f := fun q => (Z₀ q).re)
            (fun q hq => le_trans (by linarith) (hReGe q (le_of_lt (Finset.mem_filter.mp hq).2)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩)
        have h := hRe l hjl.le
        have hx0 : 0 ≤ (flagScales (layerBaseExtension D) x l).re := by
          have := (abs_le.mp h).1
          have := hReGe l hjl.le
          linarith
        have hxle : (flagScales (layerBaseExtension D) x l).re ≤ Splus + ε₁ := by
          have := (abs_le.mp h).2
          linarith
        have h4 : |ν l * (flagScales (layerBaseExtension D) x l).re| ≤ |ν l| * (Splus + ε₁) := by
          rw [abs_mul, abs_of_nonneg hx0]
          exact mul_le_mul_of_nonneg_left hxle (abs_nonneg _)
        have h5 := neg_abs_le (ν l * (flagScales (layerBaseExtension D) x l).re)
        nlinarith
      · rw [if_neg hl]
        have := abs_nonneg (ν l)
        nlinarith
    have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) => hterm l
    have hrw : ∑ l, (-(|ν l| * Splus) - |ν l| * ε₁) = -((∑ l, |ν l|) * Splus) - (∑ l, |ν l|) * ε₁ := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul]
    rw [hrw] at hsum
    have hlow : -(mass * (Rej / (layerRequestPlan X C hC A word R').working.minimumSideWeight)) - mass ≤
        ∑ l : Fin m, (if j.val + 1 ≤ l.val then ν l * (flagScales (layerBaseExtension D) x l).re else 0) := by
      have h1 : (∑ l, |ν l|) * Splus ≤ mass * (Rej / (layerRequestPlan X C hC A word R').working.minimumSideWeight) :=
        mul_le_mul hmassν hSplusLe hSplus0 hmass0
      have h2 : (∑ l, |ν l|) * ε₁ ≤ mass := by
        have hs0 : 0 ≤ ∑ l, |ν l| := Finset.sum_nonneg fun l _ => abs_nonneg (ν l)
        calc (∑ l, |ν l|) * ε₁ ≤ (∑ l, |ν l|) * 1 := mul_le_mul_of_nonneg_left hε₁1 hs0
          _ ≤ mass := by linarith
      linarith
    unfold FlagPresentation.shifted
    rw [norm_mul, norm_flagShiftFrom_eq]
    have hfs : ‖(layerBasePres X C word A 0 0).factor s (complexOrdinaryPart x)‖ ≤ Kf' := hfac s
    have hexp : Real.exp (-∑ l : Fin m, if j.val + 1 ≤ l.val then
        (layerBasePres X C word A 0 0).exponent s l * (flagScales (layerBaseExtension D) x l).re else 0) ≤
        Real.exp mass * Real.exp (mass / (layerRequestPlan X C hC A word R').working.minimumSideWeight * Rej) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hre : mass / (layerRequestPlan X C hC A word R').working.minimumSideWeight * Rej =
          mass * (Rej / (layerRequestPlan X C hC A word R').working.minimumSideWeight) := by ring
      rw [hre]
      change -∑ l : Fin m, (if j.val + 1 ≤ l.val then ν l * (flagScales (layerBaseExtension D) x l).re else 0) ≤ _
      linarith
    calc Real.exp (-∑ l : Fin m, if j.val + 1 ≤ l.val then
          (layerBasePres X C word A 0 0).exponent s l * (flagScales (layerBaseExtension D) x l).re else 0) *
          ‖(layerBasePres X C word A 0 0).factor s (complexOrdinaryPart x)‖
        ≤ (Real.exp mass * Real.exp (mass / (layerRequestPlan X C hC A word R').working.minimumSideWeight * Rej)) * Kf' :=
          mul_le_mul hexp hfs (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = (Kf' * Real.exp mass) * Real.exp (mass / (layerRequestPlan X C hC A word R').working.minimumSideWeight * Rej) := by ring
      _ ≤ Wc * Real.exp (mass / (layerRequestPlan X C hC A word R').working.minimumSideWeight * Rej) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Hilbert16.OneRateLayers
