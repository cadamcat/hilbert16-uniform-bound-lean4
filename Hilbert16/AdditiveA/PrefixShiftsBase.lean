import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
import Hilbert16.Retest.PrefixSupport
/-!
# Prefix data of an additive charge dispersal, first part: presentation, bins, small arguments

The geometric presentation of the small arguments of the two clocks, smooth bins of the outer
and inner anchors, the prefactor shifts of the prefix values and the retained child exponents.
Source: `06-additive.tex:1209–1300,1420–1430`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section SmoothBins

def powInvGlue (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then x⁻¹ ^ k * Real.exp (-x⁻¹) else 0

lemma powInvGlue_nonneg (k : ℕ) (x : ℝ) : 0 ≤ powInvGlue k x := by
  unfold powInvGlue
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]; positivity
  · rw [ite_eq_right hx]

lemma powInvGlue_pos_zero {x : ℝ} (hx : 0 < x) : 0 < powInvGlue 0 x := by
  unfold powInvGlue
  rw [ite_eq_left hx]
  positivity

lemma powInvGlue_eq_zero_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    powInvGlue k x = 0 := by
  unfold powInvGlue
  exact ite_eq_right (not_lt.mpr hx)

lemma powInvGlue_bound (k : ℕ) {x : ℝ} (hx : 0 < x) :
    x⁻¹ ^ (k + 1) * Real.exp (-x⁻¹) ≤ ((k + 2 : ℝ) ^ (k + 2)) * x := by
  have hm : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have h1 : x⁻¹ / (k + 2 : ℝ) ≤ Real.exp (x⁻¹ / (k + 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (x⁻¹ / (k + 2 : ℝ))]
  have h2 : (x⁻¹ / (k + 2 : ℝ)) ^ (k + 2) ≤ Real.exp x⁻¹ := by
    calc (x⁻¹ / (k + 2 : ℝ)) ^ (k + 2)
      _ ≤ (Real.exp (x⁻¹ / (k + 2 : ℝ))) ^ (k + 2) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (((k + 2 : ℕ) : ℝ) * (x⁻¹ / (k + 2 : ℝ))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp x⁻¹ := by
          push_cast
          rw [mul_div_cancel₀ _ hm.ne']
  have h3 : (x⁻¹ / (k + 2 : ℝ)) ^ (k + 2) * Real.exp (-x⁻¹) ≤ 1 := by
    calc (x⁻¹ / (k + 2 : ℝ)) ^ (k + 2) * Real.exp (-x⁻¹)
      _ ≤ Real.exp x⁻¹ * Real.exp (-x⁻¹) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have heq : x⁻¹ ^ (k + 1) * Real.exp (-x⁻¹) =
      (((k + 2 : ℝ) ^ (k + 2)) * x) * ((x⁻¹ / (k + 2 : ℝ)) ^ (k + 2) * Real.exp (-x⁻¹)) := by
    have hxk : x * (x⁻¹ ^ (k + 1) * x⁻¹) = x⁻¹ ^ (k + 1) := by
      rw [mul_comm (x⁻¹ ^ (k + 1)) x⁻¹, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
    have hmp : (k + 2 : ℝ) ^ (k + 2) ≠ 0 := pow_ne_zero _ hm.ne'
    rw [div_pow, pow_succ x⁻¹ (k + 1)]
    calc x⁻¹ ^ (k + 1) * Real.exp (-x⁻¹)
      _ = (x * (x⁻¹ ^ (k + 1) * x⁻¹)) * Real.exp (-x⁻¹) := by rw [hxk]
      _ = (((k + 2 : ℝ) ^ (k + 2)) * x) *
            ((x⁻¹ ^ (k + 1) * x⁻¹ / (k + 2 : ℝ) ^ (k + 2)) * Real.exp (-x⁻¹)) := by
          field_simp [hmp]
  rw [heq]
  exact mul_le_of_le_one_right (by positivity) h3

lemma hasDerivAt_powInvGlue (k : ℕ) (x : ℝ) :
    HasDerivAt (powInvGlue k)
      (powInvGlue (k + 2) x - (k : ℝ) * powInvGlue (k + 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [powInvGlue_eq_zero_of_nonpos _ hx.le, powInvGlue_eq_zero_of_nonpos _ hx.le,
      mul_zero, sub_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using powInvGlue_eq_zero_of_nonpos k hy.le
  · rw [powInvGlue_eq_zero_of_nonpos _ le_rfl, powInvGlue_eq_zero_of_nonpos _ le_rfl,
      mul_zero, sub_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ => ((k + 2 : ℝ) ^ (k + 2)) * ‖t‖) (fun t => ?_) ?_
    · by_cases ht : 0 < t
      · have hp0 : powInvGlue k 0 = 0 := powInvGlue_eq_zero_of_nonpos k le_rfl
        have hpt : powInvGlue k (0 + t) = t⁻¹ ^ k * Real.exp (-t⁻¹) := by
          rw [zero_add]; unfold powInvGlue; exact ite_eq_left ht
        have hval : t⁻¹ • (powInvGlue k (0 + t) - powInvGlue k 0) =
            t⁻¹ ^ (k + 1) * Real.exp (-t⁻¹) := by
          rw [hp0, hpt, sub_zero, smul_eq_mul]; ring
        rw [hval, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ht.le]
        exact powInvGlue_bound k ht
      · have ht_le : t ≤ 0 := not_lt.mp ht
        rw [zero_add, powInvGlue_eq_zero_of_nonpos k le_rfl,
          powInvGlue_eq_zero_of_nonpos k ht_le, sub_self, smul_zero, norm_zero]
        positivity
    · have hcont : Continuous (fun t : ℝ => ((k + 2 : ℝ) ^ (k + 2)) * ‖t‖) :=
        continuous_const.mul continuous_norm
      have ht0 : Tendsto (fun t : ℝ => ((k + 2 : ℝ) ^ (k + 2)) * ‖t‖) (nhds 0) (nhds 0) := by
        simpa using hcont.tendsto 0
      exact ht0.mono_left nhdsWithin_le_nhds
  · have hpos_eq : powInvGlue k =ᶠ[nhds x] fun y => y⁻¹ ^ k * Real.exp (-y⁻¹) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      unfold powInvGlue; exact ite_eq_left hy
    refine HasDerivAt.congr_of_eventuallyEq ?_ hpos_eq
    have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    have hexp0 := HasDerivAt.comp x (Real.hasDerivAt_exp (-x⁻¹)) hinv.neg
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹))
        (Real.exp (-x⁻¹) * - -(x ^ 2)⁻¹) x := hexp0
    cases k with
    | zero =>
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero]
        refine hexp.congr_deriv ?_
        unfold powInvGlue; rw [ite_eq_left hx, ← inv_pow]
        ring
    | succ m =>
        have hpow : HasDerivAt (fun y : ℝ => y⁻¹ ^ (m + 1))
            ((((m + 1 : ℕ) : ℝ) * x⁻¹ ^ m) * (-(x ^ 2)⁻¹)) x := hinv.pow (m + 1)
        refine (hpow.mul hexp).congr_deriv ?_
        unfold powInvGlue; rw [ite_eq_left hx, ite_eq_left hx, ← inv_pow]
        ring

lemma contDiff_powInvGlue_nat : ∀ (d : ℕ) (k : ℕ), ContDiff ℝ (d : ℕ∞) (powInvGlue k)
  | 0, k =>
      contDiff_zero.mpr (show Differentiable ℝ (powInvGlue k) from
        fun x => (hasDerivAt_powInvGlue k x).differentiableAt).continuous
  | d + 1, k => by
      change ContDiff ℝ ((((d : ℕ∞) : WithTop ℕ∞)) + 1) (powInvGlue k)
      refine (contDiff_succ_iff_deriv (n := ((d : ℕ∞) : WithTop ℕ∞))).mpr
        ⟨fun x => (hasDerivAt_powInvGlue k x).differentiableAt,
          (fun h => absurd h WithTop.coe_ne_top), ?_⟩
      have hderiv : deriv (powInvGlue k) =
          fun x => powInvGlue (k + 2) x - (k : ℝ) * powInvGlue (k + 1) x :=
        funext fun x => (hasDerivAt_powInvGlue k x).deriv
      rw [hderiv]
      exact (contDiff_powInvGlue_nat d (k + 2)).sub
        (contDiff_const.mul (contDiff_powInvGlue_nat d (k + 1)))

lemma contDiff_powInvGlue (r : ℕ∞) (k : ℕ) : ContDiff ℝ r (powInvGlue k) :=
  (contDiff_infty.mpr fun d => contDiff_powInvGlue_nat d k).of_le
    (WithTop.coe_le_coe.mpr le_top)

def smoothStep (u : ℝ) : ℝ :=
  powInvGlue 0 u / (powInvGlue 0 u + powInvGlue 0 (1 - u))

lemma smoothStep_denom_pos (u : ℝ) : 0 < powInvGlue 0 u + powInvGlue 0 (1 - u) := by
  by_cases hu : 0 < u
  · exact add_pos_of_pos_of_nonneg (powInvGlue_pos_zero hu) (powInvGlue_nonneg 0 _)
  · exact add_pos_of_nonneg_of_pos (powInvGlue_nonneg 0 _) (powInvGlue_pos_zero (by linarith))

lemma contDiff_smoothStep (r : ℕ∞) : ContDiff ℝ r smoothStep :=
  (contDiff_powInvGlue r 0).div
    ((contDiff_powInvGlue r 0).add
      ((contDiff_powInvGlue r 0).comp (contDiff_const.sub contDiff_id)))
    fun u => (smoothStep_denom_pos u).ne'

lemma smoothStep_nonneg (u : ℝ) : 0 ≤ smoothStep u :=
  div_nonneg (powInvGlue_nonneg 0 u) (smoothStep_denom_pos u).le

lemma smoothStep_le_one (u : ℝ) : smoothStep u ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (powInvGlue_nonneg 0 (1 - u)))
    (smoothStep_denom_pos u).le

lemma smoothStep_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : smoothStep u = 0 := by
  unfold smoothStep
  rw [powInvGlue_eq_zero_of_nonpos 0 hu, zero_div]

lemma smoothStep_eq_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : smoothStep u = 1 := by
  unfold smoothStep
  rw [powInvGlue_eq_zero_of_nonpos 0 (by linarith : 1 - u ≤ 0), add_zero]
  exact div_self (powInvGlue_pos_zero (by linarith : 0 < u)).ne'

def binBump (u : ℝ) : ℝ :=
  smoothStep (u + 1) - smoothStep u

lemma contDiff_binBump (r : ℕ∞) : ContDiff ℝ r binBump :=
  ((contDiff_smoothStep r).comp (contDiff_id.add contDiff_const)).sub (contDiff_smoothStep r)

lemma binBump_nonneg (u : ℝ) : 0 ≤ binBump u := by
  unfold binBump
  by_cases hu : u ≤ 0
  · rw [smoothStep_eq_zero_of_nonpos hu, sub_zero]
    exact smoothStep_nonneg _
  · rw [smoothStep_eq_one_of_one_le (by linarith : 1 ≤ u + 1)]
    linarith [smoothStep_le_one u]

lemma binBump_le_one (u : ℝ) : binBump u ≤ 1 := by
  have h1 := smoothStep_le_one (u + 1)
  have h2 := smoothStep_nonneg u
  unfold binBump
  linarith

lemma binBump_eq_zero_of_le_neg_one {u : ℝ} (hu : u ≤ -1) : binBump u = 0 := by
  unfold binBump
  rw [smoothStep_eq_zero_of_nonpos (by linarith), smoothStep_eq_zero_of_nonpos (by linarith),
    sub_self]

lemma binBump_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : binBump u = 0 := by
  unfold binBump
  rw [smoothStep_eq_one_of_one_le (by linarith), smoothStep_eq_one_of_one_le hu, sub_self]

lemma binBump_support_bounds {u : ℝ} {p : ℤ} (h : binBump (u - p) ≠ 0) :
    (p : ℝ) - 1 < u ∧ u < (p : ℝ) + 1 := by
  constructor
  · by_contra hle
    exact h (binBump_eq_zero_of_le_neg_one (by linarith))
  · by_contra hge
    exact h (binBump_eq_zero_of_one_le (by linarith))

lemma binBump_eq_zero_outside_window {p₀ p : ℤ} {v : ℝ}
    (hv1 : (p₀ : ℝ) - 1 / 2 < v) (hv2 : v < (p₀ : ℝ) + 3 / 2)
    (hp : p ∉ Finset.Icc (p₀ - 1) (p₀ + 2)) :
    binBump (v - p) = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hp
  rcases hp with hp | hp
  · have hp' : (p : ℝ) ≤ (p₀ : ℝ) - 2 := by exact_mod_cast (by omega : p ≤ p₀ - 2)
    exact binBump_eq_zero_of_one_le (by linarith)
  · have hp' : (p₀ : ℝ) + 3 ≤ (p : ℝ) := by exact_mod_cast (by omega : p₀ + 3 ≤ p)
    exact binBump_eq_zero_of_le_neg_one (by linarith)

lemma finsum_binBump_mul {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (u : ℝ) (f : ℤ → α) :
    (∑ᶠ p : ℤ, binBump (u - p) • f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) • f p := by
  have hu1 : (⌊u⌋ : ℝ) - 1 / 2 < u := by linarith [Int.floor_le u]
  have hu2 : u < (⌊u⌋ : ℝ) + 3 / 2 := by linarith [Int.lt_floor_add_one u]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2))]
  intro p hp
  rw [Function.mem_support] at hp
  by_contra hnot
  rw [binBump_eq_zero_outside_window hu1 hu2 hnot, zero_smul] at hp
  exact hp rfl

lemma finsum_binBump_eq_one (u : ℝ) : (∑ᶠ p : ℤ, binBump (u - p)) = 1 := by
  have h := finsum_binBump_mul u (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [h]
  let p₀ : ℤ := ⌊u⌋
  have hfloor : (p₀ : ℝ) ≤ u := Int.floor_le u
  have hlt : u < (p₀ : ℝ) + 1 := Int.lt_floor_add_one u
  have hIcc : Finset.Icc (p₀ - 1) (p₀ + 2) =
      ({p₀ - 1, p₀, p₀ + 1, p₀ + 2} : Finset ℤ) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  change ∑ p ∈ Finset.Icc (p₀ - 1) (p₀ + 2), binBump (u - p) = 1
  rw [hIcc]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.sum_singleton]
  have h_m1 : binBump (u - ↑(p₀ - 1)) = 0 := by
    apply binBump_eq_zero_of_one_le
    push_cast
    linarith
  have h_p2 : binBump (u - ↑(p₀ + 2)) = 0 := by
    apply binBump_eq_zero_of_le_neg_one
    push_cast
    linarith
  rw [h_m1, h_p2, zero_add, add_zero]
  unfold binBump
  push_cast
  have hs1 : smoothStep (u - p₀ + 1) = 1 :=
    smoothStep_eq_one_of_one_le (by linarith)
  have hs0 : smoothStep (u - (p₀ + 1)) = 0 :=
    smoothStep_eq_zero_of_nonpos (by linarith)
  have hmid : u - (p₀ + 1) + 1 = u - p₀ := by ring
  rw [hmid, hs1, hs0]
  ring

end SmoothBins

section ClockStructure

theorem exponent_positive_of_leading_local :
    ∀ (d : ℕ) (v : Space d) (j : Fin d), 0 < v j →
      (∀ l, l < j → v l = 0) → 0 < exponentOfCoordinates d v := by
  intro d
  induction d with
  | zero =>
      intro _ j
      exact Fin.elim0 j
  | succ d ih =>
      intro v j hj hbefore
      change toLex (0, 0) < toLex (v 0, exponentOfCoordinates d (Fin.tail v))
      by_cases hj0 : j = 0
      · subst j
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hj)
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun hval => hj0 (Fin.ext hval)
        have hhead : v 0 = 0 := hbefore 0 (by simpa using hjpos)
        let j' : Fin d := ⟨j.val - 1, by omega⟩
        have hj' : j'.succ = j := Fin.ext (by simp [j']; omega)
        have htailpos : 0 < (Fin.tail v) j' := by simpa [Fin.tail, hj'] using hj
        have htailbefore : ∀ l, l < j' → (Fin.tail v) l = 0 := fun l hl =>
          hbefore l.succ (by rw [← hj']; exact Fin.succ_lt_succ_iff.mpr hl)
        rw [hhead]
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, ih (Fin.tail v) j' htailpos htailbefore⟩)

theorem exponent_leading_of_positive_local :
    ∀ {d : ℕ} (v : Space d), 0 < exponentOfCoordinates d v →
      ∃ j, 0 < v j ∧ ∀ l, l < j → v l = 0 := by
  intro d
  induction d with
  | zero =>
      intro v hv
      exact False.elim (lt_irrefl (0 : Retest.FlagExponent 0) hv)
  | succ d ih =>
      intro v hv
      have hsplit := Prod.Lex.lt_iff.mp hv
      have hzero : ofLex (0 : Retest.FlagExponent (d + 1)) =
          ((0 : ℝ), (0 : Retest.FlagExponent d)) := rfl
      simp only [hzero, exponentOfCoordinates, ofLex_toLex] at hsplit
      rcases hsplit with hhead | ⟨hhead, htail⟩
      · exact ⟨0, hhead, fun l hl => (Nat.not_lt_zero l.val (Fin.lt_def.mp hl)).elim⟩
      · obtain ⟨j', hj'pos, hj'zero⟩ := ih (Fin.tail v) htail
        refine ⟨j'.succ, hj'pos, fun l hl => ?_⟩
        cases l using Fin.cases with
        | zero => exact hhead.symm
        | succ l' => exact hj'zero l' (Fin.succ_lt_succ_iff.mp hl)

theorem flag_exponent_positive_local (A : FlagSequence F) (v : Space m)
    (h : Tendsto (fun q => ∑ j, v j * A.scale q j) atTop atTop) :
    0 < exponentOfCoordinates m v := by
  classical
  have hv : v ≠ 0 := by
    intro hv0
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually_gt_atTop (1 : ℝ))
    have hbad := hN N le_rfl
    simp [hv0] at hbad
    linarith
  let support : Finset (Fin m) := Finset.univ.filter fun j => v j ≠ 0
  have hsupport : support.Nonempty := by
    by_contra hne
    apply hv
    funext j
    by_contra hj
    exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ : Fin m := support.min' hsupport
  have hj₀ne : v j₀ ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hsupport)).2
  have hbefore : ∀ j, j < j₀ → v j = 0 := by
    intro j hj
    by_contra hjne
    exact (not_le_of_gt hj) (support.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩))
  have hterm : ∀ j : Fin m, Tendsto
      (fun q => (v j * A.scale q j) / A.scale q j₀) atTop
      (nhds (if j = j₀ then v j₀ else 0)) := by
    intro j
    rcases lt_trichotomy j j₀ with hlt | heq | hgt
    · rw [ite_eq_right (ne_of_lt hlt)]
      simp only [hbefore j hlt, zero_mul, zero_div]
      exact tendsto_const_nhds
    · rw [ite_eq_left heq, heq]
      have heq' : (fun q => (v j₀ * A.scale q j₀) / A.scale q j₀) = fun _ => v j₀ := by
        funext q; exact mul_div_cancel_right₀ (v j₀) (A.positive q j₀).ne'
      rw [heq']
      exact tendsto_const_nhds
    · rw [ite_eq_right (ne_of_gt hgt)]
      simpa [mul_div_assoc] using (A.hierarchy j₀ j hgt).const_mul (v j)
  have hratio : Tendsto (fun q => (∑ j, v j * A.scale q j) / A.scale q j₀) atTop (nhds (v j₀)) := by
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ fun j _ => hterm j
  have hfirstpos : 0 < v j₀ := by
    rcases lt_trichotomy (v j₀) 0 with hneg | heq | hpos
    · obtain ⟨q, hqratio, hqsum⟩ :=
        ((hratio.eventually (isOpen_Iio.mem_nhds hneg)).and (h.eventually_gt_atTop 0)).exists
      have hnum : ∑ j, v j * A.scale q j < 0 := by
        simpa using (div_lt_iff₀ (A.positive q j₀)).mp hqratio
      linarith
    · exact (hj₀ne heq).elim
    · exact hpos
  exact exponent_positive_of_leading_local m v j₀ hfirstpos hbefore

theorem flag_row_difference_positive_local (D : RealFlagCoordinates F n b)
    {i j : Fin m} (hij : i < j) (hi : i ∉ Set.range F.freeNode) (hj : j ∉ Set.range F.freeNode) :
    0 < exponentOfCoordinates m (F.coefficient i - F.coefficient j) := by
  apply flag_exponent_positive_local D.flag
  have hpos : ∀ q, 0 < D.flag.scale q j / D.flag.scale q i :=
    fun q => div_pos (D.flag.positive q j) (D.flag.positive q i)
  have h0 : Tendsto (fun q => D.flag.scale q j / D.flag.scale q i) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨D.flag.hierarchy _ _ hij, Eventually.of_forall hpos⟩
  have hratio : Tendsto (fun q => D.flag.scale q i / D.flag.scale q j) atTop atTop :=
    h0.inv_tendsto_nhdsGT_zero.congr fun q => by simp only [Pi.inv_apply, inv_div]
  have hβ : Tendsto (fun q => D.flag.background q j - D.flag.background q i) atTop
      (nhds (D.flag.backgroundLimit j - D.flag.backgroundLimit i)) :=
    (((continuous_apply j).tendsto _).comp D.flag.background_converges).sub
      (((continuous_apply i).tendsto _).comp D.flag.background_converges)
  refine ((Real.tendsto_log_atTop.comp hratio).atTop_add hβ).congr fun q => ?_
  simp only [Function.comp_apply]
  rw [Real.log_div (D.flag.positive q i).ne' (D.flag.positive q j).ne',
    D.flag.exact_dependency q _ hi, D.flag.exact_dependency q _ hj]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem primary_eval_div_leading_local (P : PrimaryCombination D) :
    Tendsto (fun q => P.eval (D.reference q) /
      (P.coefficient (primaryLead P) * D.flag.scale q (primaryLead P)))
      atTop (nhds 1) := by
  classical
  let i := primaryLead P
  let remainder : ℕ → ℝ := fun q =>
    P.ordinary.value (fun j => D.reference q (Fin.castAdd k j))
  have hlead := Classical.choose_spec P.positive_leading
  change 0 < P.coefficient (primaryLead P) ∧
    ∀ j, j < primaryLead P → P.coefficient j = 0 at hlead
  have heval (q : ℕ) : P.eval (D.reference q) =
      (∑ j, P.coefficient j * D.flag.scale q j) + remainder q := by
    simp only [PrimaryCombination.eval, remainder, ← D.reference_scale q]
  have hterm : ∀ j : Fin m, Tendsto
      (fun q => P.coefficient j * D.flag.scale q j / D.flag.scale q i)
      atTop (nhds (if j = i then P.coefficient i else 0)) := by
    intro j
    rcases lt_trichotomy j i with hj | heq | hj
    · rw [ite_eq_right (ne_of_lt hj)]
      simp only [hlead.2 j hj, zero_mul, zero_div]
      exact tendsto_const_nhds
    · rw [ite_eq_left heq, heq]
      have hfun : (fun q => P.coefficient i * D.flag.scale q i / D.flag.scale q i) =
          fun _ => P.coefficient i := by
        funext q; exact mul_div_cancel_right₀ (P.coefficient i) (D.flag.positive q i).ne'
      rw [hfun]
      exact tendsto_const_nhds
    · rw [ite_eq_right (ne_of_gt hj)]
      simpa [mul_div_assoc] using (D.flag.hierarchy i j hj).const_mul (P.coefficient j)
  have hsum : Tendsto (fun q => (∑ j, P.coefficient j * D.flag.scale q j) / D.flag.scale q i)
      atTop (nhds (P.coefficient i)) := by
    simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ fun j _ => hterm j
  have hbone : Asymptotics.IsBigO atTop remainder (fun _ : ℕ => (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨P.ordinary.bound, Eventually.of_forall fun q => by
      simpa only [Real.norm_eq_abs, norm_one, mul_one] using
        P.ordinary.bounded _ (D.reference_ordinary q)⟩
  have hone : Asymptotics.IsLittleO atTop (fun _ : ℕ => (1 : ℝ)) (fun q => D.flag.scale q i) := by
    apply (Asymptotics.isLittleO_one_left_iff ℝ).mpr
    have hnorm : (fun q => ‖D.flag.scale q i‖) = fun q => D.flag.scale q i :=
      funext fun q => Real.norm_of_nonneg (D.flag.positive q i).le
    simpa only [hnorm] using D.flag.diverges i
  have hrem : Tendsto (fun q => remainder q / D.flag.scale q i) atTop (nhds 0) :=
    (hbone.trans_isLittleO hone).tendsto_div_nhds_zero
  have htotal : Tendsto (fun q => P.eval (D.reference q) / D.flag.scale q i)
      atTop (nhds (P.coefficient i)) :=
    (by simpa only [add_div, add_zero] using hsum.add hrem :
      Tendsto (fun q => ((∑ j, P.coefficient j * D.flag.scale q j) + remainder q) /
        D.flag.scale q i) atTop (nhds (P.coefficient i))).congr'
      (Eventually.of_forall fun q => by rw [← heval q])
  have hfun : (fun q => P.eval (D.reference q) / (P.coefficient i * D.flag.scale q i)) =
      fun q => (P.eval (D.reference q) / D.flag.scale q i) / P.coefficient i :=
    funext fun q => by rw [div_div, mul_comm (D.flag.scale q i) (P.coefficient i)]
  rw [hfun]
  simpa [i, hlead.1.ne'] using htotal.div_const (P.coefficient i)

theorem additive_clock_ratio_tendsto (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) :
    Tendsto (fun q => model.clock 1 (G.arguments (D.reference q)) /
      model.clock 0 (G.arguments (D.reference q))) atTop atTop := by
  have hreg := G.large_clock_regime
  cases model with
  | additiveA _ _ => exact hreg.2.1
  | additiveB _ _ => exact hreg.2.1
  | layer _ _ => cases hmodel
  | stable _ _ => cases hmodel
  | mixed _ _ => cases hmodel

theorem additive_lead_order (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {r0 r1 : Fin G.primaryCount}
    (h0 : G.clockExpression 0 = .primary r0) (h1 : G.clockExpression 1 = .primary r1) :
    primaryLead (G.primary r1) < primaryLead (G.primary r0) := by
  let e₀ : ℕ → ℝ := fun q => (G.primary r0).eval (D.reference q)
  let e₁ : ℕ → ℝ := fun q => (G.primary r1).eval (D.reference q)
  have hdom (q : ℕ) : D.reference q ∈ D.domain := ⟨D.reference_ordinary q, D.reference_free q⟩
  have hratio' : Tendsto (fun q => e₁ q / e₀ q) atTop atTop := by
    refine (additive_clock_ratio_tendsto hmodel G).congr' (Eventually.of_forall fun q => ?_)
    rw [G.clock_identity (D.reference q) (hdom q) 0, G.clock_identity (D.reference q) (hdom q) 1]
    simp [e₀, e₁, ClockExpression.eval, h0, h1]
  let i₀ := primaryLead (G.primary r0)
  let i₁ := primaryLead (G.primary r1)
  let a₀ := (G.primary r0).coefficient i₀
  let a₁ := (G.primary r1).coefficient i₁
  let z₀ : ℕ → ℝ := fun q => D.flag.scale q i₀
  let z₁ : ℕ → ℝ := fun q => D.flag.scale q i₁
  let u₀ : ℕ → ℝ := fun q => e₀ q / (a₀ * z₀ q)
  let u₁ : ℕ → ℝ := fun q => e₁ q / (a₁ * z₁ q)
  have hlead₀ := Classical.choose_spec (G.primary r0).positive_leading
  have hlead₁ := Classical.choose_spec (G.primary r1).positive_leading
  change 0 < a₀ ∧ ∀ j, j < i₀ → (G.primary r0).coefficient j = 0 at hlead₀
  change 0 < a₁ ∧ ∀ j, j < i₁ → (G.primary r1).coefficient j = 0 at hlead₁
  have h₀ : Tendsto u₀ atTop (nhds 1) := primary_eval_div_leading_local (G.primary r0)
  have h₁ : Tendsto u₁ atTop (nhds 1) := primary_eval_div_leading_local (G.primary r1)
  have hunit : Tendsto (u₁ / u₀) atTop (nhds 1) := by
    simpa only [div_self one_ne_zero] using h₁.div h₀ one_ne_zero
  have ha₀ : a₀ ≠ 0 := hlead₀.1.ne'
  have ha₁ : a₁ ≠ 0 := hlead₁.1.ne'
  have hfac : ∀ᶠ q : ℕ in atTop, e₁ q / e₀ q = (a₁ / a₀) * (u₁ q / u₀ q) * (z₁ q / z₀ q) := by
    filter_upwards [h₀.eventually (lt_mem_nhds zero_lt_one)] with q hq
    have hz₀ : z₀ q ≠ 0 := (D.flag.positive q i₀).ne'
    have hz₁ : z₁ q ≠ 0 := (D.flag.positive q i₁).ne'
    have hu₀ : u₀ q ≠ 0 := ne_of_gt hq
    have he₀ : e₀ q ≠ 0 := (div_ne_zero_iff.mp (show e₀ q / (a₀ * z₀ q) ≠ 0 from hu₀)).1
    dsimp [u₀, u₁]
    field_simp [ha₀, ha₁, hz₀, hz₁, he₀]
  have hnot_both : ∀ {L : ℝ}, Tendsto (fun q => e₁ q / e₀ q) atTop (nhds L) → False := by
    intro L hL
    obtain ⟨q, hq1, hq2⟩ := ((hratio'.eventually_gt_atTop (L + 1)).and
      (hL.eventually (Metric.ball_mem_nhds L zero_lt_one))).exists
    change dist (e₁ q / e₀ q) L < 1 at hq2
    rw [Real.dist_eq] at hq2
    linarith [abs_lt.mp hq2]
  by_contra hnot
  rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hlt
  · apply hnot_both (L := a₁ / a₀)
    refine (by simpa only [Pi.div_apply, mul_one] using hunit.const_mul (a₁ / a₀) :
      Tendsto (fun q => (a₁ / a₀) * (u₁ q / u₀ q)) atTop (nhds (a₁ / a₀))).congr' ?_
    filter_upwards [hfac] with q hq
    have hzdiv : z₁ q / z₀ q = 1 := by
      dsimp [z₀, z₁, i₀, i₁]
      rw [heq]
      exact div_self (D.flag.positive q i₁).ne'
    rw [hq, hzdiv, mul_one]
  · apply hnot_both (L := 0)
    have hlim : Tendsto (fun q => (a₁ / a₀) * (u₁ q / u₀ q) * (z₁ q / z₀ q)) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (by simpa only [Pi.div_apply, mul_one] using hunit.const_mul (a₁ / a₀) :
          Tendsto (fun q => (a₁ / a₀) * (u₁ q / u₀ q)) atTop (nhds (a₁ / a₀))).mul
          (D.flag.hierarchy i₀ i₁ hlt)
    exact hlim.congr' (hfac.mono fun _ hq => hq.symm)

end ClockStructure

section PrefixConstruction

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### First-index and retirement band order -/

theorem flagFirstIndex_eq_of_leading_local {ν : Space m} (j : Fin m)
    (hj : 0 < ν j) (hbefore : ∀ l, l < j → ν l = 0) :
    flagFirstIndex ν = j.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨j.val, j.isLt, hj.ne'⟩
  have hdef : flagFirstIndex ν = Nat.find hex := by
    unfold flagFirstIndex
    exact dite_eq_left hex
  rw [hdef]
  apply le_antisymm
  · exact Nat.find_min' hex ⟨j.isLt, hj.ne'⟩
  · by_contra hlt
    have hlt' : Nat.find hex < j.val := Nat.lt_of_not_ge hlt
    obtain ⟨hlm, hne⟩ := Nat.find_spec hex
    exact hne (hbefore ⟨Nat.find hex, hlm⟩ hlt')

theorem flagFirstIndex_lt_of_pos_local {ν : Space m}
    (h : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  obtain ⟨j, hj, hbefore⟩ := exponent_leading_of_positive_local ν h
  rw [flagFirstIndex_eq_of_leading_local j hj hbefore]
  exact j.isLt

theorem flagFirstIndex_pos_local {ν : Space m}
    (h : 0 < exponentOfCoordinates m ν) :
    0 < ν ⟨flagFirstIndex ν, flagFirstIndex_lt_of_pos_local h⟩ := by
  obtain ⟨j, hj, hbefore⟩ := exponent_leading_of_positive_local ν h
  have heq : (⟨flagFirstIndex ν, flagFirstIndex_lt_of_pos_local h⟩ : Fin m) = j :=
    Fin.ext (flagFirstIndex_eq_of_leading_local j hj hbefore)
  simpa [heq] using hj

theorem flagFirstIndex_zero_of_lt_local {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  have hdef : flagFirstIndex ν = Nat.find hex := by
    unfold flagFirstIndex
    exact dite_eq_left hex
  rw [hdef] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

theorem dependent_coeff_pos_local {u : Fin m} (hu : u ∉ Set.range F.freeNode) :
    0 < exponentOfCoordinates m (F.coefficient u) ∧ u.val < flagFirstIndex (F.coefficient u) := by
  obtain ⟨j, huj, hjpos, hjbefore⟩ := F.leading u hu
  refine ⟨exponent_positive_of_leading_local m (F.coefficient u) j hjpos hjbefore, ?_⟩
  rw [flagFirstIndex_eq_of_leading_local j hjpos hjbefore]
  exact huj

theorem smul_pos_of_pos_local {c : ℝ} (hc : 0 < c) {ν : Space m}
    (hν : 0 < exponentOfCoordinates m ν) :
    0 < exponentOfCoordinates m (c • ν) ∧ flagFirstIndex (c • ν) = flagFirstIndex ν := by
  obtain ⟨j, hj, hbefore⟩ := exponent_leading_of_positive_local ν hν
  have hj' : 0 < (c • ν) j := mul_pos hc hj
  have hbefore' : ∀ l, l < j → (c • ν) l = 0 := fun l hl => by
    simp [Pi.smul_apply, hbefore l hl]
  refine ⟨exponent_positive_of_leading_local m (c • ν) j hj' hbefore', ?_⟩
  rw [flagFirstIndex_eq_of_leading_local j hj' hbefore',
    flagFirstIndex_eq_of_leading_local j hj hbefore]

theorem shifted_log_pos_local {c : ℝ} (hc : 0 < c) {ν : Space m}
    (hν : 0 < exponentOfCoordinates m ν) {u : Fin m} (hu : u ∉ Set.range F.freeNode)
    (hsu : flagFirstIndex ν ≤ u.val) :
    0 < exponentOfCoordinates m (c • ν - F.coefficient u) ∧
      flagFirstIndex (c • ν - F.coefficient u) = flagFirstIndex ν := by
  let s : Fin m := ⟨flagFirstIndex ν, flagFirstIndex_lt_of_pos_local hν⟩
  have hspos : 0 < ν s := flagFirstIndex_pos_local hν
  have htri_s : F.coefficient u s = 0 := F.triangular u s hsu
  have hlead : 0 < (c • ν - F.coefficient u) s := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, htri_s, sub_zero]
    exact mul_pos hc hspos
  have hbefore : ∀ l, l < s → (c • ν - F.coefficient u) l = 0 := by
    intro l hl
    have hνl : ν l = 0 := flagFirstIndex_zero_of_lt_local l.isLt hl
    have hlu : l ≤ u := le_of_lt (lt_of_lt_of_le hl hsu)
    have hFl : F.coefficient u l = 0 := F.triangular u l hlu
    simp [Pi.sub_apply, Pi.smul_apply, hνl, hFl]
  have _ := hu
  exact ⟨exponent_positive_of_leading_local m _ s hlead hbefore,
    flagFirstIndex_eq_of_leading_local s hlead hbefore⟩

theorem primaryLead_not_free_local (P : PrimaryCombination D) :
    primaryLead P ∉ Set.range F.freeNode :=
  P.primary_logs (primaryLead P) (Classical.choose_spec P.positive_leading).1.ne'

theorem outerLead_coeff_pos_local (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) :
    0 < exponentOfCoordinates m (F.coefficient (additiveOuterLeadNode hmodel G)) ∧
      (additiveOuterLeadNode hmodel G).val <
        flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) :=
  dependent_coeff_pos_local (primaryLead_not_free_local
    (G.primary (additiveOuterPrimaryIndex hmodel G)))

theorem inner_retirement_order_local (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (h0 : G.clockExpression 0 = .primary r0) :
    let i := additiveOuterLeadNode hmodel G
    let l := primaryLead (G.primary r0)
    let s := flagFirstIndex (F.coefficient i)
    let sl := flagFirstIndex (F.coefficient l)
    let r := flagFirstIndex (F.coefficient i - F.coefficient l)
    i < l ∧ 0 < exponentOfCoordinates m (F.coefficient i - F.coefficient l) ∧
      s ≤ sl ∧ s ≤ r ∧ (s < l.val → r = s) := by
  intro i l s sl r
  have hil : i < l := by
    have hlead := additive_lead_order hmodel G h0 (additiveMap_clockExpression_one hmodel G)
    simpa [i, l, additiveOuterLeadNode] using hlead
  have hi_nf : i ∉ Set.range F.freeNode :=
    primaryLead_not_free_local (G.primary (additiveOuterPrimaryIndex hmodel G))
  have hl_nf : l ∉ Set.range F.freeNode := primaryLead_not_free_local (G.primary r0)
  have hdiff_pos : 0 < exponentOfCoordinates m (F.coefficient i - F.coefficient l) :=
    flag_row_difference_positive_local D hil hi_nf hl_nf
  have hi_pos : 0 < exponentOfCoordinates m (F.coefficient i) :=
    (dependent_coeff_pos_local hi_nf).1
  have hl_pos : 0 < exponentOfCoordinates m (F.coefficient l) :=
    (dependent_coeff_pos_local hl_nf).1
  have hssl : s ≤ sl := by
    by_contra hlt
    have hsl_lt_s : sl < s := Nat.lt_of_not_ge hlt
    have hsl_m : sl < m := flagFirstIndex_lt_of_pos_local hl_pos
    let idx : Fin m := ⟨sl, hsl_m⟩
    have hFi0 : F.coefficient i idx = 0 := flagFirstIndex_zero_of_lt_local hsl_m hsl_lt_s
    have hFlpos : 0 < F.coefficient l idx := flagFirstIndex_pos_local hl_pos
    obtain ⟨j, hjpos, hjbefore⟩ := exponent_leading_of_positive_local _ hdiff_pos
    rcases lt_trichotomy j idx with hjlt | hjeq | hjgt
    · have h1 : F.coefficient i j = 0 :=
        flagFirstIndex_zero_of_lt_local j.isLt (lt_trans hjlt hsl_lt_s)
      have h2 : F.coefficient l j = 0 := flagFirstIndex_zero_of_lt_local j.isLt hjlt
      simp [Pi.sub_apply, h1, h2] at hjpos
    · subst hjeq
      simp only [Pi.sub_apply, hFi0, zero_sub] at hjpos
      linarith
    · have h0' := hjbefore idx hjgt
      simp only [Pi.sub_apply, hFi0, zero_sub, neg_eq_zero] at h0'
      linarith
  have hsr : s ≤ r := by
    have hr_m : r < m := flagFirstIndex_lt_of_pos_local hdiff_pos
    by_contra hlt
    have hr_lt_s : r < s := Nat.lt_of_not_ge hlt
    have h1 : F.coefficient i ⟨r, hr_m⟩ = 0 := flagFirstIndex_zero_of_lt_local hr_m hr_lt_s
    have h2 : F.coefficient l ⟨r, hr_m⟩ = 0 :=
      flagFirstIndex_zero_of_lt_local hr_m (lt_of_lt_of_le hr_lt_s hssl)
    have hrpos : 0 < (F.coefficient i - F.coefficient l) ⟨r, hr_m⟩ :=
      flagFirstIndex_pos_local hdiff_pos
    simp [Pi.sub_apply, h1, h2] at hrpos
  have hrs_of_lt : s < l.val → r = s := by
    intro hsl
    have hs_m : s < m := flagFirstIndex_lt_of_pos_local hi_pos
    let idx : Fin m := ⟨s, hs_m⟩
    have hFl0 : F.coefficient l idx = 0 := F.triangular l idx (le_of_lt hsl)
    have hlead : 0 < (F.coefficient i - F.coefficient l) idx := by
      simp only [Pi.sub_apply, hFl0, sub_zero]
      exact flagFirstIndex_pos_local hi_pos
    have hbefore : ∀ w, w < idx → (F.coefficient i - F.coefficient l) w = 0 := by
      intro w hw
      have h1 : F.coefficient i w = 0 := flagFirstIndex_zero_of_lt_local w.isLt hw
      have h2 : F.coefficient l w = 0 :=
        flagFirstIndex_zero_of_lt_local w.isLt (lt_of_lt_of_le hw hssl)
      simp [Pi.sub_apply, h1, h2]
    exact flagFirstIndex_eq_of_leading_local idx hlead hbefore
  exact ⟨hil, hdiff_pos, hssl, hsr, hrs_of_lt⟩

/-! ### Global chart cutoff rules -/

def additivePrefixCutoffReal (c : Fin (n + k) × Bool) (x : ComplexSpace (n + k)) : ℝ :=
  if c.2 then 1 / 2 + (1 / 4) * Real.sin (x c.1).re
  else 1 / 2 + (1 / 4) * Real.cos (x c.1).re

theorem contDiff_additivePrefixCutoff (c : Fin (n + k) × Bool) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ComplexSpace (n + k) => (additivePrefixCutoffReal c x : ℂ)) := by
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun x : ComplexSpace (n + k) => (x c.1).re) :=
    Complex.reCLM.contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℂ) c.1).contDiff)
  have hreal : ContDiff ℝ (⊤ : ℕ∞) (additivePrefixCutoffReal c) := by
    unfold additivePrefixCutoffReal
    by_cases hb : c.2
    · simp only [ite_eq_left hb]
      exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp hcoord))
    · simp only [ite_eq_right hb]
      exact contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp hcoord))
  exact Complex.ofRealCLM.contDiff.comp hreal

def additivePrefixCutoff (G : PrimitiveFlagMap model D) (c : Fin (n + k) × Bool) :
    LiftedFunction (FlagLift F) (n + k) where
  Representative := FlagLift F
  tag := id
  domain := fun _ => {x | complexOrdinaryPart x ∈ (additiveChartExtension G).domain}
  domain_open := fun _ => isOpen_complexOrdinaryPreimage (additiveChartExtension G).domain_open
  value := fun _ x => (additivePrefixCutoffReal c x : ℂ)
  smooth := fun _ => (contDiff_additivePrefixCutoff c).contDiffOn
  overlap := fun _ _ _ _ _ => rfl

theorem additivePrefixCutoff_real (G : PrimitiveFlagMap model D)
    (c : Fin (n + k) × Bool) (r : (additivePrefixCutoff G c).Representative)
    (x : ComplexSpace (n + k)) (_hx : x ∈ (additivePrefixCutoff G c).domain r) :
    ((additivePrefixCutoff G c).value r x).im = 0 ∧
      0 ≤ ((additivePrefixCutoff G c).value r x).re ∧
      ((additivePrefixCutoff G c).value r x).re ≤ 1 := by
  change ((additivePrefixCutoffReal c x : ℂ)).im = 0 ∧
    0 ≤ ((additivePrefixCutoffReal c x : ℂ)).re ∧
    ((additivePrefixCutoffReal c x : ℂ)).re ≤ 1
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  unfold additivePrefixCutoffReal
  by_cases hb : c.2
  · simp only [ite_eq_left hb]
    have h1 := Real.neg_one_le_sin (x c.1).re
    have h2 := Real.sin_le_one (x c.1).re
    constructor <;> linarith
  · simp only [ite_eq_right hb]
    have h1 := Real.neg_one_le_cos (x c.1).re
    have h2 := Real.cos_le_one (x c.1).re
    constructor <;> linarith

/-! ### Non-dependent chart wrappers and ordinary room around the germ point -/

theorem analyticAt_comp_local {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {g : E₂ → E₃} {f : E₁ → E₂} {x : E₁}
    (hg : AnalyticAt ℂ g (f x)) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun z => g (f z)) x :=
  hg.comp hf

theorem analyticAt_comp_of {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {f : E₁ → E₂} {x : E₁} {g : E₂ → E₃}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) :
    AnalyticAt ℂ (fun z => g (f z)) x :=
  hg.comp hf

def chartClock0Ord (G : PrimitiveFlagMap model D) (w : ComplexSpace n) : ℂ :=
  (additiveChartData G).clock0.value w

def chartClock1Ord (G : PrimitiveFlagMap model D) (w : ComplexSpace n) : ℂ :=
  (additiveChartData G).clock1.value w

def chartClock0Val (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) : ℂ :=
  (additiveChartData G).clock0Val x

def chartClock1Val (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) : ℂ :=
  (additiveChartData G).clock1Val x

def chartBoundedOrd (G : PrimitiveFlagMap model D) (w : ComplexSpace n) :
    ComplexSpace a :=
  (additiveChartData G).boundedOrd w

theorem analyticAt_chartClock0Ord (G : PrimitiveFlagMap model D) {w : ComplexSpace n}
    (hw : w ∈ (additiveChartData G).clock0.domain) :
    AnalyticAt ℂ (chartClock0Ord G) w :=
  (additiveChartData G).clock0.analytic w hw

theorem analyticAt_chartClock1Ord (G : PrimitiveFlagMap model D) {w : ComplexSpace n}
    (hw : w ∈ (additiveChartData G).clock1.domain) :
    AnalyticAt ℂ (chartClock1Ord G) w :=
  (additiveChartData G).clock1.analytic w hw

theorem chartClock0Ord_real_agreement (G : PrimitiveFlagMap model D) (w : Space n)
    (hw : w ∈ Metric.ball b (additiveChartExtension G).radius) :
    chartClock0Ord G (complexify w) =
      ((clockOrdinaryPart_local (G.clockExpression 0)) w : ℂ) :=
  (additiveChartData G).clock0.real_agreement w hw

theorem chartClock1Ord_real_agreement (G : PrimitiveFlagMap model D) (w : Space n)
    (hw : w ∈ Metric.ball b (additiveChartExtension G).radius) :
    chartClock1Ord G (complexify w) =
      ((clockOrdinaryPart_local (G.clockExpression 1)) w : ℂ) :=
  (additiveChartData G).clock1.real_agreement w hw

theorem analyticAt_chartBoundedOrd (G : PrimitiveFlagMap model D) {w : ComplexSpace n}
    (hw : ∀ idx : Fin a, w ∈ ((additiveChartData G).bounded idx).domain) :
    AnalyticAt ℂ (chartBoundedOrd G) w :=
  analyticAt_pi_iff.mpr fun idx => ((additiveChartData G).bounded idx).analytic w (hw idx)

theorem chartClock0Val_eq_sum (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    chartClock0Val G x =
      (∑ u : Fin m,
        ((clockCoefficients_local (G.clockExpression 0) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u) +
        chartClock0Ord G (complexOrdinaryPart x) :=
  rfl

theorem chartClock1Val_eq_sum (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) :
    chartClock1Val G x =
      (∑ u : Fin m,
        ((clockCoefficients_local (G.clockExpression 1) u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x u) +
        chartClock1Ord G (complexOrdinaryPart x) :=
  rfl

theorem chartClock0Val_ordinary (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hv : G.clockExpression 0 = .ordinary v) (x : ComplexSpace (n + k)) :
    chartClock0Val G x = chartClock0Ord G (complexOrdinaryPart x) := by
  rw [chartClock0Val_eq_sum, hv]
  simp [clockCoefficients_local]

theorem analyticAt_chartClock0Val (G : PrimitiveFlagMap model D)
    {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ (additiveChartData G).ordinaryDomain) :
    AnalyticAt ℂ (chartClock0Val G) x := by
  change AnalyticAt ℂ (fun z => ((additiveChartData G).point z).1) x
  exact analyticAt_comp_of (analyticAt_additiveChartPoint (additiveChartData G) x hx)
    (analyticAt_fst (p := (additiveChartData G).point x))

def additiveOrdTarget (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) : Set (ComplexSpace n) :=
  let E := additiveChartExtension G
  let Y := additiveChartData G
  {w ∈ additiveBoxRoom X Y |
    (∀ l : Fin m, ‖E.background w l‖ < D.backgroundBound + 1) ∧
    ‖chartClock0Ord G w‖ < |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1 ∧
    ‖chartClock1Ord G w‖ < |(clockOrdinaryPart_local (G.clockExpression 1)) b| + 1 ∧
    match G.clockExpression 0 with
    | .primary _ => True
    | .ordinary v =>
        let rb := ‖chargePower X.denominator (-1) (v.value b : ℂ) * Complex.log (v.value b : ℂ)‖
        (X.threshold + v.value b) / 2 < (chartClock0Ord G w).re ∧
        |(chartClock0Ord G w).im| < min (X.angle / 2) (1 / 8) * (chartClock0Ord G w).re ∧
        ‖chargePower X.denominator (-1) (chartClock0Ord G w) *
            Complex.log (chartClock0Ord G w)‖ <
          (rb + X.radius / 2) / 2}

theorem isOpen_additiveOrdTarget (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) : IsOpen (additiveOrdTarget X G) := by
  let E := additiveChartExtension G
  let Y := additiveChartData G
  have hbox : IsOpen (additiveBoxRoom X Y) := isOpen_additiveBoxRoom X Y
  have hc0 : ContinuousOn (chartClock0Ord G) (additiveBoxRoom X Y) := fun w hw =>
    (analyticAt_chartClock0Ord G hw.1.1.1.2).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn (chartClock1Ord G) (additiveBoxRoom X Y) := fun w hw =>
    (analyticAt_chartClock1Ord G hw.1.1.2).continuousAt.continuousWithinAt
  let Ubg : Set (ComplexSpace n) :=
    additiveBoxRoom X Y ∩
      ⋂ l : Fin m,
        additiveBoxRoom X Y ∩ (fun w => ‖E.background w l‖) ⁻¹' Iio (D.backgroundBound + 1)
  have hUbg : IsOpen Ubg := by
    refine hbox.inter (isOpen_iInter_of_finite fun l => ?_)
    have hbg_l : ContinuousOn (fun w => ‖E.background w l‖) (additiveBoxRoom X Y) := fun w hw =>
      (continuous_norm.continuousAt.comp
        (E.background_analytic l w hw.1.1.1.1).continuousAt).continuousWithinAt
    exact hbg_l.isOpen_inter_preimage hbox isOpen_Iio
  let Uc0 : Set (ComplexSpace n) :=
    additiveBoxRoom X Y ∩
      (fun w => ‖chartClock0Ord G w‖) ⁻¹'
        Iio (|(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1)
  have hUc0 : IsOpen Uc0 :=
    (continuous_norm.comp_continuousOn hc0).isOpen_inter_preimage hbox isOpen_Iio
  let Uc1 : Set (ComplexSpace n) :=
    additiveBoxRoom X Y ∩
      (fun w => ‖chartClock1Ord G w‖) ⁻¹'
        Iio (|(clockOrdinaryPart_local (G.clockExpression 1)) b| + 1)
  have hUc1 : IsOpen Uc1 :=
    (continuous_norm.comp_continuousOn hc1).isOpen_inter_preimage hbox isOpen_Iio
  let Ubase : Set (ComplexSpace n) := Ubg ∩ Uc0 ∩ Uc1
  have hUbase : IsOpen Ubase := (hUbg.inter hUc0).inter hUc1
  cases hc : G.clockExpression 0 with
  | primary r0 =>
      have heq : additiveOrdTarget X G = Ubase := by
        ext w
        simp only [additiveOrdTarget, hc, Ubase, Ubg, Uc0, Uc1,
          Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio]
        exact ⟨fun hw =>
          ⟨⟨⟨hw.1, fun l => ⟨hw.1, hw.2.1 l⟩⟩, ⟨hw.1, hw.2.2.1⟩⟩, ⟨hw.1, hw.2.2.2.1⟩⟩,
          fun hw => ⟨hw.1.1.1, fun l => (hw.1.1.2 l).2, hw.1.2.2, hw.2.2, trivial⟩⟩
      rw [heq]
      exact hUbase
  | ordinary v =>
      let rb := ‖chargePower X.denominator (-1) (v.value b : ℂ) * Complex.log (v.value b : ℂ)‖
      have hc0_base : ContinuousOn (chartClock0Ord G) Ubase := hc0.mono fun _ hw => hw.1.1.1
      let Ure1 : Set (ComplexSpace n) :=
        Ubase ∩ (fun w => (chartClock0Ord G w).re) ⁻¹' Ioi ((X.threshold + v.value b) / 2)
      have hUre1 : IsOpen Ure1 :=
        (Complex.continuous_re.comp_continuousOn hc0_base).isOpen_inter_preimage hUbase isOpen_Ioi
      let Ure2 : Set (ComplexSpace n) :=
        Ubase ∩ (fun w =>
          min (X.angle / 2) (1 / 8) * (chartClock0Ord G w).re - |(chartClock0Ord G w).im|) ⁻¹'
          Ioi 0
      have hUre2 : IsOpen Ure2 := by
        have hsub : ContinuousOn
            (fun w =>
              min (X.angle / 2) (1 / 8) * (chartClock0Ord G w).re - |(chartClock0Ord G w).im|)
            Ubase :=
          (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc0_base)).sub
            (continuous_abs.comp_continuousOn (Complex.continuous_im.comp_continuousOn hc0_base))
        exact hsub.isOpen_inter_preimage hUbase isOpen_Ioi
      let Ure : Set (ComplexSpace n) := Ure1 ∩ Ure2
      have hUre : IsOpen Ure := hUre1.inter hUre2
      have hvpos : 0 < v.value b :=
        (ordinary_innerClock_mem_innerRoom X G hc D.ordinary_contains).2.1
      have hhth : 0 < (X.threshold + v.value b) / 2 := by
        have := X.threshold_large; linarith
      have hcont_pow : ContinuousOn
          (fun w => ‖chargePower X.denominator (-1) (chartClock0Ord G w) *
            Complex.log (chartClock0Ord G w)‖) Ure := by
        intro w hw
        have hre_pos : 0 < (chartClock0Ord G w).re := lt_trans hhth hw.1.2
        have hslit : chartClock0Ord G w ∈ Complex.slitPlane := Or.inl hre_pos
        have hc0_an : AnalyticAt ℂ (chartClock0Ord G) w :=
          analyticAt_chartClock0Ord G hw.1.1.1.1.1.1.1.1.2
        have hprod_an : AnalyticAt ℂ
            (fun z => chargePower X.denominator (-1) (chartClock0Ord G z) *
              Complex.log (chartClock0Ord G z)) w := by
          unfold chargePower
          exact (hc0_an.cpow analyticAt_const hslit).mul (hc0_an.clog hslit)
        exact (continuous_norm.continuousAt.comp hprod_an.continuousAt).continuousWithinAt
      let Ufinal : Set (ComplexSpace n) :=
        Ure ∩ (fun w => ‖chargePower X.denominator (-1) (chartClock0Ord G w) *
          Complex.log (chartClock0Ord G w)‖) ⁻¹' Iio ((rb + X.radius / 2) / 2)
      have hUfinal : IsOpen Ufinal := hcont_pow.isOpen_inter_preimage hUre isOpen_Iio
      have heq : additiveOrdTarget X G = Ufinal := by
        ext w
        simp only [additiveOrdTarget, hc, Ufinal, Ure, Ure1, Ure2, Ubase, Ubg, Uc0, Uc1, rb,
          Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, sub_pos]
        refine ⟨fun hw => ?_, fun hw => ?_⟩
        · have hub : ((w ∈ additiveBoxRoom X Y ∧
              ∀ l, w ∈ additiveBoxRoom X Y ∧ ‖E.background w l‖ < D.backgroundBound + 1) ∧
              w ∈ additiveBoxRoom X Y ∧
                ‖chartClock0Ord G w‖ <
                  |(clockOrdinaryPart_local (.ordinary v)) b| + 1) ∧
              w ∈ additiveBoxRoom X Y ∧
                ‖chartClock1Ord G w‖ < |(clockOrdinaryPart_local (G.clockExpression 1)) b| + 1 :=
            ⟨⟨⟨hw.1, fun l => ⟨hw.1, hw.2.1 l⟩⟩, ⟨hw.1, hw.2.2.1⟩⟩, ⟨hw.1, hw.2.2.2.1⟩⟩
          exact ⟨⟨⟨hub, hw.2.2.2.2.1⟩, ⟨hub, hw.2.2.2.2.2.1⟩⟩, hw.2.2.2.2.2.2⟩
        · exact ⟨hw.1.1.1.1.1.1, fun l => (hw.1.1.1.1.1.2 l).2,
            hw.1.1.1.1.2.2, hw.1.1.1.2.2, hw.1.1.2, hw.1.2.2, hw.2⟩
      rw [heq]
      exact hUfinal

theorem germ_mem_additiveOrdTarget (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    complexify b ∈ additiveOrdTarget X G := by
  let E := additiveChartExtension G
  let Y := additiveChartData G
  have hb_ball : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  refine ⟨germ_mem_additiveBoxRoom X Y, ?_, ?_, ?_, ?_⟩
  · intro l
    rw [E.real_agreement b hb_ball l, Complex.norm_real]
    have hle : |D.background b l| ≤ ‖D.background b‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (D.background b) l
    exact lt_of_le_of_lt (hle.trans (D.background_bounded b D.ordinary_contains)) (by linarith)
  · rw [chartClock0Ord_real_agreement G b hb_ball, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · rw [chartClock1Ord_real_agreement G b hb_ball, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · have hc0_b : chartClock0Ord G (complexify b) =
        ((clockOrdinaryPart_local (G.clockExpression 0)) b : ℂ) :=
      chartClock0Ord_real_agreement G b hb_ball
    cases hc : G.clockExpression 0 with
    | primary _ => trivial
    | ordinary v =>
        rw [hc] at hc0_b
        have hord_v : clockOrdinaryPart_local (.ordinary v :
            ClockExpression D G.primaryCount G.primary) b = v.value b := rfl
        rw [hord_v] at hc0_b
        dsimp only
        rw [hc0_b, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
        obtain ⟨hth, hvpos, _⟩ := ordinary_innerClock_mem_innerRoom X G hc D.ordinary_contains
        have hang : 0 < min (X.angle / 2) (1 / 8) :=
          lt_min (half_pos X.angle_positive) (by norm_num)
        have hx0 : chartPointWithOrdinary D b ∈ D.domain :=
          chartPointWithOrdinary_mem_domain D.ordinary_contains
        have hclk := real_clocks_mem_clockRoom X G hx0 true
        have hev0 : (G.clockExpression 0).eval (chartPointWithOrdinary D b) = v.value b := by
          rw [hc]
          simp [ClockExpression.eval, chartPointWithOrdinary_ordinary]
        rw [hev0] at hclk
        have harg := X.arguments_mem true _ _ hclk
        rw [Metric.mem_ball, dist_zero_right] at harg
        have harg4 : ‖chargeArguments X.denominator (v.value b : ℂ)
            (((G.clockExpression 1).eval (chartPointWithOrdinary D b) : ℝ) : ℂ) 4‖ <
            X.radius / 2 :=
          lt_of_le_of_lt (norm_le_pi_norm _ 4) harg
        have h4eq : chargeArguments X.denominator (v.value b : ℂ)
            (((G.clockExpression 1).eval (chartPointWithOrdinary D b) : ℝ) : ℂ) 4 =
            chargePower X.denominator (-1) (v.value b : ℂ) * Complex.log (v.value b : ℂ) := rfl
        rw [h4eq] at harg4
        refine ⟨by linarith, mul_pos hang hvpos, by linarith⟩

def additiveOrdRadius (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) : ℝ :=
  (Metric.isOpen_iff.mp (isOpen_additiveOrdTarget X G) (complexify b)
    (germ_mem_additiveOrdTarget X G)).choose / 4

theorem additiveOrdRadius_pos (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) : 0 < additiveOrdRadius X G :=
  div_pos (Metric.isOpen_iff.mp (isOpen_additiveOrdTarget X G) (complexify b)
    (germ_mem_additiveOrdTarget X G)).choose_spec.1 four_pos

theorem ball_four_additiveOrdRadius_subset (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    Metric.ball (complexify b) (4 * additiveOrdRadius X G) ⊆ additiveOrdTarget X G := by
  have h := (Metric.isOpen_iff.mp (isOpen_additiveOrdTarget X G) (complexify b)
    (germ_mem_additiveOrdTarget X G)).choose_spec.2
  unfold additiveOrdRadius
  rwa [mul_div_cancel₀ _ four_ne_zero]

def additiveGeomOrdDomain (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) : Set (ComplexSpace n) :=
  Metric.ball (complexify b) (2 * additiveOrdRadius X G)

theorem additiveGeomOrdDomain_subset_target (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    additiveGeomOrdDomain X G ⊆ additiveOrdTarget X G := by
  intro w hw
  apply ball_four_additiveOrdRadius_subset X G
  have hr := additiveOrdRadius_pos X G
  unfold additiveGeomOrdDomain at hw
  rw [Metric.mem_ball] at hw ⊢
  linarith

def additivePrefixOrdRoom (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (_W : PacketRequest m n k b) : Set (ComplexSpace n) :=
  Metric.ball (complexify b) (additiveOrdRadius X G)

/-- The closed prefix room lies in the chart domain. Source: 04-calculus.tex:46–53. -/
theorem closure_additivePrefixOrdRoom (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (W : PacketRequest m n k b) :
    closure (additivePrefixOrdRoom X G W) ⊆ (additiveChartExtension G).domain := by
  have positive := additiveOrdRadius_pos X G
  exact fun w hw => (ball_four_additiveOrdRadius_subset X G
    (Metric.closedBall_subset_ball (by linarith)
      (Metric.closure_ball_subset_closedBall hw))).1.1.1.1.1

/-! ### Geometric flag presentation of small arguments -/

def slotHQ (m : ℕ) : Fin (5 + 6 * m) := ⟨0, by omega⟩
def slotZiInv (m : ℕ) : Fin (5 + 6 * m) := ⟨1, by omega⟩
def slotHq (m : ℕ) : Fin (5 + 6 * m) := ⟨2, by omega⟩
def slotZlInv (m : ℕ) : Fin (5 + 6 * m) := ⟨3, by omega⟩
def slotRho (m : ℕ) : Fin (5 + 6 * m) := ⟨4, by omega⟩

def slotBlock (blk : Fin 6) (u : Fin m) : Fin (5 + 6 * m) :=
  ⟨5 + blk.val * m + u.val, by have := blk.isLt; have := u.isLt; nlinarith⟩

def additiveGeomScalarExp (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) : ℕ → Space m :=
  let d : ℝ := (X.denominator : ℝ)
  let i := additiveOuterLeadNode hmodel G
  let defExp : Space m := F.coefficient i
  fun idx =>
    match idx with
    | 0 => (1 / d) • F.coefficient i
    | 1 => F.coefficient i
    | 2 =>
      match G.clockExpression 0 with
      | .primary r0 => (1 / d) • F.coefficient (primaryLead (G.primary r0))
      | .ordinary _ => defExp
    | 3 =>
      match G.clockExpression 0 with
      | .primary r0 => F.coefficient (primaryLead (G.primary r0))
      | .ordinary _ => defExp
    | _ =>
      match G.clockExpression 0 with
      | .primary r0 => (1 / d) • (F.coefficient i - F.coefficient (primaryLead (G.primary r0)))
      | .ordinary _ => defExp

def additiveGeomBlockExp (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (blk : ℕ) (u : Fin m) : Space m := by
  classical
  let d : ℝ := (X.denominator : ℝ)
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  let defExp : Space m := F.coefficient i
  exact
    if blk = 0 then
      if i < u ∧ P1.coefficient u ≠ 0 then F.coefficient i - F.coefficient u else defExp
    else if blk = 1 then
      if F.coefficient i u ≠ 0 then (1 / d) • F.coefficient i - F.coefficient u else defExp
    else if blk = 2 then
      match G.clockExpression 0 with
      | .primary r0 =>
          let P0 := G.primary r0
          let l := primaryLead P0
          if l < u ∧ P0.coefficient u ≠ 0 then F.coefficient l - F.coefficient u else defExp
      | .ordinary _ => defExp
    else if blk = 3 then
      match G.clockExpression 0 with
      | .primary r0 =>
          let l := primaryLead (G.primary r0)
          if F.coefficient l u ≠ 0 then (1 / d) • F.coefficient i - F.coefficient u else defExp
      | .ordinary _ => defExp
    else if blk = 4 then
      match G.clockExpression 0 with
      | .primary r0 =>
          let l := primaryLead (G.primary r0)
          if F.coefficient l u ≠ 0 then (1 / d) • F.coefficient l - F.coefficient u else defExp
      | .ordinary _ => defExp
    else
      match G.clockExpression 0 with
      | .primary r0 =>
          let l := primaryLead (G.primary r0)
          if F.coefficient i u - F.coefficient l u ≠ 0 then
            (1 / d) • (F.coefficient i - F.coefficient l) - F.coefficient u
          else defExp
      | .ordinary _ => defExp

def additiveGeomExponent (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) : Space m :=
  if ht : t.val < 5 then
    additiveGeomScalarExp hmodel X G t.val
  else
    have hm : 0 < m := by omega
    additiveGeomBlockExp hmodel X G ((t.val - 5) / m) ⟨(t.val - 5) % m, Nat.mod_lt _ hm⟩

theorem additiveGeomScalarExp_pos (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (idx : ℕ) :
    0 < exponentOfCoordinates m (additiveGeomScalarExp hmodel X G idx) := by
  have hd : 0 < (1 / (X.denominator : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  have hi_pos : 0 < exponentOfCoordinates m (F.coefficient i) :=
    (dependent_coeff_pos_local (primaryLead_not_free_local P1)).1
  unfold additiveGeomScalarExp
  match idx with
  | 0 => exact (smul_pos_of_pos_local hd hi_pos).1
  | 1 => exact hi_pos
  | 2 =>
      cases hc : G.clockExpression 0 with
      | primary r0 =>
          exact (smul_pos_of_pos_local hd
            (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).1).1
      | ordinary _ => exact hi_pos
  | 3 =>
      cases hc : G.clockExpression 0 with
      | primary r0 =>
          exact (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).1
      | ordinary _ => exact hi_pos
  | _ + 4 =>
      cases hc : G.clockExpression 0 with
      | primary r0 =>
          exact (smul_pos_of_pos_local hd (inner_retirement_order_local hmodel G hc).2.1).1
      | ordinary _ => exact hi_pos

theorem additiveGeomBlockExp_pos (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : ℕ) (u : Fin m) :
    0 < exponentOfCoordinates m (additiveGeomBlockExp hmodel X G blk u) := by
  classical
  have hd : 0 < (1 / (X.denominator : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  have hi_nf : i ∉ Set.range F.freeNode := primaryLead_not_free_local P1
  have hi_pos : 0 < exponentOfCoordinates m (F.coefficient i) :=
    (dependent_coeff_pos_local hi_nf).1
  have hi_coeff_ne : P1.coefficient i ≠ 0 := (additiveOuterLeadCoeff_pos hmodel G).ne'
  unfold additiveGeomBlockExp
  dsimp only
  by_cases hb0 : blk = 0
  · rw [ite_eq_left hb0]
    by_cases hcond : i < u ∧ P1.coefficient u ≠ 0
    · rw [ite_eq_left hcond]
      exact flag_row_difference_positive_local D hcond.1 hi_nf (P1.primary_logs u hcond.2)
    · rw [ite_eq_right hcond]; exact hi_pos
  · rw [ite_eq_right hb0]
    by_cases hb1 : blk = 1
    · rw [ite_eq_left hb1]
      by_cases hcond : F.coefficient i u ≠ 0
      · rw [ite_eq_left hcond]
        have hu_nf : u ∉ Set.range F.freeNode := P1.polynomial_logs i hi_coeff_ne u hcond
        have hsu : flagFirstIndex (F.coefficient i) ≤ u.val := by
          by_contra hlt
          exact hcond (flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hlt))
        exact (shifted_log_pos_local hd hi_pos hu_nf hsu).1
      · rw [ite_eq_right hcond]; exact hi_pos
    · rw [ite_eq_right hb1]
      by_cases hb2 : blk = 2
      · rw [ite_eq_left hb2]
        cases hc : G.clockExpression 0 with
        | primary r0 =>
            dsimp only
            by_cases hcond : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
            · rw [ite_eq_left hcond]
              exact flag_row_difference_positive_local D hcond.1
                (primaryLead_not_free_local (G.primary r0))
                ((G.primary r0).primary_logs u hcond.2)
            · rw [ite_eq_right hcond]; exact hi_pos
        | ordinary _ => exact hi_pos
      · rw [ite_eq_right hb2]
        by_cases hb3 : blk = 3
        · rw [ite_eq_left hb3]
          cases hc : G.clockExpression 0 with
          | primary r0 =>
              dsimp only
              let P0 := G.primary r0
              let l := primaryLead P0
              by_cases hcond : F.coefficient l u ≠ 0
              · rw [ite_eq_left hcond]
                have hl_ne : P0.coefficient l ≠ 0 :=
                  (Classical.choose_spec P0.positive_leading).1.ne'
                have hu_nf := P0.polynomial_logs l hl_ne u hcond
                have hsl_u : flagFirstIndex (F.coefficient l) ≤ u.val := by
                  by_contra hlt
                  exact hcond (flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hlt))
                have hssl := (inner_retirement_order_local hmodel G hc).2.2.1
                exact (shifted_log_pos_local hd hi_pos hu_nf (le_trans hssl hsl_u)).1
              · rw [ite_eq_right hcond]; exact hi_pos
          | ordinary _ => exact hi_pos
        · rw [ite_eq_right hb3]
          by_cases hb4 : blk = 4
          · rw [ite_eq_left hb4]
            cases hc : G.clockExpression 0 with
            | primary r0 =>
                dsimp only
                let P0 := G.primary r0
                let l := primaryLead P0
                by_cases hcond : F.coefficient l u ≠ 0
                · rw [ite_eq_left hcond]
                  have hl_pos := (dependent_coeff_pos_local (primaryLead_not_free_local P0)).1
                  have hl_ne : P0.coefficient l ≠ 0 :=
                    (Classical.choose_spec P0.positive_leading).1.ne'
                  have hu_nf := P0.polynomial_logs l hl_ne u hcond
                  have hsl_u : flagFirstIndex (F.coefficient l) ≤ u.val := by
                    by_contra hlt
                    exact hcond (flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hlt))
                  exact (shifted_log_pos_local hd hl_pos hu_nf hsl_u).1
                · rw [ite_eq_right hcond]; exact hi_pos
            | ordinary _ => exact hi_pos
          · rw [ite_eq_right hb4]
            cases hc : G.clockExpression 0 with
            | primary r0 =>
                dsimp only
                let P0 := G.primary r0
                let l := primaryLead P0
                by_cases hcond : F.coefficient i u - F.coefficient l u ≠ 0
                · rw [ite_eq_left hcond]
                  have hdiff_pos := (inner_retirement_order_local hmodel G hc).2.1
                  have hl_ne : P0.coefficient l ≠ 0 :=
                    (Classical.choose_spec P0.positive_leading).1.ne'
                  have hu_nf : u ∉ Set.range F.freeNode := by
                    by_cases hiu : F.coefficient i u ≠ 0
                    · exact P1.polynomial_logs i hi_coeff_ne u hiu
                    · have hiu0 : F.coefficient i u = 0 := not_ne_iff.mp hiu
                      have hlu : F.coefficient l u ≠ 0 := by
                        intro hlu0; apply hcond; simp [hiu0, hlu0]
                      exact P0.polynomial_logs l hl_ne u hlu
                  have hru : flagFirstIndex (F.coefficient i - F.coefficient l) ≤ u.val := by
                    by_contra hlt
                    exact hcond (flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hlt))
                  exact (shifted_log_pos_local hd hdiff_pos hu_nf hru).1
                · rw [ite_eq_right hcond]; exact hi_pos
            | ordinary _ => exact hi_pos

theorem additiveGeomExponent_positive (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (t : Fin (5 + 6 * m)) :
    0 < exponentOfCoordinates m (additiveGeomExponent hmodel X G t) := by
  unfold additiveGeomExponent
  split_ifs with ht
  · exact additiveGeomScalarExp_pos hmodel X G t.val
  · exact additiveGeomBlockExp_pos hmodel X G _ _

def additiveGeomScalarFactor (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    ℕ → ComplexSpace n → ℂ :=
  let E := additiveChartExtension G
  let dc : ℂ := (X.denominator : ℂ)
  let i := additiveOuterLeadNode hmodel G
  let A0 := additiveOuterLeadCoeff hmodel G
  fun idx =>
    match idx with
    | 0 => fun w => Complex.exp (-(1 / dc) * ((Real.log A0 : ℂ) + E.background w i))
    | 1 => fun w => Complex.exp (-E.background w i) / (A0 : ℂ)
    | 2 =>
      match G.clockExpression 0 with
      | .primary r0 =>
          let P0 := G.primary r0
          let l := primaryLead P0
          fun w => Complex.exp (-(1 / dc) * ((Real.log (P0.coefficient l) : ℂ) + E.background w l))
      | .ordinary _ => fun _ => 1
    | 3 =>
      match G.clockExpression 0 with
      | .primary r0 =>
          let P0 := G.primary r0
          let l := primaryLead P0
          fun w => Complex.exp (-E.background w l) / (P0.coefficient l : ℂ)
      | .ordinary _ => fun _ => 1
    | _ =>
      match G.clockExpression 0 with
      | .primary r0 =>
          let P0 := G.primary r0
          let l := primaryLead P0
          fun w => Complex.exp ((1 / dc) *
            (((Real.log (P0.coefficient l) - Real.log A0 : ℝ) : ℂ) +
              E.background w l - E.background w i))
      | .ordinary _ => fun _ => 1

def additiveGeomBlockFactor (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (blk : ℕ) (u : Fin m) : ComplexSpace n → ℂ := by
  classical
  let E := additiveChartExtension G
  let dc : ℂ := (X.denominator : ℂ)
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  let A0 := additiveOuterLeadCoeff hmodel G
  exact
    if blk = 0 then
      if i < u ∧ P1.coefficient u ≠ 0 then
        fun w => Complex.exp (E.background w u - E.background w i)
      else fun _ => 1
    else if blk = 1 then
      if F.coefficient i u ≠ 0 then
        fun w => Complex.exp (-(1 / dc) * ((Real.log A0 : ℂ) + E.background w i) + E.background w u)
      else fun _ => 1
    else if blk = 2 then
      match G.clockExpression 0 with
      | .primary r0 =>
          let P0 := G.primary r0
          let l := primaryLead P0
          if l < u ∧ P0.coefficient u ≠ 0 then
            fun w => Complex.exp (E.background w u - E.background w l)
          else fun _ => 1
      | .ordinary _ => fun _ => 1
    else if blk = 3 then
      match G.clockExpression 0 with
      | .primary r0 =>
          let l := primaryLead (G.primary r0)
          if F.coefficient l u ≠ 0 then
            fun w => Complex.exp (-(1 / dc) * ((Real.log A0 : ℂ) + E.background w i) +
              E.background w u)
          else fun _ => 1
      | .ordinary _ => fun _ => 1
    else if blk = 4 then
      match G.clockExpression 0 with
      | .primary r0 =>
          let P0 := G.primary r0
          let l := primaryLead P0
          if F.coefficient l u ≠ 0 then
            fun w => Complex.exp (-(1 / dc) * ((Real.log (P0.coefficient l) : ℂ) + E.background w l) +
              E.background w u)
          else fun _ => 1
      | .ordinary _ => fun _ => 1
    else
      match G.clockExpression 0 with
      | .primary r0 =>
          let P0 := G.primary r0
          let l := primaryLead P0
          if F.coefficient i u - F.coefficient l u ≠ 0 then
            fun w => Complex.exp ((1 / dc) *
              (((Real.log (P0.coefficient l) - Real.log A0 : ℝ) : ℂ) +
                E.background w l - E.background w i) + E.background w u)
          else fun _ => 1
      | .ordinary _ => fun _ => 1

def additiveGeomFactor (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) : ComplexSpace n → ℂ :=
  if ht : t.val < 5 then
    additiveGeomScalarFactor hmodel X G t.val
  else
    have hm : 0 < m := by omega
    additiveGeomBlockFactor hmodel X G ((t.val - 5) / m) ⟨(t.val - 5) % m, Nat.mod_lt _ hm⟩

theorem analyticOnNhd_additiveGeomScalarFactor (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (idx : ℕ) :
    AnalyticOnNhd ℂ (additiveGeomScalarFactor hmodel X G idx) (additiveGeomOrdDomain X G) := by
  let E := additiveChartExtension G
  have hsub : additiveGeomOrdDomain X G ⊆ E.domain := fun w hw =>
    (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.1
  have hbg (u : Fin m) : AnalyticOnNhd ℂ (fun w => E.background w u) (additiveGeomOrdDomain X G) :=
    (E.background_analytic u).mono hsub
  unfold additiveGeomScalarFactor
  match idx with
  | 0 => intro w hw; exact (analyticAt_const.mul (analyticAt_const.add (hbg _ w hw))).cexp
  | 1 => intro w hw; exact ((hbg _ w hw).neg.cexp).mul analyticAt_const
  | 2 =>
      cases G.clockExpression 0 with
      | primary _ =>
          intro w hw; exact (analyticAt_const.mul (analyticAt_const.add (hbg _ w hw))).cexp
      | ordinary _ => exact analyticOnNhd_const
  | 3 =>
      cases G.clockExpression 0 with
      | primary _ =>
          intro w hw; exact ((hbg _ w hw).neg.cexp).mul analyticAt_const
      | ordinary _ => exact analyticOnNhd_const
  | _ + 4 =>
      cases G.clockExpression 0 with
      | primary _ =>
          intro w hw
          exact (analyticAt_const.mul
            ((analyticAt_const.add (hbg _ w hw)).sub (hbg _ w hw))).cexp
      | ordinary _ => exact analyticOnNhd_const

theorem analyticOnNhd_additiveGeomBlockFactor (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : ℕ) (u : Fin m) :
    AnalyticOnNhd ℂ (additiveGeomBlockFactor hmodel X G blk u) (additiveGeomOrdDomain X G) := by
  classical
  let E := additiveChartExtension G
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  have hsub : additiveGeomOrdDomain X G ⊆ E.domain := fun w hw =>
    (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.1
  have hbg (v : Fin m) : AnalyticOnNhd ℂ (fun w => E.background w v) (additiveGeomOrdDomain X G) :=
    (E.background_analytic v).mono hsub
  unfold additiveGeomBlockFactor
  dsimp only
  by_cases hb0 : blk = 0
  · rw [ite_eq_left hb0]
    by_cases hcond : i < u ∧ P1.coefficient u ≠ 0
    · rw [ite_eq_left hcond]; intro w hw; exact ((hbg _ w hw).sub (hbg _ w hw)).cexp
    · rw [ite_eq_right hcond]; exact analyticOnNhd_const
  · rw [ite_eq_right hb0]
    by_cases hb1 : blk = 1
    · rw [ite_eq_left hb1]
      by_cases hcond : F.coefficient i u ≠ 0
      · rw [ite_eq_left hcond]; intro w hw
        exact ((analyticAt_const.mul (analyticAt_const.add (hbg _ w hw))).add (hbg _ w hw)).cexp
      · rw [ite_eq_right hcond]; exact analyticOnNhd_const
    · rw [ite_eq_right hb1]
      by_cases hb2 : blk = 2
      · rw [ite_eq_left hb2]
        cases G.clockExpression 0 with
        | primary r0 =>
            dsimp only
            by_cases hcond : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
            · rw [ite_eq_left hcond]; intro w hw; exact ((hbg _ w hw).sub (hbg _ w hw)).cexp
            · rw [ite_eq_right hcond]; exact analyticOnNhd_const
        | ordinary _ => exact analyticOnNhd_const
      · rw [ite_eq_right hb2]
        by_cases hb3 : blk = 3
        · rw [ite_eq_left hb3]
          cases G.clockExpression 0 with
          | primary r0 =>
              dsimp only
              by_cases hcond : F.coefficient (primaryLead (G.primary r0)) u ≠ 0
              · rw [ite_eq_left hcond]; intro w hw
                exact ((analyticAt_const.mul (analyticAt_const.add (hbg _ w hw))).add (hbg _ w hw)).cexp
              · rw [ite_eq_right hcond]; exact analyticOnNhd_const
          | ordinary _ => exact analyticOnNhd_const
        · rw [ite_eq_right hb3]
          by_cases hb4 : blk = 4
          · rw [ite_eq_left hb4]
            cases G.clockExpression 0 with
            | primary r0 =>
                dsimp only
                by_cases hcond : F.coefficient (primaryLead (G.primary r0)) u ≠ 0
                · rw [ite_eq_left hcond]; intro w hw
                  exact ((analyticAt_const.mul (analyticAt_const.add (hbg _ w hw))).add (hbg _ w hw)).cexp
                · rw [ite_eq_right hcond]; exact analyticOnNhd_const
            | ordinary _ => exact analyticOnNhd_const
          · rw [ite_eq_right hb4]
            cases G.clockExpression 0 with
            | primary r0 =>
                dsimp only
                by_cases hcond :
                    F.coefficient i u - F.coefficient (primaryLead (G.primary r0)) u ≠ 0
                · rw [ite_eq_left hcond]; intro w hw
                  exact (((analyticAt_const.mul
                    ((analyticAt_const.add (hbg _ w hw)).sub (hbg _ w hw))).add (hbg _ w hw))).cexp
                · rw [ite_eq_right hcond]; exact analyticOnNhd_const
            | ordinary _ => exact analyticOnNhd_const

theorem analyticOnNhd_additiveGeomFactor (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (t : Fin (5 + 6 * m)) :
    AnalyticOnNhd ℂ (additiveGeomFactor hmodel X G t) (additiveGeomOrdDomain X G) := by
  unfold additiveGeomFactor
  split_ifs with ht
  · exact analyticOnNhd_additiveGeomScalarFactor hmodel X G t.val
  · exact analyticOnNhd_additiveGeomBlockFactor hmodel X G _ _

def additiveThetaQ (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ := by
  classical
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  let A0 := additiveOuterLeadCoeff hmodel G
  exact (∑ u : Fin m,
      if i < u ∧ P1.coefficient u ≠ 0 then
        ((P1.coefficient u / A0 : ℝ) : ℂ) * y.1 (slotBlock 0 u)
      else 0) +
    chartClock1Ord G y.2 * y.1 (slotZiInv m)

def additiveThetaInner (G : PrimitiveFlagMap model D)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ := by
  classical
  exact match G.clockExpression 0 with
  | .primary r0 =>
      let P0 := G.primary r0
      let l := primaryLead P0
      let A1 := P0.coefficient l
      (∑ u : Fin m,
        if l < u ∧ P0.coefficient u ≠ 0 then
          ((P0.coefficient u / A1 : ℝ) : ℂ) * y.1 (slotBlock 2 u)
        else 0) +
        chartClock0Ord G y.2 * y.1 (slotZlInv m)
  | .ordinary _ => 0

def unitPower (α : ℝ) (θ : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * Complex.log (1 + θ))

def additiveSmallArgs (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :
    Fin 5 → ℂ := by
  classical
  let E := additiveChartExtension G
  let d : ℝ := (X.denominator : ℝ)
  let i := additiveOuterLeadNode hmodel G
  let A0 := additiveOuterLeadCoeff hmodel G
  let θQ := additiveThetaQ hmodel G y
  let θq := additiveThetaInner G y
  let uQm := unitPower (-1 / d) θQ
  let logQ_lin :=
    y.1 (slotHQ m) * ((Real.log A0 : ℂ) + E.background y.2 i + Complex.log (1 + θQ)) +
      ∑ u : Fin m,
        if F.coefficient i u ≠ 0 then (F.coefficient i u : ℂ) * y.1 (slotBlock 1 u) else 0
  exact match G.clockExpression 0 with
  | .primary r0 =>
      let P0 := G.primary r0
      let l := primaryLead P0
      let A1 := P0.coefficient l
      let uqp := unitPower (1 / d) θq
      let uqm := unitPower (-1 / d) θq
      ![y.1 (slotRho m) * uqp * uQm,
        uqp * uQm *
          (y.1 (slotRho m) * (((Real.log A0 - Real.log A1 : ℝ) : ℂ) +
              E.background y.2 i - E.background y.2 l +
              Complex.log (1 + θQ) - Complex.log (1 + θq)) +
            ∑ u : Fin m,
              if F.coefficient i u - F.coefficient l u ≠ 0 then
                ((F.coefficient i u - F.coefficient l u : ℝ) : ℂ) * y.1 (slotBlock 5 u)
              else 0),
        uQm * logQ_lin,
        uQm *
          (y.1 (slotHQ m) * ((Real.log A1 : ℂ) + E.background y.2 l + Complex.log (1 + θq)) +
            ∑ u : Fin m,
              if F.coefficient l u ≠ 0 then (F.coefficient l u : ℂ) * y.1 (slotBlock 3 u) else 0),
        uqm *
          (y.1 (slotHq m) * ((Real.log A1 : ℂ) + E.background y.2 l + Complex.log (1 + θq)) +
            ∑ u : Fin m,
              if F.coefficient l u ≠ 0 then (F.coefficient l u : ℂ) * y.1 (slotBlock 4 u) else 0)]
  | .ordinary _ =>
      let qv := chartClock0Ord G y.2
      ![chargePower X.denominator 1 qv * y.1 (slotHQ m) * uQm,
        chargePower X.denominator 1 qv * uQm *
          (logQ_lin - y.1 (slotHQ m) * Complex.log qv),
        uQm * logQ_lin,
        y.1 (slotHQ m) * uQm * Complex.log qv,
        chargePower X.denominator (-1) qv * Complex.log qv]

theorem slitPlane_one_add_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    1 + z ∈ Complex.slitPlane := by
  apply Or.inl
  have hre : -‖z‖ ≤ z.re := (neg_le_neg (Complex.abs_re_le_norm z)).trans (neg_abs_le z.re)
  simp only [Complex.add_re, Complex.one_re]
  linarith

theorem analyticAt_additiveThetaQ (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y.2 ∈ additiveGeomOrdDomain X G) :
    AnalyticAt ℂ (additiveThetaQ hmodel G) y := by
  classical
  have hc1 : y.2 ∈ (additiveChartData G).clock1.domain :=
    (additiveGeomOrdDomain_subset_target X G hy).1.1.1.2
  have hfst (s : Fin (5 + 6 * m)) :
      AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => z.1 s) y :=
    analyticAt_comp_local
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ) s).analyticAt y.1)
      analyticAt_fst
  unfold additiveThetaQ
  refine (Finset.analyticAt_fun_sum _ fun u _ => ?_).add
    ((analyticAt_comp_local (analyticAt_chartClock1Ord G hc1) analyticAt_snd).mul (hfst _))
  split_ifs
  · exact analyticAt_const.mul (hfst _)
  · exact analyticAt_const

theorem analyticAt_additiveThetaInner (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D)
    {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y.2 ∈ additiveGeomOrdDomain X G) :
    AnalyticAt ℂ (additiveThetaInner G) y := by
  classical
  have hc0 : y.2 ∈ (additiveChartData G).clock0.domain :=
    (additiveGeomOrdDomain_subset_target X G hy).1.1.1.1.2
  have hfst (s : Fin (5 + 6 * m)) :
      AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => z.1 s) y :=
    analyticAt_comp_local
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ) s).analyticAt y.1)
      analyticAt_fst
  unfold additiveThetaInner
  cases G.clockExpression 0 with
  | primary r0 =>
      dsimp only
      refine (Finset.analyticAt_fun_sum _ fun u _ => ?_).add
        ((analyticAt_comp_local (analyticAt_chartClock0Ord G hc0) analyticAt_snd).mul (hfst _))
      split_ifs
      · exact analyticAt_const.mul (hfst _)
      · exact analyticAt_const
  | ordinary _ => exact analyticAt_const

theorem analyticAt_additiveSmallArgs (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y.2 ∈ additiveGeomOrdDomain X G)
    (hθQ : ‖additiveThetaQ hmodel G y‖ < 1 / 2)
    (hθq : ‖additiveThetaInner G y‖ < 1 / 2) :
    AnalyticAt ℂ (additiveSmallArgs hmodel X G) y := by
  classical
  let E := additiveChartExtension G
  have htarget := additiveGeomOrdDomain_subset_target X G hy
  have hE : y.2 ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : y.2 ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hfst (s : Fin (5 + 6 * m)) :
      AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => z.1 s) y :=
    analyticAt_comp_local
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ) s).analyticAt y.1)
      analyticAt_fst
  have hbg (u : Fin m) :
      AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => E.background z.2 u) y :=
    analyticAt_comp_local (E.background_analytic u y.2 hE) analyticAt_snd
  have haθQ := analyticAt_additiveThetaQ hmodel X G hy
  have haθq := analyticAt_additiveThetaInner X G hy
  have hlogQ : AnalyticAt ℂ (fun z => Complex.log (1 + additiveThetaQ hmodel G z)) y :=
    (analyticAt_const.add haθQ).clog (slitPlane_one_add_of_norm_lt_half hθQ)
  have hlogq : AnalyticAt ℂ (fun z => Complex.log (1 + additiveThetaInner G z)) y :=
    (analyticAt_const.add haθq).clog (slitPlane_one_add_of_norm_lt_half hθq)
  have huQ (α : ℝ) : AnalyticAt ℂ (fun z => unitPower α (additiveThetaQ hmodel G z)) y :=
    (analyticAt_const.mul hlogQ).cexp
  have huq (α : ℝ) : AnalyticAt ℂ (fun z => unitPower α (additiveThetaInner G z)) y :=
    (analyticAt_const.mul hlogq).cexp
  have hlinQ : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n =>
        z.1 (slotHQ m) * ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
          E.background z.2 (additiveOuterLeadNode hmodel G) +
          Complex.log (1 + additiveThetaQ hmodel G z)) +
        ∑ u : Fin m,
          if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
            (F.coefficient (additiveOuterLeadNode hmodel G) u : ℂ) * z.1 (slotBlock 1 u)
          else 0) y := by
    refine ((hfst _).mul ((analyticAt_const.add (hbg _)).add hlogQ)).add
      (Finset.analyticAt_fun_sum _ fun u _ => ?_)
    split_ifs
    · exact analyticAt_const.mul (hfst _)
    · exact analyticAt_const
  apply analyticAt_pi_iff.mpr
  intro idx
  unfold additiveSmallArgs
  cases hc : G.clockExpression 0 with
  | primary r0 =>
      fin_cases idx
      · exact ((hfst _).mul (huq _)).mul (huQ _)
      · refine ((huq _).mul (huQ _)).mul ?_
        refine ((hfst _).mul ((((analyticAt_const.add (hbg _)).sub (hbg _)).add hlogQ).sub hlogq)).add
          (Finset.analyticAt_fun_sum _ fun u _ => ?_)
        split_ifs
        · exact analyticAt_const.mul (hfst _)
        · exact analyticAt_const
      · exact (huQ _).mul hlinQ
      · refine (huQ _).mul (((hfst _).mul ((analyticAt_const.add (hbg _)).add hlogq)).add
          (Finset.analyticAt_fun_sum _ fun u _ => ?_))
        split_ifs
        · exact analyticAt_const.mul (hfst _)
        · exact analyticAt_const
      · refine (huq _).mul (((hfst _).mul ((analyticAt_const.add (hbg _)).add hlogq)).add
          (Finset.analyticAt_fun_sum _ fun u _ => ?_))
        split_ifs
        · exact analyticAt_const.mul (hfst _)
        · exact analyticAt_const
  | ordinary v =>
      have hord_target := htarget.2.2.2.2
      rw [hc] at hord_target
      have hvpos := (ordinary_innerClock_mem_innerRoom X G hc D.ordinary_contains).2.1
      have hre_pos : 0 < (chartClock0Ord G y.2).re := by
        have := X.threshold_large
        linarith [hord_target.1]
      have hslit : chartClock0Ord G y.2 ∈ Complex.slitPlane := Or.inl hre_pos
      have hqv : AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n =>
          chartClock0Ord G z.2) y :=
        analyticAt_comp_local (analyticAt_chartClock0Ord G hc0) analyticAt_snd
      have hqv_log : AnalyticAt ℂ (fun z => Complex.log (chartClock0Ord G z.2)) y :=
        hqv.clog hslit
      have hqv_pow (kpow : ℤ) :
          AnalyticAt ℂ (fun z => chargePower X.denominator kpow (chartClock0Ord G z.2)) y := by
        unfold chargePower
        exact hqv.cpow analyticAt_const hslit
      fin_cases idx
      · exact ((hqv_pow 1).mul (hfst _)).mul (huQ _)
      · exact ((hqv_pow 1).mul (huQ _)).mul (hlinQ.sub ((hfst _).mul hqv_log))
      · exact (huQ _).mul hlinQ
      · exact ((hfst _).mul (huQ _)).mul hqv_log
      · exact (hqv_pow (-1)).mul hqv_log

def additiveGeomRoom (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    Set ((Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ additiveGeomOrdDomain X G ∧
    ‖additiveThetaQ hmodel G y‖ < 1 / 16 ∧
    ‖additiveThetaInner G y‖ < 1 / 16 ∧
    additiveSmallArgs hmodel X G y ∈ Metric.ball 0 (X.radius / 2)}

def additiveGeomWideRoom (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    Set ((Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ additiveGeomOrdDomain X G ∧
    ‖additiveThetaQ hmodel G y‖ < 1 / 8 ∧
    ‖additiveThetaInner G y‖ < 1 / 8 ∧
    additiveSmallArgs hmodel X G y ∈ Metric.ball 0 X.radius}

theorem isOpen_additiveGeomRoom_aux (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (θBound ζBound : ℝ) (hθ : θBound ≤ 1 / 4) :
    IsOpen {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n |
      y.2 ∈ additiveGeomOrdDomain X G ∧
      ‖additiveThetaQ hmodel G y‖ < θBound ∧
      ‖additiveThetaInner G y‖ < θBound ∧
      additiveSmallArgs hmodel X G y ∈ Metric.ball 0 ζBound} := by
  let U0 : Set ((Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :=
    Prod.snd ⁻¹' additiveGeomOrdDomain X G
  have hU0 : IsOpen U0 := Metric.isOpen_ball.preimage continuous_snd
  have hcontQ : ContinuousOn (fun y => ‖additiveThetaQ hmodel G y‖) U0 := fun y hy =>
    (continuous_norm.continuousAt.comp
      (analyticAt_additiveThetaQ hmodel X G hy).continuousAt).continuousWithinAt
  have hcontq : ContinuousOn (fun y => ‖additiveThetaInner G y‖) U0 := fun y hy =>
    (continuous_norm.continuousAt.comp
      (analyticAt_additiveThetaInner X G hy).continuousAt).continuousWithinAt
  let U1 : Set ((Fin (5 + 6 * m) → ℂ) × ComplexSpace n) :=
    (U0 ∩ (fun y => ‖additiveThetaQ hmodel G y‖) ⁻¹' Iio θBound) ∩
      (U0 ∩ (fun y => ‖additiveThetaInner G y‖) ⁻¹' Iio θBound)
  have hU1 : IsOpen U1 :=
    (hcontQ.isOpen_inter_preimage hU0 isOpen_Iio).inter
      (hcontq.isOpen_inter_preimage hU0 isOpen_Iio)
  have hcontArgs : ContinuousOn (additiveSmallArgs hmodel X G) U1 := fun y hy =>
    (analyticAt_additiveSmallArgs hmodel X G hy.1.1
      (lt_of_lt_of_le hy.1.2 (by linarith))
      (lt_of_lt_of_le hy.2.2 (by linarith))).continuousAt.continuousWithinAt
  have hU2 : IsOpen (U1 ∩ additiveSmallArgs hmodel X G ⁻¹' Metric.ball 0 ζBound) :=
    hcontArgs.isOpen_inter_preimage hU1 Metric.isOpen_ball
  convert hU2 using 1
  ext y
  exact ⟨fun hy => ⟨⟨⟨hy.1, hy.2.1⟩, ⟨hy.1, hy.2.2.1⟩⟩, hy.2.2.2⟩,
    fun hy => ⟨hy.1.1.1, hy.1.1.2, hy.1.2.2, hy.2⟩⟩

abbrev additiveGeomPresentation (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    FlagPresentation (additiveChartExtension G) where
  count := 5 + 6 * m
  exponent := additiveGeomExponent hmodel X G
  exponent_positive := additiveGeomExponent_positive hmodel X G
  ordinaryDomain := additiveGeomOrdDomain X G
  ordinaryDomain_open := Metric.isOpen_ball
  ordinaryDomain_chart := fun _ hw =>
    (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.1
  factor := additiveGeomFactor hmodel X G
  factor_analytic := analyticOnNhd_additiveGeomFactor hmodel X G
  room := additiveGeomRoom hmodel X G
  room_open := isOpen_additiveGeomRoom_aux hmodel X G (1 / 16) (X.radius / 2) (by norm_num)
  value := fun _ => 0
  analytic := analyticOnNhd_const

/-! ### Constructive finiteness of matching multi-indices and parameterized extraction -/

def matchesBoundAux {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) : ℕ → ℕ
  | 0 => 0
  | u + 1 =>
    if hu : u < j then
      let prev := matchesBoundAux P j hj α u
      let numer : ℝ := |α ⟨u, hu⟩| +
        ∑ t : Fin P.count, (prev : ℝ) * |P.exponent t ⟨u, lt_of_lt_of_le hu hj⟩|
      Finset.univ.sup fun t : Fin P.count =>
        if flagFirstIndex (P.exponent t) = u then
          max prev (⌈numer / P.exponent t ⟨u, lt_of_lt_of_le hu hj⟩⌉₊ + 1)
        else prev
    else matchesBoundAux P j hj α u

theorem matchesBoundAux_mono {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (hp : 0 < P.count) (u : ℕ) :
    matchesBoundAux P j hj α u ≤ matchesBoundAux P j hj α (u + 1) := by
  simp only [matchesBoundAux]
  split_ifs with hu
  · let t0 : Fin P.count := ⟨0, hp⟩
    refine le_trans ?_ (Finset.le_sup (f := fun t : Fin P.count =>
      if flagFirstIndex (P.exponent t) = u then
        max (matchesBoundAux P j hj α u)
          (⌈(|α ⟨u, hu⟩| + ∑ t : Fin P.count,
            (matchesBoundAux P j hj α u : ℝ) *
              |P.exponent t ⟨u, lt_of_lt_of_le hu hj⟩|) /
            P.exponent t ⟨u, lt_of_lt_of_le hu hj⟩⌉₊ + 1)
      else matchesBoundAux P j hj α u) (Finset.mem_univ t0))
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · exact le_rfl

theorem matches_le_boundAux {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (hp : 0 < P.count) {β : Fin P.count → ℕ}
    (hβ : P.Matches j hj α β) :
    ∀ u ≤ j, ∀ t : Fin P.count, flagFirstIndex (P.exponent t) < u →
      β t ≤ matchesBoundAux P j hj α u := by
  intro u
  induction u with
  | zero =>
      intro _ _ ht
      exact (Nat.not_lt_zero _ ht).elim
  | succ u ih =>
      intro huj t ht
      have hu : u < j := Nat.lt_of_succ_le huj
      have hum : u < m := lt_of_lt_of_le hu hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · exact (ih (le_of_lt hu) t hlt).trans (matchesBoundAux_mono P j hj α hp u)
      · simp only [matchesBoundAux, dite_eq_left hu]
        refine le_trans ?_ (Finset.le_sup (f := fun s : Fin P.count =>
          if flagFirstIndex (P.exponent s) = u then
            max (matchesBoundAux P j hj α u)
              (⌈(|α ⟨u, hu⟩| + ∑ s' : Fin P.count,
                (matchesBoundAux P j hj α u : ℝ) *
                  |P.exponent s' ⟨u, hum⟩|) /
                P.exponent s ⟨u, hum⟩⌉₊ + 1)
          else matchesBoundAux P j hj α u) (Finset.mem_univ t))
        rw [ite_eq_left heq]
        refine le_trans ?_ (le_max_right _ _)
        have hpos_exp : 0 < P.exponent t ⟨u, hum⟩ := by
          have hf := flagFirstIndex_pos_local (P.exponent_positive t)
          have hfin : (⟨flagFirstIndex (P.exponent t),
              flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩ : Fin m) = ⟨u, hum⟩ :=
            Fin.ext heq
          simpa [hfin] using hf
        have hsum_eq := hβ.2 ⟨u, hu⟩
        have hterm_bound : (β t : ℝ) * P.exponent t ⟨u, hum⟩ ≤
            |α ⟨u, hu⟩| + ∑ s : Fin P.count,
              (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| := by
          have hsplit : (β t : ℝ) * P.exponent t ⟨u, hum⟩ ≤
              ∑ s : Fin P.count,
                if flagFirstIndex (P.exponent s) = u then
                  (β s : ℝ) * P.exponent s ⟨u, hum⟩
                else 0 := by
            have hself : (β t : ℝ) * P.exponent t ⟨u, hum⟩ =
                (if flagFirstIndex (P.exponent t) = u then
                  (β t : ℝ) * P.exponent t ⟨u, hum⟩ else 0) :=
              (ite_eq_left heq).symm
            rw [hself]
            refine Finset.single_le_sum
              (f := fun s : Fin P.count =>
                if flagFirstIndex (P.exponent s) = u then
                  (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0)
              (fun s _ => ?_) (Finset.mem_univ t)
            split_ifs with hs
            · have hps : 0 < P.exponent s ⟨u, hum⟩ := by
                have hf := flagFirstIndex_pos_local (P.exponent_positive s)
                have hfin : (⟨flagFirstIndex (P.exponent s),
                    flagFirstIndex_lt_of_pos_local (P.exponent_positive s)⟩ : Fin m) = ⟨u, hum⟩ :=
                  Fin.ext hs
                simpa [hfin] using hf
              positivity
            · exact le_rfl
          have htotal : (∑ s : Fin P.count, (β s : ℝ) * P.exponent s ⟨u, hum⟩) =
              (∑ s : Fin P.count,
                if flagFirstIndex (P.exponent s) = u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) +
              (∑ s : Fin P.count,
                if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro s _
            rcases lt_trichotomy (flagFirstIndex (P.exponent s)) u with hslt | hseq | hsgt
            · rw [ite_eq_right (ne_of_lt hslt), ite_eq_left hslt, zero_add]
            · rw [ite_eq_left hseq, ite_eq_right (by omega), add_zero]
            · rw [ite_eq_right (ne_of_gt hsgt), ite_eq_right (by omega), add_zero,
                flagFirstIndex_zero_of_lt_local hum hsgt, mul_zero]
          have hprev_le : -(∑ s : Fin P.count,
                if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0) ≤
              ∑ s : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| := by
            calc -(∑ s : Fin P.count,
                  if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0)
              _ ≤ |∑ s : Fin P.count,
                  if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0| :=
                  neg_le_abs _
              _ ≤ ∑ s : Fin P.count,
                  |if flagFirstIndex (P.exponent s) < u then (β s : ℝ) * P.exponent s ⟨u, hum⟩ else 0| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ s : Fin P.count,
                  (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩| := by
                  apply Finset.sum_le_sum
                  intro s _
                  split_ifs with hslt
                  · rw [abs_mul, Nat.abs_cast]
                    exact mul_le_mul_of_nonneg_right
                      (Nat.cast_le.mpr (ih (le_of_lt hu) s hslt)) (abs_nonneg _)
                  · rw [abs_zero]
                    positivity
          have hle_alpha : α ⟨u, hu⟩ ≤ |α ⟨u, hu⟩| := le_abs_self _
          linarith
        have hdiv : (β t : ℝ) ≤
            (|α ⟨u, hu⟩| + ∑ s : Fin P.count,
              (matchesBoundAux P j hj α u : ℝ) * |P.exponent s ⟨u, hum⟩|) /
              P.exponent t ⟨u, hum⟩ :=
          (le_div_iff₀ hpos_exp).mpr hterm_bound
        exact (Nat.cast_le.mp (hdiv.trans (Nat.le_ceil _))).trans (Nat.le_succ _)

def matchingFinset {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) : Finset (Fin P.count → ℕ) := by
  classical
  let B := matchesBoundAux P j hj α j
  exact (Fintype.piFinset fun _ : Fin P.count => Finset.range (B + 1)).filter
    fun β => P.Matches j hj α β

theorem mem_matchingFinset_iff {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (hp : 0 < P.count) (β : Fin P.count → ℕ) :
    β ∈ matchingFinset P j hj α ↔ P.Matches j hj α β := by
  classical
  simp only [matchingFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun t => ?_, h⟩⟩
  by_cases hearly : P.Early j t
  · exact Nat.lt_succ_of_le (matches_le_boundAux P j hj α hp h j le_rfl t hearly)
  · rw [h.1 t hearly]
    exact Nat.zero_lt_succ _

def smallTaylorCoeffParam {p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (β : Fin p → ℕ) : ℂ :=
  iteratedFDeriv ℂ (multiIndexList β).length f y
      (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) /
    ∏ t, ((β t).factorial : ℂ)

def paramExtract {E : FlagChartExtension D} (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (qFn : ComplexSpace (n + k) → ℂ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) : ℂ :=
  ∑ β ∈ matchingFinset P j hj α,
    smallTaylorCoeffParam f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) β *
      ∏ t, P.shifted j t x ^ β t

theorem analyticAt_flagShiftFrom_local (E : FlagChartExtension D) (j : ℕ)
    (ν : Space m) {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (flagShiftFrom E j ν) x := by
  have hscales := analyticAt_flagScales_local E x hx
  unfold flagShiftFrom
  refine (Finset.analyticAt_fun_sum _ fun l _ => ?_).neg.cexp
  split_ifs
  · exact analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)
  · exact analyticAt_const

theorem analyticAt_paramExtract {E : FlagChartExtension D} (P : FlagPresentation E)
    {U : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n))}
    {f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {qFn : ComplexSpace (n + k) → ℂ}
    (j : ℕ) (hj : j ≤ m) (α : Space j) {x : ComplexSpace (n + k)}
    (hord : complexOrdinaryPart x ∈ P.ordinaryDomain)
    (hq : AnalyticAt ℂ qFn x)
    (hmem : ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) ∈ U) :
    AnalyticAt ℂ (paramExtract P f qFn j hj α) x := by
  classical
  have hE : complexOrdinaryPart x ∈ E.domain := P.ordinaryDomain_chart hord
  have hpt1 : AnalyticAt ℂ (fun z => (P.pointAt j z).1) x := by
    apply analyticAt_pi_iff.mpr
    intro t
    change AnalyticAt ℂ (fun z => if P.Early j t then (0 : ℂ) else P.argument t z) x
    split_ifs
    · exact analyticAt_const
    · exact (analyticAt_flagShiftFrom_local E 0 (P.exponent t) hE).mul
        (analyticAt_comp_local (P.factor_analytic t _ hord) (analyticAt_complexOrdinaryPart_local x))
  have hpt : AnalyticAt ℂ
      (fun z => ((P.pointAt j z).1, (qFn z, complexOrdinaryPart z))) x :=
    hpt1.prod (hq.prod (analyticAt_complexOrdinaryPart_local x))
  unfold paramExtract
  refine Finset.analyticAt_fun_sum _ fun β _ => ?_
  have hiter : AnalyticOnNhd ℂ (iteratedFDeriv ℂ (multiIndexList β).length f) U :=
    hf.iteratedFDeriv (multiIndexList β).length
  let v := fun r : Fin (multiIndexList β).length =>
    ((Pi.single ((multiIndexList β).get r) 1 : Fin P.count → ℂ), (0 : ℂ × ComplexSpace n))
  let evalCLM := ContinuousMultilinearMap.apply ℂ
    (fun _ : Fin (multiIndexList β).length => (Fin P.count → ℂ) × (ℂ × ComplexSpace n)) ℂ v
  have hcoeff : AnalyticAt ℂ
      (fun z => smallTaylorCoeffParam f ((P.pointAt j z).1, (qFn z, complexOrdinaryPart z)) β) x := by
    have hev : AnalyticAt ℂ
        (fun y => evalCLM (iteratedFDeriv ℂ (multiIndexList β).length f y))
        ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) :=
      analyticAt_comp_of (hiter _ hmem) (evalCLM.analyticAt _)
    exact (analyticAt_comp_of hpt hev).mul analyticAt_const
  have hprod : AnalyticAt ℂ (fun z => ∏ t : Fin P.count, P.shifted j t z ^ β t) x := by
    refine Finset.analyticAt_fun_prod _ fun t _ => ?_
    exact ((analyticAt_flagShiftFrom_local E j (P.exponent t) hE).mul
      (analyticAt_comp_local (P.factor_analytic t _ hord)
        (analyticAt_complexOrdinaryPart_local x))).pow (β t)
  exact hcoeff.mul hprod

/-! ### Independence helpers and holomorphy of formal charge series -/

theorem flagScaleVector_eq_of_free_eq_local (B : ComplexSpace m)
    (X' Y' : ComplexSpace k) (depth : ℕ)
    (hfree : ∀ j : Fin k, depth ≤ (F.freeNode j).val → X' j = Y' j) :
    ∀ l : Fin m, depth ≤ l.val → flagScaleVector F B X' l = flagScaleVector F B Y' l := by
  classical
  have hiterate : ∀ r (l : Fin m), m ≤ r + l.val → depth ≤ l.val →
      ((flagScaleStep F B X')^[r] 0) l = ((flagScaleStep F B Y')^[r] 0) l := by
    intro r
    induction r with
    | zero =>
        intro l hl _
        omega
    | succ r ih =>
        intro l hl hd
        rw [Function.iterate_succ_apply' (flagScaleStep F B X') r 0,
            Function.iterate_succ_apply' (flagScaleStep F B Y') r 0]
        by_cases hfn : l ∈ Set.range F.freeNode
        · rw [flagScaleStep_free_local B X' _ hfn, flagScaleStep_free_local B Y' _ hfn]
          apply hfree
          rw [Classical.choose_spec (Set.mem_range.mp hfn)]
          exact hd
        · rw [flagScaleStep_dependent_local B X' _ hfn, flagScaleStep_dependent_local B Y' _ hfn]
          apply congrArg Complex.exp
          apply congrArg (· + B l)
          apply Finset.sum_congr rfl
          intro j _
          by_cases hzero : F.coefficient l j = 0
          · simp [hzero]
          · have hlt : l < j := by
              by_contra hle
              exact hzero (F.triangular l j (le_of_not_gt hle))
            exact congrArg ((F.coefficient l j : ℂ) * ·) (ih j (by omega) (by omega))
  intro l hl
  exact hiterate m l (by omega) hl

theorem flagScales_eq_of_independent_local (E : FlagChartExtension D)
    (x y : ComplexSpace (n + k)) (depth : ℕ)
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ j : Fin k, depth ≤ (F.freeNode j).val → complexFreePart x j = complexFreePart y j) :
    ∀ l : Fin m, depth ≤ l.val → flagScales E x l = flagScales E y l := by
  intro l hl
  unfold flagScales
  rw [hord]
  exact flagScaleVector_eq_of_free_eq_local (E.background (complexOrdinaryPart y))
    (complexFreePart x) (complexFreePart y) depth hfree l hl

theorem flagShiftFrom_eq_of_independent_local (E : FlagChartExtension D)
    (j : ℕ) (ν : Space m) (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ q : Fin k, j ≤ (F.freeNode q).val → complexFreePart x q = complexFreePart y q) :
    flagShiftFrom E j ν x = flagShiftFrom E j ν y := by
  unfold flagShiftFrom
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  split_ifs with hjl
  · rw [flagScales_eq_of_independent_local E x y j hord hfree l hjl]
  · rfl

theorem flagShiftFrom_zero_eq_of_firstIndex_local (E : FlagChartExtension D)
    (j : ℕ) {ν : Space m} (hj : j ≤ flagFirstIndex ν) (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ q : Fin k, j ≤ (F.freeNode q).val → complexFreePart x q = complexFreePart y q) :
    flagShiftFrom E 0 ν x = flagShiftFrom E 0 ν y := by
  unfold flagShiftFrom
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  simp only [Nat.zero_le, ite_true]
  by_cases hlt : l.val < j
  · rw [flagFirstIndex_zero_of_lt_local l.isLt (lt_of_lt_of_le hlt hj)]
    simp
  · rw [flagScales_eq_of_independent_local E x y j hord hfree l (Nat.le_of_not_lt hlt)]

theorem pointAt_eq_of_independent_local {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ q : Fin k, j ≤ (F.freeNode q).val → complexFreePart x q = complexFreePart y q) :
    P.pointAt j x = P.pointAt j y := by
  classical
  unfold FlagPresentation.pointAt
  ext t
  · dsimp only
    split_ifs with he
    · rfl
    · unfold FlagPresentation.argument
      have hj : j ≤ flagFirstIndex (P.exponent t) := Nat.le_of_not_lt he
      rw [flagShiftFrom_zero_eq_of_firstIndex_local E j hj x y hord hfree, hord]
  · exact congrFun hord t

theorem paramExtract_eq_of_independent_local {E : FlagChartExtension D}
    (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (qFn : ComplexSpace (n + k) → ℂ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ q : Fin k, j ≤ (F.freeNode q).val → complexFreePart x q = complexFreePart y q)
    (hq : qFn x = qFn y) :
    paramExtract P f qFn j hj α x = paramExtract P f qFn j hj α y := by
  unfold paramExtract
  have hpt : (P.pointAt j x).1 = (P.pointAt j y).1 :=
    congrArg Prod.fst (pointAt_eq_of_independent_local P j x y hord hfree)
  rw [hpt, hq, hord]
  apply Finset.sum_congr rfl
  intro β _
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  unfold FlagPresentation.shifted
  rw [flagShiftFrom_eq_of_independent_local E j (P.exponent t) x y hord hfree, hord]

def finSuccNatEquiv (r : ℕ) : (Fin (r + 1) → ℕ) ≃ ℕ × (Fin r → ℕ) where
  toFun κ := (κ 0, Fin.tail κ)
  invFun p := Fin.cons p.1 p.2
  left_inv κ := Fin.cons_self_tail κ
  right_inv p := by ext <;> simp

def equivFinPosNat : ∀ r : ℕ, (Fin (r + 1) → ℕ) ≃ ℕ
  | 0 => Equiv.funUnique (Fin 1) ℕ
  | r + 1 =>
      (finSuccNatEquiv (r + 1)).trans
        ((Equiv.prodCongr (Equiv.refl ℕ) (equivFinPosNat r)).trans Nat.pairEquiv)

theorem summable_half_pow_sum (r : ℕ) :
    Summable (fun κ : Fin r → ℕ => (1 / 2 : ℝ) ^ (∑ i, κ i)) := by
  induction r with
  | zero => exact (hasSum_fintype _).summable
  | succ r ih =>
      rw [← (finSuccNatEquiv r).symm.summable_iff]
      have hg2 : Summable (fun d : ℕ => (1 / 2 : ℝ) ^ d) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hprod : Summable (fun p : ℕ × (Fin r → ℕ) =>
          (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ (∑ i, p.2 i)) :=
        Summable.mul_of_nonneg
          (f := fun d : ℕ => (1 / 2 : ℝ) ^ d)
          (g := fun κ : Fin r → ℕ => (1 / 2 : ℝ) ^ (∑ i, κ i))
          hg2 ih (fun _ => by positivity) (fun _ => by positivity)
      refine hprod.congr fun p => ?_
      change (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ (∑ i, p.2 i) =
        (1 / 2 : ℝ) ^ (∑ i : Fin (r + 1), Fin.cons p.1 p.2 i)
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, pow_add]

theorem analyticAt_proj22_local {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (y : A × (B × C)) :
    AnalyticAt ℂ (fun z : A × (B × C) => z.2.2) y :=
  analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_snd (p := y.2))

theorem analyticAt_proj1_22_local {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (y : A × (B × C)) :
    AnalyticAt ℂ (fun z : A × (B × C) => (z.1, z.2.2)) y :=
  analyticAt_fst.prod (analyticAt_proj22_local y)

theorem analyticOnNhd_formalSeries (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (jQ jq : ℕ) :
    let U : Set ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :=
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}
    AnalyticOnNhd ℂ
      (fun y => chargeSeries
        (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
        (additiveSmallArgs hmodel X G (y.1, y.2.2))) U := by
  intro U
  have hU : IsOpen U := by
    have hproj : Continuous
        (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => (y.1, y.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    exact (isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage hproj
  obtain ⟨Gconst, hGpos, hfb⟩ := X.formal_bound word sign n' π
  have hex : Nonempty ((Fin 5 → ℕ) ≃ ℕ) := ⟨equivFinPosNat 4⟩
  let e := (Classical.choice hex).symm
  let term : (Fin 5 → ℕ) → ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) → ℂ := fun κ y =>
    X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2) *
      chargeMonomial (additiveSmallArgs hmodel X G (y.1, y.2.2)) κ
  have hterm_an : ∀ κ : Fin 5 → ℕ, AnalyticOnNhd ℂ (term κ) U := by
    intro κ y hy
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hroom : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
    have hbnd : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
          chartBoundedOrd G z.2.2) y :=
      analyticAt_comp_of (analyticAt_proj22_local y)
        (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
    have hformal_at := analyticAt_comp_of hbnd
      (X.formal_analytic word sign n' π jQ jq κ _ hroom)
    have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
      (analyticAt_additiveSmallArgs hmodel X G hy.1
        (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
    have hmon : AnalyticAt ℂ
        (fun z => chargeMonomial (additiveSmallArgs hmodel X G (z.1, z.2.2)) κ) y := by
      unfold chargeMonomial
      refine Finset.analyticAt_fun_prod _ fun idx _ => ?_
      exact ((analyticAt_pi_iff.mp hargs) idx).pow (κ idx)
    exact hformal_at.mul hmon
  let M : ℝ := Gconst ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ)
  have hsum_u : Summable (fun d : ℕ => M * (1 / 2 : ℝ) ^ (∑ idx, e d idx)) :=
    (e.summable_iff.mpr (summable_half_pow_sum 5)).mul_left M
  have hterm_bd : ∀ d : ℕ, ∀ y ∈ U,
      ‖term (e d) y‖ ≤ M * (1 / 2 : ℝ) ^ (∑ idx, e d idx) := by
    intro d y hy
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hroom : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
    have hball : additiveSmallArgs hmodel X G (y.1, y.2.2) ∈ Metric.ball 0 X.radius :=
      hy.2.2.2
    rw [Metric.mem_ball, dist_zero_right] at hball
    have h1 := hfb jQ jq (e d) _ hroom
    have h2 : ‖chargeMonomial (additiveSmallArgs hmodel X G (y.1, y.2.2)) (e d)‖ ≤
        X.radius ^ (∑ idx, e d idx) := by
      unfold chargeMonomial
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun idx _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_pi_norm _ idx).trans hball.le) _
    have hrad : 0 < X.radius := X.radius_positive
    calc ‖term (e d) y‖
      _ = ‖X.formal word sign n' π jQ jq (e d) (chartBoundedOrd G y.2.2)‖ *
          ‖chargeMonomial (additiveSmallArgs hmodel X G (y.1, y.2.2)) (e d)‖ := norm_mul _ _
      _ ≤ (M / (2 * X.radius) ^ (∑ idx, e d idx)) * X.radius ^ (∑ idx, e d idx) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = M * (X.radius / (2 * X.radius)) ^ (∑ idx, e d idx) := by
          rw [div_pow]
          ring
      _ = M * (1 / 2 : ℝ) ^ (∑ idx, e d idx) := by
          have hrdiv : X.radius / (2 * X.radius) = 1 / 2 := by
            field_simp [hrad.ne']
          rw [hrdiv]
  have han_nat := analyticOnNhd_tsum_of_bound hU (fun d => hterm_an (e d)) hsum_u hterm_bd
  refine han_nat.congr hU fun y _ => ?_
  unfold chargeSeries
  exact e.tsum_eq (fun κ => term κ y)

/-! ### Smooth bin windows, scale logarithms, prefix domain, and prefix values -/

def nodeScaleLog (E : FlagChartExtension D) (u : Fin m)
    (x : ComplexSpace (n + k)) : ℂ :=
  ∑ v : Fin m, (F.coefficient u v : ℂ) * flagScales E x v +
    E.background (complexOrdinaryPart x) u

def outerLeadLog (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (x : ComplexSpace (n + k)) : ℂ :=
  (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
    nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x

def innerLeadLog (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (x : ComplexSpace (n + k)) : ℂ :=
  let P0 := G.primary r0
  let l := primaryLead P0
  (Real.log (P0.coefficient l) : ℂ) + nodeScaleLog (additiveChartExtension G) l x

theorem analyticAt_nodeScaleLog (E : FlagChartExtension D) (u : Fin m)
    {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (nodeScaleLog E u) x := by
  have hscales := analyticAt_flagScales_local E x hx
  unfold nodeScaleLog
  refine (Finset.analyticAt_fun_sum _ fun v _ =>
    analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) v)).add ?_
  exact analyticAt_comp_local (E.background_analytic u _ hx) (analyticAt_complexOrdinaryPart_local x)

theorem nodeScaleLog_eq_of_independent (E : FlagChartExtension D) (u : Fin m)
    (j : ℕ) (hj : j ≤ flagFirstIndex (F.coefficient u))
    (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ q : Fin k, j ≤ (F.freeNode q).val → complexFreePart x q = complexFreePart y q) :
    nodeScaleLog E u x = nodeScaleLog E u y := by
  unfold nodeScaleLog
  rw [hord]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hlt : v.val < j
  · rw [flagFirstIndex_zero_of_lt_local v.isLt (lt_of_lt_of_le hlt hj)]
    simp
  · rw [flagScales_eq_of_independent_local E x y j hord hfree v (Nat.le_of_not_lt hlt)]

theorem clock0Val_eq_of_independent (G : PrimitiveFlagMap model D)
    (j : ℕ)
    (hj : match G.clockExpression 0 with
      | .primary r0 => j ≤ (primaryLead (G.primary r0)).val
      | .ordinary _ => True)
    (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ q : Fin k, j ≤ (F.freeNode q).val → complexFreePart x q = complexFreePart y q) :
    chartClock0Val G x = chartClock0Val G y := by
  rw [chartClock0Val_eq_sum, chartClock0Val_eq_sum, hord]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  cases hc : G.clockExpression 0 with
  | ordinary v =>
      simp [clockCoefficients_local]
  | primary r0 =>
      rw [hc] at hj
      have hlead := (Classical.choose_spec (G.primary r0).positive_leading).2
      change ∀ w, w < primaryLead (G.primary r0) → (G.primary r0).coefficient w = 0 at hlead
      by_cases hul : u < primaryLead (G.primary r0)
      · simp [clockCoefficients_local, hlead u hul]
      · have hju : j ≤ u.val := le_trans hj (Nat.le_of_not_lt hul)
        rw [flagScales_eq_of_independent_local (additiveChartExtension G) x y j hord hfree u hju]

theorem contDiffOn_binWindow_single {Ω : Set (ComplexSpace (n + k))} (hΩ : IsOpen Ω)
    {L : ComplexSpace (n + k) → ℂ} (hL : AnalyticOnNhd ℂ L Ω)
    {term : ℤ → ComplexSpace (n + k) → ℂ}
    (hterm : ∀ x₀ ∈ Ω, ∃ U₀ : Set (ComplexSpace (n + k)), IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ Ω ∧
      ∀ p ∈ Finset.Icc (⌊16 * (L x₀).re⌋ - 1) (⌊16 * (L x₀).re⌋ + 2),
        ContDiffOn ℝ (⊤ : ℕ∞) (term p) U₀) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∑ᶠ p : ℤ, (binBump (16 * (L x).re - p) : ℂ) * term p x) Ω := by
  intro x₀ hx₀
  obtain ⟨U₀, hU₀_open, hx₀U, hU₀Ω, htermU⟩ := hterm x₀ hx₀
  let p₀ : ℤ := ⌊16 * (L x₀).re⌋
  let U₁ : Set (ComplexSpace (n + k)) :=
    U₀ ∩ (fun x => |(16 * (L x).re) - (16 * (L x₀).re)|) ⁻¹' Iio (1 / 2)
  have hU₁_open : IsOpen U₁ := by
    have hUnear : IsOpen (Ω ∩ (fun x => |(16 * (L x).re) - (16 * (L x₀).re)|) ⁻¹' Iio (1 / 2)) := by
      have hOn : ContinuousOn (fun x => |(16 * (L x).re) - (16 * (L x₀).re)|) Ω := fun z hz =>
        (continuous_abs.continuousAt.comp
          ((continuous_const.continuousAt.mul
            (Complex.continuous_re.continuousAt.comp (hL z hz).continuousAt)).sub
            continuousAt_const)).continuousWithinAt
      exact hOn.isOpen_inter_preimage hΩ isOpen_Iio
    have heq : U₁ = U₀ ∩ (Ω ∩ (fun x => |(16 * (L x).re) - (16 * (L x₀).re)|) ⁻¹' Iio (1 / 2)) := by
      ext z
      exact ⟨fun h => ⟨h.1, hU₀Ω h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [heq]
    exact hU₀_open.inter hUnear
  have hx₀U₁ : x₀ ∈ U₁ := ⟨hx₀U, by simp [Set.mem_preimage, Set.mem_Iio]⟩
  let S : Finset ℤ := Finset.Icc (p₀ - 1) (p₀ + 2)
  have heq_on : ∀ x ∈ U₁,
      (∑ᶠ p : ℤ, (binBump (16 * (L x).re - p) : ℂ) * term p x) =
      ∑ p ∈ S, (binBump (16 * (L x).re - p) : ℂ) * term p x := by
    intro x hx
    have habs := abs_lt.mp (show |(16 * (L x).re) - (16 * (L x₀).re)| < 1 / 2 from hx.2)
    have hfl_le : (p₀ : ℝ) ≤ 16 * (L x₀).re := Int.floor_le _
    have hlt_fl : 16 * (L x₀).re < (p₀ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    intro p hp
    rw [Function.mem_support] at hp
    have hbump_ne : binBump (16 * (L x).re - p) ≠ 0 := by
      intro hz; apply hp; simp [hz]
    have hgt : -1 < 16 * (L x).re - p := by
      by_contra hle; exact hbump_ne (binBump_eq_zero_of_le_neg_one (not_lt.mp hle))
    have hlt : 16 * (L x).re - p < 1 := by
      by_contra hge; exact hbump_ne (binBump_eq_zero_of_one_le (not_lt.mp hge))
    change p ∈ Finset.Icc (p₀ - 1) (p₀ + 2)
    rw [Finset.mem_Icc]
    have hp1 : ((p₀ - 1 : ℤ) : ℝ) < (p : ℝ) + 1 / 2 := by push_cast; linarith
    have hp2 : (p : ℝ) < ((p₀ + 2 : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
    have hp1' : (p₀ - 1 : ℤ) ≤ p := by
      by_contra hc
      have hle' : (p : ℝ) ≤ ((p₀ - 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : p ≤ p₀ - 2)
      push_cast at hle' hp1
      linarith
    have hp2' : p ≤ p₀ + 2 := by
      by_contra hc
      have hge' : ((p₀ + 3 : ℤ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : p₀ + 3 ≤ p)
      push_cast at hge' hp2
      linarith
    exact ⟨hp1', hp2'⟩
  have hL_cd : ContDiffOn ℝ (⊤ : ℕ∞) L U₁ :=
    (((hL.mono (fun z hz => hU₀Ω hz.1)).restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le
      le_top
  have hre_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L x).re) U₁ :=
    Complex.reCLM.contDiff.comp_contDiffOn hL_cd
  have hsum_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∑ p ∈ S, (binBump (16 * (L x).re - p) : ℂ) * term p x) U₁ := by
    refine ContDiffOn.sum fun p hp => ?_
    have harg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => 16 * (L x).re - (p : ℝ)) U₁ :=
      (contDiffOn_const.mul hre_cd).sub contDiffOn_const
    have hbump_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (binBump (16 * (L x).re - p) : ℂ)) U₁ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiff_binBump (⊤ : ℕ∞)).comp_contDiffOn harg_cd)
    exact hbump_cd.mul ((htermU p hp).mono fun z hz => hz.1)
  have hat : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x => ∑ᶠ p : ℤ, (binBump (16 * (L x).re - p) : ℂ) * term p x) x₀ :=
    (hsum_cd.contDiffAt (hU₁_open.mem_nhds hx₀U₁)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU₁_open.mem_nhds hx₀U₁) heq_on)
  exact hat.contDiffWithinAt

/-! ### Proportions, anchors, prefactor choices, prefix domain, and prefix values -/

def binAnchor (p : ℤ) : ℝ := Real.exp ((p : ℝ) / 16)

theorem binAnchor_pos (p : ℤ) : 0 < binAnchor p := Real.exp_pos _

def propOuter (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ) : ℝ := by
  classical
  let pRem := (X.fringe_remainder word sign n').choose
  let sGev : Finset ℝ := (X.prefactors word sign n').image fun π =>
    1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose)
  let pGev := sGev.fold min 1 id
  let pBnd := match G.clockExpression 0 with
    | .primary _ => (1 : ℝ)
    | .ordinary v =>
        let B := |v.value b| + 1
        (X.bounded_transition word sign n' B 1 (by norm_num)).choose
  let sFormal : Finset ℝ := (X.prefactors word sign n').image fun π =>
    1 / (8 * max 1 (X.formal_bound word sign n' π).choose)
  let pFormal := sFormal.fold min 1 id
  exact min (min (1 / 2) (min pRem (min pGev pBnd))) pFormal

theorem propOuter_pos (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ) :
    0 < propOuter X G word sign n' := by
  classical
  unfold propOuter
  refine lt_min ?_ ?_
  · refine lt_min (by norm_num) (lt_min (X.fringe_remainder word sign n').choose_spec.1 (lt_min ?_ ?_))
    · suffices ∀ s : Finset ℝ, (∀ r ∈ s, 0 < r) → 0 < s.fold min 1 id by
        apply this
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨π, _, rfl⟩
        positivity
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; norm_num
      | insert a s _ ih =>
          intro hs
          rw [Finset.fold_insert_idem]
          exact lt_min (hs a (Finset.mem_insert_self a s))
            (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))
    · cases G.clockExpression 0 with
      | primary _ => norm_num
      | ordinary v =>
          exact (X.bounded_transition word sign n' (|v.value b| + 1) 1 (by norm_num)).choose_spec.1
  · suffices ∀ s : Finset ℝ, (∀ r ∈ s, 0 < r) → 0 < s.fold min 1 id by
      apply this
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨π, _, rfl⟩
      positivity
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; norm_num
    | insert a s _ ih =>
        intro hs
        rw [Finset.fold_insert_idem]
        exact lt_min (hs a (Finset.mem_insert_self a s))
          (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))

def propInner (X : AdditiveChargeData K model)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) : ℝ := by
  classical
  let s : Finset ℝ := (X.prefactors word sign n').image fun π =>
    min (X.inner_formal word sign n' π).choose_spec.choose
      (1 / (8 * max 1 (X.formal_bound word sign n' π).choose))
  exact min (1 / 2) (s.fold min 1 id)

def binOrderOuter (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (p : ℤ) : ℕ :=
  ⌊(3 / 4) * propOuter X G word sign n' * binAnchor p⌋₊

def binOrderInner (X : AdditiveChargeData K model)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (p : ℤ) : ℕ :=
  ⌊(3 / 4) * propInner X word sign n' * binAnchor p⌋₊

def additiveCharge (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) : ℕ :=
  if h : (additiveOuterLeadNode hmodel G).val < j then
    ⌊α ⟨(additiveOuterLeadNode hmodel G).val, h⟩ / additiveOuterLeadCoeff hmodel G + 1 / 2⌋₊
  else 0

def chargeBaseShift (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D) :
    Space m :=
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  match G.clockExpression 0 with
  | .primary r0 => P1.coefficient - (G.primary r0).coefficient
  | .ordinary _ => P1.coefficient

def logChoiceShift (F : FlagSignature m k) (uLead : Fin m) : Option (Fin m) → Space m
  | none => 0
  | some v => if F.coefficient uLead v ≠ 0 then -F.coefficient v else 0

def logChoiceOrd (E : FlagChartExtension D) (uLead : Fin m) (w : ComplexSpace n) :
    Option (Fin m) → ℂ
  | none => 1
  | some v =>
      if F.coefficient uLead v ≠ 0 then
        (F.coefficient uLead v : ℂ) * Complex.exp (E.background w v)
      else 0

def logChoiceUnitCount {e : ℕ} (γ : Fin e → Option (Fin m)) : ℕ :=
  (Finset.univ.filter fun t => γ t = none).card

def largePrefactorShift (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
    (δ : Fin π.2.2.2 → Option (Fin m)) : Space m :=
  let d : ℝ := (X.denominator : ℝ)
  let i := additiveOuterLeadNode hmodel G
  let l := primaryLead (G.primary r0)
  (n' : ℝ) • chargeBaseShift hmodel G -
    ((π.1 : ℝ) / d) • F.coefficient l -
    ((π.2.1 : ℝ) / d) • F.coefficient i +
    (∑ t : Fin π.2.2.1, logChoiceShift F l (γ t)) +
    (∑ t : Fin π.2.2.2, logChoiceShift F i (δ t))

def largePrefactorOrd (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
    (δ : Fin π.2.2.2 → Option (Fin m)) (w : ComplexSpace n) : ℂ :=
  let E := additiveChartExtension G
  let dc : ℂ := (X.denominator : ℂ)
  let i := additiveOuterLeadNode hmodel G
  let A0 := additiveOuterLeadCoeff hmodel G
  let P0 := G.primary r0
  let l := primaryLead P0
  let A1 := P0.coefficient l
  Complex.exp (-(n' : ℂ) * (chartClock1Ord G w - chartClock0Ord G w)) *
    Complex.exp (((π.1 : ℂ) / dc) * ((Real.log A1 : ℂ) + E.background w l)) *
    Complex.exp (((π.2.1 : ℂ) / dc) * ((Real.log A0 : ℂ) + E.background w i)) *
    (∏ t : Fin π.2.2.1, logChoiceOrd E l w (γ t)) *
    (∏ t : Fin π.2.2.2, logChoiceOrd E i w (δ t))

def boundedPrefactorShift (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (n' : ℕ) (bpow : ℤ) {fpow : ℕ}
    (δ : Fin fpow → Option (Fin m)) : Space m :=
  let d : ℝ := (X.denominator : ℝ)
  let i := additiveOuterLeadNode hmodel G
  (n' : ℝ) • chargeBaseShift hmodel G -
    ((bpow : ℝ) / d) • F.coefficient i +
    (∑ t : Fin fpow, logChoiceShift F i (δ t))

def boundedPrefactorOrd (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (n' : ℕ) (bpow : ℤ) {fpow : ℕ}
    (δ : Fin fpow → Option (Fin m)) (w : ComplexSpace n) : ℂ :=
  let E := additiveChartExtension G
  let dc : ℂ := (X.denominator : ℂ)
  let i := additiveOuterLeadNode hmodel G
  let A0 := additiveOuterLeadCoeff hmodel G
  Complex.exp (-(n' : ℂ) * (chartClock1Ord G w - chartClock0Ord G w)) *
    Complex.exp (((bpow : ℂ) / dc) * ((Real.log A0 : ℂ) + E.background w i)) *
    (∏ t : Fin fpow, logChoiceOrd E i w (δ t))

def restrictSpacePrefix (j : ℕ) (hj : j ≤ m) (ν : Space m) : Space j :=
  fun u => ν ⟨u.val, lt_of_lt_of_le u.isLt hj⟩

/-- The ratio margin of the finite-anchor bands at band `j`: the ratio argument `ζ₀` at the
evaluation point of the band stays within a fixed factor of its actual size, against the leading
size `e^{Re outerLeadLog}` of the outer clock: `‖ζ₀‖^d e^{Re L} < 16 ‖q‖` (at the actual arguments
`‖ζ₀‖^d = ‖q‖/‖Q‖` and `‖Q‖ ≈ e^{Re L}`). With the bins it gives the ratio premise
`‖ζ₀‖^d · binAnchor p < 64 ‖q‖` of the fringe fields (`mul_exp_lt_of_binWindow`).
Source: `06-additive.tex:1077–1078,1211–1252,1321–1335`. -/
def additiveRatioMargin (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (j : ℕ) (x : ComplexSpace (n + k)) : Prop :=
  ‖additiveSmallArgs hmodel X G ((additiveGeomPresentation hmodel X G).pointAt j x) 0‖ ^
      X.denominator * Real.exp (outerLeadLog hmodel G x).re < 16 * ‖chartClock0Val G x‖

/-- The finite-anchor (fringe) bands of the prefix values: `j ≤ s = σ(i)` for an ordinary inner clock,
`j ≤ min (l, r)` for a primary inner clock with leading node `l` and `r = σ(F_i − F_l)` (the first two
branches of `additivePrefixValue`). Source: `06-additive.tex:1279–1312`. -/
def additiveFringeBand (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D) (j : ℕ) :
    Prop :=
  match G.clockExpression 0 with
  | .ordinary _ => j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))
  | .primary r0 => j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))

end PrefixConstruction

end Hilbert16.AdditiveA
