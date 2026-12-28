import Mathlib.Analysis.Complex.Schwarz
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EntireFreePath
/-! # Explicit free paths which stay extremely near are equal

The free nodes are compared from the last one. The last logarithm is the exponential. A node below a dependent
node is a tower in one later node, which the signature fixes, and one amplitude, which is read at the end of the
real ray. A free gap has an amplitude and at most one cap. The cap changes the gap by half the square of the
uncapped gap over the cap, so the scale of the cap is read at a distance smaller than its inverse, and the scales
at different free nodes have different growth.
Source: `02-flags.tex:288–336`; `04-calculus.tex:223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-! ## A gap with a cap on the reals -/

/-- A free gap with amplitude `x` and the inverse `σ` of its cap, where no cap is the inverse zero.
Source: `02-flags.tex:305–322`. -/
def gapValue (x σ : ℝ) : ℝ := if σ = 0 then x else (1 - Real.exp (-(x * σ))) / σ

private theorem gapValue_expand {x σ : ℝ} (hx : 0 ≤ x) (hσ : 0 ≤ σ) (small : x * σ ≤ 1) :
    |gapValue x σ - (x - x ^ 2 * σ / 2)| ≤ x ^ 3 * σ ^ 2 := by
  unfold gapValue
  split_ifs with zero
  · simp [zero]
  · have pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm zero)
    have r0 : 0 ≤ x * σ := mul_nonneg hx hσ
    have h := Real.exp_bound (x := -(x * σ)) (by rwa [abs_neg, abs_of_nonneg r0]) (n := 3) (by norm_num)
    have sum : ∑ i ∈ Finset.range 3, (-(x * σ)) ^ i / (i.factorial : ℝ) = 1 - x * σ + (x * σ) ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
      ring
    rw [sum, abs_neg, abs_of_nonneg r0] at h
    have upper : |Real.exp (-(x * σ)) - (1 - x * σ + (x * σ) ^ 2 / 2)| ≤ (x * σ) ^ 3 := by
      refine h.trans ?_
      norm_num [Nat.factorial]
      nlinarith only [pow_nonneg r0 3]
    have split : (1 - Real.exp (-(x * σ))) / σ - (x - x ^ 2 * σ / 2) =
        -(Real.exp (-(x * σ)) - (1 - x * σ + (x * σ) ^ 2 / 2)) / σ := by
      field_simp
      ring
    rw [split, abs_div, abs_neg, abs_of_pos pos, div_le_iff₀ pos]
    exact upper.trans_eq (by ring)

private theorem gapValue_linear {c e s : ℝ} (hc : 0 < c) (he : 1 ≤ e) (hs : 0 ≤ s) (small : c * (e ^ 2 * s) ≤ 1) :
    |gapValue (c * e) s - c * e| ≤ c ^ 2 * (e ^ 2 * s) + c ^ 3 * (e ^ 2 * s) ^ 2 := by
  have e0 : 0 ≤ e := zero_le_one.trans he
  have less : e * s ≤ e ^ 2 * s := mul_le_mul_of_nonneg_right (by nlinarith only [he]) hs
  have h := gapValue_expand (mul_nonneg hc.le e0) hs
    ((by nlinarith only [mul_le_mul_of_nonneg_left less hc.le] : c * e * s ≤ c * (e ^ 2 * s)).trans small)
  have cube : (c * e) ^ 3 * s ^ 2 ≤ c ^ 3 * (e ^ 2 * s) ^ 2 := by
    have : e ^ 3 * s ^ 2 ≤ e ^ 4 * s ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he (by norm_num)) (sq_nonneg s)
    calc (c * e) ^ 3 * s ^ 2 = c ^ 3 * (e ^ 3 * s ^ 2) := by ring
      _ ≤ c ^ 3 * (e ^ 4 * s ^ 2) := mul_le_mul_of_nonneg_left this (pow_pos hc 3).le
      _ = _ := by ring
  have half : 0 ≤ c ^ 2 * (e ^ 2 * s) := by positivity
  rw [abs_le] at h ⊢
  constructor <;> nlinarith only [h.1, h.2, cube, half]

/-- The inverse of a cap at a later free node, in the real logarithms of the free nodes. -/
def capInverse (a : Fin k → ℝ → ℝ) : Option (Fin k × ℝ) → ℝ → ℝ
  | none, _ => 0
  | some e, u => Real.exp (-(a e.1 u)) / e.2

private theorem capInverse_nonneg {a : Fin k → ℝ → ℝ} {cap : Option (Fin k × ℝ)} (pos : ∀ e ∈ cap, 0 < e.2)
    (u : ℝ) : 0 ≤ capInverse a cap u := by
  cases cap with
  | none => exact le_rfl
  | some e => exact (div_pos (Real.exp_pos _) (pos e rfl)).le

private theorem capInverse_small {a : Fin k → ℝ → ℝ} (floor : ∀ᶠ u in atTop, ∀ j, Real.exp u ≤ a j u)
    {cap : Option (Fin k × ℝ)} (pos : ∀ e ∈ cap, 0 < e.2) :
    Tendsto (fun u => Real.exp u ^ 2 * capInverse a cap u) atTop (𝓝 0) := by
  cases cap with
  | none => simp only [capInverse, mul_zero, tendsto_const_nhds]
  | some e =>
    have te : 0 < e.2 := pos e rfl
    have bound : ∀ᶠ u : ℝ in atTop, Real.exp u ^ 2 * capInverse a (some e) u ≤ Real.exp (-u) / e.2 := by
      filter_upwards [floor, eventually_ge_atTop 4] with u low four
      have q := Real.quadratic_le_exp_of_nonneg (by linarith only [four] : 0 ≤ u)
      have h := low e.1
      change Real.exp u ^ 2 * (Real.exp (-(a e.1 u)) / e.2) ≤ _
      rw [← mul_div_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) te.le
      push_cast
      nlinarith only [q, h, four]
    have zero : Tendsto (fun u : ℝ => Real.exp (-u) / e.2) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).div_const e.2
    exact squeeze_zero' (Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (capInverse_nonneg pos u)) bound zero

/-- The inverses of two different caps stay apart by a fixed part of their sum. -/
private theorem capInverse_apart {a : Fin k → ℝ → ℝ}
    (gaps : ∀ i j, i < j → Tendsto (fun u => a i u - a j u) atTop atTop)
    {cap cap' : Option (Fin k × ℝ)} (pos : ∀ e ∈ cap, 0 < e.2) (pos' : ∀ e ∈ cap', 0 < e.2) (other : cap ≠ cap') :
    ∃ κ > 0, ∃ τ > 0, ∃ j, ∀ᶠ u in atTop,
      κ * (capInverse a cap u + capInverse a cap' u) ≤ |capInverse a cap u - capInverse a cap' u| ∧
        τ * Real.exp (-(a j u)) ≤ capInverse a cap u + capInverse a cap' u := by
  have ordered (e e' : Fin k × ℝ) (te : 0 < e.2) (te' : 0 < e'.2) (less : e.1 < e'.1) : ∀ᶠ u in atTop,
      1 / 2 * (capInverse a (some e) u + capInverse a (some e') u) ≤
          |capInverse a (some e) u - capInverse a (some e') u| ∧
        1 / e'.2 * Real.exp (-(a e'.1 u)) ≤ capInverse a (some e) u + capInverse a (some e') u := by
    have zero : Tendsto (fun u => Real.exp (-(a e.1 u - a e'.1 u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (gaps _ _ less)
    filter_upwards [zero.eventually (eventually_le_nhds (show 0 < e.2 / (3 * e'.2) by positivity))] with u h
    have p : 0 < capInverse a (some e) u := div_pos (Real.exp_pos _) te
    have p' : 0 < capInverse a (some e') u := div_pos (Real.exp_pos _) te'
    have third : capInverse a (some e) u ≤ capInverse a (some e') u / 3 := by
      change Real.exp (-(a e.1 u)) / e.2 ≤ Real.exp (-(a e'.1 u)) / e'.2 / 3
      have shift : Real.exp (-(a e.1 u)) = Real.exp (-(a e.1 u - a e'.1 u)) * Real.exp (-(a e'.1 u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [shift, div_le_iff₀ te]
      refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
      field_simp
    constructor
    · rw [abs_sub_comm, abs_of_nonneg (by linarith only [third, p'])]
      linarith only [third, p']
    · have same : 1 / e'.2 * Real.exp (-(a e'.1 u)) = capInverse a (some e') u := by
        change _ = Real.exp (-(a e'.1 u)) / e'.2
        ring
      rw [same]
      linarith only [p]
  rcases cap with _ | e <;> rcases cap' with _ | e'
  · exact (other rfl).elim
  · have te := pos' e' rfl
    refine ⟨1, one_pos, 1 / e'.2, by positivity, e'.1, Eventually.of_forall fun u => ?_⟩
    have p : 0 < capInverse a (some e') u := div_pos (Real.exp_pos _) te
    have same : 1 / e'.2 * Real.exp (-(a e'.1 u)) = capInverse a (some e') u := by
      change _ = Real.exp (-(a e'.1 u)) / e'.2
      ring
    change 1 * (0 + _) ≤ |0 - _| ∧ _ ≤ 0 + _
    rw [same, zero_sub, abs_neg, abs_of_pos p]
    constructor <;> linarith only
  · have te := pos e rfl
    refine ⟨1, one_pos, 1 / e.2, by positivity, e.1, Eventually.of_forall fun u => ?_⟩
    have p : 0 < capInverse a (some e) u := div_pos (Real.exp_pos _) te
    have same : 1 / e.2 * Real.exp (-(a e.1 u)) = capInverse a (some e) u := by
      change _ = Real.exp (-(a e.1 u)) / e.2
      ring
    change 1 * (_ + 0) ≤ |_ - 0| ∧ _ ≤ _ + 0
    rw [same, sub_zero, abs_of_pos p]
    constructor <;> linarith only
  · have te := pos e rfl
    have te' := pos' e' rfl
    rcases lt_trichotomy e.1 e'.1 with less | equal | less
    · exact ⟨1 / 2, by norm_num, 1 / e'.2, by positivity, e'.1, ordered e e' te te' less⟩
    · obtain ⟨j, t⟩ := e
      obtain ⟨j', t'⟩ := e'
      dsimp only at te te' equal
      subst equal
      have apart : 1 / t - 1 / t' ≠ 0 := fun h => other (by
        have : t = t' := by
          rw [one_div, one_div] at h
          exact inv_injective (sub_eq_zero.mp h)
        rw [this])
      have total : 0 < 1 / t + 1 / t' := by positivity
      refine ⟨|1 / t - 1 / t'| / (1 / t + 1 / t'), div_pos (abs_pos.mpr apart) total, 1 / t, by positivity, j,
        Eventually.of_forall fun u => ?_⟩
      have p := Real.exp_pos (-(a j u))
      change _ * (Real.exp (-(a j u)) / t + Real.exp (-(a j u)) / t') ≤
        |Real.exp (-(a j u)) / t - Real.exp (-(a j u)) / t'| ∧
          _ ≤ Real.exp (-(a j u)) / t + Real.exp (-(a j u)) / t'
      have sum : Real.exp (-(a j u)) / t + Real.exp (-(a j u)) / t' = Real.exp (-(a j u)) * (1 / t + 1 / t') := by ring
      have diff : Real.exp (-(a j u)) / t - Real.exp (-(a j u)) / t' = Real.exp (-(a j u)) * (1 / t - 1 / t') := by ring
      rw [sum, diff, abs_mul, abs_of_pos p]
      constructor
      · refine le_of_eq ?_
        field_simp
      · rw [mul_comm (1 / t)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) p.le
    · refine ⟨1 / 2, by norm_num, 1 / e.2, by positivity, e.1, (ordered e' e te' te less).mono fun u h => ?_⟩
      rw [abs_sub_comm, add_comm (capInverse a (some e) u)]
      exact h

/-- Two gaps which stay near compared with every free scale have one amplitude and one cap.
Source: `02-flags.tex:305–336`. -/
private theorem gap_data_eq {a : Fin k → ℝ → ℝ} (l : Fin k) (floor : ∀ᶠ u in atTop, ∀ j, Real.exp u ≤ a j u)
    (gaps : ∀ i j, i < j → Tendsto (fun u => a i u - a j u) atTop atTop) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {cap cap' : Option (Fin k × ℝ)} (pos : ∀ e ∈ cap, 0 < e.2) (pos' : ∀ e ∈ cap', 0 < e.2)
    (near : ∀ᶠ u in atTop, ∀ j, |gapValue (c * Real.exp u) (capInverse a cap u) -
      gapValue (c' * Real.exp u) (capInverse a cap' u)| ≤ Real.exp (-(a j u))) : c = c' ∧ cap = cap' := by
  have w := capInverse_small floor pos
  have w' := capInverse_small floor pos'
  have amplitude : c = c' := by
    by_contra different
    have gap : 0 < |c - c'| := abs_pos.mpr (sub_ne_zero.mpr different)
    have large : ∀ᶠ u in atTop, 3 / |c - c'| < Real.exp u := Real.tendsto_exp_atTop.eventually_gt_atTop _
    have rest (d : ℝ) (e : Option (Fin k × ℝ)) (h : Tendsto (fun u => Real.exp u ^ 2 * capInverse a e u) atTop (𝓝 0)) :
        ∀ᶠ u in atTop, d * (Real.exp u ^ 2 * capInverse a e u) ≤ 1 ∧
          d ^ 2 * (Real.exp u ^ 2 * capInverse a e u) + d ^ 3 * (Real.exp u ^ 2 * capInverse a e u) ^ 2 ≤ 1 := by
      have one : Tendsto (fun u => d * (Real.exp u ^ 2 * capInverse a e u)) atTop (𝓝 0) := by
        simpa using h.const_mul d
      have two : Tendsto (fun u => d ^ 2 * (Real.exp u ^ 2 * capInverse a e u) +
          d ^ 3 * (Real.exp u ^ 2 * capInverse a e u) ^ 2) atTop (𝓝 0) := by
        simpa using (h.const_mul (d ^ 2)).add ((h.pow 2).const_mul (d ^ 3))
      exact (one.eventually (eventually_le_nhds one_pos)).and (two.eventually (eventually_le_nhds one_pos))
    obtain ⟨u, ⟨small, bound⟩, ⟨small', bound'⟩, big, close, low, nonneg⟩ :=
      ((rest c cap w).and ((rest c' cap' w').and (large.and (near.and (floor.and (eventually_ge_atTop 0)))))).exists
    have e1 : 1 ≤ Real.exp u := Real.one_le_exp nonneg
    have h := (gapValue_linear hc e1 (capInverse_nonneg pos u) small).trans bound
    have h' := (gapValue_linear hc' e1 (capInverse_nonneg pos' u) small').trans bound'
    have d := (close l).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((Real.exp_pos u).le.trans (low l))))
    rw [div_lt_iff₀ gap] at big
    have total : |c - c'| * Real.exp u ≤ 3 := by
      rw [show |c - c'| * Real.exp u = |(c - c') * Real.exp u| by rw [abs_mul, abs_of_pos (Real.exp_pos u)]]
      rw [abs_le] at h h' d ⊢
      constructor <;> nlinarith only [h.1, h.2, h'.1, h'.2, d.1, d.2]
    linarith only [big, total, mul_comm (Real.exp u) |c - c'|]
  subst amplitude
  refine ⟨rfl, ?_⟩
  by_contra other
  obtain ⟨κ, hκ, τ, hτ, j, apart⟩ := capInverse_apart gaps pos pos' other
  have total : Tendsto (fun u => c * (Real.exp u ^ 2 * capInverse a cap u + Real.exp u ^ 2 * capInverse a cap' u))
      atTop (𝓝 0) := by simpa using (w.add w').const_mul c
  have large : ∀ᶠ u in atTop, 4 / (c ^ 2 * τ * κ) < Real.exp u := Real.tendsto_exp_atTop.eventually_gt_atTop _
  obtain ⟨u, ⟨far, lower⟩, part, one, big, close, nonneg⟩ := (apart.and
    ((total.eventually (eventually_le_nhds (show 0 < κ / 4 by positivity))).and
      ((total.eventually (eventually_le_nhds one_pos)).and (large.and (near.and (eventually_ge_atTop 0)))))).exists
  have e1 : 1 ≤ Real.exp u := Real.one_le_exp nonneg
  have E := close j
  set s := capInverse a cap u
  set s' := capInverse a cap' u
  have s0 : 0 ≤ s := capInverse_nonneg pos u
  have s0' : 0 ≤ s' := capInverse_nonneg pos' u
  set e := Real.exp u
  have e0 : 0 ≤ e := zero_le_one.trans e1
  have x0 : 0 < c * e := mul_pos hc (zero_lt_one.trans_le e1)
  have scale : c * e * (s + s') ≤ c * (e ^ 2 * s + e ^ 2 * s') := by
    have : e * (s + s') ≤ e ^ 2 * (s + s') := mul_le_mul_of_nonneg_right (by nlinarith only [e1]) (add_nonneg s0 s0')
    nlinarith only [mul_le_mul_of_nonneg_left this hc.le]
  have less : c * e * s ≤ 1 := by nlinarith only [scale, one, mul_nonneg x0.le s0']
  have less' : c * e * s' ≤ 1 := by nlinarith only [scale, one, mul_nonneg x0.le s0]
  have h := gapValue_expand x0.le s0 less
  have h' := gapValue_expand x0.le s0' less'
  -- the difference of the two gaps from below
  have squares : (c * e) ^ 3 * s ^ 2 + (c * e) ^ 3 * s' ^ 2 ≤ (c * e) ^ 2 * (s + s') * (κ / 4) := by
    have : (c * e) ^ 2 * (s + s') * (c * e * (s + s')) ≤ (c * e) ^ 2 * (s + s') * (κ / 4) :=
      mul_le_mul_of_nonneg_left (scale.trans part) (by positivity)
    nlinarith only [this, mul_nonneg (pow_pos x0 3).le (mul_nonneg s0 s0')]
  have main : (c * e) ^ 2 / 2 * |s - s'| ≤ |gapValue (c * e) s - gapValue (c * e) s'| +
      ((c * e) ^ 3 * s ^ 2 + (c * e) ^ 3 * s' ^ 2) := by
    rw [show (c * e) ^ 2 / 2 * |s - s'| = |(c * e) ^ 2 / 2 * (s - s')| by
      rw [abs_mul, abs_of_pos (show 0 < (c * e) ^ 2 / 2 by positivity)]]
    have t := le_abs_self (gapValue (c * e) s - gapValue (c * e) s')
    have t' := neg_abs_le (gapValue (c * e) s - gapValue (c * e) s')
    rw [abs_le] at h h' ⊢
    constructor <;> nlinarith only [h.1, h.2, h'.1, h'.2, t, t']
  have grow : (c * e) ^ 2 / 2 * (κ * (s + s')) ≤ (c * e) ^ 2 / 2 * |s - s'| :=
    mul_le_mul_of_nonneg_left far (by positivity)
  have least : (c * e) ^ 2 * (κ / 4) * (τ * Real.exp (-(a j u))) ≤ (c * e) ^ 2 * (κ / 4) * (s + s') :=
    mul_le_mul_of_nonneg_left lower (by positivity)
  have final : (c ^ 2 * τ * κ / 4 * e ^ 2) * Real.exp (-(a j u)) ≤ 1 * Real.exp (-(a j u)) := by
    nlinarith only [least, grow, main, squares, E]
  have one' : c ^ 2 * τ * κ / 4 * e ^ 2 ≤ 1 := le_of_mul_le_mul_right final (Real.exp_pos _)
  rw [div_lt_iff₀ (by positivity)] at big
  nlinarith only [big, one', e1, mul_le_mul_of_nonneg_left (show e ≤ e ^ 2 by nlinarith only [e1])
    (show 0 ≤ c ^ 2 * τ * κ by positivity)]

/-! ## The rules of the free nodes with their amplitudes -/

private theorem leadingChild_unique {i j j' : Fin m} (h : LeadingChild F i j) (h' : LeadingChild F i j') : j = j' := by
  rcases lt_trichotomy j j' with less | equal | less
  · exact (h.2.2.1.ne' (h'.2.2.2 j less)).elim
  · exact equal
  · exact (h'.2.2.1.ne' (h.2.2.2 j' less)).elim

/-- The chain of leading children to a free node is fixed by its start. Source: `02-flags.tex:322–336`. -/
private theorem leadingChain_unique {L L' : ℕ} {chain : Fin (L + 1) → Fin m} {chain' : Fin (L' + 1) → Fin m}
    {e e' : Fin k} (start : chain 0 = chain' 0) (last : chain (Fin.last L) = F.freeNode e)
    (last' : chain' (Fin.last L') = F.freeNode e')
    (steps : ∀ a : Fin L, LeadingChild F (chain a.castSucc) (chain a.succ))
    (steps' : ∀ a : Fin L', LeadingChild F (chain' a.castSucc) (chain' a.succ)) : L = L' ∧ e = e' := by
  have same : ∀ i (h : i < L + 1) (h' : i < L' + 1), chain ⟨i, h⟩ = chain' ⟨i, h'⟩ := by
    intro i
    induction i with
    | zero => exact fun _ _ => start
    | succ i ih =>
      intro h h'
      have p : LeadingChild F (chain ⟨i, by omega⟩) (chain ⟨i + 1, h⟩) := steps ⟨i, by omega⟩
      have p' : LeadingChild F (chain' ⟨i, by omega⟩) (chain' ⟨i + 1, h'⟩) := steps' ⟨i, by omega⟩
      rw [ih (by omega) (by omega)] at p
      exact leadingChild_unique p p'
  have length : L = L' := by
    rcases lt_trichotomy L L' with less | equal | less
    · have p : LeadingChild F (chain' ⟨L, by omega⟩) (chain' ⟨L + 1, by omega⟩) := steps' ⟨L, less⟩
      exact (p.1 ⟨e, last.symm.trans (same L (by omega) (by omega))⟩).elim
    · exact equal
    · have p : LeadingChild F (chain ⟨L', by omega⟩) (chain ⟨L' + 1, by omega⟩) := steps ⟨L', less⟩
      exact (p.1 ⟨e', last'.symm.trans (same L' (by omega) (by omega)).symm⟩).elim
  subst length
  exact ⟨rfl, F.freeNode.injective (last.symm.trans ((same L (by omega) (by omega)).trans last'))⟩

/-- A free gap with its amplitude and its cap at every complex time. Source: `02-flags.tex:288–336`. -/
def gapTerm (log : ℂ → Fin k → ℂ) (c : ℝ) : Option (Fin k × ℝ) → ℂ → ℂ
  | none, z => (c : ℂ) * Complex.exp z
  | some e, z => (e.2 : ℂ) * Complex.exp (log z e.1) *
      (1 - Complex.exp (-((c : ℂ) * Complex.exp z / ((e.2 : ℂ) * Complex.exp (log z e.1)))))

private theorem shifted (c a : ℝ) (z : ℂ) :
    (c : ℂ) * Complex.exp (z - (a : ℂ)) = ((c * Real.exp (-a) : ℝ) : ℂ) * Complex.exp z := by
  push_cast
  rw [sub_eq_add_neg, Complex.exp_add]
  ring

/-- The rule of a free node: the last one, a gap over the next node, or a tower below a dependent node.
Source: `02-flags.tex:288–336`. -/
private theorem freeRule_form {A : FlagSequence F} {q : ℕ} {P : FreePath F} {B : ℝ} {tuning : Fin k → ℝ} {l : Fin k}
    (rule : GlobalFreeNodeRule A q P B tuning l) :
    ((F.freeNode l).val + 1 = m ∧ ∀ z, P.freeLog z l = Complex.exp z) ∨
    (∃ (next : Fin k) (c : ℝ) (cap : Option (Fin k × ℝ)), (F.freeNode next).val = (F.freeNode l).val + 1 ∧ 0 < c ∧
      (∀ e ∈ cap, l < e.1 ∧ 0 < e.2) ∧ ∀ z, P.freeLog z l = P.freeLog z next + gapTerm P.freeLog c cap z) ∨
    ∃ (length : ℕ) (chain : Fin (length + 1) → Fin m) (terminal : Fin k) (c : ℝ), 0 < length ∧
      (chain 0).val = (F.freeNode l).val + 1 ∧ chain (Fin.last length) = F.freeNode terminal ∧
      (∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) ∧
      ∀ z, P.freeLog z l = ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
        (c : ℂ) * Complex.exp z := by
  rcases rule with ⟨last, formula⟩ | ⟨next, connected, uncapped | capped⟩ | tower
  · exact .inl ⟨last, fun z => (formula z).1⟩
  · obtain ⟨_, positive, _, formula⟩ := uncapped
    refine .inr (.inl ⟨next, _ * Real.exp (-P.anchor), none, connected, mul_pos positive (Real.exp_pos _),
      fun e h => (Option.not_mem_none e h).elim, fun z => ?_⟩)
    rw [formula z, shifted]
    rfl
  · obtain ⟨d, child, owner, tuned, _, _, _, _, positive, formula⟩ := capped
    refine .inr (.inl ⟨next, _ * Real.exp (-P.anchor), some (child, tuning l), connected,
      mul_pos positive (Real.exp_pos _), fun e h => ?_, fun z => ?_⟩)
    · obtain rfl := Option.mem_some_iff.mp h
      exact ⟨F.freeNode.lt_iff_lt.mp owner.2.2.1, tuned⟩
    · have read := formula z
      dsimp only at read
      rw [shifted] at read
      exact read
  · obtain ⟨length, chain, terminal, nonzero, first, last, links, _, _, formula⟩ := tower
    refine .inr (.inr ⟨length, chain, terminal, (Real.log (A.scale q (F.freeNode l)) -
      ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2) * Real.exp (-P.anchor),
      nonzero, first, last, links, fun z => ?_⟩)
    rw [formula z, shifted]

/-- A gap at a real time is the gap with a cap on the reals. -/
private theorem gapTerm_real {log : ℂ → Fin k → ℂ} {a : Fin k → ℝ → ℝ} {c u : ℝ} {cap : Option (Fin k × ℝ)}
    (pos : ∀ e ∈ cap, 0 < e.2) (real : ∀ e ∈ cap, log u e.1 = (a e.1 u : ℂ)) :
    gapTerm log c cap u = (gapValue (c * Real.exp u) (capInverse a cap u) : ℂ) := by
  cases cap with
  | none =>
    simp only [gapTerm, gapValue, capInverse, ite_true]
    push_cast
    rfl
  | some e =>
    have te := pos e rfl
    have ne : capInverse a (some e) u ≠ 0 := (div_pos (Real.exp_pos _) te).ne'
    have inverse : capInverse a (some e) u = 1 / (e.2 * Real.exp (a e.1 u)) := by
      change Real.exp (-(a e.1 u)) / e.2 = _
      rw [Real.exp_neg]
      field_simp
    simp only [gapTerm, gapValue, ite_eq_right ne]
    rw [real e rfl, inverse]
    push_cast
    rw [mul_one_div, div_div_eq_mul_div, div_one, mul_comm (1 - _)]

/-! ## The paths -/

/-- Two explicit free paths are equal if their free logarithms at far real times differ by less than the inverse of
every free scale. Source: `02-flags.tex:288–336`; `04-calculus.tex:223–241`. -/
theorem freeLog_eq_of_near {P Q : FreePath F} (rulesP : FollowsFreeRules P) (rulesQ : FollowsFreeRules Q)
    (gaps : ∀ i j : Fin k, i < j → Tendsto (fun u => P.referenceLog (F.freeNode i) u - P.referenceLog (F.freeNode j) u)
      atTop atTop)
    (near : ∀ᶠ u : ℝ in atTop, ∀ l j, ‖Q.freeLog u l - P.freeLog u l‖ ≤ Real.exp (-(P.referenceLog (F.freeNode j) u))) :
    Q.freeLog = P.freeLog := by
  obtain ⟨A, q, B, tuning, rules⟩ := rulesP
  obtain ⟨A', q', B', tuning', rules'⟩ := rulesQ
  let a (j : Fin k) (u : ℝ) : ℝ := P.referenceLog (F.freeNode j) u
  have real : ∀ᶠ u : ℝ in atTop, ∀ j, P.freeLog u j = (a j u : ℂ) := by
    filter_upwards [eventually_gt_atTop P.start] with u hu j
    refine Complex.ext ?_ ?_
    · rw [Complex.ofReal_re]
      exact (P.free_agreement j u hu).symm
    · rw [Complex.ofReal_im]
      exact P.freeLog_real u hu j
  obtain ⟨least, hleast⟩ := P.smallest_free
  have floor : ∀ᶠ u in atTop, ∀ j, Real.exp u ≤ a j u := by
    refine eventually_all.mpr fun j => ?_
    have order : j ≤ least := F.freeNode.le_iff_le.mp (by
      rw [hleast, Fin.le_def]
      have := P.smallest_last
      have := (F.freeNode j).isLt
      omega)
    have base (u : ℝ) (hu : P.start < u) : a least u = Real.exp u := by
      change P.referenceLog (F.freeNode least) u = _
      rw [hleast]
      exact P.smallest_log u hu
    rcases order.lt_or_eq with less | rfl
    · filter_upwards [(gaps j least less).eventually_ge_atTop 0, eventually_gt_atTop P.start] with u gap hu
      rw [← base u hu]
      exact sub_nonneg.mp gap
    · filter_upwards [eventually_gt_atTop P.start] with u hu
      exact (base u hu).ge
  suffices all : ∀ l : Fin k, ∀ z, Q.freeLog z l = P.freeLog z l from funext fun z => funext fun l => all l z
  intro l
  induction l using WellFoundedGT.induction with
  | ind l later =>
  have beyond {r : Fin k} (h : (F.freeNode l).val < (F.freeNode r).val) : ∀ z, Q.freeLog z r = P.freeLog z r :=
    later r (F.freeNode.lt_iff_lt.mp h)
  rcases freeRule_form (rules l) with ⟨last, formula⟩ | ⟨next, c, cap, connected, hc, caps, formula⟩ |
      ⟨length, chain, terminal, c, nonzero, first, last, links, formula⟩ <;>
    rcases freeRule_form (rules' l) with ⟨last', formula'⟩ | ⟨next', c', cap', connected', hc', caps', formula'⟩ |
      ⟨length', chain', terminal', c', nonzero', first', last', links', formula'⟩
  · exact fun z => (formula' z).trans (formula z).symm
  · have := (F.freeNode next').isLt
    omega
  · have := (chain' 0).isLt
    omega
  · have := (F.freeNode next).isLt
    omega
  · -- two gaps over the same node
    obtain rfl : next' = next := F.freeNode.injective (Fin.ext (connected'.trans connected.symm))
    have same := beyond (r := next') (by omega)
    have term : gapTerm Q.freeLog c' cap' = gapTerm P.freeLog c' cap' := by
      funext z
      cases cap' with
      | none => rfl
      | some e => simp only [gapTerm, later e.1 (caps' e rfl).1 z]
    have close : ∀ᶠ u in atTop, ∀ j, |gapValue (c * Real.exp u) (capInverse a cap u) -
        gapValue (c' * Real.exp u) (capInverse a cap' u)| ≤ Real.exp (-(a j u)) := by
      filter_upwards [near, real] with u h re j
      have d := h l j
      rw [formula u, formula' u, same u, add_sub_add_left_eq_sub, term,
        gapTerm_real (fun e h => (caps e h).2) fun e _ => re e.1,
        gapTerm_real (fun e h => (caps' e h).2) fun e _ => re e.1, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm] at d
      exact d
    obtain ⟨rfl, rfl⟩ := gap_data_eq l floor gaps hc hc' (fun e h => (caps e h).2) (fun e h => (caps' e h).2) close
    intro z
    rw [formula' z, formula z, same z, term]
  · have link := links' ⟨0, nonzero'⟩
    exact (link.1 ⟨next, Fin.ext (connected.trans first'.symm)⟩).elim
  · have := (chain 0).isLt
    omega
  · have link := links ⟨0, nonzero⟩
    exact (link.1 ⟨next', Fin.ext (connected'.trans first.symm)⟩).elim
  · -- two towers in the same terminal node
    obtain ⟨rfl, rfl⟩ := leadingChain_unique (Fin.ext (first.trans first'.symm)) last last' links links'
    have order : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun i => (links i).2.1
    have same := beyond (r := terminal) (by
      have bound := order.monotone (Fin.zero_le (Fin.last length))
      rw [last, Fin.le_def] at bound
      omega)
    have amplitude : c' = c := by
      by_contra different
      have gap : 0 < |c' - c| := abs_pos.mpr (sub_ne_zero.mpr different)
      obtain ⟨u, h, low, big⟩ := (near.and (floor.and
        (Real.tendsto_exp_atTop.eventually_gt_atTop (1 / |c' - c|)))).exists
      have d := (h l l).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((Real.exp_pos u).le.trans (low l))))
      rw [formula u, formula' u, same u, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal] at d
      rw [div_lt_iff₀ gap] at big
      linarith only [d, big, mul_comm (Real.exp u) |c' - c|]
    intro z
    rw [formula' z, formula z, same z, amplitude]

/-- The last free logarithm is the exponential. -/
private theorem last_freeLog {P : FreePath F} (rules : FollowsFreeRules P) {l : Fin k}
    (last : (F.freeNode l).val + 1 = m) (z : ℂ) : P.freeLog z l = Complex.exp z := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  rcases freeRule_form (rule l) with ⟨_, formula⟩ | ⟨next, _, _, connected, _⟩ | ⟨_, chain, _, _, _, first, _⟩
  · exact formula z
  · have := (F.freeNode next).isLt
    omega
  · have := (chain 0).isLt
    omega

private theorem norm_le_of_exp_near {x : ℂ} {δ : ℝ} (h : ‖Complex.exp x - 1‖ ≤ δ) (small : δ ≤ 1 / 2)
    (im : |x.im| < Real.pi) : ‖x‖ ≤ 3 / 2 * δ := by
  have read : Complex.log (1 + (Complex.exp x - 1)) = x := by
    rw [add_sub_cancel]
    exact Complex.log_exp (abs_lt.mp im).1 (abs_lt.mp im).2.le
  rw [← read]
  exact (Complex.norm_log_one_add_half_le_self (h.trans small)).trans (by linarith only [h])

private theorem tolerance_small {S : ℝ} (hS : 0 ≤ S) :
    3 * (1 + S) * Real.exp (-Real.exp (Real.exp S)) ≤ Real.exp (-S) ∧ Real.exp (-Real.exp (Real.exp S)) ≤ 1 / 3 := by
  set t := Real.exp S with ht
  have t1 : 1 ≤ t := Real.one_le_exp hS
  have p := Real.quadratic_le_exp_of_nonneg (zero_le_one.trans t1)
  have r := Real.quadratic_le_exp_of_nonneg (Real.exp_pos t).le
  have square : (t ^ 2 / 2 + 2) ^ 2 ≤ Real.exp t ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [p, t1]) 2
  have big : 3 * t ^ 2 ≤ Real.exp (Real.exp t) := by
    nlinarith only [square, r, p, t1, sq_nonneg (t ^ 2 - 6)]
  have pos := Real.exp_pos (Real.exp t)
  have low : 1 + S ≤ t := by linarith only [Real.add_one_le_exp S]
  rw [Real.exp_neg, Real.exp_neg, ← ht]
  constructor
  · rw [← div_eq_mul_inv, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (zero_lt_one.trans_le t1)]
    nlinarith only [big, mul_le_mul_of_nonneg_right low (zero_le_one.trans t1)]
  · rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [big, t1])

/-- Two explicit free paths are equal if at far real times the free inputs of the second lie extremely near to those
of the first at some time near the reals, compared with a bound of the logarithms of the first near that time.
Source: `02-flags.tex:288–336`; `04-calculus.tex:223–241,998–1004`. -/
theorem freeLog_eq_of_near_time {P Q : FreePath F} (rulesP : FollowsFreeRules P) (rulesQ : FollowsFreeRules Q)
    (gaps : ∀ i j : Fin k, i < j → Tendsto (fun u => P.referenceLog (F.freeNode i) u - P.referenceLog (F.freeNode j) u)
      atTop atTop)
    (near : ∀ᶠ u : ℝ in atTop, ∃ (z : ℂ) (S : ℝ), |z.im| < Real.pi ∧ |(Complex.exp z).im| < Real.pi ∧
      (∀ v ∈ closedBall z 2, ∀ l, ‖P.freeLog v l‖ ≤ S) ∧
      ∀ l, ‖Complex.exp (Q.freeLog u l) - Complex.exp (P.freeLog z l)‖ <
        ‖Complex.exp (P.freeLog z l)‖ * Real.exp (-Real.exp (Real.exp S))) :
    Q.freeLog = P.freeLog := by
  refine freeLog_eq_of_near rulesP rulesQ gaps ?_
  obtain ⟨least, hleast⟩ := P.smallest_free
  have lastNode : (F.freeNode least).val + 1 = m := by rw [hleast]; exact P.smallest_last
  have entire := rulesP.freeLog_entire
  filter_upwards [near, eventually_gt_atTop P.start, eventually_gt_atTop Q.start, eventually_ge_atTop 0] with
    u ⟨z, S, strip, strip', size, close⟩ hP hQ nonneg
  have centre : z ∈ closedBall z 2 := mem_closedBall_self zero_le_two
  have S0 : 0 ≤ S := (norm_nonneg _).trans (size z centre least)
  obtain ⟨tiny, third⟩ := tolerance_small S0
  set ε := Real.exp (-Real.exp (Real.exp S)) with hε
  have ε0 : 0 < ε := Real.exp_pos _
  have ratio (l : Fin k) : ‖Complex.exp (Q.freeLog u l - P.freeLog z l) - 1‖ ≤ ε := by
    have h := close l
    have ne := Complex.exp_ne_zero (P.freeLog z l)
    rw [Complex.exp_sub, ← div_self ne, ← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr ne), mul_comm]
    exact h.le
  -- the time of the first path
  have clock : ‖Complex.exp u - Complex.exp z‖ ≤ 3 / 2 * ε := by
    have h := ratio least
    rw [last_freeLog rulesP lastNode, last_freeLog rulesQ lastNode] at h
    refine norm_le_of_exp_near h (by linarith only [third]) ?_
    rw [Complex.sub_im, ← Complex.ofReal_exp, Complex.ofReal_im, zero_sub, abs_neg]
    exact strip'
  have time : ‖z - u‖ ≤ 9 / 4 * ε := by
    have h : ‖Complex.exp (z - u) - 1‖ ≤ 3 / 2 * ε := by
      have ne := Complex.exp_ne_zero (u : ℂ)
      rw [Complex.exp_sub, ← div_self ne, ← sub_div, norm_div, norm_sub_rev, Complex.norm_exp_ofReal]
      exact (div_le_self (norm_nonneg _) (Real.one_le_exp nonneg)).trans clock
    refine (norm_le_of_exp_near h (by linarith only [third]) ?_).trans_eq (by ring)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact strip
  have inside : (u : ℂ) ∈ ball z 2 := by
    rw [mem_ball, dist_comm, dist_eq_norm]
    linarith only [time, third]
  have move (l : Fin k) : ‖P.freeLog u l - P.freeLog z l‖ ≤ S * (9 / 4 * ε) := by
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun v => P.freeLog v l) (c := z) (R₁ := 2) (R₂ := 2 * S)
      (differentiable_pi.mp entire l).differentiableOn (fun v hv => by
        rw [mem_closedBall, dist_eq_norm]
        linarith only [norm_sub_le (P.freeLog v l) (P.freeLog z l), size v (ball_subset_closedBall hv) l,
          size z centre l])
      inside
    rw [dist_eq_norm, dist_comm, dist_eq_norm, mul_div_cancel_left₀ S (two_ne_zero)] at h
    exact h.trans (mul_le_mul_of_nonneg_left time S0)
  intro l j
  have shift := move l
  have total : 3 / 2 * ε + S * (9 / 4 * ε) ≤ Real.exp (-S) := by
    nlinarith only [tiny, ε0, mul_nonneg S0 ε0.le]
  have first : ‖Q.freeLog u l - P.freeLog z l‖ ≤ 3 / 2 * ε := by
    refine norm_le_of_exp_near (ratio l) (by linarith only [third]) ?_
    have h := (Complex.abs_im_le_norm _).trans shift
    rw [Complex.sub_im, P.freeLog_real u hP l] at h
    rw [Complex.sub_im, Q.freeLog_real u hQ l]
    refine h.trans_lt (lt_of_le_of_lt ?_ Real.pi_gt_three)
    linarith only [total, ε0, Real.exp_le_one_iff.mpr (neg_nonpos.mpr S0)]
  have scale : P.referenceLog (F.freeNode j) u ≤ S := by
    rw [P.free_agreement j u hP]
    exact (Complex.re_le_norm _).trans (size u (ball_subset_closedBall inside) j)
  calc ‖Q.freeLog u l - P.freeLog u l‖
      = ‖(Q.freeLog u l - P.freeLog z l) - (P.freeLog u l - P.freeLog z l)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ 3 / 2 * ε + S * (9 / 4 * ε) := (norm_sub_le _ _).trans (add_le_add first shift)
    _ ≤ Real.exp (-S) := total
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg scale)

/-- The free logarithms of a tested path have diverging gaps. Source: `04-calculus.tex:46–57`. -/
theorem controlledFamily_freeGaps {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (a : ι) (i j : Fin k) (less : i < j) :
    Tendsto (fun u => (A.test a).path.referenceLog (F.freeNode i) u - (A.test a).path.referenceLog (F.freeNode j) u)
      atTop atTop := by
  obtain ⟨e, member, form⟩ := A.gap_comparisons _ _ (F.freeNode.lt_iff_lt.mpr less)
  have h := A.comparisons_diverge a e member
  rw [form] at h
  refine h.congr fun u => ?_
  change (A.test a).path.referenceLog (F.freeNode i) u + -1 * (A.test a).path.referenceLog (F.freeNode j) u = _
  ring

/-- An explicit free path which stays extremely near to a tested path is that path.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–57,223–241,998–1004`. -/
theorem controlledFamily_freeLog_eq {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (a : ι) {Q : FreePath F} (rules : FollowsFreeRules Q)
    (near : ∀ᶠ u : ℝ in atTop, ∃ (z : ℂ) (S : ℝ), |z.im| < Real.pi ∧ |(Complex.exp z).im| < Real.pi ∧
      (∀ v ∈ closedBall z 2, ∀ l, ‖(A.test a).path.freeLog v l‖ ≤ S) ∧
      ∀ l, ‖Complex.exp (Q.freeLog u l) - Complex.exp ((A.test a).path.freeLog z l)‖ <
        ‖Complex.exp ((A.test a).path.freeLog z l)‖ * Real.exp (-Real.exp (Real.exp S))) :
    Q.freeLog = (A.test a).path.freeLog :=
  freeLog_eq_of_near_time (A.free_rules a) rules (controlledFamily_freeGaps A a) near

#print axioms freeLog_eq_of_near
#print axioms freeLog_eq_of_near_time
#print axioms controlledFamily_freeLog_eq

end Hilbert16.CleanRoom
