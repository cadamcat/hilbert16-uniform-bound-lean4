import Hilbert16.Blueprint.Elimination.Monomials.AtAnchor
import Hilbert16.Blueprint.Elimination.Monomials.BoundedBackgroundJets
import Hilbert16.Blueprint.Elimination.Monomials.CurrentMonomial
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.Blueprint.Elimination.Monomials.TwoSidedModerate
import Hilbert16.Blueprint.Elimination.Monomials.Value
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.MonomialTools
/-!
# Anchor asymptotics for current widths

At the reference anchors the width `ρ = exp(-∑ α_i Z_i - B)` is dominated by
its first nonzero scale. Hence `ρ → 0`, every scale at or below the first
scale of the width is `O(1 + |log ρ|)`, and a two-sided moderate monomial has
no exponent above that first scale.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n : ℕ} {F : FlagSignature m k}

/-- In a linear combination of hierarchical scales whose coefficients vanish
before `i₀`, the `i₀` term dominates. -/
theorem flag_dominant (A : FlagSequence F) (γ : Space m) (i₀ : Fin m)
    (hzero : ∀ i, i < i₀ → γ i = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, |∑ i, γ i * A.scale q i - γ i₀ * A.scale q i₀| ≤ ε * A.scale q i₀ := by
  set M := 1 + ∑ i, |γ i| with hM
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ i, |γ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  set δ := ε / M
  have hδ : 0 < δ := div_pos hε hM0
  have hall : ∀ᶠ q in atTop, ∀ i, i₀ < i → A.scale q i ≤ δ * A.scale q i₀ := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases h : i₀ < i
    · have ht := A.hierarchy i₀ i h
      filter_upwards [ht.eventually (ge_mem_nhds hδ)] with q hq _
      have hpos := A.positive q i₀
      rwa [div_le_iff₀ hpos] at hq
    · exact Eventually.of_forall fun q h' => absurd h' h
  filter_upwards [hall] with q hq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_sub_cancel_left]
  have hpos := A.positive q i₀
  have hterm : ∀ i ∈ Finset.univ.erase i₀, |γ i * A.scale q i| ≤ |γ i| * (δ * A.scale q i₀) := by
    intro i hi
    rw [abs_mul, abs_of_pos (A.positive q i)]
    rcases lt_trichotomy i i₀ with h | h | h
    · rw [hzero i h]; simp
    · exact absurd h (Finset.ne_of_mem_erase hi)
    · exact mul_le_mul_of_nonneg_left (hq i h) (abs_nonneg _)
  calc |∑ i ∈ Finset.univ.erase i₀, γ i * A.scale q i|
      ≤ ∑ i ∈ Finset.univ.erase i₀, |γ i * A.scale q i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.univ.erase i₀, |γ i| * (δ * A.scale q i₀) := Finset.sum_le_sum hterm
    _ ≤ ∑ i, |γ i| * (δ * A.scale q i₀) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => by positivity)
    _ = (∑ i, |γ i|) * δ * A.scale q i₀ := by rw [← Finset.sum_mul]; ring
    _ ≤ M * δ * A.scale q i₀ := by
        gcongr; linarith
    _ = ε * A.scale q i₀ := by
        rw [show δ = ε / M from rfl]; field_simp

section Chart

variable (C : CurrentScaleChart F n) (W : CurrentWidth C)

/-- The anchor scales. -/
abbrev anchorScale (q : ℕ) (i : Fin m) : ℝ := C.flag.scale q i

/-- The logarithmic loss at the anchors. -/
def logLoss (q : ℕ) : ℝ := 1 + |Real.log (W.atAnchor q)|

theorem one_le_logLoss (q : ℕ) : 1 ≤ logLoss C W q := by
  unfold logLoss; linarith [abs_nonneg (Real.log (W.atAnchor q))]

theorem log_currentMonomial (γ : Space m) (q : ℕ) (x : Space (n + k)) :
    Real.log (currentMonomial C γ q x) = -∑ i, γ i * C.scale q x i := by
  unfold currentMonomial; rw [Real.log_exp]

theorem currentMonomial_pos (γ : Space m) (q : ℕ) (x : Space (n + k)) :
    0 < currentMonomial C γ q x := Real.exp_pos _

theorem width_value_eq (q : ℕ) (x : Space (n + k)) :
    W.value q x = Real.exp (-(∑ i, W.exponent i * C.scale q x i) - W.logRemainder q x 0) := by
  unfold CurrentWidth.value currentMonomial
  rw [← Real.exp_add]; ring_nf

theorem width_value_pos (q : ℕ) (x : Space (n + k)) : 0 < W.value q x := by
  rw [width_value_eq]; exact Real.exp_pos _

theorem log_width_value (q : ℕ) (x : Space (n + k)) :
    Real.log (W.value q x) = -(∑ i, W.exponent i * C.scale q x i) - W.logRemainder q x 0 := by
  rw [width_value_eq, Real.log_exp]

theorem atAnchor_pos (q : ℕ) : 0 < W.atAnchor q := width_value_pos C W q _

theorem point_mem_domain (q : ℕ) : C.point q ∈ C.domain q :=
  C.room_inside q _ (mem_ball_self C.room_positive) fun i _ => by
    rw [dist_self]; exact C.freeRoom_positive q

theorem log_atAnchor (q : ℕ) :
    Real.log (W.atAnchor q) =
      -(∑ i, W.exponent i * anchorScale C q i) - W.logRemainder q (C.point q) 0 := by
  unfold CurrentWidth.atAnchor
  rw [log_width_value]
  simp [anchorScale, C.anchor_scale q]

/-- The log remainder is bounded on the domain. -/
theorem remainder_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ q x, x ∈ C.domain q →
    |W.logRemainder q x 0| ≤ B := by
  obtain ⟨B, hB, h⟩ := W.remainder_jets.bounds 0
  refine ⟨B, hB.le, fun q x hx => ?_⟩
  have := h q x hx
  rw [norm_iteratedFDeriv_zero] at this
  exact (norm_le_pi_norm (W.logRemainder q x) 0).trans this

/-- The width sum is comparable to its first scale. -/
theorem width_sum_comparable :
    ∀ᶠ q in atTop,
      W.exponent W.first / 2 * anchorScale C q W.first ≤
        ∑ i, W.exponent i * anchorScale C q i ∧
      ∑ i, W.exponent i * anchorScale C q i ≤
        3 * W.exponent W.first / 2 * anchorScale C q W.first := by
  have h := flag_dominant C.flag W.exponent W.first W.before_first
    (half_pos W.first_positive)
  filter_upwards [h] with q hq
  rw [abs_le] at hq
  constructor <;> nlinarith [hq.1, hq.2]

/-- The width at the anchors tends to zero. -/
theorem atAnchor_tendsto_zero : Tendsto W.atAnchor atTop (𝓝 0) := by
  obtain ⟨B, hB, hBb⟩ := remainder_bound C W
  have hdiv := C.flag.diverges W.first
  have hlog : Tendsto (fun q => Real.log (W.atAnchor q)) atTop atBot := by
    have hlow : Tendsto (fun q => -(W.exponent W.first / 2 * anchorScale C q W.first) + B)
        atTop atBot := by
      refine tendsto_atBot_add_const_right _ B ?_
      exact tendsto_neg_atTop_atBot.comp (hdiv.const_mul_atTop (half_pos W.first_positive))
    refine tendsto_atBot_mono' atTop ?_ hlow
    filter_upwards [width_sum_comparable C W] with q hq
    rw [log_atAnchor]
    have := (abs_le.1 (hBb q _ (point_mem_domain C q))).1
    linarith [hq.1]
  have h := Real.tendsto_exp_atBot.comp hlog
  refine h.congr fun q => ?_
  simp [Function.comp, Real.exp_log (atAnchor_pos C W q)]

/-- Scales at or below the first width scale are `O(1 + |log ρ|)` at the anchors. -/
theorem anchor_scale_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in atTop, ∀ i, W.first ≤ i →
    anchorScale C q i ≤ K * logLoss C W q := by
  obtain ⟨B, hB, hBb⟩ := remainder_bound C W
  have hα := W.first_positive
  refine ⟨2 * (1 + B) / W.exponent W.first, by positivity, ?_⟩
  have hle : ∀ᶠ q in atTop, ∀ i, W.first < i → anchorScale C q i ≤ anchorScale C q W.first := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases h : W.first < i
    · have ht := C.flag.hierarchy W.first i h
      filter_upwards [ht.eventually (ge_mem_nhds one_pos)] with q hq _
      have hpos := C.flag.positive q W.first
      rw [div_le_iff₀ hpos, one_mul] at hq
      exact hq
    · exact Eventually.of_forall fun q h' => absurd h' h
  filter_upwards [width_sum_comparable C W, hle] with q hq hq'
  have hfirst : anchorScale C q W.first ≤ 2 * (1 + B) / W.exponent W.first * logLoss C W q := by
    have hlog := log_atAnchor C W q
    have hb := (abs_le.1 (hBb q _ (point_mem_domain C q)))
    have habs : -Real.log (W.atAnchor q) ≤ |Real.log (W.atAnchor q)| := neg_le_abs _
    have hL1 := one_le_logLoss C W q
    have h1 : W.exponent W.first / 2 * anchorScale C q W.first ≤ (1 + B) * logLoss C W q := by
      unfold logLoss at hL1 ⊢
      nlinarith [hq.1]
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    nlinarith
  intro i hi
  rcases eq_or_lt_of_le hi with h | h
  · rw [← h]; exact hfirst
  · exact (hq' i h).trans hfirst

/-- The logarithmic loss is at most a multiple of the first width scale. -/
theorem logLoss_le_first : ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop,
    logLoss C W q ≤ K * anchorScale C q W.first := by
  obtain ⟨B, hB, hBb⟩ := remainder_bound C W
  have hα := W.first_positive
  refine ⟨1 + B + 3 * W.exponent W.first / 2, by positivity, ?_⟩
  have hge : ∀ᶠ q in atTop, 1 ≤ anchorScale C q W.first :=
    (C.flag.diverges W.first).eventually (eventually_ge_atTop 1)
  filter_upwards [width_sum_comparable C W, hge] with q hq h1
  have hlog := log_atAnchor C W q
  have hb := abs_le.1 (hBb q _ (point_mem_domain C q))
  have hpos : 0 ≤ ∑ i, W.exponent i * anchorScale C q i := by
    have := C.flag.positive q W.first; nlinarith [hq.1]
  have habs : |Real.log (W.atAnchor q)| ≤ 3 * W.exponent W.first / 2 * anchorScale C q W.first + B := by
    rw [hlog, abs_le]; constructor <;> nlinarith [hq.2]
  unfold logLoss
  nlinarith

/-- A two-sided moderate monomial has no exponent above the first width scale. -/
theorem moderate_exponent_zero {β : Space m} (hmod : TwoSidedModerate C W β) :
    ∀ i, i < W.first → β i = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hi₁, hβ₁⟩ := hcon
  set T := Finset.univ.filter fun i => β i ≠ 0
  have hT : T.Nonempty := ⟨i₁, by simp [T, hβ₁]⟩
  set i₀ := T.min' hT
  have hi₀T : i₀ ∈ T := T.min'_mem hT
  have hβ₀ : β i₀ ≠ 0 := by simpa [T] using hi₀T
  have hi₀ : i₀ < W.first := lt_of_le_of_lt (T.min'_le i₁ (by simp [T, hβ₁])) hi₁
  have hzero : ∀ i, i < i₀ → β i = 0 := by
    intro i hi
    by_contra h
    exact absurd (T.min'_le i (by simp [T, h])) (not_le.2 hi)
  obtain ⟨N, hN⟩ := hmod
  obtain ⟨K, hK, hKL⟩ := logLoss_le_first C W
  have hb0 : 0 < |β i₀| := abs_pos.2 hβ₀
  have hdom := flag_dominant C.flag β i₀ hzero (half_pos hb0)
  set κ := |β i₀| / (2 * ((N : ℝ) + 1) * K)
  have hκ : 0 < κ := by positivity
  have hratio := (C.flag.hierarchy i₀ W.first hi₀).eventually (gt_mem_nhds hκ)
  obtain ⟨q, hqN, hqK, hqd, hqr⟩ := (hN.and (hKL.and (hdom.and hratio))).exists
  -- At this `q` the moderate bound contradicts the hierarchy.
  have hρ := atAnchor_pos C W q
  have hm0 := currentMonomial_pos C β q (C.point q)
  have hlogm : Real.log (currentMonomial C β q (C.point q)) = -∑ i, β i * anchorScale C q i := by
    rw [log_currentMonomial]; simp [anchorScale, C.anchor_scale q]
  have hmodlog : |∑ i, β i * anchorScale C q i| ≤ N * |Real.log (W.atAnchor q)| := by
    have h1 := Real.log_le_log (pow_pos hρ N) hqN.1
    have h2 := Real.log_le_log hm0 hqN.2
    rw [Real.log_pow] at h1
    rw [Real.log_inv, Real.log_pow] at h2
    rw [hlogm] at h1 h2
    rw [abs_le]
    have := neg_abs_le (Real.log (W.atAnchor q))
    have := le_abs_self (Real.log (W.atAnchor q))
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    constructor <;> nlinarith
  have hpos₀ := C.flag.positive q i₀
  have hposf := C.flag.positive q W.first
  have hlower : |β i₀| / 2 * anchorScale C q i₀ ≤ |∑ i, β i * anchorScale C q i| := by
    have h := abs_sub_abs_le_abs_sub (∑ i, β i * anchorScale C q i) (β i₀ * anchorScale C q i₀)
    rw [abs_mul, abs_of_pos hpos₀] at h
    have : |∑ i, β i * anchorScale C q i| - |β i₀| * anchorScale C q i₀ ≥
        -(|β i₀| / 2 * anchorScale C q i₀) := by
      have h' := abs_sub_abs_le_abs_sub (β i₀ * anchorScale C q i₀) (∑ i, β i * anchorScale C q i)
      rw [abs_mul, abs_of_pos hpos₀, abs_sub_comm] at h'
      linarith
    linarith
  have hL : |Real.log (W.atAnchor q)| ≤ logLoss C W q := by unfold logLoss; linarith
  have hchain : |β i₀| / 2 * anchorScale C q i₀ ≤ ((N : ℝ) + 1) * (K * anchorScale C q W.first) := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc |β i₀| / 2 * anchorScale C q i₀ ≤ N * |Real.log (W.atAnchor q)| := hlower.trans hmodlog
      _ ≤ ((N : ℝ) + 1) * logLoss C W q := by
          have := one_le_logLoss C W q
          nlinarith [abs_nonneg (Real.log (W.atAnchor q))]
      _ ≤ ((N : ℝ) + 1) * (K * anchorScale C q W.first) := by gcongr
  have hqr' : anchorScale C q W.first / anchorScale C q i₀ < κ := hqr
  rw [div_lt_iff₀ hpos₀] at hqr'
  have : κ * anchorScale C q i₀ * (2 * ((N : ℝ) + 1) * K) = |β i₀| * anchorScale C q i₀ := by
    simp only [κ]; field_simp
  have hmul := mul_lt_mul_of_pos_left hqr' (by positivity : 0 < ((N : ℝ) + 1) * K)
  nlinarith

end Chart

end Hilbert16.EliminationNumerics
