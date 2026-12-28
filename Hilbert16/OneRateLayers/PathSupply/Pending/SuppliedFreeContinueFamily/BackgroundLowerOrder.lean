import Hilbert16.Blueprint.Controls
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Lowering the Taylor order of a controlled background on a horizontal strip -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/-- A power `|v| ^ k` whose exponent lies between `e` and `e + J` is at most
`|v| ^ e * (1 + V) ^ J` when `|v| < V`. -/
private theorem abs_pow_strip_le {V : ℝ} (hV : 0 < V) {v : ℝ} (hv : |v| < V)
    {e k J : ℕ} (hek : e ≤ k) (hkJ : k ≤ e + J) :
    |v| ^ k ≤ |v| ^ e * (1 + V) ^ J := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hek
  have hm : m ≤ J := by omega
  have hbase : |v| ≤ 1 + V := by linarith
  have hpow : |v| ^ m ≤ (1 + V) ^ J :=
    (pow_le_pow_left₀ (abs_nonneg v) hbase m).trans (pow_le_pow_right₀ (by linarith) hm)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg (abs_nonneg v) e)

/-- A Taylor term `I ^ (h + a) * v ^ h / h!` times a factor `z` of norm at most `B` has norm
at most `B * |v| ^ h`. -/
private theorem norm_jetTerm_le {a h : ℕ} (v : ℝ) (z : ℂ) {B : ℝ} (hz : ‖z‖ ≤ B) :
    ‖Complex.I ^ (h + a) * (v : ℂ) ^ h / (h.factorial : ℂ) * z‖ ≤ B * |v| ^ h := by
  have hfac : (1 : ℝ) ≤ (h.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
  have hX : 0 ≤ |v| ^ h := pow_nonneg (abs_nonneg v) h
  have hdiv : |v| ^ h / (h.factorial : ℝ) ≤ |v| ^ h := div_le_self hX hfac
  have hmul : |v| ^ h / (h.factorial : ℝ) * ‖z‖ ≤ |v| ^ h * B :=
    mul_le_mul hdiv hz (norm_nonneg z) hX
  have hnorm : ‖Complex.I ^ (h + a) * (v : ℂ) ^ h / (h.factorial : ℂ) * z‖ =
      |v| ^ h / (h.factorial : ℝ) * ‖z‖ := by
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  rw [hnorm]
  exact hmul.trans (le_of_eq (mul_comm _ _))

/-- The comparison bound of the lower order on the cut strip, with constant
`(J + 2) c (1 + V)^(J + 1)`. The Taylor polynomial of order `J` differs from the order-`T`
one by at most `J` terms, each bounded by `c |v|^(T+1-a)`. -/
private theorem lowerOrder_comparison {J : ℕ} (c : ControlledBackground J) (T : ℕ)
    (hT : T ≤ J) (V : ℝ) (hV : 0 < V) :
    ∀ a : ℕ, a ≤ T → ∀ u v : ℝ,
      (u : ℂ) + Complex.I * v ∈ c.domain ∩ {z : ℂ | |z.im| < V} →
      ‖realJet a (fun w => c.value ((u : ℂ) + Complex.I * w)) v -
          realJet a (realTaylor T c.reference u) v‖ ≤
        ((J : ℝ) + 2) * c.constant * (1 + V) ^ (J + 1) * |v| ^ (T + 1 - a) := by
  intro a ha u v hmem
  have hdom : (u : ℂ) + Complex.I * v ∈ c.domain := hmem.1
  have hstrip : |v| < V := by simpa using hmem.2
  have h1V : 0 < 1 + V := by linarith
  have hP : 0 ≤ c.constant * |v| ^ (T + 1 - a) :=
    mul_nonneg c.constant_positive.le (pow_nonneg (abs_nonneg v) _)
  have hB : 0 ≤ c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J :=
    mul_nonneg hP (pow_nonneg h1V.le _)
  -- Comparison of the value with the order-`J` Taylor polynomial.
  have hfirst : ‖realJet a (fun w => c.value ((u : ℂ) + Complex.I * w)) v -
      realJet a (realTaylor J c.reference u) v‖ ≤
        c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J := by
    have h1 := c.comparison a (ha.trans hT) u v hdom
    have hpow : |v| ^ (J + 1 - a) ≤ |v| ^ (T + 1 - a) * (1 + V) ^ J :=
      abs_pow_strip_le hV hstrip (by omega) (by omega)
    calc _ ≤ c.constant * |v| ^ (J + 1 - a) := h1
      _ ≤ c.constant * (|v| ^ (T + 1 - a) * (1 + V) ^ J) :=
          mul_le_mul_of_nonneg_left hpow c.constant_positive.le
      _ = c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J := by ring
  -- The difference of the two Taylor jets is the sum of the terms with index in `[T+1-a, J+1-a)`.
  have hsplit : realJet a (realTaylor J c.reference u) v -
        realJet a (realTaylor T c.reference u) v =
      ∑ h ∈ Finset.Ico (T + 1 - a) (J + 1 - a),
        Complex.I ^ (h + a) * (v : ℂ) ^ h / (h.factorial : ℂ) * realJet (h + a) c.reference u := by
    rw [realJet_realTaylor J c.reference u a v, realJet_realTaylor T c.reference u a v,
      ← Finset.sum_range_add_sum_Ico _ (show T + 1 - a ≤ J + 1 - a by omega)]
    ring
  have hterm : ∀ h ∈ Finset.Ico (T + 1 - a) (J + 1 - a),
      ‖Complex.I ^ (h + a) * (v : ℂ) ^ h / (h.factorial : ℂ) * realJet (h + a) c.reference u‖ ≤
        c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J := by
    intro h hh
    obtain ⟨hh1, hh2⟩ := Finset.mem_Ico.mp hh
    have hjet : ‖realJet (h + a) c.reference u‖ ≤ c.constant :=
      c.real_jet_bound (h + a) (by omega) u ⟨v, hdom⟩
    have hpow : |v| ^ h ≤ |v| ^ (T + 1 - a) * (1 + V) ^ J :=
      abs_pow_strip_le hV hstrip (by omega) (by omega)
    calc _ ≤ c.constant * |v| ^ h := norm_jetTerm_le v _ hjet
      _ ≤ c.constant * (|v| ^ (T + 1 - a) * (1 + V) ^ J) :=
          mul_le_mul_of_nonneg_left hpow c.constant_positive.le
      _ = c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J := by ring
  have hcard : (Finset.Ico (T + 1 - a) (J + 1 - a)).card ≤ J := by
    rw [Nat.card_Ico]
    omega
  have hdiff : ‖realJet a (realTaylor J c.reference u) v -
      realJet a (realTaylor T c.reference u) v‖ ≤
        (J : ℝ) * (c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J) := by
    rw [hsplit]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
  have htri : ‖realJet a (fun w => c.value ((u : ℂ) + Complex.I * w)) v -
      realJet a (realTaylor T c.reference u) v‖ ≤
        ‖realJet a (fun w => c.value ((u : ℂ) + Complex.I * w)) v -
          realJet a (realTaylor J c.reference u) v‖ +
        ‖realJet a (realTaylor J c.reference u) v -
          realJet a (realTaylor T c.reference u) v‖ := by
    have h := norm_add_le (realJet a (fun w => c.value ((u : ℂ) + Complex.I * w)) v -
          realJet a (realTaylor J c.reference u) v)
        (realJet a (realTaylor J c.reference u) v - realJet a (realTaylor T c.reference u) v)
    have e : (realJet a (fun w => c.value ((u : ℂ) + Complex.I * w)) v -
          realJet a (realTaylor J c.reference u) v) +
        (realJet a (realTaylor J c.reference u) v - realJet a (realTaylor T c.reference u) v) =
        realJet a (fun w => c.value ((u : ℂ) + Complex.I * w)) v -
          realJet a (realTaylor T c.reference u) v := by ring
    rw [e] at h
    exact h
  -- Numerical comparison, using `(1 + V)^J ≤ (1 + V)^(J+1)`.
  have hpJ : (1 + V) ^ J ≤ (1 + V) ^ (J + 1) :=
    pow_le_pow_right₀ (by linarith) (Nat.le_succ J)
  have key : ((J : ℝ) + 1) * (c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J) ≤
      ((J : ℝ) + 2) * (c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ (J + 1)) := by
    have h4 : (J : ℝ) + 1 ≤ (J : ℝ) + 2 := by linarith
    have hJ2 : (0 : ℝ) ≤ (J : ℝ) + 2 := by positivity
    have h6 : c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J ≤
        c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ (J + 1) :=
      mul_le_mul_of_nonneg_left hpJ hP
    calc ((J : ℝ) + 1) * (c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J)
        ≤ ((J : ℝ) + 2) * (c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ J) :=
          mul_le_mul_of_nonneg_right h4 hB
      _ ≤ ((J : ℝ) + 2) * (c.constant * |v| ^ (T + 1 - a) * (1 + V) ^ (J + 1)) :=
          mul_le_mul_of_nonneg_left h6 hJ2
  calc _ ≤ _ := htri
    _ ≤ _ := add_le_add hfirst hdiff
    _ ≤ ((J : ℝ) + 2) * c.constant * (1 + V) ^ (J + 1) * |v| ^ (T + 1 - a) := by
        linarith [key]

/-- A controlled background of order `J` is one of every lower order `T` on its domain cut to a
horizontal strip of half width `V`, with the same value and reference and the explicit constant
`(J + 2) c (1 + V)^(J + 1)`.

Proof sketch. Domain `c.domain ∩ {z | |z.im| < V}` (open: `isOpen_lt` of `|im|`); `smooth` and
`reference_smooth` by `ContDiffOn.of_le`/`ContDiff.of_le` (`T + 1 ≤ J + 1`) and `mono`.
`real_jet_bound`: `a ≤ T + 1 ≤ J + 1`, a point of the cut domain is a point of `c.domain`, and
`c.constant ≤` the new constant (`1 ≤ (J + 2) (1 + V)^(J+1)`). `comparison` at `a ≤ T`, `|v| < V`:
split `jet_a value − jet_a (Taylor_T)` as `(jet_a value − jet_a Taylor_J) + (jet_a Taylor_J −
jet_a Taylor_T)`. The first is `≤ c |v|^(J+1−a)` (`c.comparison`). By `realJet_realTaylor`
(Pending/RealTaylorJet.lean:69) the second is the sum over `h ∈ [T+1−a, J+1−a)` of
`I^(h+a) v^h / h! · realJet (h+a) ref u`, each of norm `≤ |v|^h · c` (`c.real_jet_bound` with
`h + a ≤ J`, the point `u + I v` of the domain); there are at most `J` terms. Every power
`|v|^e` with `e ≥ T + 1 − a`, `e ≤ J + 1`, is `≤ |v|^(T+1−a) (1 + V)^(J+1)` (`|v| ≤ 1 + V`,
`pow_le_pow_left₀`, `pow_add`). Sum: `≤ (J + 1) c (1 + V)^(J+1) |v|^(T+1−a)`. -/
theorem ControlledBackground.exists_lowerOrder {J : ℕ} (c : ControlledBackground J) (T : ℕ)
    (hT : T ≤ J) (V : ℝ) (hV : 0 < V) :
    ∃ c' : ControlledBackground T, c'.domain = c.domain ∩ {z : ℂ | |z.im| < V} ∧
      c'.value = c.value ∧ c'.reference = c.reference ∧
      c'.constant = ((J : ℝ) + 2) * c.constant * (1 + V) ^ (J + 1) := by
  have h1V : 0 < 1 + V := by linarith
  have hK : 0 < ((J : ℝ) + 2) * c.constant * (1 + V) ^ (J + 1) :=
    mul_pos (mul_pos (by positivity) c.constant_positive) (pow_pos h1V _)
  have hcK : c.constant ≤ ((J : ℝ) + 2) * c.constant * (1 + V) ^ (J + 1) := by
    have h2 : (1 : ℝ) ≤ (1 + V) ^ (J + 1) := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (J : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
      linarith
    have hone : (1 : ℝ) ≤ ((J : ℝ) + 2) * (1 + V) ^ (J + 1) :=
      one_le_mul_of_one_le_of_one_le h3 h2
    calc c.constant = c.constant * 1 := (mul_one _).symm
      _ ≤ c.constant * (((J : ℝ) + 2) * (1 + V) ^ (J + 1)) :=
          mul_le_mul_of_nonneg_left hone c.constant_positive.le
      _ = ((J : ℝ) + 2) * c.constant * (1 + V) ^ (J + 1) := by ring
  refine ⟨{ domain := c.domain ∩ {z : ℂ | |z.im| < V}
            domain_open := c.domain_open.inter (isOpen_lt (by fun_prop) (by fun_prop))
            reference := c.reference
            value := c.value
            smooth := (c.smooth.mono Set.inter_subset_left).of_le
              (by exact_mod_cast Nat.add_le_add_right hT 1)
            reference_smooth := c.reference_smooth.of_le
              (by exact_mod_cast Nat.add_le_add_right hT 1)
            constant := ((J : ℝ) + 2) * c.constant * (1 + V) ^ (J + 1)
            constant_positive := hK
            comparison := lowerOrder_comparison c T hT V hV
            real_jet_bound := fun a ha u hu => by
              obtain ⟨v, hv⟩ := hu
              exact (c.real_jet_bound a (by omega) u ⟨v, hv.1⟩).trans hcK },
    rfl, rfl, rfl, rfl⟩

end Hilbert16.OneRateLayers.PathSupply
