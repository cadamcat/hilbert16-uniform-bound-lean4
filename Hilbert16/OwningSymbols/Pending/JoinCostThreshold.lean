import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Uniform lower thresholds for join costs -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- For `x ≥ 1`, `1 + log x ≤ x`. -/
private lemma one_add_log_le_self {x : ℝ} (hx : 1 ≤ x) : 1 + Real.log x ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  linarith

/-- For `x ≥ 1`, a power of `1 + log x` is at most the same power of `x`. -/
private lemma one_add_log_pow_le_pow {x : ℝ} {N : ℕ} (hx : 1 ≤ x) :
    (1 + Real.log x) ^ N ≤ x ^ N := by
  have hbase : 1 + Real.log x ≤ x := one_add_log_le_self hx
  have hnonneg : 0 ≤ 1 + Real.log x := by
    linarith [Real.log_nonneg hx]
  exact pow_le_pow_left₀ hnonneg hbase N

/-- `exp x / (C * x * (1 + log x)^N)` tends to infinity, so it exceeds any fixed `L`. -/
private lemma exists_join_log_threshold (C : ℝ) (N : ℕ) (hC : 0 < C) (L : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      L ≤ Real.exp x / (C * x * (1 + Real.log x) ^ N) := by
  set M : ℝ := max L 0
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop (N + 1)).eventually_ge_atTop (C * M))
  refine ⟨max A 1, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := le_trans (le_max_right A 1) hx
  have hAx : A ≤ x := le_trans (le_max_left A 1) hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hpow : (1 + Real.log x) ^ N ≤ x ^ N := one_add_log_pow_le_pow hx1
  have hxN : 0 < x ^ (N + 1) := pow_pos hx0 _
  have hbase_pos : 0 < 1 + Real.log x := by
    linarith [Real.log_nonneg hx1]
  have hden_pos : 0 < C * x * (1 + Real.log x) ^ N :=
    mul_pos (mul_pos hC hx0) (pow_pos hbase_pos N)
  have hmul : x * (1 + Real.log x) ^ N ≤ x * x ^ N :=
    mul_le_mul_of_nonneg_left hpow hx0.le
  have hden_le : C * x * (1 + Real.log x) ^ N ≤ C * x ^ (N + 1) := by
    calc
      C * x * (1 + Real.log x) ^ N = C * (x * (1 + Real.log x) ^ N) := by ring
      _ ≤ C * (x * x ^ N) := mul_le_mul_of_nonneg_left hmul hC.le
      _ = C * x ^ (N + 1) := by rw [← pow_succ']
  have hgrow : C * M ≤ Real.exp x / x ^ (N + 1) := hA x hAx
  have hLarge : M ≤ Real.exp x / (C * x ^ (N + 1)) := by
    have hprod : C * M * x ^ (N + 1) ≤ Real.exp x := (le_div_iff₀ hxN).mp hgrow
    have hCden : 0 < C * x ^ (N + 1) := mul_pos hC hxN
    have hre : M * (C * x ^ (N + 1)) ≤ Real.exp x := by
      rw [show M * (C * x ^ (N + 1)) = C * M * x ^ (N + 1) by ring]
      exact hprod
    exact (le_div_iff₀ hCden).mpr hre
  have hcmp : Real.exp x / (C * x ^ (N + 1)) ≤
      Real.exp x / (C * x * (1 + Real.log x) ^ N) :=
    div_le_div_of_nonneg_left (Real.exp_nonneg x) hden_pos hden_le
  exact le_trans (le_max_left L 0) (le_trans hLarge hcmp)

/-- A common finite logarithm threshold makes every join cost large on
every member's rooms. Source: 03-separation.tex:187–204;
04-calculus.tex:407–429.

Use the family's geometry_bound and polylog_bound in the upper real rate
bound. The quotient exp(x)/(C*x*(1+log x)^N) tends to infinity. Choose one
lower logarithm bound for the desired L, and put it at each .logarithm l
comparison. The family's logarithm_comparisons supply the expression law.
At a room point, reference_positive and real_rate_bounds give positive
denominators and the quotient lower bound. No member-dependent choice is
made after the threshold. -/
theorem joinCostThreshold_exists
    (A : ControlledPacketTests F b R ι) (L : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j l : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        H.Ready (A.test i).path z.re → L ≤ (A.test i).path.joinCost l z.re := by
  obtain ⟨X, hX⟩ :=
    exists_join_log_threshold A.commonBound A.polylogBound A.commonBound_positive L
  let comparisons : List (RateExpression m × ℝ) :=
    List.ofFn fun (l : Fin m) => (RateExpression.logarithm l, X)
  let H : RateThreshold m := ⟨comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨t, ht, ht1⟩ := A.logarithm_comparisons l
    exact ⟨t, ht, ht1.symm⟩
  · intro i sign j l z hz hready
    set P := (A.test i).path
    set G := (A.test i).geometry
    have hstart : (G.room sign j).start < z.re := by
      dsimp [BandRoom.domain] at hz
      exact hz.1
    have href : 1 < P.referenceLog l z.re := G.reference_positive sign j l z.re hstart
    have hbounds := G.real_rate_bounds sign j l z.re hstart
    have hrate_pos : 0 < P.rate l z.re := by
      have hquot : 0 < P.referenceLog l z.re / G.constant :=
        div_pos (lt_trans zero_lt_one href) G.constant_positive
      exact lt_of_lt_of_le hquot hbounds.1
    have hmem : (RateExpression.logarithm l, X) ∈ H.comparisons :=
      List.mem_ofFn.mpr ⟨l, rfl⟩
    set x : ℝ := P.referenceLog l z.re
    have hlogX : X ≤ x := by
      have hcmp := hready (RateExpression.logarithm l, X) hmem
      simpa [RateExpression.eval, x] using hcmp
    have hconst_le : G.constant ≤ A.commonBound := A.geometry_bound i
    have hpoly_le : G.polylogPower ≤ A.polylogBound := A.polylog_bound i
    have hbase : 1 ≤ 1 + Real.log x := by
      linarith [Real.log_pos href]
    have hpow_mono : (1 + Real.log x) ^ G.polylogPower ≤
        (1 + Real.log x) ^ A.polylogBound :=
      pow_le_pow_right₀ hbase hpoly_le
    have htail_nonneg : 0 ≤ x * (1 + Real.log x) ^ G.polylogPower :=
      mul_nonneg (le_of_lt (lt_trans zero_lt_one href)) (pow_nonneg (by linarith) _)
    have hupper : P.rate l z.re ≤
        A.commonBound * x * (1 + Real.log x) ^ A.polylogBound := by
      calc
        P.rate l z.re
            ≤ G.constant * x * (1 + Real.log x) ^ G.polylogPower := hbounds.2
        _ = G.constant * (x * (1 + Real.log x) ^ G.polylogPower) := by ring
        _ ≤ A.commonBound * (x * (1 + Real.log x) ^ G.polylogPower) :=
            mul_le_mul_of_nonneg_right hconst_le htail_nonneg
        _ = A.commonBound * x * (1 + Real.log x) ^ G.polylogPower := by ring
        _ = (A.commonBound * x) * (1 + Real.log x) ^ G.polylogPower := by ring
        _ ≤ (A.commonBound * x) * (1 + Real.log x) ^ A.polylogBound :=
            mul_le_mul_of_nonneg_left hpow_mono
              (mul_nonneg A.commonBound_positive.le (le_of_lt (lt_trans zero_lt_one href)))
        _ = A.commonBound * x * (1 + Real.log x) ^ A.polylogBound := by ring
    have hquot : Real.exp x / (A.commonBound * x * (1 + Real.log x) ^ A.polylogBound) ≤
        Real.exp x / P.rate l z.re :=
      div_le_div_of_nonneg_left (Real.exp_nonneg x) hrate_pos hupper
    have hlarge : L ≤
        Real.exp x / (A.commonBound * x * (1 + Real.log x) ^ A.polylogBound) :=
      hX x hlogX
    have hjoin : P.joinCost l z.re = Real.exp x / P.rate l z.re := by
      simp [FreePath.joinCost, FreePath.scale, x]
    exact (hlarge.trans hquot).trans_eq hjoin.symm

end Hilbert16.OwningSymbols
