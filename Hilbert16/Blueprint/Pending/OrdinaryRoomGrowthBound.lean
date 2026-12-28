import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Room growth of a family whose ordinary derivatives are bounded on the rooms -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem room_scale_re_lower_bound {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (p : ℕ)
    (hp : G.bufferPower ≤ p) (hz : z ∈ (G.room sign j).domain) :
    1 / ((2 : ℝ) ^ p * p.factorial) ≤ ((G.determination sign j).scale j z).re := by
  rcases hz with ⟨hstart, hrest⟩
  let L := P.referenceLog j z.re
  have hL : 1 < L := by
    exact G.reference_positive sign j j z.re hstart
  have hL_nonneg : 0 ≤ L := by linarith
  have hbase : 1 ≤ 2 * L := by linarith
  have hden : 0 < 1 + L := by linarith
  have hpow : (1 + L) ^ G.bufferPower ≤ (2 * L) ^ p := by
    calc
      (1 + L) ^ G.bufferPower ≤ (2 * L) ^ G.bufferPower := by
        gcongr <;> linarith
      _ ≤ (2 * L) ^ p := pow_le_pow_right₀ hbase hp
  have hprod : (1 / ((2 : ℝ) ^ p * p.factorial)) * (1 + L) ^ G.bufferPower ≤
      Real.exp L := by
    calc
      (1 / ((2 : ℝ) ^ p * p.factorial)) * (1 + L) ^ G.bufferPower ≤
          (1 / ((2 : ℝ) ^ p * p.factorial)) * (2 * L) ^ p :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = L ^ p / p.factorial := by
        have htwo : (2 : ℝ) ^ p ≠ 0 := by positivity
        have hfact : (p.factorial : ℝ) ≠ 0 := by positivity
        rw [mul_pow]
        field_simp [htwo, hfact]
      _ ≤ Real.exp L := Real.pow_div_factorial_le_exp L hL_nonneg p
  have hdiv : 1 / ((2 : ℝ) ^ p * p.factorial) ≤
      Real.exp L / (1 + L) ^ G.bufferPower :=
    (le_div_iff₀ (pow_pos hden _)).2 hprod
  have hbuf := G.retained_buffer sign j j z le_rfl ⟨hstart, hrest⟩
  simpa [L, FreePath.scale] using hdiv.trans hbuf

private theorem enteringExceptional_nonnegative (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · cases h : P.uncappedAnchor ⟨j.val - 1, by omega⟩ with
    | none => simp [FreePath.exceptional, h]
    | some x =>
      have hx := P.uncapped_positive ⟨j.val - 1, by omega⟩ x h
      simpa [FreePath.exceptional, h] using (Real.log_nonneg (by linarith))
  · exact le_rfl

/- Proof sketch. (1) The room's own scale has real part at least `c := 1 / (2 ^ p * p.factorial)` on
every room point of every member: for `z ∈ ((test i).geometry.room sign j).domain`, the room start
lies below `z.re` (the domain's first condition), so `L := (test i).path.referenceLog j z.re > 1`
(`AngularGeometry.reference_positive`), and `retained_buffer` with `i := j` gives
`exp L / (1 + L) ^ q ≤ (scale j z).re` with `q := (test i).geometry.bufferPower ≤ p` (`FreePath.scale`
is `Real.exp ∘ referenceLog`). For `L ≥ 1`: `(1 + L) ^ q ≤ (2 L) ^ p ≤ 2 ^ p * p.factorial * exp L`
(`1 + L ≤ 2 L`, `pow_le_pow_right₀` for `q ≤ p` since `2 L ≥ 1`, and `L ^ p / p! ≤ exp L`,
`Real.pow_div_factorial_le_exp`).
(2) `enteringExceptional ≥ 0` (`FreePath.exceptional` is `1` or `log (2 + x)` with `x > 0`,
`uncapped_positive`).
(3) Take `K := Real.log (max 1 D) / c ≥ 0`. Then `log (max 1 ‖deriv …‖) ≤ log (max 1 D)` (`Real.log_le_log`,
`max_le_max le_rfl (hD …)`) `= K * c ≤ K * ((scale j z).re + enteringExceptional j)`.
The threshold is not used beyond `hD`.
source: 04-calculus.tex:46–62; 02-flags.tex:602–630 (the retained buffer).
constants: c = 1 / (2 ^ p * p!), K = log (max 1 D) / c. -/
/-- A family of tests whose ordinary values have one bound `D` on their derivatives on the rooms
past the threshold, and whose buffer exponents are at most `p`, has the room growth of its
ordinary derivatives (`OrdinaryRoomGrowth`): the real part of the room's own scale is bounded
below on every room by a constant of `p` alone.
Source: 04-calculus.tex:46–62; 02-flags.tex:602–630. -/
theorem OrdinaryRoomGrowth.of_deriv_bound {R : PacketRequest m n k b} {ι : Type}
    (test : ι → PacketTest F n b R) (threshold : RateThreshold m) (p : ℕ)
    (hp : ∀ i, (test i).geometry.bufferPower ≤ p) (D : ℝ)
    (hD : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test i).geometry.room sign j).domain →
      (test i).workingAnchor - R.backstep ≤ z.re → threshold.Ready (test i).path z.re →
        ‖deriv (test i).ordinary.value z‖ ≤ D) :
    OrdinaryRoomGrowth test threshold := by
  let c : ℝ := 1 / ((2 : ℝ) ^ p * p.factorial)
  let K : ℝ := Real.log (max 1 D) / c
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hlog_nonneg : 0 ≤ Real.log (max 1 D) :=
    Real.log_nonneg (le_max_left 1 D)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg hlog_nonneg hc.le
  refine ⟨K, ?_⟩
  intro i sign j z hz hf hready
  have hderiv := hD i sign j z hz hf hready
  have hmax : max 1 ‖deriv (test i).ordinary.value z‖ ≤ max 1 D :=
    max_le_max le_rfl hderiv
  have hlog : Real.log (max 1 ‖deriv (test i).ordinary.value z‖) ≤
      Real.log (max 1 D) :=
    Real.log_le_log (by positivity) hmax
  have hscale := room_scale_re_lower_bound (test i).geometry p (hp i) hz
  have hexceptional := enteringExceptional_nonnegative (test i).path j
  have hsum : c ≤ (((test i).geometry.determination sign j).scale j z).re +
      (test i).path.enteringExceptional j := by
    dsimp [c] at hscale ⊢
    linarith
  have hmul : K * c ≤ K * ((((test i).geometry.determination sign j).scale j z).re +
      (test i).path.enteringExceptional j) :=
    mul_le_mul_of_nonneg_left hsum hK
  have hKc : K * c = Real.log (max 1 D) := by
    dsimp [K]
    exact div_mul_cancel₀ _ (ne_of_gt hc)
  calc
    Real.log (max 1 ‖deriv (test i).ordinary.value z‖) ≤ Real.log (max 1 D) := hlog
    _ = K * c := hKc.symm
    _ ≤ K * ((((test i).geometry.determination sign j).scale j z).re +
        (test i).path.enteringExceptional j) := hmul

end Hilbert16.Blueprint
