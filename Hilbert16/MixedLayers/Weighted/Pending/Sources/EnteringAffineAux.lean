import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.EnteringExceptionalLog
import Hilbert16.OneRateLayers.Pending.EnteringGuardBand
/-! # Scalar estimates for entering-exceptional allowances -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped BigOperators

/-- For `t ≥ 0`, the power `(1 + t) ^ N` is at most `(2 N + 2) ^ N` times `exp (t / 2)`. -/
theorem one_add_pow_le_exp_half_mul (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ N ≤ (2 * (N : ℝ) + 2) ^ N * Real.exp (t / 2) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM : (0 : ℝ) < 2 * (N : ℝ) + 2 := by linarith
  have hdiv : (2 * (N : ℝ) + 2) * (t / (2 * (N : ℝ) + 2)) = t := by
    field_simp
  have h1 : 1 + t ≤ (2 * (N : ℝ) + 2) * (1 + t / (2 * (N : ℝ) + 2)) := by
    rw [mul_add, mul_one, hdiv]
    linarith
  have h2 : 1 + t / (2 * (N : ℝ) + 2) ≤ Real.exp (t / (2 * (N : ℝ) + 2)) := by
    linarith [Real.add_one_le_exp (t / (2 * (N : ℝ) + 2))]
  have h3 : (1 + t / (2 * (N : ℝ) + 2)) ^ N ≤ Real.exp (t / (2 * (N : ℝ) + 2)) ^ N :=
    pow_le_pow_left₀ (by positivity) h2 N
  have h4 : Real.exp (t / (2 * (N : ℝ) + 2)) ^ N = Real.exp (N * (t / (2 * (N : ℝ) + 2))) :=
    (Real.exp_nat_mul _ N).symm
  have h5 : (N : ℝ) * (t / (2 * (N : ℝ) + 2)) ≤ t / 2 := by
    have hNM : (N : ℝ) / (2 * (N : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hM]
      linarith
    have e1 : (N : ℝ) * (t / (2 * (N : ℝ) + 2)) = (N / (2 * (N : ℝ) + 2)) * t := by ring
    have e2 : t / 2 = (1 / 2) * t := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hNM ht
  calc (1 + t) ^ N ≤ ((2 * (N : ℝ) + 2) * (1 + t / (2 * (N : ℝ) + 2))) ^ N :=
        pow_le_pow_left₀ (by linarith) h1 N
    _ = (2 * (N : ℝ) + 2) ^ N * (1 + t / (2 * (N : ℝ) + 2)) ^ N := mul_pow _ _ _
    _ ≤ (2 * (N : ℝ) + 2) ^ N * Real.exp (t / (2 * (N : ℝ) + 2)) ^ N :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 * (N : ℝ) + 2) ^ N * Real.exp (N * (t / (2 * (N : ℝ) + 2))) := by rw [h4]
    _ ≤ (2 * (N : ℝ) + 2) ^ N * Real.exp (t / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) (by positivity)

/-- A scale `exp f` that a polynomial buffer `(1 + f) ^ B` keeps below `X` is at most
`K₀ ^ 2 (1 + X) ^ 2`, where `K₀` bounds `(1 + t) ^ N` by `K₀ exp (t / 2)`. -/
theorem exp_le_sq_mul_of_buffer (N B : ℕ) (K₀ : ℝ) (hK₀ : 0 ≤ K₀)
    (hpoly : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ N ≤ K₀ * Real.exp (t / 2))
    (f X : ℝ) (hf : 0 ≤ f) (hB : B ≤ N) (hX : 0 ≤ X)
    (hbuf : Real.exp f / (1 + f) ^ B ≤ X) :
    Real.exp f ≤ K₀ ^ 2 * (1 + X) ^ 2 := by
  have hpowpos : 0 < (1 + f) ^ B := pow_pos (by linarith) B
  have hg : Real.exp f ≤ X * (1 + f) ^ B := (div_le_iff₀ hpowpos).1 hbuf
  have hBN : (1 + f) ^ B ≤ (1 + f) ^ N := pow_le_pow_right₀ (by linarith) hB
  have hE : 0 < Real.exp (f / 2) := Real.exp_pos _
  have hsplit : Real.exp f = Real.exp (f / 2) * Real.exp (f / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp f ≤ X * (K₀ * Real.exp (f / 2)) :=
    calc Real.exp f ≤ X * (1 + f) ^ B := hg
      _ ≤ X * (1 + f) ^ N := mul_le_mul_of_nonneg_left hBN hX
      _ ≤ X * (K₀ * Real.exp (f / 2)) := mul_le_mul_of_nonneg_left (hpoly f hf) hX
  have h2 : Real.exp (f / 2) ≤ K₀ * X := by
    have h1' : Real.exp (f / 2) * Real.exp (f / 2) ≤ (K₀ * X) * Real.exp (f / 2) :=
      calc Real.exp (f / 2) * Real.exp (f / 2) = Real.exp f := hsplit.symm
        _ ≤ X * (K₀ * Real.exp (f / 2)) := h1
        _ = (K₀ * X) * Real.exp (f / 2) := by ring
    exact le_of_mul_le_mul_right h1' hE
  have h3 : Real.exp f ≤ (K₀ * X) * (K₀ * X) := by
    rw [hsplit]
    exact mul_le_mul h2 h2 hE.le (mul_nonneg hK₀ hX)
  have hX1 : X ≤ 1 + X := by linarith
  calc Real.exp f ≤ (K₀ * X) * (K₀ * X) := h3
    _ = K₀ ^ 2 * X ^ 2 := by ring
    _ ≤ K₀ ^ 2 * (1 + X) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hX1 2) (sq_nonneg K₀)

/-- Along a free path, a later node has a reference logarithm bounded by a fixed power of an earlier
one, as the rates are ordered and comparable to the logarithm powers. -/
theorem rate_chain_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ} (hstart : (G.room sign j).start < u)
    {r a : Fin m} (hra : r < a) (Mx : ℝ) (hMx : G.constant ≤ Mx) (Mp : ℕ)
    (hMp : G.polylogPower ≤ Mp) (hr1 : 1 < P.referenceLog r u) :
    P.referenceLog a u ≤ Mx ^ 2 * P.referenceLog r u ^ (Mp + 1) := by
  have hc := G.constant_positive
  have hlow := (G.real_rate_bounds sign j a u hstart).1
  have hup := (G.real_rate_bounds sign j r u hstart).2
  have hord := G.real_rate_order sign j r a u hstart hra
  have h1 : P.referenceLog a u / G.constant <
      G.constant * P.referenceLog r u * (1 + Real.log (P.referenceLog r u)) ^ G.polylogPower :=
    lt_of_le_of_lt hlow (lt_of_lt_of_le hord hup)
  have h2 := (div_lt_iff₀ hc).mp h1
  have hfr0 : 0 ≤ P.referenceLog r u := by linarith
  have hL : 0 ≤ Real.log (P.referenceLog r u) := Real.log_nonneg hr1.le
  have hg0 : 0 ≤ 1 + Real.log (P.referenceLog r u) := by linarith
  have hgf : 1 + Real.log (P.referenceLog r u) ≤ P.referenceLog r u := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < P.referenceLog r u)
    linarith
  have hgp : (1 + Real.log (P.referenceLog r u)) ^ G.polylogPower ≤
      P.referenceLog r u ^ G.polylogPower := pow_le_pow_left₀ hg0 hgf _
  have hfp : P.referenceLog r u ^ G.polylogPower ≤ P.referenceLog r u ^ Mp :=
    pow_le_pow_right₀ hr1.le hMp
  have hcc : G.constant * G.constant ≤ Mx ^ 2 := by
    rw [sq]; exact mul_le_mul hMx hMx hc.le (le_trans hc.le hMx)
  calc P.referenceLog a u ≤ G.constant * P.referenceLog r u *
        (1 + Real.log (P.referenceLog r u)) ^ G.polylogPower * G.constant := h2.le
    _ = (G.constant * G.constant) *
        (P.referenceLog r u * (1 + Real.log (P.referenceLog r u)) ^ G.polylogPower) := by ring
    _ ≤ Mx ^ 2 * (P.referenceLog r u * P.referenceLog r u ^ Mp) :=
        mul_le_mul hcc (mul_le_mul_of_nonneg_left (le_trans hgp hfp) hfr0) (by positivity)
          (sq_nonneg _)
    _ = Mx ^ 2 * P.referenceLog r u ^ (Mp + 1) := by ring

/-- A scalar bound on the current complex scales controls every later real reference scale. -/
theorem current_scale_sq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    (i : ι) (sign : Bool) (j₀ : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j₀).domain)
    (X : ℝ) (hX : 0 ≤ X)
    (hhyp : ∀ l : Fin m, j₀ ≤ l →
      |(((T.test i).geometry.determination sign j₀).scale l z).re| +
        logPlusNorm (((T.test i).geometry.determination sign j₀).scale l z) ≤ X)
    (l : Fin m) (hl : j₀ ≤ l) :
    (T.test i).path.scale l z.re ≤
      ((2 * (T.bufferBound : ℝ) + 2) ^ T.bufferBound) ^ 2 * (1 + X) ^ 2 := by
  have hstart : ((T.test i).geometry.room sign j₀).start < z.re := hz.1
  have hf : 1 < (T.test i).path.referenceLog l z.re :=
    (T.test i).geometry.reference_positive sign j₀ l z.re hstart
  have hbuf := (T.test i).geometry.retained_buffer sign j₀ l z hl hz
  have hlog : 0 ≤
      logPlusNorm (((T.test i).geometry.determination sign j₀).scale l z) := by
    unfold logPlusNorm
    exact Real.log_nonneg (le_max_left _ _)
  have hZX : |(((T.test i).geometry.determination sign j₀).scale l z).re| ≤ X := by
    linarith [hhyp l hl, hlog]
  exact exp_le_sq_mul_of_buffer T.bufferBound (T.test i).geometry.bufferPower
    ((2 * (T.bufferBound : ℝ) + 2) ^ T.bufferBound) (by positivity)
    (fun t ht => one_add_pow_le_exp_half_mul T.bufferBound t ht)
    ((T.test i).path.referenceLog l z.re) X
    (by linarith) (T.buffer_bound i) hX
    (le_trans hbuf (le_trans (le_abs_self _) hZX))


end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
