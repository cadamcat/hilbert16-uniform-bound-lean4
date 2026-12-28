import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.InwardRooms
/-!
Polynomial real-rate control preserves quantitative widths when an
arbitrary retained side moves inward. One enlarged buffer power and
one common constant pay both the original widths and a quarter of the
good-to-side gap. Source: §3, lines 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {p : Fin m}

/-- The original polylogarithmic rate bound implies a polynomial bound
in its own reference logarithm, at every retained index. -/
theorem rate_le_reference_power (geometry : AngularGeometry P) (i : Fin m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    P.rate i u ≤ geometry.constant *
      (1 + P.referenceLog i u) ^ (geometry.polylogPower + 1) := by
  have hroom : (geometry.room true i).start < u := by rwa [geometry.common_start]
  have href := geometry.reference_positive true i i u hroom
  have hlog : 0 ≤ 1 + Real.log (P.referenceLog i u) := by
    linarith only [Real.log_nonneg href.le]
  have hlogBound : 1 + Real.log (P.referenceLog i u) ≤ 1 + P.referenceLog i u :=
    add_le_add le_rfl (Real.log_le_self (zero_lt_one.trans href).le)
  have hpow := pow_le_pow_left₀ hlog hlogBound geometry.polylogPower
  calc
    _ ≤ geometry.constant * P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ geometry.polylogPower :=
      (geometry.real_rate_bounds true i i u hroom).2
    _ ≤ geometry.constant * (1 + P.referenceLog i u) *
        (1 + P.referenceLog i u) ^ geometry.polylogPower :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) geometry.constant_positive.le)
        hpow (pow_nonneg hlog _)
        (mul_nonneg geometry.constant_positive.le (by linarith only [href]))
    _ = _ := by rw [pow_succ]; ring

variable {sign : Bool} {B : BandRoom sign} {start : ℝ} {side : ℝ → ℝ}
  {hstart : B.start ≤ start} {hcontinuous : Continuous side}
  {hside : ∀ u, start < u → side u ∈ Ioo (B.good u) (B.side u)}

/-- A polynomial bound for the actual rate pays the narrowed side width
without any equality between the rate and the reference logarithm. -/
theorem inwardRoom_side_lower_of_rate_le_power
    {u epsilon rate reference C D C' : ℝ} {a b b' : ℕ}
    (hrate : 0 < rate) (hreference : 0 ≤ reference)
    (hC : 0 < C) (hD : 0 < D) (hC' : C ≤ C')
    (hD' : 4 * D * C ≤ C' * epsilon) (ha : a ≤ b') (hb : b ≤ b')
    (hrateBound : rate ≤ C * (1 + reference) ^ a)
    (hold : 1 / (C * rate * (1 + reference) ^ b) ≤ B.sideWidth u)
    (hgap : epsilon / (D * rate ^ 2) ≤ side u - B.good u) :
    1 / (C' * rate * (1 + reference) ^ b') ≤
      (inwardRoom B start side hstart hcontinuous hside).sideWidth u := by
  have hCpos := hC.trans_le hC'
  have hbase : 1 ≤ 1 + reference := by linarith only [hreference]
  have hpower : 0 ≤ (1 + reference) ^ b' := pow_nonneg (by linarith) _
  have hstep := pow_le_pow_right₀ hbase hb
  have hratePower : rate ≤ C * (1 + reference) ^ b' :=
    hrateBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase ha) hC.le)
  have hscaled : 4 * D * rate ≤ (C' * epsilon) * (1 + reference) ^ b' := by
    calc
      _ ≤ (4 * D * C) * (1 + reference) ^ b' := by
        nlinarith only [mul_le_mul_of_nonneg_left hratePower (show 0 ≤ 4 * D by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hD' hpower
  have hden : 4 * (D * rate ^ 2) ≤
      epsilon * (C' * rate * (1 + reference) ^ b') := by
    nlinarith only [mul_le_mul_of_nonneg_right hscaled hrate.le]
  have hdenpos : 0 < C' * rate * (1 + reference) ^ b' := by positivity
  change _ ≤ min _ _
  refine le_min ((div_le_div_of_nonneg_left (by norm_num)
    (by positivity : 0 < C * rate * (1 + reference) ^ b) ?_).trans hold) ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_right hC' hrate.le) hstep
      (by positivity) (by positivity)
  · have hquot : 1 / (C' * rate * (1 + reference) ^ b') ≤
        epsilon / (4 * (D * rate ^ 2)) := by
      rw [div_le_div_iff₀ hdenpos (by positivity)]
      simpa only [one_mul] using hden
    calc
      _ ≤ _ := hquot
      _ = (epsilon / (D * rate ^ 2)) / 4 := by ring
      _ ≤ (side u - B.good u) / 4 := by linarith only [hgap]

/-- At any retained index, one quantitative good-to-side gap gives both
width bounds on the whole later ray, with the same constant for both
signs. The original extra room is retained. -/
theorem exists_inwardRoom_width_bounds (geometry : AngularGeometry P)
    (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hside : ∀ sign u, start < u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (D : ℝ) (hD : 0 < D)
    (hgap : ∀ sign u, start < u →
      geometry.epsilon p / (D * (P.rate p u) ^ 2) ≤
        side sign u - (geometry.room sign p).good u) :
    let rooms := fun sign => inwardRoom (geometry.room sign p) start (side sign)
      (by rw [geometry.common_start]; exact hstart) (hcontinuous sign) (hside sign)
    ∃ C' : ℝ, 0 < C' ∧ geometry.constant ≤ C' ∧ ∀ sign u, start < u →
      geometry.epsilon p / (C' * (P.rate p u) ^ 2) ≤ (rooms sign).collarWidth u ∧
      1 / (C' * P.rate p u * (1 + P.referenceLog p u) ^
        max geometry.bufferPower (geometry.polylogPower + 1)) ≤ (rooms sign).sideWidth u := by
  let C' := max geometry.constant
    (max (4 * D) (4 * D * geometry.constant / geometry.epsilon p))
  have hC : geometry.constant ≤ C' := le_max_left _ _
  have hCpos := geometry.constant_positive.trans_le hC
  have hDC : 4 * D ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hDCepsilon : 4 * D * geometry.constant ≤ C' * geometry.epsilon p := by
    apply (div_le_iff₀ (geometry.epsilon_positive p)).mp
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C', hCpos, hC, ?_⟩
  intro sign u hu
  have hcommon := hstart.trans_lt hu
  have hroom : (geometry.room sign p).start < u := by rwa [geometry.common_start]
  have hroomStart : (geometry.room sign p).start ≤ start := by
    rwa [geometry.common_start]
  have hrate := geometry.rates_positive sign p u hroom
  refine ⟨inwardRoom_collar_lower (hstart := hroomStart) (hcontinuous := hcontinuous sign)
    (hside := hside sign) (geometry.epsilon_positive p).le hrate geometry.constant_positive hD
    hC hDC (geometry.collar_width_lower sign p u hroom) (hgap sign u hu), ?_⟩
  exact inwardRoom_side_lower_of_rate_le_power
    (hstart := hroomStart) (hcontinuous := hcontinuous sign) (hside := hside sign)
    hrate (by linarith only [geometry.reference_positive sign p p u hroom])
    geometry.constant_positive hD hC hDCepsilon (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    (rate_le_reference_power geometry p hcommon) (geometry.side_width_lower sign p u hroom)
    (hgap sign u hu)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.rate_le_reference_power
#print axioms Hilbert16.Separation.inwardRoom_side_lower_of_rate_le_power
#print axioms Hilbert16.Separation.exists_inwardRoom_width_bounds
