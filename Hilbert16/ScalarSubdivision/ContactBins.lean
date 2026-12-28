import Mathlib.Topology.Order.Compact
import Hilbert16.ScalarSubdivision.PreparedClock
/-! # Finite relative clock bins and exact contact-power identities -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

/-- A compact positive clock-ratio interval is covered by finitely many
bins with positive baselines and any prescribed relative width.
Source: 09-subdivision.tex:107–146. -/
theorem exists_contact_baselines {lo hi η : ℝ} (hlo : 0 < lo) (hη : 0 < η) :
    ∃ q : ℕ, ∃ b : Fin q → ℝ, (∀ i, 0 < b i) ∧
      ∀ r ∈ Icc lo hi, ∃ i, b i < r ∧ r < (1 + η) * b i := by
  classical
  let b (x : Icc lo hi) : ℝ := x.val / (1 + η / 2)
  have hden : 0 < 1 + η / 2 := by linarith
  have hb (x : Icc lo hi) : 0 < b x :=
    div_pos (hlo.trans_le x.property.1) hden
  have hid (x : Icc lo hi) : (1 + η / 2) * b x = x.val := by
    dsimp [b]
    field_simp
  have hcover : Icc lo hi ⊆ ⋃ x : Icc lo hi, Ioo (b x) ((1 + η) * b x) := by
    intro r hr
    apply mem_iUnion.mpr
    refine ⟨⟨r, hr⟩, ?_⟩
    have hp := mul_pos hη (hb ⟨r, hr⟩)
    have heq := hid ⟨r, hr⟩
    constructor <;> nlinarith
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Icc lo hi => Ioo (b x) ((1 + η) * b x)) (fun _ => isOpen_Ioo) hcover
  let I := {x : Icc lo hi // x ∈ s}
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => b (e.symm i).val, fun i => hb _, ?_⟩
  intro r hr
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hr)
  obtain ⟨hxs, hbin⟩ := mem_iUnion.mp hx
  refine ⟨e ⟨x, hxs⟩, ?_⟩
  have heq := e.symm_apply_apply (⟨x, hxs⟩ : I)
  dsimp only
  rw [heq]
  exact hbin

theorem contact_bin_shift {b t τ η : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hbin : b < τ / t ∧ τ / t < (1 + η) * b) :
    0 < τ - b * t ∧ (τ - b * t) / (b * t) < η := by
  have hleft := (lt_div_iff₀ ht).mp hbin.1
  have hright := (div_lt_iff₀ ht).mp hbin.2
  refine ⟨by linarith, (div_lt_iff₀ (mul_pos hb ht)).mpr ?_⟩
  nlinarith

/-- The new positive clock divided by its baseline is the sole contact
argument; the old clock is recovered exactly. -/
theorem contact_clock_factorization {t θ : ℝ} (ht : 0 < t) :
    t + θ = t * (1 + θ / t) := by
  field_simp

/-- The Euler multiplier gives leading contact exponent one for every
real power, hence for every prepared rational power.
Source: 09-subdivision.tex:130–137. -/
theorem contact_power_identity {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ)
    (A r : ℝ) :
    θ / (t + θ) * (A * Real.rpow (t + θ) r) =
      A * Real.rpow t (r - 1) * θ * Real.rpow (1 + θ / t) (r - 1) := by
  have hsum : 0 < t + θ := add_pos ht hθ
  have hratio : 0 < 1 + θ / t := by positivity
  calc
    θ / (t + θ) * (A * Real.rpow (t + θ) r) =
        A * θ * Real.rpow (t + θ) (r - 1) := by
      simp only [Real.rpow_eq_pow]
      rw [Real.rpow_sub hsum, Real.rpow_one]
      ring
    _ = A * Real.rpow t (r - 1) * θ * Real.rpow (1 + θ / t) (r - 1) := by
      simp only [Real.rpow_eq_pow]
      rw [contact_clock_factorization ht, Real.mul_rpow (le_of_lt ht) (le_of_lt hratio)]
      ring

#print axioms exists_contact_baselines
#print axioms contact_bin_shift
#print axioms contact_power_identity

end Hilbert16.ScalarSubdivision
