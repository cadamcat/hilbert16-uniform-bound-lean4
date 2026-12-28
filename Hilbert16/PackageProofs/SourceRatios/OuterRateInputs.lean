import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
/-!
# Polynomial real rates and affine join bounds

Source: 03-separation.tex:617–630,640–700.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

/-- The rate of a reference logarithm is polynomial in it. -/
theorem rate_le_poly {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {C0 : ℝ} {Pp : ℕ}
    (hC : geometry.constant ≤ C0) (hpoly : geometry.polylogPower ≤ Pp)
    (t : Fin m) {u : ℝ} (hu : geometry.commonStart < u) :
    P.rate t u ≤ C0 * (1 + P.referenceLog t u) ^ (Pp + 1) := by
  have hstart : (geometry.room true t).start < u := by rw [geometry.common_start]; exact hu
  have hgC := geometry.constant_positive
  have hC0 : 0 < C0 := hgC.trans_le hC
  set f := P.referenceLog t u with hf
  have hf1 : 1 < f := geometry.reference_positive true t t u hstart
  have hlogf : Real.log f ≤ f := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hrate := (geometry.real_rate_bounds true t t u hstart).2
  have hlog0 := Real.log_nonneg hf1.le
  calc P.rate t u ≤ geometry.constant * f * (1 + Real.log f) ^ geometry.polylogPower := hrate
    _ ≤ C0 * (1 + f) * (1 + f) ^ Pp := by
        apply mul_le_mul (mul_le_mul hC (by linarith) (by linarith) hC0.le)
        · calc (1 + Real.log f) ^ geometry.polylogPower ≤ (1 + f) ^ geometry.polylogPower :=
                pow_le_pow_left₀ (by linarith) (by linarith) _
            _ ≤ (1 + f) ^ Pp := pow_le_pow_right₀ (by linarith) hpoly
        · positivity
        · positivity
    _ = C0 * (1 + f) ^ (Pp + 1) := by rw [pow_succ]; ring

/-- A large reference logarithm makes its join cost dominate any affine
function of it. -/
theorem exists_joinCost_ge_affine {m k : ℕ} {F : FlagSignature m k} (C0 : ℝ) (Pp : ℕ)
    (hC0 : 0 < C0) {jp : ℝ} (hjp : 0 < jp) (Dl L : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {P : FreePath F} (geometry : AngularGeometry P),
      geometry.constant ≤ C0 → geometry.polylogPower ≤ Pp → ∀ (t : Fin m) (u : ℝ),
      geometry.commonStart < u → T ≤ P.referenceLog t u →
      Dl * P.referenceLog t u + L ≤ jp * P.joinCost t u := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine jp C0 Dl L (Pp + 1) hjp hC0
  refine ⟨T, hT1, ?_⟩
  intro P geometry hC hpoly t u hu hfT
  have hstart : (geometry.room true t).start < u := by rw [geometry.common_start]; exact hu
  have hΛ := geometry.rates_positive true t u hstart
  have hrate := rate_le_poly geometry hC hpoly t hu
  have hf := hT _ hfT
  have hpos : 0 < 1 + P.referenceLog t u := by linarith
  calc Dl * P.referenceLog t u + L ≤
      jp * Real.exp (P.referenceLog t u) / (C0 * (1 + P.referenceLog t u) ^ (Pp + 1)) := hf
    _ ≤ jp * Real.exp (P.referenceLog t u) / P.rate t u :=
        div_le_div_of_nonneg_left (by positivity) hΛ hrate
    _ = jp * P.joinCost t u := by
        simp only [FreePath.joinCost, FreePath.scale]; ring

end Hilbert16.PackageProofs.SourceRatios
