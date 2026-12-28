import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
/-!
# PolylogThreshold

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem exists_exp_half_le_scaled_exp_div_of_polylog (D a : ℝ) (N : ℕ)
    (hD : 0 < D) (ha : 0 < a) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f L : ℝ, T ≤ f → 0 < L →
      L ≤ D * f * (1 + Real.log f) ^ N → Real.exp (f / 2) ≤ a * (Real.exp f / L) := by
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (N + 1)
    (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left D).bound ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro f L hf hL hrate
  have hf1 : 1 ≤ f := (le_max_left _ _).trans hf
  have hf0 : 0 ≤ f := zero_le_one.trans hf1
  have hlog0 := Real.log_nonneg hf1
  have hlogle := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hf1)
  have hpow : (1 + Real.log f) ^ N ≤ f ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  have hb := hT f ((le_max_right _ _).trans hf)
  rw [Real.norm_of_nonneg (mul_nonneg hD.le (pow_nonneg hf0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  rw [show (1 / 2 : ℝ) * f = f / 2 by ring] at hb
  have hupper : L ≤ a * Real.exp (f / 2) := by
    calc
      L ≤ D * f * (1 + Real.log f) ^ N := hrate
      _ ≤ D * f * f ^ N := mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hf0)
      _ = D * f ^ (N + 1) := by rw [pow_succ]; ring
      _ ≤ a * Real.exp (f / 2) := hb
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hL).mpr
  calc
    Real.exp (f / 2) * L ≤ Real.exp (f / 2) * (a * Real.exp (f / 2)) :=
      mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le
    _ = a * (Real.exp (f / 2) * Real.exp (f / 2)) := by ring
    _ = a * Real.exp f := by rw [← Real.exp_add]; congr 2; ring

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
