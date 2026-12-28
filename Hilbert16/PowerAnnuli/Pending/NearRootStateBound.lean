import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The diagonal state of the near-root band is near one

Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. With `k, T, U > 0` as in `nearRoot_profile_bound`, the state
`z = U / (k T)` is `(swapRatio N x)⁻¹` (`abs_of_pos`), so `|log z| < ρ₀`
(`Real.log_inv`, `abs_neg`). Then `z ∈ (exp (-ρ₀), exp ρ₀)`; use
`Real.add_one_le_exp` for `1 - ρ₀ ≤ exp (-ρ₀)`, and for `ρ₀ ≤ 1` the bound
`exp ρ₀ ≤ 1 + 2 ρ₀` (convexity: `exp t ≤ 1 + (e - 1) t` on `[0, 1]`, e.g. via
`Real.exp_bound'` or `convexOn_exp`, with `Real.exp_one_lt_d9`). -/
theorem nearRoot_state_bound (N : AnnulusData P ε) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≤ 1) :
    ∀ x ∈ P.region ∩ nearRootSet N ρ₀,
      |(P.coordinate x).2 / (N.amplitude (fun i => x (Fin.castAdd 2 i)) * (P.coordinate x).1) - 1|
        ≤ 2 * ρ₀ := by
  intro x hx
  rcases hx with ⟨hxP, hxN⟩
  change 0 < N.amplitude (fun i => x (Fin.castAdd 2 i)) ∧
    |Real.log (swapRatio N x)| < ρ₀ at hxN
  rcases hxN with ⟨hk, hlog⟩
  let k := N.amplitude (fun i => x (Fin.castAdd 2 i))
  let T := (P.coordinate x).1
  let U := (P.coordinate x).2
  let z := U / (k * T)
  have hkpos : 0 < k := hk
  have hTpos : 0 < T := P.positive_clock x hxP
  have hUpos : 0 < U := N.positive_state x hxP
  have hratio : swapRatio N x = k * T / U := by
    simp [swapRatio, k, T, U, abs_of_pos hkpos]
  have hzpos : 0 < z := by
    dsimp [z]
    positivity
  have hinv : z = (swapRatio N x)⁻¹ := by
    dsimp [z]
    rw [hratio]
    field_simp
  have hlogz : |Real.log z| < ρ₀ := by
    rw [hinv, Real.log_inv]
    simpa [abs_neg] using hlog
  have hρpos : 0 < ρ₀ := (abs_nonneg (Real.log z)).trans_lt hlogz
  have hexpLo : Real.exp (-ρ₀) < z := by
    calc
      Real.exp (-ρ₀) < Real.exp (Real.log z) :=
        Real.exp_lt_exp.mpr (abs_lt.mp hlogz).1
      _ = z := Real.exp_log hzpos
  have hexpHi : z < Real.exp ρ₀ := by
    calc
      z = Real.exp (Real.log z) := (Real.exp_log hzpos).symm
      _ < Real.exp ρ₀ := Real.exp_lt_exp.mpr (abs_lt.mp hlogz).2
  have hlow : 1 - ρ₀ ≤ z :=
    (Real.one_sub_le_exp_neg ρ₀).trans hexpLo.le
  have hρabs : |ρ₀| ≤ 1 := by
    rw [abs_of_nonneg hρpos.le]
    exact hρ₀
  have hexpSub : Real.exp ρ₀ - 1 ≤ 2 * ρ₀ := by
    calc
      Real.exp ρ₀ - 1 ≤ |Real.exp ρ₀ - 1| := le_abs_self _
      _ ≤ 2 * |ρ₀| := Real.abs_exp_sub_one_le hρabs
      _ = 2 * ρ₀ := by rw [abs_of_nonneg hρpos.le]
  have hhigh : z ≤ 1 + 2 * ρ₀ := hexpHi.le.trans (by linarith)
  change |z - 1| ≤ 2 * ρ₀
  rw [abs_le]
  constructor <;> nlinarith

end Hilbert16.PowerAnnuli
