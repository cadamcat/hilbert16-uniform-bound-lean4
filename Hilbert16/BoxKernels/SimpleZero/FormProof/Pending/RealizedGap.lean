import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.OnBranch
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
/-!
# Branch readings: `realized_gap`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-- Realized states are within the tolerance of the selected root or
farther than `2ρ₂` from it. Source: 10-terminal.tex:196–218. -/
theorem realized_gap (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N)
    (hεR : ε ≤ N.factor.radius)
    (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁) {x : Space (a + 2)} (hx : x ∈ P.region)
    (hω : ‖N.factor.ordinary (fun i => x (Fin.castAdd 2 i)) - ω₀‖ < ρ₁) :
    |(P.coordinate x).2 - L.rRoot (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))| < ε ∨
      2 * ρ₂ < |(P.coordinate x).2 -
        L.rRoot (boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x))| := by
  obtain ⟨ζ, hζz, hζ0⟩ := realized_complex_root F hsimple hεR hx
  have hεpos : 0 < ε := (abs_nonneg _).trans_lt hζz
  have hερ : ε < ρ₂ := by nlinarith
  set q := boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) with hq
  have hbase : complexify q ∈ baseBoxC (complexify ω₀) ρ₁ :=
    complexify_mem_baseBoxC (by rw [hq, boxArg_ord]; exact hω)
      ((realized_prof_norm hx hεpos).trans (by linarith))
  by_cases hn : |ζ - ζ₀| < 4 * ρ₂
  · left
    have hnear : ‖(ζ : ℂ) - (ζ₀ : ℂ)‖ < 4 * ρ₂ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hn
    have heq := L.root_unique _ hbase ζ hnear hζ0
    have hr : L.rRoot q = ζ := by
      unfold rRoot; rw [← heq, Complex.ofReal_re]
    rw [hr]; exact hζz
  · right
    replace hn := not_lt.mp hn
    have hrn : |L.rRoot q - ζ₀| < ρ₂ := by
      have h := L.root_near _ hbase
      have e : L.rRoot q - ζ₀ = (L.root (complexify q) - (ζ₀ : ℂ)).re := by
        unfold rRoot; simp
      rw [e]
      exact (Complex.abs_re_le_norm _).trans_lt h
    have h1 : |ζ - ζ₀| ≤ |ζ - (P.coordinate x).2| + |(P.coordinate x).2 - L.rRoot q| +
        |L.rRoot q - ζ₀| := by
      have := abs_sub_le ζ (P.coordinate x).2 ζ₀
      have := abs_sub_le (P.coordinate x).2 (L.rRoot q) ζ₀
      linarith
    rw [abs_sub_comm] at hζz
    linarith

end ZeroLinearization

end Hilbert16.BoxKernels
