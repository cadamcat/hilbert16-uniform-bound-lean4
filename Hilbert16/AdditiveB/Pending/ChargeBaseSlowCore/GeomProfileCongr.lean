import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralLogCongr
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # The slow profiles seen by two inner moduli of a lateral geometry -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- `AdditiveA.lateralProfiles_congr` for an arbitrary lateral geometry (its proof uses the linearization only through its
geometry): points of two inner moduli with matching amplitudes see the same slow profiles on the smaller domain.
Proof sketch: as in the proof of `AdditiveA.lateralProfiles_congr` (AdditiveA/Pending/ChargeBaseSlowCore/LateralProfileCongr.lean) with
`L.geometry` replaced by `G` (`AdditiveA.lateral_logarithm_congr`, `AdditiveA.lateral_logarithm_eq_log` are stated for a geometry).
Source: `06-additive.tex:193–228`. -/
theorem geometryProfiles_congr (G : AdditiveLateralGeometry) (Sl : SlowProfileList) {p : ℕ} (upper : Bool)
    {q₁ q₂ R₀ : ℝ} (h₁ : G.threshold < q₁) (h₁R : 4 * q₁ < R₀) (h₂ : G.threshold < q₂)
    (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂) {z₁ z₂ : ℂ} {a₁ a₂ : ComplexSpace (Sl.count + 1 + p)}
    (hz₁ : z₁ ∈ G.innerRoom upper q₁ R₀) (hz₂ : z₂ ∈ G.innerRoom upper q₂ R₀)
    (hre₁ : 0 < z₁.re) (hre₂ : 0 < z₂.re)
    (hpos : ∀ i : Fin (Sl.count + 1), 0 < additiveSlowWeight Sl i →
      a₁ (Fin.castAdd p i) = a₂ (Fin.castAdd p i))
    (hneg : ∀ i : Fin (Sl.count + 1), ¬ 0 < additiveSlowWeight Sl i →
      a₁ (Fin.castAdd p i) * Complex.exp (-(additiveSlowWeight Sl i : ℂ) * Complex.log z₁) =
        a₂ (Fin.castAdd p i) * Complex.exp (-(additiveSlowWeight Sl i : ℂ) * Complex.log z₂)) :
    ∀ ζ ∈ G.domain upper q₂ R₀,
      lateralSlowProfiles G Sl upper q₁ R₀ (z₁, ζ, a₁) = lateralSlowProfiles G Sl upper q₂ R₀ (z₂, ζ, a₂) := by
  intro ζ hζ
  have hlog₁ : G.logarithm upper q₁ R₀ z₁ = Complex.log z₁ :=
    AdditiveA.lateral_logarithm_eq_log G upper h₁ h₁R hz₁.1 (Or.inl hre₁)
  have hlog₂ : G.logarithm upper q₂ R₀ z₂ = Complex.log z₂ :=
    AdditiveA.lateral_logarithm_eq_log G upper h₂ h₂R hz₂.1 (Or.inl hre₂)
  have hcongr : G.logarithm upper q₁ R₀ ζ = G.logarithm upper q₂ R₀ ζ :=
    AdditiveA.lateral_logarithm_congr G upper h₁ h₁R h₂ h₂R hq ζ hζ
  funext i
  dsimp only [lateralSlowProfiles]
  by_cases hw : 0 < additiveSlowWeight Sl i
  · rw [if_pos hw, if_pos hw, hcongr, hpos i hw]
  · rw [if_neg hw, if_neg hw, hcongr, hlog₁, hlog₂]
    have hn := hneg i hw
    set w : ℂ := ((additiveSlowWeight Sl i : ℚ) : ℂ) with hwdef
    set E : ℂ := G.logarithm upper q₂ R₀ ζ with hEdef
    have e1 : Complex.exp (w * (E - Complex.log z₁)) =
        Complex.exp (-w * Complex.log z₁) * Complex.exp (w * E) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have e2 : Complex.exp (w * (E - Complex.log z₂)) =
        Complex.exp (-w * Complex.log z₂) * Complex.exp (w * E) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [e1, e2]
    linear_combination (Complex.exp (w * E)) * hn

end Hilbert16.AdditiveB
