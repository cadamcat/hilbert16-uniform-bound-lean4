import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The flag presentation of a comparable mixed passage at one main charge

Write the first clock along the flag substitution as `L = A_L Z_i (1 + Θ)` with
`i` its leading node, `h₀ = 1/(A_L Z_i)`, and `Θ` the linear form in the clock
ratios `Z_l / Z_i` and `h₀`. At one main charge `ν` the cluster terms of the tree
expansion are `e^{-νL} L^{|J|-1} K_ν(1/L, H)`; with the strict-small arguments
`Q_p = Z_i^p e^{-νL}` (`p ≤ P`), `h₀` and the ratios, they are a flag
presentation: `L^p e^{-νL} = (A_L (1+Θ))^p Q_p` and `1/L = h₀ (1+Θ)⁻¹`. The value
is linear in the `Q`'s, so at the leading band only one of them is extracted.

Source: `08-mixed.tex:100–208,438–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}

/-- The first clock of a mixed flag map is a primary combination. -/
theorem mixed_first_clock_primary (A : PrimitiveFlagMap (.mixed S C) D) :
    ∃ r, A.clockExpression 0 = .primary r := by
  have hprimary : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  cases hclock : A.clockExpression 0 with
  | primary r => exact ⟨r, rfl⟩
  | ordinary value =>
      simp only [hclock, ClockExpression.IsPrimary] at hprimary

/-- The primary combination of the first clock. -/
def mixedPrimary (A : PrimitiveFlagMap (.mixed S C) D) : PrimaryCombination D :=
  A.primary (mixed_first_clock_primary A).choose

/-- The leading node `i` of the first clock. -/
def mixedLeadNode (A : PrimitiveFlagMap (.mixed S C) D) : Fin m :=
  (mixedPrimary A).positive_leading.choose

/-- The leading coefficient `A_L` of the first clock. -/
def mixedLeadCoeff (A : PrimitiveFlagMap (.mixed S C) D) : ℝ :=
  (mixedPrimary A).coefficient (mixedLeadNode A)

theorem mixedLeadCoeff_pos (A : PrimitiveFlagMap (.mixed S C) D) : 0 < mixedLeadCoeff A :=
  (mixedPrimary A).positive_leading.choose_spec.1

/-- The coefficient of the ratio `Z_l / Z_i` in `Θ`. -/
def mixedRatioCoeff (A : PrimitiveFlagMap (.mixed S C) D) (l : Fin m) : ℝ :=
  if l = mixedLeadNode A then 0 else (mixedPrimary A).coefficient l / mixedLeadCoeff A

/-- The ratio `Z_l / Z_i` is a used small argument. -/
def MixedRatioUsed (A : PrimitiveFlagMap (.mixed S C) D) (l : Fin m) : Prop :=
  l ≠ mixedLeadNode A ∧ (mixedPrimary A).coefficient l ≠ 0

/-- Shift exponents of the small arguments of the charge-`ν` presentation with `P + 1`
clock-weighted exponentials: `Q_p` (index `p ≤ P`) has `ν c - p F_i`, `h₀` (index
`P + 1`) has `F_i`, the ratio of node `l` (index `P + 2 + l`) has `F_i - F_l`; an unused
ratio slot repeats the exponent of `Q_0`. At charge zero the slots `p ≤ P` are dummies
with the exponent of `h₀` (their factors vanish), and so is an unused ratio slot. -/
def mixedExponent (A : PrimitiveFlagMap (.mixed S C) D) (ν : ℝ) (P : ℕ) (t : Fin (P + m + 2)) : Space m := by
  classical
  exact if t.val ≤ P then
      (if ν = 0 then F.coefficient (mixedLeadNode A)
      else ν • (mixedPrimary A).coefficient - (t.val : ℝ) • F.coefficient (mixedLeadNode A))
    else if t.val = P + 1 then F.coefficient (mixedLeadNode A)
    else if h : P + 2 ≤ t.val then
      (if MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩ then
        F.coefficient (mixedLeadNode A) - F.coefficient ⟨t.val - (P + 2), by omega⟩
      else if ν = 0 then F.coefficient (mixedLeadNode A) else ν • (mixedPrimary A).coefficient)
    else if ν = 0 then F.coefficient (mixedLeadNode A) else ν • (mixedPrimary A).coefficient

variable {E : FlagChartExtension D}

/-- Holomorphic ordinary factors: `e^{p B_i - ν o_L}` for `Q_p` (zero at charge zero),
`e^{-B_i} / A_L` for `h₀`, `e^{B_l - B_i}` for the ratio of node `l` (`B` the chart
backgrounds, `o_L` the remainder of the first clock). -/
def mixedFactor {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (ν : ℝ) (P : ℕ)
    (t : Fin (P + m + 2)) (w : ComplexSpace n) : ℂ := by
  classical
  exact if t.val ≤ P then
      (if ν = 0 then 0
      else Complex.exp ((t.val : ℂ) * E.background w (mixedLeadNode A) - (ν : ℂ) * (Y.clock 0).value w))
    else if t.val = P + 1 then Complex.exp (-E.background w (mixedLeadNode A)) / (mixedLeadCoeff A : ℂ)
    else if h : P + 2 ≤ t.val then
      (if MixedRatioUsed A ⟨t.val - (P + 2), by omega⟩ then
        Complex.exp (E.background w ⟨t.val - (P + 2), by omega⟩ - E.background w (mixedLeadNode A))
      else Complex.exp (-(ν : ℂ) * (Y.clock 0).value w))
    else Complex.exp (-(ν : ℂ) * (Y.clock 0).value w)

/-- The relative correction `Θ = ∑_l (c_l / A_L) (Z_l / Z_i) + o_L h₀` of the first clock, `L = L₀ (1 + Θ)` with
`L₀ = A_L Z_i` and `h₀ = L₀⁻¹` (the argument of slot `P + 1` is `e^{-B_i} Z^{F_i} / A_L = 1 / (A_L Z_i)`), as a linear form
in the small arguments. Source: `08-mixed.tex:100–208`; `07-regular.tex:436–445`. -/
def mixedTheta {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (P : ℕ)
    (y : (Fin (P + m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨P + 2 + l.val, by omega⟩ +
    (Y.clock 0).value y.2 * y.1 ⟨P + 1, by omega⟩

/-- The detuning `H = o_W - c₀ o_L` at a complex ordinary point (proportional clocks). -/
def mixedDetuning {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ)
    (w : ComplexSpace n) : ℂ :=
  (Y.clock 1).value w - (c₀ : ℂ) * (Y.clock 0).value w

end Hilbert16.MixedLayers
