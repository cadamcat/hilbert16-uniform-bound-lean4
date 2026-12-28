import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The flag presentation of a separated comparable passage at one main charge

Without proportional clocks the detuning `H = W - c₀ L = A_H Z_{i'} (1 + Θ_H)` is primary
with leading node `i' > i`. At the main charge `ν` the terms
`e^{-νL - BH} L^{l} δ^e` (`δ = H/L`) are a flag presentation in the clock slots
`Q_{B,a,τ} = Z_i^a (Z_i/Z_{i'})^τ e^{-νL - BH}`, the inverse clocks `h₀ = 1/(A_L Z_i)`,
`h_H = 1/(A_H Z_{i'})` and the ratio slots `Z_l/Z_i`, `Z_l/Z_{i'}` of both clocks:
`L^a = (A_L (1+Θ_L))^a Z_i^a`, `δ = (A_H/A_L) (Z_{i'}/Z_i) (1+Θ_H)/(1+Θ_L)` and
`δ^{-τ} = ((A_L/A_H) (1+Θ_L)/(1+Θ_H))^τ (Z_i/Z_{i'})^τ`. The value is linear in the clock
slots. The slots are numbered by the room data: `dec` lists the triples `(B, a, τ)` and
`enc` finds them.

Source: `08-mixed.tex:468–517`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}

/-- The coefficient vector `c_W - c₀ c_L` of the detuning. -/
def mixedDetuningCoeff (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ) : Space m :=
  clockCoefficients (A.clockExpression 1) - c₀ • clockCoefficients (A.clockExpression 0)

/-- The leading node `i'` of the detuning (the leading node of `L` if the detuning vanishes). -/
def mixedDetuningNode (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ) : Fin m :=
  (leadIndex (mixedDetuningCoeff A c₀)).elim (mixedLeadNode A) id

/-- The leading coefficient `A_H` of the detuning. -/
def mixedDetuningLeadCoeff (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ) : ℝ :=
  leadValue (mixedDetuningCoeff A c₀)

/-- The coefficient of the ratio `Z_l / Z_{i'}` in `Θ_H`. -/
def mixedDetuningRatioCoeff (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ) (l : Fin m) : ℝ :=
  if l = mixedDetuningNode A c₀ then 0 else mixedDetuningCoeff A c₀ l / mixedDetuningLeadCoeff A c₀

/-- Shift exponents of the separated presentation with `Q` clock slots (`dec` gives their triples
`(B, a, τ)`): the clock slot has `ν c_L + B c_H - a F_i - τ (F_i - F_{i'})`, `h₀` has `F_i`, the ratio
`Z_l/Z_i` (`l > i`) has `F_i - F_l`, `h_H` has `F_{i'}`, the ratio `Z_l/Z_{i'}` (`l > i'`) has
`F_{i'} - F_l`; unused slots and the clock slots of charge zero carry `F_i` (their factors vanish). -/
def mixedSepExponent (A : PrimitiveFlagMap (.mixed S C) D) (c₀ ν : ℝ) (Q : ℕ) (dec : Fin Q → ℚ × ℕ × ℕ)
    (t : Fin (Q + 2 * m + 2)) : Space m := by
  classical
  let i := mixedLeadNode A
  let i' := mixedDetuningNode A c₀
  exact if h : t.val < Q then
      (if ν = 0 then F.coefficient i
      else ν • clockCoefficients (A.clockExpression 0) + ((dec ⟨t.val, h⟩).1 : ℝ) • mixedDetuningCoeff A c₀ -
        ((dec ⟨t.val, h⟩).2.1 : ℝ) • F.coefficient i - ((dec ⟨t.val, h⟩).2.2 : ℝ) • (F.coefficient i - F.coefficient i'))
    else if t.val = Q then F.coefficient i
    else if h1 : t.val < Q + 1 + m then
      (if hi : i.val < t.val - (Q + 1) then F.coefficient i - F.coefficient ⟨t.val - (Q + 1), by omega⟩
      else F.coefficient i)
    else if t.val = Q + 1 + m then F.coefficient i'
    else if h2 : t.val < Q + 2 + 2 * m then
      (if hi : i'.val < t.val - (Q + 2 + m) then F.coefficient i' - F.coefficient ⟨t.val - (Q + 2 + m), by omega⟩
      else F.coefficient i)
    else F.coefficient i

variable {E : FlagChartExtension D}

/-- The ordinary part `o_H = o_W - c₀ o_L` of the detuning. -/
def mixedSepDetuningOrdinary {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ)
    (w : ComplexSpace n) : ℂ :=
  (Y.clock 1).value w - (c₀ : ℂ) * (Y.clock 0).value w

/-- Holomorphic ordinary factors of the separated presentation: `e^{a B_i + τ (B_i - B_{i'}) - ν o_L - B o_H}`
for a clock slot (zero at charge zero), `e^{-B_i}/A_L` for `h₀`, `e^{B_l - B_i}` for `Z_l/Z_i`, `e^{-B_{i'}}/A_H` for
`h_H`, `e^{B_l - B_{i'}}` for `Z_l/Z_{i'}` (`B` the chart backgrounds); unused slots carry `0`. -/
def mixedSepFactor {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ ν : ℝ) (Q : ℕ)
    (dec : Fin Q → ℚ × ℕ × ℕ) (t : Fin (Q + 2 * m + 2)) (w : ComplexSpace n) : ℂ := by
  classical
  let i := mixedLeadNode A
  let i' := mixedDetuningNode A c₀
  exact if h : t.val < Q then
      (if ν = 0 then 0
      else Complex.exp (((dec ⟨t.val, h⟩).2.1 : ℂ) * E.background w i +
        ((dec ⟨t.val, h⟩).2.2 : ℂ) * (E.background w i - E.background w i') -
        (ν : ℂ) * (Y.clock 0).value w - (((dec ⟨t.val, h⟩).1 : ℚ) : ℂ) * mixedSepDetuningOrdinary Y c₀ w))
    else if t.val = Q then Complex.exp (-E.background w i) / (mixedLeadCoeff A : ℂ)
    else if h1 : t.val < Q + 1 + m then
      (if hi : i.val < t.val - (Q + 1) then
        Complex.exp (E.background w ⟨t.val - (Q + 1), by omega⟩ - E.background w i)
      else 0)
    else if t.val = Q + 1 + m then Complex.exp (-E.background w i') / (mixedDetuningLeadCoeff A c₀ : ℂ)
    else if h2 : t.val < Q + 2 + 2 * m then
      (if hi : i'.val < t.val - (Q + 2 + m) then
        Complex.exp (E.background w ⟨t.val - (Q + 2 + m), by omega⟩ - E.background w i')
      else 0)
    else 0

/-- `Θ_L = ∑_{l > i} (c_l/A_L) (Z_l/Z_i) + o_L h₀`, `h₀ = 1/(A_L Z_i)` (the slot carries the lead coefficient). -/
def mixedSepThetaL {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (Q : ℕ)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * y.1 ⟨Q + 1 + l.val, by omega⟩ +
    (Y.clock 0).value y.2 * y.1 ⟨Q, by omega⟩

/-- `Θ_H = ∑_{l > i'} (c^H_l/A_H) (Z_l/Z_{i'}) + o_H h_H`, `h_H = 1/(A_H Z_{i'})` (the slot carries the lead coefficient). -/
def mixedSepThetaH {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  ∑ l : Fin m, (mixedDetuningRatioCoeff A c₀ l : ℂ) * y.1 ⟨Q + 2 + m + l.val, by omega⟩ +
    mixedSepDetuningOrdinary Y c₀ y.2 * y.1 ⟨Q + 1 + m, by omega⟩

/-- `δ = H/L = (A_H/A_L) (Z_{i'}/Z_i) (1 + Θ_H)/(1 + Θ_L)` in the small arguments. -/
def mixedSepDelta {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  (mixedDetuningLeadCoeff A c₀ : ℂ) / (mixedLeadCoeff A : ℂ) *
    y.1 ⟨Q + 1 + (mixedDetuningNode A c₀).val, by omega⟩ *
    (1 + mixedSepThetaH Y c₀ Q y) / (1 + mixedSepThetaL Y Q y)

/-- The clock part of a monomial `e^{-νL - BH} L^{c-d} H^{s-u}` (with `B` its second rate) in the separated
arguments: with `l' := c - d + s - u`, `e := s - u`, `a := max l' 0`, `τ := max (-e) 0`, the clock slot of
`(B, a, τ)` times `(A_L (1+Θ_L))^a`, times `(h₀ (1+Θ_L)⁻¹)^{-l'}` if `l' < 0`, times `δ^e` if `e ≥ 0` and
`((A_L/A_H)(1+Θ_L)/(1+Θ_H))^τ` otherwise; zero if the triple has no slot. -/
def mixedSepClockPart {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ)
    (enc : ℚ × ℕ × ℕ → Option (Fin Q)) (B : ℚ) (μ : MixedMonomial)
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  let lp : ℤ := (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower
  let e : ℤ := (μ.detuningPower : ℤ) - μ.inverseDetuningPower
  match enc (B, lp.toNat, (-e).toNat) with
  | none => 0
  | some j =>
      y.1 ⟨j.val, by omega⟩ * ((mixedLeadCoeff A : ℂ) * (1 + mixedSepThetaL Y Q y)) ^ lp.toNat *
        (y.1 ⟨Q, by omega⟩ * (1 + mixedSepThetaL Y Q y)⁻¹) ^ (-lp).toNat *
        (if 0 ≤ e then mixedSepDelta Y c₀ Q y ^ e.toNat
        else ((mixedLeadCoeff A : ℂ) / (mixedDetuningLeadCoeff A c₀ : ℂ) *
          (1 + mixedSepThetaL Y Q y) / (1 + mixedSepThetaH Y c₀ Q y)) ^ (-e).toNat)

/-- The clock part of a monomial at charge zero, where no clock slot is used (`e^{-0 L - 0 H} = 1`): with
`l' := c - d + s - u` and `e := s - u`, `L^{c-d} H^{s-u} = L^{l'} δ^e` is `(h₀ (1+Θ_L)⁻¹)^{-l'} δ^e` if `l' ≤ 0 ≤ e`
(`L⁻¹ = h₀ (1+Θ_L)⁻¹`), and `0` otherwise (as `mixedClockPart` at charge zero, ComplexRecipe.lean). -/
def mixedSepZeroClockPart {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) (c₀ : ℝ) (Q : ℕ)
    (μ : MixedMonomial) (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ :=
  let lp : ℤ := (μ.clockPower 0 : ℤ) - μ.inversePower 0 + μ.detuningPower - μ.inverseDetuningPower
  let e : ℤ := (μ.detuningPower : ℤ) - μ.inverseDetuningPower
  if lp ≤ 0 ∧ 0 ≤ e then
    (y.1 ⟨Q, by omega⟩ * (1 + mixedSepThetaL Y Q y)⁻¹) ^ (-lp).toNat * mixedSepDelta Y c₀ Q y ^ e.toNat
  else 0

/-- The charge-`ν` value of a complex recipe in the separated arguments: its terms of charge
`rate₀ + c₀ rate₁ = ν` without second-clock powers, with coefficients at the complexified coefficient point
(and the complex clock remainders of the ordinary input), times their clock parts (at charge zero the clock part
without clock slot, `mixedSepZeroClockPart`). -/
def mixedSepChargeValue {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E)
    (R : MixedComplexRecipe S) (c₀ ν : ℝ) (Q : ℕ) (enc : ℚ × ℕ × ℕ → Option (Fin Q))
    (y : (Fin (Q + 2 * m + 2) → ℂ) × ComplexSpace n) : ℂ := by
  classical
  exact ∑' p : ℕ, if (R.monomial p).rate 0 + c₀ * (R.monomial p).rate 1 = ν ∧ (R.monomial p).clockPower 1 = 0 ∧
      (R.monomial p).inversePower 1 = 0 then
    R.coefficient p (mixedComplexLayout C (fun j => (Y.bounded j).value y.2)).2
        ((Y.clock 0).value y.2) ((Y.clock 1).value y.2) *
      (if ν = 0 then mixedSepZeroClockPart Y c₀ Q (R.monomial p) y
      else if h : ∃ B : ℚ, (B : ℝ) = (R.monomial p).rate 1 then
        mixedSepClockPart Y c₀ Q enc h.choose (R.monomial p) y else 0)
    else 0

end Hilbert16.MixedLayers
