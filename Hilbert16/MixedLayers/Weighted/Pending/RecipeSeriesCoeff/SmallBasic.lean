import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotForm
/-!
# The small arguments of the small-damping values as slot terms

For a small-damping presentation (dominant clock `L`) the stage-true value is a series of products of the slot
functions `D = e^{-ωW}`, `X = a_L (1 + θ_L)`, the inverse leading slot `λ = Z_lead⁻¹` of `L`, `1/W = λ_W / (a_W (1 + θ_W))`,
the inverse ratio `h = W/L` and `1/L = λ / X`, with the charge argument and a coefficient of the coefficient point. Under
a shift of the clocks `D ↦ D e^{-ω v_W}`, `X ↦ X + v_L λ`, `1/W ↦ 1/W - v_W (1/W)²`, `h ↦ h (1 + v_W/W)/(1 + v_L/L)` to
first order, and the charge argument gains `e^{-ν v_L + σ ω v_W}`. The clock class of such a product is
`(X-power - h-power - (1/L)-power, h-power - (1/W)-power)`.

Source: `08-mixed.tex:105–127,468–517,525–553,691–705,1130–1135`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D}

/-- The points of the small shift action: small arguments, ordinary point, free coefficient point. -/
abbrev SmallActionPoint (g : MixedUnbalancedGeometry A 0) :=
  ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S

/-- The shift of the clocks by `v.1` and of the coefficient point by `v.2`. -/
def smallShiftAction (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (x : SmallActionPoint g) : SmallActionPoint g :=
  ((smallSlotShift g ν v.1 x.1.1, x.1.2), x.2 + v.2)

/-- The retained clock slot `a_c (1 + θ_c)`. -/
def smallClockSlot (g : MixedUnbalancedGeometry A 0) (c : Fin 2)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : ℂ :=
  (g.leadingCoeff c : ℂ) * (1 + smallTheta g c z)

/-- The slot `1/W`: the inverse leading slot of `W` over its retained clock slot. -/
def smallInvWSlot (g : MixedUnbalancedGeometry A 0) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : ℂ :=
  (smallClockSlot g 1 z)⁻¹ * fastSlotAt g z (.leadInverse 1) trivial

/-- The slot `1/L`: the inverse leading slot of `L` over its retained clock slot. -/
def smallInvLSlot (g : MixedUnbalancedGeometry A 0) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : ℂ :=
  fastSlotAt g z (.leadInverse 0) trivial * (smallClockSlot g 0 z)⁻¹

/-- The powers of a product of small slot functions: `D`, `X = a_L (1 + θ_L)`, `λ = Z_lead⁻¹`, `1/W`, `h`, `1/L`. -/
structure SmallSlotPowers where
  shift : ℕ
  clock : ℕ
  lead : ℕ
  invW : ℕ
  ratio : ℕ
  invL : ℕ

/-- The clock class of a product of small slot functions. -/
def smallSlotPowersClass (α : SmallSlotPowers) : ℤ × ℤ :=
  ((α.clock : ℤ) - α.ratio - α.invL, (α.ratio : ℤ) - α.invW)

/-- A small slot term: a coefficient function of the free coefficient point times the charge argument (when
`charge`) and the powers of the slot functions. -/
def smallSlotTerm (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (charge : Bool)
    (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers) (x : SmallActionPoint g) : ℂ :=
  s.1 x.2 * (if charge then fastSlotAt g x.1.1 .charge trivial else 1) *
    fastSlotAt g x.1.1 .shift trivial ^ s.2.shift * smallClockSlot g 0 x.1.1 ^ s.2.clock *
    fastSlotAt g x.1.1 (.leadInverse 0) trivial ^ s.2.lead * smallInvWSlot g x.1.1 ^ s.2.invW *
    smallInverseRatio g E x.1 ^ s.2.ratio * smallInvLSlot g x.1.1 ^ s.2.invL

/-- The shift derivative of a small slot term in the direction `d`, at the slow step `ω`, the charge weight `χ` and
the charge slope term `σω`: the coefficient derivative, the exponential rates of `D` and the charge argument,
`X ↦ λ`, `1/W ↦ -(1/W)²`, `h ↦ h/W` and `h ↦ -h/L`, `1/L ↦ -(1/L)²`. -/
def smallSlotStep (ω χ σω : ℝ) (charge : Bool) (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    (s : (MixedCoefficientPoint S → ℂ) × SmallSlotPowers) :
    List ((MixedCoefficientPoint S → ℂ) × SmallSlotPowers) :=
  [(fun pt => fderiv ℂ s.1 pt d.2, s.2),
    (fun pt => (-(if charge then (χ : ℂ) else 0) * d.1.1 +
      ((if charge then (σω : ℂ) else 0) - (ω : ℂ) * (s.2.shift : ℂ)) * d.1.2) * s.1 pt, s.2),
    (fun pt => (s.2.clock : ℂ) * d.1.1 * s.1 pt, { s.2 with clock := s.2.clock - 1, lead := s.2.lead + 1 }),
    (fun pt => -(s.2.invW : ℂ) * d.1.2 * s.1 pt, { s.2 with invW := s.2.invW + 1 }),
    (fun pt => (s.2.ratio : ℂ) * d.1.2 * s.1 pt, { s.2 with invW := s.2.invW + 1 }),
    (fun pt => -(s.2.ratio : ℂ) * d.1.1 * s.1 pt, { s.2 with invL := s.2.invL + 1 }),
    (fun pt => -(s.2.invL : ℂ) * d.1.1 * s.1 pt, { s.2 with invL := s.2.invL + 1 })]

/-- The class list of a list of small slot terms. -/
def smallSlotClassList (L : List ((MixedCoefficientPoint S → ℂ) × SmallSlotPowers)) : ClockClassList S :=
  L.map fun s => (s.1, smallSlotPowersClass s.2)

/-- The coefficient room of the small-damping series. -/
def smallSeriesCoefficientRoom (G : MixedTreeCoefficients S) : Set (MixedCoefficientPoint S) :=
  mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S))

/-- The region of the series of the stage-true small-damping values: small arguments in twice the slot polydisc,
ordinary point in the box, coefficient point in the coefficient room of the damping series. -/
def smallSeriesRegion (g : MixedUnbalancedGeometry A 0) {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) : Set (SmallActionPoint g) :=
  {x | (∀ t, ‖x.1.1 t‖ < 2 * κ.slot) ∧ x.1.2 ∈ κ.box ∧ x.2 ∈ smallSeriesCoefficientRoom G}

open Classical in
/-- The terms of the stage-true small-damping value of charge `ν` truncated at inverse-ratio degree `Q`: the free term
(index `none`), and for a clock power `l` below the cluster bound, an inverse-ratio degree `q ≤ Q` and a slow-exponential
index `m'` the residue coefficient times the charge argument, the clock-power prefactor, `D ^ m'` and `h ^ q`. -/
def smallSeriesTerm (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ν : ℝ) (Q : ℕ)
    (i : Option (ℕ × ℕ × ℕ)) (x : SmallActionPoint g) : ℂ :=
  match i with
  | none => smallFreeTerm S ν (fastSlotAt g x.1.1 .shift trivial) x.2
  | some (l, q, m') =>
      if l < mixedSmallClusterBound S ν ∧ q ≤ Q then
        smallChargeFactor g ν x.1.1 * (smallClockPrefactor g ν l x.1.1 *
          (mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m') l (mixedSmallInverseIndex S ν q) x.2 *
            fastSlotAt g x.1.1 .shift trivial ^ m') * smallInverseRatio g E x.1 ^ q)
      else 0

end Hilbert16.MixedLayers
