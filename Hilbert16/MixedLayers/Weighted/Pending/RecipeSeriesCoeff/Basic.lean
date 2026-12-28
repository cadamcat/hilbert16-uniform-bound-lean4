import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.FastSlotForm
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.Retest.ArrayAlgebra
/-!
# Clock classes of word jets of recipe series

Along a word of ambient directions the word jet of a recipe term and the word jet of its value in the small
arguments are compared through their clock classes. A term `c · e^{-ρ₀ L - ρ₁ W} L^{e_L} W^{e_W}` is recorded as the
pair of its coefficient function of the coefficient point and its class `(e_L, e_W)`; one derivative in an ambient
direction `d` with clock components `(v_L, v_W)` sends it to the four terms
`(∂_d c, κ)`, `(-(ρ₀ v_L + ρ₁ v_W) c, κ)`, `(e_L v_L c, κ - (1, 0))` and `(e_W v_W c, κ - (0, 1))`.
Two lists of terms are equivalent on a set of coefficient points when their coefficient sums agree class by class
there. On the recipe side the eleven pieces of `mixedRecipeDerivative` of a term at slope `0` are equivalent to this
step; on the side of the small arguments the slot functions satisfy pointwise shift rules whose terms are again
equivalent to it. The flag value of a list is the sum of the coefficient germs times the formal monomials.

Source: `08-mixed.tex:1130–1135,1366–1408`; `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ### Clock classes -/

/-- A list of terms: a coefficient function of the coefficient point and a clock class `(e_L, e_W)`. -/
abbrev ClockClassList (S : MixedSpec) := List ((MixedCoefficientPoint S → ℂ) × (ℤ × ℤ))

/-- The sum of the coefficients of the terms of class `κ` at a coefficient point. -/
def clockClassSum (L : ClockClassList S) (κ : ℤ × ℤ) (pt : MixedCoefficientPoint S) : ℂ :=
  (L.map fun s => if s.2 = κ then s.1 pt else 0).sum

/-- Two lists are equivalent on `O` when their class sums agree on `O`. -/
def ClockClassEquiv (O : Set (MixedCoefficientPoint S)) (L₁ L₂ : ClockClassList S) : Prop :=
  ∀ κ, ∀ pt ∈ O, clockClassSum L₁ κ pt = clockClassSum L₂ κ pt

/-- All coefficient functions of a list are holomorphic on `O`. -/
def ClockClassAnalytic (O : Set (MixedCoefficientPoint S)) (L : ClockClassList S) : Prop :=
  ∀ s ∈ L, AnalyticOnNhd ℂ s.1 O

/-- One derivative of a term in the direction `d` at the rates `ρ`. -/
def clockClassStep (ρ : ℝ × ℝ) (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    (s : (MixedCoefficientPoint S → ℂ) × (ℤ × ℤ)) : ClockClassList S :=
  [(fun pt => fderiv ℂ s.1 pt d.2, s.2),
    (fun pt => -((ρ.1 : ℂ) * d.1.1 + (ρ.2 : ℂ) * d.1.2) * s.1 pt, s.2),
    (fun pt => (s.2.1 : ℂ) * d.1.1 * s.1 pt, (s.2.1 - 1, s.2.2)),
    (fun pt => (s.2.2 : ℂ) * d.1.2 * s.1 pt, (s.2.1, s.2.2 - 1))]

/-- The jet of a list along a word (outermost letter last applied), in the layout directions. -/
def clockClassJet (C : MixedCertificate K S) (ρ : ℝ × ℝ) :
    List (Fin a) → ClockClassList S → ClockClassList S
  | [], L => L
  | j :: w, L => (clockClassJet C ρ w L).flatMap
      (clockClassStep ρ (mixedDirection (C.layout (Pi.single j 1))))

/-- The integer power of a formal clock: `x ^ k` for `k ≥ 0`, `(x⁻¹) ^ (-k)` for `k < 0`. -/
def formalClockZPow (x : FlagArray m n b) (k : ℤ) : FlagArray m n b :=
  x ^ k.toNat * Ring.inverse x ^ (-k).toNat

/-- The formal monomial of a class at the rates `ρ`: `e^{-ρ₀ L - ρ₁ W} L^{e_L} W^{e_W}`. -/
def clockClassArray (A : PrimitiveFlagMap (.mixed S C) D) (ρ : ℝ × ℝ) (κ : ℤ × ℤ) : FlagArray m n b :=
  formalDecayRate D (A.clockExpression 0) ρ.1 * formalDecayRate D (A.clockExpression 1) ρ.2 *
    (formalClockZPow (formalClock D (A.clockExpression 0)) κ.1 *
      formalClockZPow (formalClock D (A.clockExpression 1)) κ.2)

/-- The flag value of a list: the constant arrays of the coefficients along `φ` times the formal monomials. -/
def clockClassEval (A : PrimitiveFlagMap (.mixed S C) D) (φ : Space n → MixedCoefficientPoint S)
    (ρ : ℝ × ℝ) (L : ClockClassList S) : FlagArray m n b :=
  (L.map fun s => flagConstant m (fun t => s.1 (φ t)) * clockClassArray A ρ s.2).sum

/-- The coefficient point of the bounded arguments of a flag substitution. -/
def mixedBoundedPoint (A : PrimitiveFlagMap (.mixed S C) D) (t : Space n) : MixedCoefficientPoint S :=
  mixedKernelPoint C (A.boundedArguments t)

/-- The clock class of a mixed monomial: `L`-exponent `a₀ - b₀`, `W`-exponent `a₁ - b₁ + s - u`
(the detuning `H = W - c L` counts as `W`; only slope `0` is read this way). -/
def mixedMonomialClass (μ : MixedMonomial) : ℤ × ℤ :=
  ((μ.clockPower 0 : ℤ) - μ.inversePower 0,
    (μ.clockPower 1 : ℤ) - μ.inversePower 1 + μ.detuningPower - μ.inverseDetuningPower)

/-! ### Recipe pieces -/

/-- The `k`-th piece of the derivative of a term `(c, μ)` in the ambient direction `v`
(`mixedRecipeDerivative`, with the coefficient written as a holomorphic function of the coefficient point). -/
def recipeJetPiece (v : MixedArguments S.left.count S.right.count S.ordinaryDimension) (k : ℕ)
    (s : (MixedCoefficientPoint S → ℂ) × MixedMonomial) : (MixedCoefficientPoint S → ℂ) × MixedMonomial :=
  if k = 0 then (fun pt => fderiv ℂ s.1 pt (mixedDirection v).2, s.2)
  else (fun pt => mixedMonomialFactor s.2 v.1 v.2.1 k * s.1 pt, mixedMonomialShift s.2 k)

/-- The term `q` of the jet of a single term along a word: `q % 11` is the piece of the outermost letter. -/
def recipeJetTerm (C : MixedCertificate K S) :
    List (Fin a) → (MixedCoefficientPoint S → ℂ) × MixedMonomial → ℕ →
      (MixedCoefficientPoint S → ℂ) × MixedMonomial
  | [], s, _ => s
  | j :: w, s, q => recipeJetPiece (C.layout (Pi.single j 1)) (q % 11) (recipeJetTerm C w s (q / 11))

/-- The class list of the `11 ^ |word|` terms of the jet of a single term. -/
def recipeJetClassList (C : MixedCertificate K S) (w : List (Fin a))
    (s : (MixedCoefficientPoint S → ℂ) × MixedMonomial) : ClockClassList S :=
  (List.range (11 ^ w.length)).map fun q =>
    ((recipeJetTerm C w s q).1, mixedMonomialClass (recipeJetTerm C w s q).2)

/-! ### Jets along a shift action -/

/-- A list of terms evaluated as a function: the sum of the term functions. -/
def termListFun {T X : Type*} (ev : T → X → ℂ) (L : List T) (x : X) : ℂ :=
  (L.map fun s => ev s x).sum

/-- The jet along a word of a function on a space acted on by the shifts `v`: each letter differentiates
`v ↦ G (Ψ v x)` at `v = 0` in its layout direction (outermost letter last applied). -/
def actionJet {X : Type*} (C : MixedCertificate K S) (Ψ : (ℂ × ℂ) × MixedCoefficientPoint S → X → X)
    (G : X → ℂ) : List (Fin a) → X → ℂ
  | [] => G
  | j :: w => fun x => fderiv ℂ (fun v => actionJet C Ψ G w (Ψ v x)) 0
      (mixedDirection (C.layout (Pi.single j 1)))

/-- Iterated one-step expansion of a list of terms along a word (outermost letter last applied). -/
def termListJet {T : Type*} (C : MixedCertificate K S)
    (step : (ℂ × ℂ) × MixedCoefficientPoint S → T → List T) : List (Fin a) → List T → List T
  | [], L => L
  | j :: w, L => (termListJet C step w L).flatMap (step (mixedDirection (C.layout (Pi.single j 1))))

/-! ### The fast small arguments -/

variable {A : PrimitiveFlagMap (.mixed S C) D}

/-- The points of the shift action: small arguments, ordinary point, free coefficient point. -/
abbrev FastActionPoint (g : MixedUnbalancedGeometry A 1) :=
  ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S

/-- The shift of the clocks by `v.1` and of the coefficient point by `v.2`. -/
def fastShiftAction (g : MixedUnbalancedGeometry A 1) (ω ν : ℝ) (v : (ℂ × ℂ) × MixedCoefficientPoint S)
    (x : FastActionPoint g) : FastActionPoint g :=
  ((fastSlotShift g ω ν v.1 x.1.1, x.1.2), x.2 + v.2)

/-- The slot `1/L`: the inverse leading slot of the clock `L` over its retained correction. -/
def fastInvLSlot (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  fastSlotAt g y.1 (.leadInverse 0) trivial /
    ((g.leadingCoeff 0 : ℂ) * (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t))

/-- The slot `1/W`: the inverse leading slot of the clock `W` over its retained correction. -/
def fastInvWSlot (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  fastSlotAt g y.1 (.leadInverse 1) trivial /
    ((g.leadingCoeff 1 : ℂ) * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t))

/-- The powers of a product of fast slot functions: `D`, `L·D`, the inverse ratio `h`, `1/L` and `1/W`. -/
structure FastSlotPowers where
  shift : ℕ
  ld : ℕ
  ratio : ℕ
  invL : ℕ
  invW : ℕ

/-- The clock class of a product of fast slot functions: `D = e^{-ωL}`, `L·D`, `h = L/W`, `1/L`, `1/W`. -/
def fastSlotPowersClass (α : FastSlotPowers) : ℤ × ℤ :=
  ((α.ld : ℤ) + α.ratio - α.invL, -((α.ratio : ℤ) + α.invW))

/-- A fast slot term: a coefficient function of the free coefficient point times the charge argument (when
`charge`) and the powers of the slot functions. -/
def fastSlotTerm (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (charge : Bool)
    (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) (x : FastActionPoint g) : ℂ :=
  s.1 x.2 * (if charge then fastSlotAt g x.1.1 .charge trivial else 1) *
    fastSlotAt g x.1.1 .shift trivial ^ s.2.shift * fastLDValue g x.1.1 ^ s.2.ld *
    ((fastPoleRatio g E).value x.1)⁻¹ ^ s.2.ratio * fastInvLSlot g E x.1 ^ s.2.invL *
    fastInvWSlot g E x.1 ^ s.2.invW

/-- The shift derivative of a fast slot term in the direction `d`, at the damping step `ω` and the charge weight
`χ`: the coefficient derivative, the exponential rates of `D`, `L·D` and the charge argument, `L·D ↦ D`,
`h ↦ h/L` and `h ↦ -h/W`, `1/L ↦ -1/L²`, `1/W ↦ -1/W²`. -/
def fastSlotStep (ω χ : ℝ) (charge : Bool) (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) :
    List ((MixedCoefficientPoint S → ℂ) × FastSlotPowers) :=
  [(fun pt => fderiv ℂ s.1 pt d.2, s.2),
    (fun pt => (-((ω : ℂ) * ((s.2.shift + s.2.ld : ℕ) : ℂ)) * d.1.1 -
      (if charge then (χ : ℂ) else 0) * d.1.2) * s.1 pt, s.2),
    (fun pt => (s.2.ld : ℂ) * d.1.1 * s.1 pt, { s.2 with shift := s.2.shift + 1, ld := s.2.ld - 1 }),
    (fun pt => (s.2.ratio : ℂ) * d.1.1 * s.1 pt, { s.2 with invL := s.2.invL + 1 }),
    (fun pt => -(s.2.ratio : ℂ) * d.1.2 * s.1 pt, { s.2 with invW := s.2.invW + 1 }),
    (fun pt => -(s.2.invL : ℂ) * d.1.1 * s.1 pt, { s.2 with invL := s.2.invL + 1 }),
    (fun pt => -(s.2.invW : ℂ) * d.1.2 * s.1 pt, { s.2 with invW := s.2.invW + 1 })]

/-- The class list of a list of fast slot terms. -/
def fastSlotClassList (L : List ((MixedCoefficientPoint S → ℂ) × FastSlotPowers)) : ClockClassList S :=
  L.map fun s => (s.1, fastSlotPowersClass s.2)

/-- The region of the series of the stage-true fast values: small arguments in twice the slot polydisc, ordinary point in
the box, coefficient point in twice the amplitude, state and parameter radii. -/
def fastSeriesRegion (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
    Set (FastActionPoint g) :=
  {x | (∀ t, ‖x.1.1 t‖ < 2 * κ.slot) ∧ x.1.2 ∈ κ.box ∧ ‖fastAmplitudes x.2‖ < 2 * κ.amplitude ∧
    ‖x.2.2.2.1‖ < 2 * κ.state ∧ ‖x.2.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter}

open Classical in
/-- The term of an endpoint recipe index in the stage-true fast value of charge `r` truncated at inverse-ratio degree
`Q`: the regrouped coefficient times the slot form of the recipe monomial, for the indices of charge `r` and
inverse-slope degree below `Q`. -/
def fastRecipeSeriesTerm (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (r Q : ℕ)
    (t : MixedFastRecipeIndex) (x : FastActionPoint g) : ℂ :=
  if t.1 = r ∧ t.2.2.2 < Q then
    fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2 x.2 * fastMonomialSlotForm g E (mixedFastRecipeMonomial t) x.1
  else 0

end Hilbert16.MixedLayers
