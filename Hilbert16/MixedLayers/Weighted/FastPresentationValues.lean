import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Values and rooms of the fast-damping charge presentations

At charge `m` the fast-damping passage contributes
`e^{-mW} e^{m β_s L} t_{m,out} Φ_in^m` (and the output graph at charge zero). In the shared small
arguments of `FastPresentation`: `e^{-mW}` is the charge argument, `D = e^{-ωL}` the damping argument,
`L·D` the sum of its summand arguments, and the large clock ratio `c = W/L` is the retained ratio.
Every layer monomial contributes its endpoint amplitudes times a power of `D`: the left charge at the
output, the right charge at the input. The balanced detuning is `β_s = D β̃(D)`, so `β_s L = β̃(D)·(L D)`.

Before the bin transition (stage `false`) the values use the one-sided charts of the frozen charge
cutoff `N_p = ⌊ε 2^p⌋ + 1` of the bin `p`. After it (stage `true`) they use the full charts, expanded
in the inverse ratio `h = 1/c` term by term as in the endpoint recipe and truncated at the frozen
degree `⌊ε' 2^p⌋`; there `L^ℓ = (L D)^ℓ D^{-ℓ}` and `L^q W^{-q} = h^q`.

Source: `08-mixed.tex:771–815,918–927,1007–1137,1138–1183`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The common step `ω` of the rational layer charges: the reciprocal of the product of the intercept
denominators. Source: `08-mixed.tex:773–775`. -/
def fastOmega (S : MixedSpec) : ℚ :=
  1 / ((∏ j, ((S.left.intercept j).den : ℚ)) * ∏ j, ((S.right.intercept j).den : ℚ))

theorem fastOmega_pos (S : MixedSpec) : 0 < (fastOmega S : ℝ) := by
  unfold fastOmega
  have h1 : (0 : ℚ) < ∏ j, ((S.left.intercept j).den : ℚ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast (S.left.intercept j).den_pos
  have h2 : (0 : ℚ) < ∏ j, ((S.right.intercept j).den : ℚ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast (S.right.intercept j).den_pos
  have : (0 : ℚ) < 1 / ((∏ j, ((S.left.intercept j).den : ℚ)) * ∏ j, ((S.right.intercept j).den : ℚ)) := by
    positivity
  exact_mod_cast this

/-- The charges of the fast-damping presentations: the natural numbers. -/
def fastChargeSet : Set ℝ := Set.range (Nat.cast : ℕ → ℝ)

/-- The power of `D = e^{-ωL}` carried by a layer monomial at an endpoint: its left charge at the output
(`input = false`), its right charge at the input. Source: `08-mixed.tex:1007–1010`. -/
def fastDampingSteps (S : MixedSpec) (input : Bool) (μ : MixedFastIndex S) : ℕ :=
  ⌊(if input then mixedChartRightCharge S μ else mixedChartLeftCharge S μ) / fastOmega S⌋₊

/-- The power of `D` of an endpoint pair: output left charge plus input right charge. -/
def fastPairSteps (S : MixedSpec) (μ : MixedFastIndex S × MixedFastIndex S) : ℕ :=
  ⌊(mixedChartLeftCharge S μ.1 + mixedChartRightCharge S μ.2) / fastOmega S⌋₊

/-- Evaluation of an array of layer coefficients at the endpoint amplitudes and a damping value.
Source: `08-mixed.tex:1007–1010`. -/
def fastLayerEval (S : MixedSpec) (input : Bool) (f : MixedFastIndex S → ℂ)
    (amp : ComplexSpace (S.left.count + S.right.count)) (Dv : ℂ) : ℂ :=
  ∑' μ, f μ * fastMonomial amp μ * Dv ^ fastDampingSteps S input μ

/-- The quotient `β̃(D) = β_s / D` of the balanced detuning (its coefficients vanish at the zero index).
Source: `08-mixed.tex:1011–1016`. -/
def fastBetaQuotient (S : MixedSpec) (f : MixedFastIndex S → ℂ)
    (amp : ComplexSpace (S.left.count + S.right.count)) (Dv : ℂ) : ℂ :=
  ∑' μ, f μ * fastMonomial amp μ * Dv ^ (fastDampingSteps S false μ - 1)

/-- The endpoint amplitudes of a coefficient point (left, then right). -/
def fastAmplitudes {S : MixedSpec} (pt : MixedCoefficientPoint S) :
    ComplexSpace (S.left.count + S.right.count) :=
  Fin.append pt.1 pt.2.1

/-- The charge-`m` term of a one-sided chart family at the clock ratio `c`, with the damping argument,
the argument `L·D` and the charge argument: the output graph at charge zero, and
`q · exp(m β̃(D) (L D)) · t_{m,out} · Φ_in^m` at positive charge.
Source: `08-mixed.tex:938–940,1007–1022`. -/
def fastChargeTerm (S : MixedSpec) (graph beta fiber : MixedChartArray S)
    (inputLog : MixedChartStateArray S) (constant : MixedChartArray S) (m : ℕ)
    (c Dv LDv q : ℂ) (pt : MixedCoefficientPoint S) : ℂ :=
  let x : MixedChartParameter S := (c, 0, pt.2.2.2)
  if m = 0 then fastLayerEval S false (fun μ => graph μ x) (fastAmplitudes pt) Dv
  else
    q * Complex.exp ((m : ℂ) * fastBetaQuotient S (fun μ => beta μ x) (fastAmplitudes pt) Dv * LDv) *
      fastLayerEval S false (fun μ => mixedDetuningSubstitution S fiber beta x μ) (fastAmplitudes pt) Dv *
      fastLayerEval S true
        (fun μ => mixedInputDetuningSubstitution S inputLog constant beta x pt.2.2.1 μ)
        (fastAmplitudes pt) Dv ^ m

/-- The full-chart charge-`m` value truncated at inverse-ratio degree `Q`: the endpoint recipe's terms
`h^q (L D)^ℓ D^{τ/ω - ℓ}` with the charge argument at positive charge.
Source: `08-mixed.tex:1073–1137,1166–1183`. -/
def fastFullChargeTerm (S : MixedSpec) (Q m : ℕ) (Dv LDv q h : ℂ) (pt : MixedCoefficientPoint S) : ℂ :=
  (if m = 0 then 1 else q) *
    ∑ i ∈ Finset.range Q, h ^ i *
      ∑' (μ : MixedFastIndex S × MixedFastIndex S) (ell : ℕ),
        iteratedDeriv i (fastInfinityExtension
            (fastEndpointFactor S m ell μ.1 μ.2 pt.2.2.2 pt.2.2.1)) 0 / (i.factorial : ℂ) *
          fastMonomial (fastAmplitudes pt) (fun t => μ.1 t + μ.2 t) *
          Dv ^ (fastPairSteps S μ - ell) * LDv ^ ell

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}

/-- The coefficient point of the bounded arguments at an ordinary point. -/
def fastCoefficientPoint {E : FlagChartExtension D} (Y : MixedChartData A E) (w : ComplexSpace n) :
    MixedCoefficientPoint S :=
  (mixedComplexLayout C (fun j => (Y.bounded j).value w)).2

/-- The value of a used slot at an argument vector. -/
def fastSlotAt (g : MixedUnbalancedGeometry A d) (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (s : FastSlot m) (hs : s.Valid g) : ℂ :=
  y (fastSlotEquiv g ⟨s, hs⟩)

/-- The argument `L·D` as the sum of its summand arguments. Source: `08-mixed.tex:1013–1016`. -/
def fastLDValue (g : MixedUnbalancedGeometry A d) (y : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : ℂ :=
  ∑ s : FastSlotIndex g,
    (match s.1 with
      | .shiftNode _ => 1
      | .shiftOrdinary => 1
      | _ => 0) * y (fastSlotEquiv g s)

/-- The frozen charge cutoff of a bin. Source: `08-mixed.tex:791–794,1206–1210`. -/
def fastCutoff (ε : ℝ) (p : ℤ) : ℕ := ⌊ε * (2 : ℝ) ^ p⌋₊ + 1

/-- The frozen inverse-ratio truncation degree of a bin. Source: `08-mixed.tex:1170–1183,1206–1210`. -/
def fastGevreyDegree (ε : ℝ) (p : ℤ) : ℕ := ⌊ε * (2 : ℝ) ^ p⌋₊

/-- The fiber order used at a charge. -/
def fastFiberOrder (ν : ℝ) : ℕ := max ⌈ν⌉₊ 1

/-- The presentation value of a charge at a stage and a bin at a free coefficient point `pt`, from the charts of
the library: the charge-`ν` term (zero off the natural charges) at the retained clock ratio. At
`pt = fastCoefficientPoint Y y.2` this is the value of the empty word.
Source: `08-mixed.tex:918–927,1007–1022,1138–1183`. -/
def fastBaseValueAt (g : MixedUnbalancedGeometry A d) (E : FlagChartExtension D)
    (Φ : MixedFastChartLibrary S) (ε ε' : ℝ) (ν : ℝ) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S) : ℂ := by
  classical
  exact if hν : ∃ j : ℕ, (j : ℝ) = ν then
    let c := (fastPoleRatio g E).value y
    let Dv := fastSlotAt g y.1 .shift trivial
    let q := fastSlotAt g y.1 .charge trivial
    if stage then
      fastFullChargeTerm S (fastGevreyDegree ε' p) hν.choose Dv (fastLDValue g y.1) q c⁻¹ pt
    else
      let χ := Φ.chart (fastCutoff ε p) (fastFiberOrder ν) (Nat.le_add_left 1 _) (le_max_right _ _)
      fastChargeTerm S χ.graph χ.beta (χ.fiber hν.choose) χ.inputLog χ.inputConstant hν.choose
        c Dv (fastLDValue g y.1) q pt
  else 0

/-- The shift of a clock pair `v = (v₀, v₁)` (the components shift the clocks `0` and `1`, in the order of
`MixedChartData.point`) at the clock `c`. -/
def fastClockShift (v : ℂ × ℂ) (c : Fin 2) : ℂ := if c = 0 then v.1 else v.2

/-- The small arguments after shifting the ordinary parts of the two clocks by `v`: the charge argument
`e^{-ν W}` gains `e^{-ν' v_d}` (`ν' = fastChargeWeight ν`), the damping argument `D = e^{-ωL}` and the node
summands of `L·D` gain `e^{-ω v_o}`, the ordinary summand `R_o D` becomes `(R_o + v_o) D e^{-ω v_o}`, and the
ordinary correction summand `R_c / Z_{lead c}` of the clock `c` gains `v_c Z_{lead c}⁻¹` (`o` the other clock, `d`
the dominant one); the node corrections, the inverse slot and the inverse leading slots do not move.
Source: `08-mixed.tex:105–127,1041–1048,1130–1135`. -/
def fastSlotShift (g : MixedUnbalancedGeometry A d) (ω ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) : Fin (Fintype.card (FastSlotIndex g)) → ℂ :=
  fun t => match ((fastSlotEquiv g).symm t).1 with
    | .charge => z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v d)
    | .shift => z t * Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))
    | .shiftNode _ => z t * Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))
    | .shiftOrdinary => (z t + fastClockShift v (otherMixedClock d) * fastSlotAt g z .shift trivial) *
        Complex.exp (-(ω : ℂ) * fastClockShift v (otherMixedClock d))
    | .thetaOrdinary c => z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial
    | _ => z t

/-- The presentation value at the point with the two clocks and the coefficient point shifted by `v`.
Source: `08-mixed.tex:1130–1135`. -/
def fastValueShift (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (Φ : MixedFastChartLibrary S) (ε ε' : ℝ) (ν : ℝ) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) : ℂ :=
  fastBaseValueAt g E Φ ε ε' ν stage p (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2)
    (fastCoefficientPoint Y y.2 + v.2)

/-- The complex jet of a function of the clocks and the coefficient point along an ambient word, in
the complexified layout directions (outermost letter last applied). -/
def mixedOutputJet (C : MixedCertificate K S) (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) :
    List (Fin a) → (ℂ × ℂ) × MixedCoefficientPoint S → ℂ
  | [] => f
  | j :: rest => fun p => fderiv ℂ (mixedOutputJet C f rest) p (mixedDirection (C.layout (Pi.single j 1)))

/-- The presentation value of a charge at a stage and a bin along an ambient word: the jet along the word, in the
layout directions of the clocks and the coefficient point, of the shifted value at zero shift (at the empty word,
the value at the coefficient point of the ordinary point). The charge parts of the central jet of a word are these
values; Cauchy estimates in the shift transfer the bounds of the shifted values to the jets.
Source: `08-mixed.tex:918–927,1007–1022,1130–1135,1138–1183`. -/
def fastValue (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (Φ : MixedFastChartLibrary S) (word : List (Fin a)) (ε ε' : ℝ) (ν : ℝ) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  mixedOutputJet C (fastValueShift g Y Φ ε ε' ν stage p y) word 0

/-- The room of the presentations of a charge at a stage and a bin, with slot radius `r`, amplitude
radius `ra`, state radius `rs` and parameter radius `rp`: before the bin transition the retained ratio
is regular, inside the chart domain of the bin's cutoff and in the strict half-angle sector, and the scalar
detuning disk of twice the damping argument is pole-free for the fiber order (the balanced detuning
`β_s = D β̃(D)` is substituted by its Taylor series at scalar zero, whose radius is the distance to the
detuned poles); after it the inverse ratio's unit factor does not vanish. On both stages the ratio unit stays above a fixed multiple of the
charge-cutoff fraction `ε`, so the inverse ratio is bounded on the room.
Source: `08-mixed.tex:120–126,544–570,646–651,664–675,791–815,1024–1032,1138–1183`. -/
def fastPresRoom (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (Φ : MixedFastChartLibrary S) (ε r ra rs rp : ℝ) (ν : ℝ) (stage : Bool) (p : ℤ) :
    Set ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧ ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ < ra ∧
    ‖(fastCoefficientPoint Y y.2).2.2.1‖ < rs ∧
    ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ < rp ∧
    (∀ t, ‖y.1 t‖ < r) ∧
    g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 ∧
    (stage = false → (fastPoleRatio g E).Regular y ∧
      ((fastPoleRatio g E).value y, (0 : ℂ), (fastCoefficientPoint Y y.2).2.2.2) ∈
        mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) rp ∧
      ∀ z : ℂ, ‖z‖ ≤ 2 * ‖fastSlotAt g y.1 .shift trivial‖ →
        mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g E).value y) z) ∧
    2048 * ε < ‖g.ratioUnit E y.2‖}

/-- The wide room: doubled slot, amplitude, state and parameter radii; on stage `false` the pole-free
detuning disk has the radius of the damping argument.
Source: `08-mixed.tex:646–651,664–675,1024–1032,1138–1183`. -/
def fastPresWideRoom (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (Φ : MixedFastChartLibrary S) (ε r ra rs rp : ℝ) (ν : ℝ) (stage : Bool) (p : ℤ) :
    Set ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
  {y | y.2 ∈ Y.ordinaryDomain ∧ ‖fastAmplitudes (fastCoefficientPoint Y y.2)‖ < 2 * ra ∧
    ‖(fastCoefficientPoint Y y.2).2.2.1‖ < 2 * rs ∧
    ‖(fastCoefficientPoint Y y.2).2.2.2 - complexify S.parameterCenter‖ < 2 * rp ∧
    (∀ t, ‖y.1 t‖ < 2 * r) ∧
    g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 ∧
    (stage = false → (fastPoleRatio g E).Regular y ∧
      ((fastPoleRatio g E).value y, (0 : ℂ), (fastCoefficientPoint Y y.2).2.2.2) ∈
        mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) (2 * rp) ∧
      ∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ →
        mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g E).value y) z) ∧
    2048 * ε < ‖g.ratioUnit E y.2‖}

/-- The wide room with a free coefficient point: the conditions of `fastPresWideRoom` with the coefficient point
of the ordinary point replaced by `q.2` (so `y ∈ fastPresWideRoom … ↔ (y, fastCoefficientPoint Y y.2) ∈ …`). The
shifted values of the word jets are evaluated here. Source: `08-mixed.tex:664–675,1130–1135,1138–1183`. -/
def fastJointWideRoom (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (Φ : MixedFastChartLibrary S) (ε r ra rs rp : ℝ) (ν : ℝ) (stage : Bool) (p : ℤ) :
    Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :=
  {q | q.1.2 ∈ Y.ordinaryDomain ∧ ‖fastAmplitudes q.2‖ < 2 * ra ∧
    ‖q.2.2.2.1‖ < 2 * rs ∧
    ‖q.2.2.2.2 - complexify S.parameterCenter‖ < 2 * rp ∧
    (∀ t, ‖q.1.1 t‖ < 2 * r) ∧
    g.ratioUnit E q.1.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t q.1.2 * q.1.1 t) ≠ 0 ∧
    (stage = false → (fastPoleRatio g E).Regular q.1 ∧
      ((fastPoleRatio g E).value q.1, (0 : ℂ), q.2.2.2.2) ∈
        mixedFastChartDomain S (fastCutoff ε p) (fastFiberOrder ν) (2 * rp) ∧
      ∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g q.1.1 .shift trivial‖ →
        mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g E).value q.1) z) ∧
    2048 * ε < ‖g.ratioUnit E q.1.2‖}

/-- Wide-room points with their own coefficient point are points of the joint wide room. -/
theorem mem_fastJointWideRoom_of_wide (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (Φ : MixedFastChartLibrary S) (ε r ra rs rp : ℝ) (ν : ℝ) (stage : Bool) (p : ℤ)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y ∈ fastPresWideRoom g Y Φ ε r ra rs rp ν stage p) :
    (y, fastCoefficientPoint Y y.2) ∈ fastJointWideRoom g Y Φ ε r ra rs rp ν stage p :=
  hy

/-- The damping argument at a band point: the slot `D` carrying the balanced detuning `β_s = D β̃(D)`,
zero once `D` is dispersed. Source: `08-mixed.tex:1009–1032`. -/
def fastDetuning (g : MixedUnbalancedGeometry A d) {E : FlagChartExtension D} (Y : MixedChartData A E)
    {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (x : ComplexSpace (n + k)) : ℝ :=
  ‖fastSlotAt g ((fastBasePres g Y hω ν hν).pointAt j x).1 .shift trivial‖

/-- The pole lattices of a charge: the multiples `l = 1, …, M` of the ratio against the charge lattice
`ω ℤ`, `M` the fiber order. Source: `08-mixed.tex:546–570,815–820,1285–1286`. -/
def fastPoleLattices (S : MixedSpec) (ν : ℝ) : PositivePoleLattices where
  count := fastFiberOrder ν
  multiple i := (i.val : ℝ) + 1
  multiple_positive i := by positivity
  period _ := (fastOmega S : ℝ)
  period_positive _ := fastOmega_pos S
  offset _ := 0

/-- The bin of a label from the first band without bins on: the first bin whose truncation degree
exceeds a fixed multiple of the size of the label's entries before that band.
Source: `08-mixed.tex:1170–1183,1366–1408`. -/
def fastFinalBin (ε' Kf : ℝ) (limit : ℕ) {j : ℕ} (α : Space j) : ℤ :=
  ⌈Real.logb 2 (Kf * (1 + ∑ l : Fin j, if l.val < limit then |α l| else 0) / ε')⌉ + 1

end Hilbert16.MixedLayers
