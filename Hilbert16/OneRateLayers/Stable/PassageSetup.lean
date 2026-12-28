import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Complexified stable passages

The bounded arguments of a stable passage are the input state and the ordinary
parameters, complexified on a box about zero and the parameter center; the clock
is complexified on the logarithmic sector of the layer passages. The damped
equation `v' = -q v + g(s, v, η)` has no layer profiles, so the passage is
continued along real slow time `s ∈ [0, 1]` for every clock of the sector.
Source: `07-regular.tex:41–45,138–146,398–429`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Complexified bounded stable arguments: input state and ordinary field parameters. -/
abbrev StableBoundedPoint (S : StableSpec) := ℂ × ComplexSpace S.ordinaryDimension

/-- The complex box of bounded stable arguments with the given input and parameter radii
about zero and the parameter center. -/
def stableBoundedBox (S : StableSpec) (inputRadius parameterRadius : ℝ) : Set (StableBoundedPoint S) :=
  {w | ‖w.1‖ < inputRadius ∧ ‖w.2 - complexify S.parameterCenter‖ < parameterRadius}

/-- The complexified bounded arguments of a real kernel argument. -/
def stableBoundedArguments {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) : StableBoundedPoint S :=
  let (_, v, η) := C.layout x
  ((v : ℂ), complexify η)

/-- The real clock of a kernel argument. -/
def stableClock {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (x : Space a) : ℝ :=
  (C.layout x).1

/-- The complexified damped stable field `-q v + g(s, v, η)` at real slow time `s`. -/
def stableComplexField (S : StableSpec) (q : ℂ) (s : ℝ) (v : ℂ) (η : ComplexSpace S.ordinaryDimension) : ℂ :=
  -q * v + S.field.value (Fin.append (Fin.append (fun _ : Fin 1 => (s : ℂ)) (fun _ : Fin 1 => v)) η)

/-- The actual stable passage continued holomorphically in the clock on a
logarithmic sector and in the bounded arguments on the doubled library box.
It is the same function for every compatible certificate and agrees with the
real transfer of every compatible kernel. It is the endpoint at slow time one of
the solution of the damped integral equation along real slow time, which stays
in half the state disk; a wider sector with a unit margin carries the same
holomorphic and bounded function, for Cauchy estimates in the clock.
Source: `07-regular.tex:41–45,82–90,138–146,398–429`. -/
structure StableComplexPassage {S : StableSpec} {N : StableFormalNormalization S}
    (B : StableLibrarySize N) where
  output : ℂ → StableBoundedPoint S → ℂ
  sectorThreshold : ℝ
  sectorSlope : ℝ
  sectorSlope_positive : 0 < sectorSlope
  analytic : AnalyticOnNhd ℂ (Function.uncurry output)
    (clockSector sectorThreshold sectorSlope ×ˢ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
  real_identity : ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S), B.Compatible C →
    ∀ x ∈ K.domain, (K.transfer x : ℂ) = output (stableClock C x : ℂ) (stableBoundedArguments C x)
  real_sector : ∀ q : ℝ, B.threshold < q → (q : ℂ) ∈ clockSector sectorThreshold sectorSlope
  solution : ℂ × StableBoundedPoint S → ℝ → ℂ
  solution_continuous : ContinuousOn (fun x : (ℂ × StableBoundedPoint S) × ℝ => solution x.1 x.2)
    ((clockSector sectorThreshold sectorSlope ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) ×ˢ Icc 0 1)
  solution_equation : ∀ p ∈ clockSector sectorThreshold sectorSlope ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius),
    ∀ s ∈ Icc (0 : ℝ) 1, solution p s = p.2.1 +
      ∫ σ in (0 : ℝ)..s, stableComplexField S p.1 σ (solution p σ) p.2.2
  solution_states : ∀ p ∈ clockSector sectorThreshold sectorSlope ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius),
    ∀ s ∈ Icc (0 : ℝ) 1, ‖solution p s‖ < S.stateRadius / 2
  output_eq : ∀ q w, output q w = solution (q, w) 1
  outerThreshold : ℝ
  outerSlope : ℝ
  outerThreshold_nonneg : 0 ≤ outerThreshold
  outer_analytic : AnalyticOnNhd ℂ (Function.uncurry output)
    (clockSector outerThreshold outerSlope ×ˢ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
  sector_margin : ∀ q ∈ clockSector sectorThreshold sectorSlope,
    Metric.ball q 1 ⊆ clockSector outerThreshold outerSlope
  outputBound : ℝ
  output_bounded : ∀ p ∈ clockSector outerThreshold outerSlope ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius),
    ‖Function.uncurry output p‖ ≤ outputBound

end Hilbert16.OneRateLayers
