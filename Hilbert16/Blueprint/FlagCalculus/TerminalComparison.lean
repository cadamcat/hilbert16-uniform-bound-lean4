import Mathlib.Analysis.Calculus.ContDiff.Defs
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ComplexCorrectionPackage
import Hilbert16.PackageProofs.TerminalCauchyWindows.Components
import Hilbert16.PackageProofs.TerminalWindowLimits.Components
/-!
# Terminal comparison on finite windows

The actual normalized values retain their finite supported defects. Uniform
costs give small unweighted Cauchy corrections after a receding left column.
The two lateral boundary limits then identify the ordinary coefficients;
their common value controls the whole inner wedge, including its sides.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter MeasureTheory
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- The selected terminal domain ends at the middle of the last collar,
where the ordinary coefficient is compared with the normalized value. -/
def terminalInnerSide {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G a} (I : TerminalIsolation G a last earlier)
    (sign : Bool) : Set ℂ :=
  terminalCoupledDomain I.narrowing.geometry sign p ∩
    {z | signedHeight sign z < (I.narrowing.geometry.room sign p).good z.re}

/-- Common quantitative data for one fixed finite terminal calculation.
There is no common time of return to deeper ordinary boxes. Both fixed-path
tail windows and families of different anchored paths are permitted.
Source: 03-separation.tex:1128–1147,1335–1374,1410–1427. -/
structure ControlledTerminalFamily (V : PacketPathSupply C D)
    (p : Fin m) (ell : Space m) (a : ℝ) (last : p.val + 1 = m) where
  selected : ℕ → SelectedCoupledPrefix V p ell
  earlier : ∀ q, EarlierTerminalZero (selected q) a
  isolated : ∀ q, TerminalIsolation (selected q) a last (earlier q)
  anchor : ℕ → ℝ
  anchors_far : Tendsto anchor atTop atTop
  left : ℕ → ℝ
  left_after : ∀ q, (isolated q).left < left q
  backstep : ℝ
  backstep_positive : 0 < backstep
  left_backstep : ∀ q, anchor q - backstep ≤ left q
  window_room : ∀ q, left q + 2 ≤ anchor q
  bound : ℝ
  bound_positive : 0 < bound
  constant_bound : ∀ q, (isolated q).constant ≤ bound
  precision : ℝ
  precision_positive : 0 < precision
  precision_bound : ∀ q, precision ≤ (isolated q).precision
  sourceCount : ℕ
  source_count : ∀ q sign, ((isolated q).next.coupled.packet () sign).sourceCount ≤ sourceCount
  costExponent : ℝ
  costExponent_positive : 0 < costExponent
  cost_growth : ∀ q sign j z, z ∈ terminalInnerSide (isolated q) sign →
    left q < z.re → ((isolated q).source sign j).value z ≠ 0 →
      Real.exp (costExponent * Real.exp z.re) ≤ ((isolated q).source sign j).cost z
  stripHeight : ℝ
  stripHeight_positive : 0 < stripHeight
  strip : ∀ q sign z, z ∈ terminalInnerSide (isolated q) sign →
    left q < z.re → |z.im| ≤ stripHeight
  geometry_bound : ∀ q, (isolated q).narrowing.geometry.constant ≤ bound
  polylogPower : ℕ
  polylog_bound : ∀ q, (isolated q).narrowing.geometry.polylogPower ≤ polylogPower
  bufferPower : ℕ
  buffer_bound : ∀ q, (isolated q).narrowing.geometry.bufferPower ≤ bufferPower
  side_weight_bound : ∀ q, (isolated q).narrowing.geometry.sideWeight ≤ bound
  epsilon : Fin m → ℝ
  epsilon_positive : ∀ j, 0 < epsilon j
  epsilon_fixed : ∀ q j, (isolated q).narrowing.geometry.epsilon j = epsilon j
  geometryError : VanishingModulus
  geometry_error : ∀ q u, (isolated q).narrowing.geometry.commonStart < u →
    (isolated q).narrowing.geometry.error.value u ≤ geometryError.value u
  ordinaryCompact : Set (ComplexSpace n)
  ordinary_compact : IsCompact ordinaryCompact
  coefficient_room : ∀ sign, ordinaryCompact ⊆
    (C.coefficient sign (Function.update ell p a)).domain
  ordinary_range : ∀ q sign z, z ∈ closure (terminalInnerSide (isolated q) sign) →
    left q < z.re → (isolated q).next.test.ordinary.value z ∈ ordinaryCompact

namespace ControlledTerminalFamily

variable (A : ControlledTerminalFamily V p ell a last)

def domain (q : ℕ) : Set ℂ :=
  {z | (∃ sign, z ∈ terminalInnerSide (A.isolated q) sign) ∧ A.left q < z.re}

def window (q : ℕ) : Set ℂ := A.domain q ∩ {z | |z.re - A.anchor q| < 1}

def value (q : ℕ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ terminalCoupledDomain (A.isolated q).narrowing.geometry true p then
    (A.isolated q).value true z
  else (A.isolated q).value false z

def coordinate (q : ℕ) (z : ℂ) : ℂ :=
  (A.isolated q).next.test.path.freeLog z (A.isolated q).lastFree

def source (q : ℕ) : ℂ → ℂ :=
  (A.domain q).indicator (fun z =>
    fderiv ℝ (A.value q) z Complex.I - Complex.I * fderiv ℝ (A.value q) z 1)

def corrected (q : ℕ) (z : ℂ) : ℂ :=
  A.value q z - (Complex.I / 2) * Separation.areaCauchyTransform (A.source q) z

def coefficient (A : ControlledTerminalFamily V p ell a last) (sign : Bool) (t : Space n) : ℂ :=
  (C.coefficient sign (Function.update ell p a)).value (fun j => (t j : ℂ))

end ControlledTerminalFamily

/-- Actual unweighted corrections and the geometry of the last logarithm.
No injectivity of that logarithmic coordinate is assumed. The frontier of a
finite window consists only of its two ends and the actual terminal collars.
Source: 03-separation.tex:1128–1209,1410–1427. -/
structure TerminalCauchyWindows (A : ControlledTerminalFamily V p ell a last) where
  domain_open : ∀ q, IsOpen (A.domain q)
  ray_covered : ∀ q (u : ℝ), A.left q < u → (u : ℂ) ∈ A.domain q
  smooth : ∀ q, ContDiffOn ℝ 1 (A.value q) (A.domain q)
  source_integrable : ∀ q, Integrable (A.source q)
  sourceBound : ℝ
  sourceBound_positive : 0 < sourceBound
  source_bound : ∀ q, ∀ᵐ z, ‖A.source q z‖ ≤ sourceBound
  envelopeAmplitude : ℝ
  envelopeAmplitude_positive : 0 < envelopeAmplitude
  envelope : ∀ q, ∀ᵐ z, ‖A.source q z‖ ≤
    envelopeAmplitude * Separation.stripSourceEnvelope
      (-A.stripHeight) A.stripHeight (A.left q) z
  corrected_holomorphic : ∀ q, DifferentiableOn ℂ (A.corrected q) (A.domain q)
  corrected_continuous : ∀ q, ContinuousOn (A.corrected q) (closure (A.domain q))
  correctionConstant : ℝ
  correctionConstant_positive : 0 < correctionConstant
  correction_bound : ∀ q z, ‖A.corrected q z - A.value q z‖ ≤
    correctionConstant * Real.exp (-A.left q)
  correction_tail : ∀ q, Tendsto (fun z => A.corrected q z - A.value q z)
    (comap Complex.re atTop) (𝓝 0)
  correctedBound : ℝ
  correctedBound_positive : 0 < correctedBound
  corrected_bound : ∀ q z, z ∈ closure (A.domain q) → ‖A.corrected q z‖ ≤ correctedBound
  coordinate_holomorphic : ∀ q, AnalyticOnNhd ℂ (A.coordinate q) (closure (A.window q))
  coordinate_real : ∀ q (u : ℝ), A.left q < u → (A.coordinate q u).im = 0
  window_frontier : ∀ᶠ q in atTop, ∀ z ∈ frontier (A.window q),
    |z.re - A.anchor q| = 1 ∨ ∃ sign,
      z = atHeight sign z.re (((A.isolated q).narrowing.geometry.room sign p).good z.re)
  lateral_covered : ∀ᶠ q in atTop, ∀ sign u, |u - A.anchor q| ≤ 1 →
    atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u) ∈
      closure (A.window q)
  angle_bound : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop,
    ∀ z ∈ closure (A.window q), |(A.coordinate q z).im| ≤ Real.pi / 2 + δ
  lateral_angles : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop, ∀ sign u,
    |u - A.anchor q| ≤ 1 →
    |(A.coordinate q
      (atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u))).im -
        lateralSign sign * (Real.pi / 2)| ≤ δ
  endDistance : ℕ → ℝ
  ends_escape : Tendsto endDistance atTop atTop
  left_end : ∀ᶠ q in atTop, ∀ z ∈ closure (A.window q), z.re = A.anchor q - 1 →
    ∀ w ∈ closure (A.window q), w.re = A.anchor q →
      endDistance q ≤ (A.coordinate q w).re - (A.coordinate q z).re
  right_end : ∀ᶠ q in atTop, ∀ z ∈ closure (A.window q), z.re = A.anchor q + 1 →
    ∀ w ∈ closure (A.window q), w.re = A.anchor q →
      endDistance q ≤ (A.coordinate q z).re - (A.coordinate q w).re

/-- Slow variation is local to each fixed target window. Every individual
ordinary path still returns to the original germ point at infinity.
Source: 03-separation.tex:1148–1166,1410–1427. -/
structure TerminalOrdinaryWindow (A : ControlledTerminalFamily V p ell a last)
    (t : Space n) : Prop where
  target_room : (fun j => (t j : ℂ)) ∈ A.ordinaryCompact
  slow_window : ∀ r ε : ℝ, 0 < r → 0 < ε → ∀ᶠ q in atTop,
    ∀ z ∈ closure (A.domain q), |z.re - A.anchor q| ≤ r →
      ‖(A.isolated q).next.test.ordinary.value z - (fun j => (t j : ℂ))‖ < ε

/-- Both lateral germs give the real limit. Once they have been identified,
the same limit holds throughout the inner wedge and every already used band,
even for targets approaching one of its sides. -/
structure TerminalWindowLimits (A : ControlledTerminalFamily V p ell a last)
    (t : Space n) : Prop where
  real_limits : ∀ sign, Tendsto (fun q => A.value q (A.anchor q))
    atTop (𝓝 (A.coefficient sign t))
  inner_limit : ∀ z : ℕ → ℂ, (∀ q, z q ∈ A.domain q) →
    (∀ q, (z q).re = A.anchor q) →
      Tendsto (fun q => A.value q (z q)) atTop (𝓝 (A.coefficient true t))

namespace Packages

end Packages

/-- Actual ordinary probes on an open real neighborhood, each approaching its
probed value on the fixed windows about the anchors (the source's exponential
return to the germ point is one such probe; only the windows are read). Each
probe comes with one controlled finite terminal calculation, rather than
arbitrary pointwise eventual bounds on unrelated paths.
Source: 03-separation.tex:1148–1166,1198–1209. -/
structure TerminalProbeSupply (V : PacketPathSupply C D)
    (p : Fin m) (ell : Space m) (a : ℝ) (last : p.val + 1 = m) where
  room : Set (Space n)
  room_open : IsOpen room
  contains_germ : b ∈ room
  family : ∀ t ∈ room, ControlledTerminalFamily V p ell a last
  windows : ∀ t ht, TerminalOrdinaryWindow (family t ht) t

end Hilbert16.Blueprint
