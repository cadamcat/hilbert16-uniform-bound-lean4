import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
/-!
# Explicit free paths and buffered angular contours

The continuation rules use only free nodes. A change of ordinary tests can
change dependent logarithms and their current backgrounds, while preserving
the already selected free path.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- All three continuation rules, as identities on the actual complex path.
The boundary tower follows leading children to a terminal free node.
The capped gap is `y (1 - exp (-x / y))` with the same `x = x₀ e^{s - u₀}`
and `y = η Z_k` as the parallel sum `x y / (x + y)` of the source, and `x₀`
calibrated so that the gap is the anchor gap at the anchor. It is entire,
lies between `(1 - e⁻¹) min x y` and `min x y` on the real ray, and its
logarithmic derivative is a convex combination of `1` and `Λ_k`; the parallel
sum has a pole where `x + y = 0`, which lies in later angular ranges. The entire
cap may vanish in later angular ranges; its reciprocal and logarithm are only
controlled on the angular scales of its own node.
Source: 02-flags.tex:288–336 (cap and calibration 305–320; its real, jet and
angular estimates 429–487, 444–447, 524–533). -/
def FreeNodeRule {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (q : ℕ) (P : FreePath F) (B : ℝ) (tuning : Fin k → ℝ) (l : Fin k) : Prop :=
  ((F.freeNode l).val + 1 = m ∧
    ∀ z ∈ P.domain, P.freeLog z l = Complex.exp z ∧
      P.uncappedAnchor (F.freeNode l) = none) ∨
  (∃ next : Fin k, (F.freeNode next).val = (F.freeNode l).val + 1 ∧
    let gap := Real.log (A.scale q (F.freeNode l)) -
      Real.log (A.scale q (F.freeNode next))
    ((¬ ∃ d child, CapOwner A (F.freeNode l) d child) ∧ 0 < gap ∧
      P.uncappedAnchor (F.freeNode l) = some gap ∧
      ∀ z ∈ P.domain, P.freeLog z l = P.freeLog z next +
        (gap : ℂ) * Complex.exp (z - (P.anchor : ℂ))) ∨
    (∃ d child, CapOwner A (F.freeNode l) d child ∧
      0 < tuning l ∧ gap < tuning l * A.scale q (F.freeNode child) ∧
      Real.rpow (P.scale (F.freeNode child) (P.anchor - B)) (-(1 / 4 : ℝ)) ≤ tuning l ∧
      P.uncappedAnchor (F.freeNode l) = none ∧
      let y₀ := tuning l * A.scale q (F.freeNode child)
      let x₀ := y₀ * Real.log (y₀ / (y₀ - gap))
      0 < gap ∧ 0 < x₀ ∧ ∀ z ∈ P.domain,
        let x := (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))
        let y := (tuning l : ℂ) * Complex.exp (P.freeLog z child)
        P.freeLog z l = P.freeLog z next + y * (1 - Complex.exp (-(x / y))))) ∨
  (∃ (length : ℕ) (chain : Fin (length + 1) → Fin m) (terminal : Fin k),
    0 < length ∧ (chain 0).val = (F.freeNode l).val + 1 ∧
    chain (Fin.last length) = F.freeNode terminal ∧
    (∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) ∧
    let tower₀ := (Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)
    let x₀ := Real.log (A.scale q (F.freeNode l)) - tower₀ ^ 2
    0 < x₀ ∧ P.uncappedAnchor (F.freeNode l) = some x₀ ∧
    ∀ z ∈ P.domain,
      P.freeLog z l =
        ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
          (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))

/-- Selected paths through the actual scale anchors, including fixed caps and
an arbitrary requested fixed backstep. Source: 02-flags.tex:288–350. -/
structure ExplicitFlagPaths {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (B : ℝ) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  smallest : Fin m
  smallest_last : smallest.val + 1 = m
  path : ℕ → FreePath F
  backstep : ∀ q, (path q).start < (path q).anchor - B
  anchor_parameter : ∀ q, (path q).anchor =
    Real.log (Real.log (A.scale (subsequence q) smallest))
  anchors_diverge : Tendsto (fun q => (path q).anchor) atTop atTop
  through_anchor : ∀ q i,
    (path q).referenceLog i (path q).anchor = Real.log (A.scale (subsequence q) i)
  background_constant : ∀ q u, (path q).referenceBackground u = A.background (subsequence q)
  dependent_uncapped : ∀ q i, i ∉ Set.range F.freeNode →
    (path q).uncappedAnchor i = none
  tuning : ℕ → Fin k → ℝ
  tuning_zero : ∀ l, Tendsto (fun q => tuning q l) atTop (𝓝 0)
  rules : ∀ q l, FreeNodeRule A (subsequence q) (path q) B (tuning q) l

/-- The broad angular range used before the working sides are selected. -/
def angularRange {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (j : Fin m) (width start : ℝ) : Set ℂ :=
  {z | start < z.re ∧ |z.im| < width / P.rate j z.re}

/-- Uniform bounded finite-jet backgrounds on already selected free paths.
The actual triangular determinations and their Taylor controls are retained;
real boundedness alone supplies no complex control. The angular ranges are
required for the far anchors only, from the member `first` on.
Source: 02-flags.tex:338–364,389–406; far anchors 02-flags.tex:286, 366–372. -/
structure ControlledPathVariations {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths A B) (N : ℕ) where
  path : ℕ → FreePath F
  same_free : ∀ q, (path q).freeLog = (X.path q).freeLog
  same_anchor : ∀ q, (path q).anchor = (X.path q).anchor
  same_exceptional : ∀ q, (path q).uncappedAnchor = (X.path q).uncappedAnchor
  backstep : ∀ q, (path q).start < (path q).anchor - B
  first : ℕ
  width : ℝ
  width_large : 4 ≤ width
  constant : ℝ
  constant_positive : 0 < constant
  determination : ∀ q, Bool → Fin m → BandDetermination (path q)
  background : ℕ → Bool → Fin m → Fin m → ControlledBackground N
  path_domain : ∀ q, first ≤ q → ∀ j,
    angularRange (path q) j width ((path q).anchor - B) ⊆ (path q).domain
  domain : ∀ q, first ≤ q → ∀ sign j,
    angularRange (path q) j width ((path q).anchor - B) ⊆
      (determination q sign j).domain
  background_domain : ∀ q, first ≤ q → ∀ sign j l,
    angularRange (path q) j width ((path q).anchor - B) ⊆
      (background q sign j l).domain
  current_background : ∀ q, first ≤ q → ∀ sign j l, Set.EqOn
    (background q sign j l).value (fun z => (determination q sign j).background z l)
      (angularRange (path q) j width ((path q).anchor - B))
  real_background : ∀ q sign j l u,
    (background q sign j l).reference u = ((path q).referenceBackground u l : ℂ)
  background_bound : ∀ q sign j l, (background q sign j l).constant ≤ constant
  /-- The current backgrounds are holomorphic up to an antiholomorphic defect that
  vanishes on the real ray: `‖∂_u b + i ∂_v b‖ ≤ c |v|` on the actual angular ranges.
  This is the horizontal companion of the vertical Taylor comparison.
  Source: 02-flags.tex:352–364 (controlled determinations), 401–405 (antiholomorphic
  defects of smooth interpolations). -/
  background_defect : ∀ q, first ≤ q → ∀ sign j l, ∃ c : ℝ, ∀ z,
    z ∈ angularRange (path q) j width ((path q).anchor - B) →
      ‖fderiv ℝ (fun w => (determination q sign j).background w l) z 1 +
        Complex.I * fderiv ℝ (fun w => (determination q sign j).background w l) z Complex.I‖ ≤
          c * |z.im|

/-- Real and vertical angular estimates for one fixed finite request: every field of
the path estimates except the horizontal phase, which is derived from them.
Source: 02-flags.tex:366–407,793–835. -/
structure PathEstimatesBase {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (D : Bool → Fin m → BandDetermination P) (N : ℕ) (width start : ℝ) where
  path_domain : ∀ j, angularRange P j width start ⊆ P.domain
  determination_domain : ∀ sign j, angularRange P j width start ⊆ (D sign j).domain
  constant : ℝ
  constant_positive : 0 < constant
  polylogPower : ℕ
  error : VanishingModulus
  positive : ∀ i u, start < u → 1 < P.referenceLog i u ∧ 0 < P.rate i u
  diverges : ∀ i, Tendsto (P.referenceLog i) atTop atTop
  rate_diverges : ∀ i, Tendsto (P.rate i) atTop atTop
  gap_diverges : ∀ i j, i < j → Tendsto (fun u => P.referenceLog i u - P.referenceLog j u)
    atTop atTop
  first_bounds : ∀ i u, start < u →
    P.referenceLog i u / 2 ≤ P.rate i u ∧
      P.rate i u ≤ constant * P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ polylogPower
  gaps : ∀ i j u, i < j → start < u →
    (P.referenceLog i u - P.referenceLog j u) / 2 ≤ P.rate i u - P.rate j u ∧
    P.rate i u - P.rate j u ≤ constant * (P.referenceLog i u - P.referenceLog j u) *
      (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ polylogPower
  rate_order : ∀ i j u, i < j → start < u → P.rate j u < P.rate i u
  adjacent_speed : ∀ (i : Fin m) (h : i.val + 1 < m) u, start < u →
    (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) /
      (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤
        constant * P.rate ⟨i.val + 1, h⟩ u
  jets : ∀ i r u, 0 < r → r ≤ N → start < u →
    ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ ≤
      constant * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ polylogPower
  gap_jets : ∀ i j r u, i < j → 0 < r → r ≤ N → start < u →
    ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog j v : ℝ) : ℂ)) u‖ ≤
      constant * (P.referenceLog i u - P.referenceLog j u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ polylogPower
  second_small : ∀ i u, start < u →
    |deriv (P.rate i) u| ≤ error.value u * (P.rate i u) ^ 2
  angular_real : ∀ sign j i z, j ≤ i → z ∈ angularRange P j width start →
    |((D sign j).logarithm i z).re - P.referenceLog i z.re| ≤ error.value z.re
  angular_imaginary : ∀ sign j i z, j ≤ i → z ∈ angularRange P j width start →
    |((D sign j).logarithm i z).im - z.im * P.rate i z.re| ≤
      error.value z.re * |z.im| * P.rate i z.re
  angular_gap : ∀ sign j i l z, j ≤ i → i < l → z ∈ angularRange P j width start →
    |((D sign j).logarithm i z - (D sign j).logarithm l z).im -
      z.im * (P.rate i z.re - P.rate l z.re)| ≤
        error.value z.re * |z.im| * (P.rate i z.re - P.rate l z.re)
  angular_speed : ∀ sign j i z, j ≤ i → z ∈ angularRange P j width start →
    |fderiv ℝ (fun w => ((D sign j).logarithm i w).im) z Complex.I - P.rate i z.re| ≤
      error.value z.re * P.rate i z.re
  vertical_real_speed : ∀ sign j i z, j ≤ i → z ∈ angularRange P j width start →
    |fderiv ℝ (fun w => ((D sign j).logarithm i w).re) z Complex.I| ≤
      error.value z.re * P.rate i z.re
  vertical_jets : ∀ sign j i r z, j ≤ i → 1 ≤ r → r ≤ 2 →
    z ∈ angularRange P j width start →
    ‖realJet r (fun v => (D sign j).logarithm i ((z.re : ℂ) + Complex.I * v)) z.im‖ ≤
      constant * P.referenceLog i z.re *
        (1 + Real.log (P.referenceLog i z.re)) ^ polylogPower
  vertical_gap_jets : ∀ sign j i l r z, j ≤ i → i < l → 1 ≤ r → r ≤ 2 →
    z ∈ angularRange P j width start →
    ‖realJet r (fun v => (D sign j).logarithm i ((z.re : ℂ) + Complex.I * v) -
      (D sign j).logarithm l ((z.re : ℂ) + Complex.I * v)) z.im‖ ≤
      constant * (P.referenceLog i z.re - P.referenceLog l z.re) *
        (1 + Real.log (P.referenceLog i z.re - P.referenceLog l z.re)) ^ polylogPower
  free_jets : ∀ j l r z, j ≤ F.freeNode l → r ≤ N →
    z ∈ angularRange P j width start →
    ‖realJet r (fun u => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
      Real.exp (constant * P.referenceLog (F.freeNode l) z.re)
  exceptional_error : ℕ → VanishingModulus
  exceptional : ∀ (j : Fin m) (h : 0 < j.val) (power : ℕ) u, start < u →
    Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ u) ≤
      constant * P.enteringExceptional j +
        (exceptional_error power).value u * P.scale j u /
          (1 + P.referenceLog j u) ^ power
  exceptional_speed : ∀ (j : Fin m) (h : 0 < j.val) u,
    start < u → constant < P.enteringExceptional j →
    Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / constant ≤
      P.rate ⟨j.val - 1, by omega⟩ u

/-- Real and angular estimates for one fixed finite request. The start is
explicit and the same determinations will be used to select working rooms.
Besides the real and vertical estimates, far out the horizontal derivative of
the own band phase is at most exponential in the reference logarithm.
Source: 02-flags.tex:352–364,366–407,793–835. -/
structure PathEstimates {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (D : Bool → Fin m → BandDetermination P) (N : ℕ) (width start : ℝ)
    extends PathEstimatesBase P D N width start where
  horizontal_phase : ∀ sign j, ∃ c U : ℝ, ∀ z, z ∈ angularRange P j width start → U < z.re →
    |fderiv ℝ (fun w => ((D sign j).logarithm j w).im) z 1| ≤
      Real.exp (c * P.referenceLog j z.re)

/-- Consecutive band determinations keep the next node's signed phase
within a quarter of the adjacent rate gap. This compares the actual
determinations used on the two bands.
Source: 02-flags.tex:351–364,581–727; 03-separation.tex:86–90. -/
def PathEstimates.BandCompatible {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (_H : PathEstimates P D N width start) (S0 : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (h : j.val + 1 < m) (u : ℝ), S0 < u →
    ∀ t : ℝ, 0 ≤ t → t ≤ 2 / P.rate j u →
      lateralSign sign * ((D sign ⟨j.val + 1, h⟩).logarithm
        ⟨j.val + 1, h⟩ (atHeight sign u t)).im ≤
        lateralSign sign * ((D sign j).logarithm
          ⟨j.val + 1, h⟩ (atHeight sign u t)).im +
          t * (P.rate j u - P.rate ⟨j.val + 1, h⟩ u) / 4

/-- Uniform estimates hold on the full fixed-backstep ranges of a tail of
anchors inside the controlled tail; the common error also tends to zero along
each forward ray. -/
structure UniformPathEstimates {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {J : ℕ}
    (V : ControlledPathVariations X J) (N : ℕ) where
  first : ℕ
  first_after : V.first ≤ first
  estimate : ∀ q, first ≤ q → PathEstimates (V.path q) (V.determination q) N V.width
    ((V.path q).anchor - B)
  constant : ℝ
  constant_positive : 0 < constant
  bound : ∀ q h, (estimate q h).constant ≤ constant
  polylogPower : ℕ
  polylog_bound : ∀ q h, (estimate q h).polylogPower ≤ polylogPower
  error : VanishingModulus
  error_bound : ∀ q h u, (estimate q h).error.value u ≤ error.value u
  exceptional_error : ℕ → VanishingModulus
  exceptional_error_bound : ∀ q h power u,
    ((estimate q h).exceptional_error power).value u ≤ (exceptional_error power).value u

/-- Working geometry retains the supplied determinations on every actual
band, together with room for any specified finite subsequent narrowing.
Small good-contour margins are attained exactly, so geometries built with the
same ceilings share their margins (the fixed angular rooms of one request).
Source: 02-flags.tex:581–727; 04-calculus.tex:44–52. -/
structure ContourConstruction {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimates P D N width start)
    (A K : ℝ) (epsilonCeiling : Fin m → ℝ) where
  geometry : AngularGeometry P
  determination : ∀ sign j, geometry.determination sign j = D sign j
  starts : ∀ sign j, start ≤ (geometry.room sign j).start
  broad_range : ∀ sign j, (geometry.room sign j).domain ⊆ angularRange P j width start
  epsilon_bound : ∀ j, geometry.epsilon j ≤ epsilonCeiling j
  epsilon_eq : ∀ j, epsilonCeiling j ≤ 1 / 2 → geometry.epsilon j = epsilonCeiling j
  side_weight : A ≤ geometry.sideWeight
  side_power : geometry.sidePower = K
  order : N ≤ geometry.jetOrder
  good_lower : ∀ sign j u, (geometry.room sign j).start < u →
    geometry.epsilon j * P.joinCost j u / geometry.constant ≤
      ((D sign j).scale j (atHeight sign u ((geometry.room sign j).good u))).re
  good_later : ∀ sign j i u, j < i → (geometry.room sign j).start < u →
    let comparison := P.scale i u * (geometry.epsilon j + P.rate j u - P.rate i u) / P.rate j u
    comparison / geometry.constant ≤
      ((D sign j).scale i (atHeight sign u ((geometry.room sign j).good u))).re ∧
    ((D sign j).scale i (atHeight sign u ((geometry.room sign j).good u))).re ≤
      geometry.constant * comparison
  derivative_absorption : ∀ (loss decay : ℝ), 0 < decay → ∀ sign j i, j ≤ i →
    ∀ᶠ u in atTop, ∀ z ∈ (geometry.room sign j).domain, z.re = u →
      loss * P.referenceLog i u ≤ decay * ((D sign j).scale j z).re

/-- Uniform contour constants and error moduli over the selected anchor tail.
The rooms still contain the anchors on the first band. -/
structure UniformContourConstruction {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {J N : ℕ}
    {V : ControlledPathVariations X J} (U : UniformPathEstimates V N)
    (weight power : ℝ) (epsilonCeiling : Fin m → ℝ) where
  first : ℕ
  first_after : U.first ≤ first
  construction : ∀ q (h : first ≤ q),
    ContourConstruction (U.estimate q (first_after.trans h)) weight power epsilonCeiling
  constant : ℝ
  constant_positive : 0 < constant
  bound : ∀ q h, (construction q h).geometry.constant ≤ constant
  error : VanishingModulus
  error_bound : ∀ q h u, (construction q h).geometry.error.value u ≤ error.value u
  polylogPower : ℕ
  bufferPower : ℕ
  polylog_bound : ∀ q h, (construction q h).geometry.polylogPower ≤ polylogPower
  buffer_bound : ∀ q h, (construction q h).geometry.bufferPower ≤ bufferPower
  anchor_room : ∀ q h sign j, j.val = 0 →
    ((V.path q).anchor : ℂ) ∈ ((construction q h).geometry.room sign j).domain

end Hilbert16.Blueprint
