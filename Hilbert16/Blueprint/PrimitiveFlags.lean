import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Flag tests of independent passage kernels

Primary clocks are exact affine combinations of flag scales with bounded
ordinary remainders. Their required logarithmic basis nodes are retained.
All other model inputs remain ordinary independent arguments. Kernel jets
are formed in the original ambient argument space before this substitution.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A real independent flag chart, including a genuine saturated reference
sequence. Source: 02-flags.tex:25–49,92–105. -/
structure RealFlagCoordinates {m k : ℕ} (F : FlagSignature m k) (n : ℕ) (b : Space n) where
  ordinaryDomain : Set (Space n)
  ordinary_open : IsOpen ordinaryDomain
  ordinary_contains : b ∈ ordinaryDomain
  freeDomain : Set (Space k)
  free_open : IsOpen freeDomain
  scale : Space (n + k) → Space m
  scale_analytic : AnalyticOnNhd ℝ scale
    {x | (fun j => x (Fin.castAdd k j)) ∈ ordinaryDomain ∧
      (fun j => x (Fin.natAdd n j)) ∈ freeDomain}
  background : Space n → Space m
  background_analytic : AnalyticOnNhd ℝ background ordinaryDomain
  backgroundBound : ℝ
  backgroundBound_positive : 0 < backgroundBound
  background_bounded : ∀ t ∈ ordinaryDomain, ‖background t‖ ≤ backgroundBound
  positive : ∀ t ∈ ordinaryDomain, ∀ S ∈ freeDomain, ∀ i, 0 < scale (Fin.append t S) i
  free_identity : ∀ t ∈ ordinaryDomain, ∀ S ∈ freeDomain, ∀ j,
    scale (Fin.append t S) (F.freeNode j) = S j
  dependency : ∀ t ∈ ordinaryDomain, ∀ S ∈ freeDomain, ∀ i,
    i ∉ Set.range F.freeNode → Real.log (scale (Fin.append t S) i) =
      ∑ j, F.coefficient i j * scale (Fin.append t S) j + background t i
  reference : ℕ → Space (n + k)
  reference_ordinary : ∀ q, (fun j => reference q (Fin.castAdd k j)) ∈ ordinaryDomain
  reference_free : ∀ q, (fun j => reference q (Fin.natAdd n j)) ∈ freeDomain
  ordinary_limit : Tendsto (fun q => fun j => reference q (Fin.castAdd k j)) atTop (𝓝 b)
  flag : FlagSequence F
  flag_saturated : Saturated flag
  reference_scale : ∀ q, flag.scale q = scale (reference q)
  reference_background : ∀ q,
    flag.background q = background (fun j => reference q (Fin.castAdd k j))

def RealFlagCoordinates.domain {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) : Set (Space (n + k)) :=
  {x | (fun j => x (Fin.castAdd k j)) ∈ C.ordinaryDomain ∧
    (fun j => x (Fin.natAdd n j)) ∈ C.freeDomain}

/-- Ordinary arguments have actual analytic representatives and bounded room. -/
structure BoundedOrdinaryInput {n : ℕ} (D : Set (Space n)) where
  value : Space n → ℝ
  analytic : AnalyticOnNhd ℝ value D
  bound : ℝ
  bound_positive : 0 < bound
  bounded : ∀ t ∈ D, |value t| ≤ bound

/-- All participating primary basis nodes and fixed polynomial log factors
have the dependent logarithms required by the primitive theorems.
Source: 06-additive.tex:95–103; 07-regular.tex:16–22; 08-mixed.tex:41–47. -/
structure PrimaryCombination {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) where
  coefficient : Space m
  ordinary : BoundedOrdinaryInput C.ordinaryDomain
  positive_leading : ∃ i, 0 < coefficient i ∧ ∀ j, j < i → coefficient j = 0
  primary_logs : ∀ i, coefficient i ≠ 0 → i ∉ Set.range F.freeNode
  polynomial_logs : ∀ i, coefficient i ≠ 0 → ∀ j,
    F.coefficient i j ≠ 0 → j ∉ Set.range F.freeNode

def PrimaryCombination.eval {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (P : PrimaryCombination C) (x : Space (n + k)) : ℝ :=
  ∑ i, P.coefficient i * C.scale x i + P.ordinary.value (fun j => x (Fin.castAdd k j))

/-- A clock is either a retained primary combination or a bounded ordinary input. -/
inductive ClockExpression {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (r : ℕ) (primary : Fin r → PrimaryCombination C) where
  | primary (i : Fin r)
  | ordinary (value : BoundedOrdinaryInput C.ordinaryDomain)

namespace ClockExpression

variable {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {primary : Fin r → PrimaryCombination C}

def eval : ClockExpression C r primary → Space (n + k) → ℝ
  | .primary i => (primary i).eval
  | .ordinary value => fun x => value.value (fun j => x (Fin.castAdd k j))

def IsPrimary : ClockExpression C r primary → Prop
  | .primary _ => True
  | .ordinary _ => False

end ClockExpression

/-- The first nonzero coefficient of a primary combination is positive and
sits at the node `l`. Source: 08-mixed.tex:105–111. -/
def PrimaryCombination.LeadsAt {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (P : PrimaryCombination C) (l : Fin m) : Prop :=
  0 < P.coefficient l ∧ ∀ j, j < l → P.coefficient j = 0

/-- The ratio geometry of an unbalanced mixed passage: when both clocks are
primary, the auxiliary primary leads after the earlier clock leading node, and
the logarithmic row of that earlier node is the row of the later clock node plus
the row of the auxiliary leading node. A replay keeps these selected affine
formulas instead of tying the auxiliary to a new reference.
Source: 08-mixed.tex:41–47,113–127,1401–1403. -/
def MixedAuxiliaryRows {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {primary : Fin r → PrimaryCombination C}
    (clocks : Fin 2 → ClockExpression C r primary) (aux : Fin r) : Prop :=
  ∀ (p₀ p₁ : Fin r) (l₀ l₁ i : Fin m),
    clocks 0 = .primary p₀ → clocks 1 = .primary p₁ →
    (primary p₀).LeadsAt l₀ → (primary p₁).LeadsAt l₁ → (primary aux).LeadsAt i →
    (l₀ < l₁ → l₀ < i ∧ F.coefficient l₀ = F.coefficient l₁ + F.coefficient i) ∧
    (l₁ < l₀ → l₁ < i ∧ F.coefficient l₁ = F.coefficient l₀ + F.coefficient i)

/-- The actual primary clocks, read through the independent model layout. -/
def PrimitiveCertificate.clock {a : ℕ} {K : ScalarKernel a} (C : PrimitiveCertificate K)
    (j : Fin 2) (x : Space a) : ℝ :=
  match C with
  | .additiveA _ c => let (q, Q, _, _, _, _) := c.layout x; if j = 0 then q else Q
  | .additiveB _ c => let (q, Q, _, _, _, _, _, _) := c.layout x; if j = 0 then q else Q
  | .layer _ c => let (q, _, _, _, _) := c.layout x; if j = 0 then q else 0
  | .stable _ c => let (q, _, _) := c.layout x; if j = 0 then q else 0
  | .mixed _ c => let (L, W, _, _, _, _) := c.layout x; if j = 0 then L else W

/-- Erasing only clock slots leaves every other independent model argument. -/
def PrimitiveCertificate.withoutClocks {a : ℕ} {K : ScalarKernel a}
    (C : PrimitiveCertificate K) (x : Space a) : Space a :=
  match C with
  | .additiveA _ c => let (_, _, δ, χ, v, η) := c.layout x; c.layout.symm (0, 0, δ, χ, v, η)
  | .additiveB _ c => let (_, _, δ, χ, e, d, z, η) := c.layout x
                     c.layout.symm (0, 0, δ, χ, e, d, z, η)
  | .layer _ c => let (_, e, d, z, η) := c.layout x; c.layout.symm (0, e, d, z, η)
  | .stable _ c => let (_, v, η) := c.layout x; c.layout.symm (0, v, η)
  | .mixed _ c => let (_, _, e, d, z, η) := c.layout x; c.layout.symm (0, 0, e, d, z, η)

/-- An admitted independent flag substitution of one actual kernel. -/
structure PrimitiveFlagMap {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
    {b : Space n} (model : PrimitiveCertificate K) (C : RealFlagCoordinates F n b) where
  primaryCount : ℕ
  primary : Fin primaryCount → PrimaryCombination C
  arguments : Space (n + k) → Space a
  arguments_analytic : AnalyticOnNhd ℝ arguments C.domain
  admitted : ∀ x ∈ C.domain, arguments x ∈ K.domain
  clockExpression : Fin 2 → ClockExpression C primaryCount primary
  clock_identity : ∀ x ∈ C.domain, ∀ j,
    model.clock j (arguments x) = (clockExpression j).eval x
  boundedArguments : Space n → Space a
  bounded_analytic : AnalyticOnNhd ℝ boundedArguments C.ordinaryDomain
  bounded_identity : ∀ x ∈ C.domain,
    model.withoutClocks (arguments x) = boundedArguments (fun j => x (Fin.castAdd k j))
  large_clock_regime :
    let c₀ := fun q => model.clock 0 (arguments (C.reference q))
    let c₁ := fun q => model.clock 1 (arguments (C.reference q))
    match model with
    | .additiveA _ _ | .additiveB _ _ =>
      (clockExpression 1).IsPrimary ∧ Tendsto (fun q => c₁ q / c₀ q) atTop atTop ∧
      ((Tendsto c₀ atTop atTop ∧ (clockExpression 0).IsPrimary) ∨
        ∃ q₀ : ℝ, 1 < q₀ ∧ Tendsto c₀ atTop (𝓝 q₀))
    | .layer _ _ | .stable _ _ => (clockExpression 0).IsPrimary ∧ Tendsto c₀ atTop atTop
    | .mixed S _ => (clockExpression 0).IsPrimary ∧ (clockExpression 1).IsPrimary ∧
      Tendsto c₀ atTop atTop ∧ Tendsto c₁ atTop atTop ∧
      (S.damped = false → Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 S.slopeLimit)) ∧
      ((Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 0) ∨
        Tendsto (fun q => c₁ q / c₀ q) atTop atTop) →
        ∃ r : Fin primaryCount,
          (∀ q, (primary r).eval (C.reference q) = max (c₀ q) (c₁ q) / min (c₀ q) (c₁ q)) ∨
            MixedAuxiliaryRows clockExpression r)

/-- The packet is tied to an actual ambient kernel jet along the admitted
substitution. Its domain must contain a tail of the original real anchors. -/
structure PrimitivePacketConstruction {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} (A : PrimitiveFlagMap model C)
    (word : List (Fin a)) where
  Tag : Type
  core : PacketCore Tag F n b
  data : PacketData core
  chart_domain : core.realDomain ⊆ C.domain
  scale_identity : ∀ x hx i,
    Real.exp (core.realLogarithm x hx i).value.re = C.scale x i
  background_identity : ∀ x hx i,
    (core.realBackground x hx i).value = (C.background (fun j => x (Fin.castAdd k j)) i : ℂ)
  reference_covered : ∀ᶠ q in atTop, C.reference q ∈ core.realDomain
  actual_jet : ∀ x hx, (core.realCentral x hx).value =
    (independentJet word K.transfer (A.arguments x) : ℂ)

end Hilbert16.Blueprint
