import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
/-!
# Independent scalar passage models

Each certificate identifies an actual normalized ODE on its independent
arguments. A label alone does not identify a passage class. Clock ratios in
the homogeneous generator and layers are exact; bounded field copies remain
independent until physical graph ties are imposed.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A bounded holomorphic field on a larger complex box, with a real scalar
restriction. Different argument roles are kept in separate coordinate slots. -/
structure BoundedAnalyticField (a : ℕ) where
  domain : Set (ComplexSpace a)
  domain_open : IsOpen domain
  value : ComplexSpace a → ℂ
  analytic : AnalyticOnNhd ℂ value domain
  bound : ℝ
  bound_positive : 0 < bound
  bounded : ∀ z ∈ domain, ‖value z‖ ≤ bound
  real_values : ∀ x : Space a, (fun j => (x j : ℂ)) ∈ domain →
    (value (fun j => (x j : ℂ))).im = 0

def complexify {a : ℕ} (x : Space a) : ComplexSpace a := fun j => (x j : ℂ)

def BoundedAnalyticField.realValue {a : ℕ} (g : BoundedAnalyticField a)
    (x : Space a) : ℝ := (g.value (fun j => (x j : ℂ))).re

/-- Rational slow profiles, with zero powers separated as ordinary inputs. -/
structure SlowProfileList where
  count : ℕ
  exponent : Fin count → ℚ
  nonzero : ∀ j, exponent j ≠ 0

/-- A discrete positive charge unit has been absorbed into these integer weights. -/
structure ChargeList where
  count : ℕ
  weight : Fin count → ℕ
  positive : ∀ j, 0 < weight j

/-- Two independent clocks, a logarithmic correction, slow amplitudes, input
state, and ordinary field parameters. -/
abbrev AdditiveAArguments (s p : ℕ) := ℝ × ℝ × ℝ × Space s × ℝ × Space p

abbrev AdditiveBArguments (s e h p : ℕ) :=
  ℝ × ℝ × ℝ × Space s × Space e × Space h × ℝ × Space p

/-- Endpoint layers on a normalized slow interval. -/
abbrev LayerArguments (e h p : ℕ) := ℝ × Space e × Space h × ℝ × Space p

abbrev StableArguments (p : ℕ) := ℝ × ℝ × Space p

/-- Two clocks remain independent even when their ratio is bounded. -/
abbrev MixedArguments (e h p : ℕ) := ℝ × ℝ × Space e × Space h × ℝ × Space p

def slowProfiles (S : SlowProfileList) (q Q w : ℝ) (χ : Space S.count) : Space S.count :=
  fun j => χ j * Real.rpow (if S.exponent j < 0 then w / q else w / Q) (S.exponent j : ℝ)

def action (q δ w : ℝ) : ℝ := w + δ * q * Real.log (w / q)

def additiveLeftProfiles (E : ChargeList) (β : Fin E.count → ℚ)
    (q δ w : ℝ) (e : Space E.count) : Space E.count :=
  fun j => e j * Real.rpow (w / q) (β j : ℝ) *
    Real.exp (-(E.weight j : ℝ) * (action q δ w - q))

def additiveRightProfiles (H : ChargeList) (ν : Fin H.count → ℚ)
    (q Q δ w : ℝ) (d : Space H.count) : Space H.count :=
  fun j => d j * Real.rpow (w / Q) (ν j : ℝ) *
    Real.exp (-(H.weight j : ℝ) * (Q - action q δ w))

/-- Analytic input room for the additive damped model. The state and ordinary
field inputs are separate from the clock/profile arguments.
Source: 06-additive.tex:28–61,81–103. -/
structure AdditiveASpec where
  slow : SlowProfileList
  ordinaryDimension : ℕ
  field : BoundedAnalyticField (slow.count + 1 + ordinaryDimension)
  stateRadius : ℝ
  stateRadius_positive : 0 < stateRadius
  parameterCenter : Space ordinaryDimension
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  larger_room : ∀ (X : ComplexSpace slow.count) (v : ℂ) (η : ComplexSpace ordinaryDimension),
    ‖X‖ < profileRadius → ‖v‖ < stateRadius →
    ‖η - complexify parameterCenter‖ < parameterRadius →
      Fin.append (Fin.append X (fun _ : Fin 1 => v)) η ∈ field.domain
  zero_profiles : ∀ (v : ℂ) (η : ComplexSpace ordinaryDimension),
    ‖v‖ < stateRadius → ‖η - complexify parameterCenter‖ < parameterRadius →
    field.value (Fin.append (Fin.append 0 (fun _ : Fin 1 => v)) η) = 0
  sign : ℝ
  sign_choice : sign = -1 ∨ sign = 1

/-- A certificate of the actual additive ODE, including its analytic endpoint
and a nonempty independent input range. Source: 06-additive.tex:35–103,129–170. -/
structure AdditiveACertificate {a : ℕ} (K : ScalarKernel a) (S : AdditiveASpec) where
  kind_eq : K.kind = .additive
  layout : Space a ≃L[ℝ] AdditiveAArguments S.slow.count S.ordinaryDimension
  threshold : ℝ
  threshold_large : 1 < threshold
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_small : amplitude < min S.profileRadius (min S.stateRadius (1 / 4))
  parameterSlack : ℝ
  parameterSlack_positive : 0 < parameterSlack
  parameterSlack_small : parameterSlack < S.parameterRadius
  outerEndpoint : Space a → ℝ
  endpoint_analytic : AnalyticOnNhd ℝ outerEndpoint K.domain
  endpoint : ∀ x ∈ K.domain,
    let (q, Q, δ, _, _, _) := layout x
    q < outerEndpoint x ∧ action q δ (outerEndpoint x) = Q
  admitted : ∀ (x : Space a),
    let (q, Q, δ, χ, v, η) := layout x
    x ∈ K.domain ↔ threshold < q ∧ 4 * q < Q ∧ |δ| < amplitude ∧ ‖χ‖ < amplitude ∧
      |v| < amplitude ∧ ‖η - S.parameterCenter‖ < parameterSlack
  input_identity : ∀ x ∈ K.domain,
    let (_, _, _, _, v, _) := layout x
    K.input x = v
  trajectory_room : ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |K.solution x t| < S.stateRadius
  field_identity : ∀ x t v, (x, t, v) ∈ K.stateDomain → x ∈ K.domain →
    let (q, Q, δ, χ, _, η) := layout x
    let w := if S.sign = -1 then q + t * (outerEndpoint x - q)
      else outerEndpoint x - t * (outerEndpoint x - q)
    K.field (x, t, v) = (-S.sign) * (outerEndpoint x - q) *
      (S.sign * (1 + δ * q / w) * v +
        S.field.realValue (Fin.append
          (Fin.append (slowProfiles S.slow q Q w χ) (fun _ : Fin 1 => v)) η) / w)

/-- Residual additive fields vanish when both endpoint-layer tuples vanish.
Source: 06-additive.tex:62–79. -/
structure AdditiveBSpec where
  slow : SlowProfileList
  left : ChargeList
  right : ChargeList
  leftPower : Fin left.count → ℚ
  rightPower : Fin right.count → ℚ
  ordinaryDimension : ℕ
  field : BoundedAnalyticField (slow.count + left.count + right.count + 1 + ordinaryDimension)
  stateCenter : ℝ
  stateRadius : ℝ
  stateRadius_positive : 0 < stateRadius
  parameterCenter : Space ordinaryDimension
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  larger_room : ∀ (X : ComplexSpace slow.count) (E : ComplexSpace left.count)
    (H : ComplexSpace right.count) (z : ℂ) (η : ComplexSpace ordinaryDimension),
    ‖X‖ < profileRadius → ‖E‖ < profileRadius → ‖H‖ < profileRadius →
    ‖z - (stateCenter : ℂ)‖ < stateRadius →
    ‖η - complexify parameterCenter‖ < parameterRadius →
      Fin.append (Fin.append (Fin.append (Fin.append X E) H) (fun _ : Fin 1 => z)) η ∈
        field.domain
  zero_fast : ∀ (X : ComplexSpace slow.count) (z : ℂ) (η : ComplexSpace ordinaryDimension),
    ‖X‖ < profileRadius → ‖z - (stateCenter : ℂ)‖ < stateRadius →
    ‖η - complexify parameterCenter‖ < parameterRadius →
    field.value
      (Fin.append (Fin.append (Fin.append (Fin.append X 0) 0) (fun _ : Fin 1 => z)) η) = 0

/-- The residual additive output is the actual forward flow, with no endpoint
or parameter ties imposed on its independent arguments. -/
structure AdditiveBCertificate {a : ℕ} (K : ScalarKernel a) (S : AdditiveBSpec) where
  kind_eq : K.kind = .additive
  layout : Space a ≃L[ℝ] AdditiveBArguments
    S.slow.count S.left.count S.right.count S.ordinaryDimension
  threshold : ℝ
  threshold_large : 1 < threshold
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_small : amplitude < min S.profileRadius (1 / 4)
  inputRadius : ℝ
  inputRadius_positive : 0 < inputRadius
  inputRadius_small : inputRadius < S.stateRadius
  parameterSlack : ℝ
  parameterSlack_positive : 0 < parameterSlack
  parameterSlack_small : parameterSlack < S.parameterRadius
  outerEndpoint : Space a → ℝ
  endpoint_analytic : AnalyticOnNhd ℝ outerEndpoint K.domain
  endpoint : ∀ x ∈ K.domain,
    let (q, Q, δ, _, _, _, _, _) := layout x
    q < outerEndpoint x ∧ action q δ (outerEndpoint x) = Q
  admitted : ∀ x : Space a,
    let (q, Q, δ, χ, e, d, z, η) := layout x
    x ∈ K.domain ↔ threshold < q ∧ 4 * q < Q ∧ |δ| < amplitude ∧ ‖χ‖ < amplitude ∧
      ‖e‖ < amplitude ∧ ‖d‖ < amplitude ∧ |z - S.stateCenter| < inputRadius ∧
      ‖η - S.parameterCenter‖ < parameterSlack
  input_identity : ∀ x ∈ K.domain,
    let (_, _, _, _, _, _, z, _) := layout x
    K.input x = z
  trajectory_room : ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |K.solution x t - S.stateCenter| < S.stateRadius
  field_identity : ∀ x t z, (x, t, z) ∈ K.stateDomain → x ∈ K.domain →
    let (q, Q, δ, χ, e, d, _, η) := layout x
    let w := q + t * (outerEndpoint x - q)
    K.field (x, t, z) = (outerEndpoint x - q) *
      S.field.realValue (Fin.append (Fin.append (Fin.append
        (Fin.append (slowProfiles S.slow q Q w χ)
          (additiveLeftProfiles S.left S.leftPower q δ w e))
            (additiveRightProfiles S.right S.rightPower q Q δ w d)) (fun _ : Fin 1 => z)) η)

/-- A regular base flow is supplied on a larger fixed state/parameter room.
Source: 07-regular.tex:29–40,68–81. -/
structure RegularBaseFlow (p : ℕ) where
  stateCenter : ℝ
  stateRadius : ℝ
  stateRadius_positive : 0 < stateRadius
  parameterCenter : Space p
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  stateBound : ℝ
  stateBound_positive : 0 < stateBound
  stateSlack : ℝ
  stateSlack_positive : 0 < stateSlack
  field : BoundedAnalyticField (1 + 1 + p)
  field_room : ∀ (t z : ℂ) (η : ComplexSpace p),
    (∃ r ∈ Set.Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < stateSlack) →
    ‖z - (stateCenter : ℂ)‖ < stateBound → ‖η - complexify parameterCenter‖ < parameterRadius →
    Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η ∈ field.domain
  flow : Space p × ℝ × ℝ → ℝ
  largerDomain : Set (Space p × ℝ × ℝ)
  larger_open : IsOpen largerDomain
  flow_analytic : AnalyticOnNhd ℝ flow largerDomain
  room : ∀ η z t, ‖η - parameterCenter‖ < parameterRadius →
    |z - stateCenter| < stateRadius → t ∈ Set.Icc (0 : ℝ) 1 →
    (η, t, z) ∈ largerDomain
  trajectory_room : ∀ η z t, (η, t, z) ∈ largerDomain →
    |flow (η, t, z) - stateCenter| + stateSlack < stateBound
  initial : ∀ η z, (η, 0, z) ∈ largerDomain → flow (η, 0, z) = z
  solution : ∀ η z t, (η, t, z) ∈ largerDomain →
    HasDerivAt (fun s => flow (η, s, z))
      (field.realValue (Fin.append
        (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => flow (η, t, z))) η)) t
  regular : ∀ η z t, (η, t, z) ∈ largerDomain →
    deriv (fun v => flow (η, t, v)) z ≠ 0

/-- One-rate endpoint-layer fields. Source: 07-regular.tex:24–40. -/
structure LayerSpec where
  left : ChargeList
  right : ChargeList
  ordinaryDimension : ℕ
  base : RegularBaseFlow ordinaryDimension
  field : BoundedAnalyticField (1 + left.count + right.count + 1 + ordinaryDimension)
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  zero_layers : ∀ (t z : ℂ) (η : ComplexSpace ordinaryDimension),
    field.value (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) 0) 0) (fun _ : Fin 1 => z)) η) = 0
  larger_room : ∀ (t z : ℂ) (E : ComplexSpace left.count)
    (H : ComplexSpace right.count) (η : ComplexSpace ordinaryDimension),
    (∃ r ∈ Set.Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < base.stateSlack) →
    ‖E‖ < profileRadius → ‖H‖ < profileRadius →
    ‖z - (base.stateCenter : ℂ)‖ < base.stateBound →
    ‖η - complexify base.parameterCenter‖ < base.parameterRadius →
    Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η ∈ field.domain

def layerProfiles (E : ChargeList) (q t : ℝ) (e : Space E.count) : Space E.count :=
  fun j => e j * Real.exp (-(E.weight j : ℝ) * q * t)

/-- The regular flow with endpoint layers, on a full independent input box. -/
structure LayerCertificate {a : ℕ} (K : ScalarKernel a) (S : LayerSpec) where
  kind_eq : K.kind = .oneRate
  layout : Space a ≃L[ℝ] LayerArguments S.left.count S.right.count S.ordinaryDimension
  threshold : ℝ
  threshold_positive : 0 < threshold
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_small : amplitude < S.profileRadius
  inputRadius : ℝ
  inputRadius_positive : 0 < inputRadius
  inputRadius_small : inputRadius < S.base.stateRadius
  parameterSlack : ℝ
  parameterSlack_positive : 0 < parameterSlack
  parameterSlack_small : parameterSlack < S.base.parameterRadius
  admitted : ∀ x : Space a,
    let (q, e, d, z, η) := layout x
    x ∈ K.domain ↔ threshold < q ∧ ‖e‖ < amplitude ∧ ‖d‖ < amplitude ∧
      |z - S.base.stateCenter| < inputRadius ∧ ‖η - S.base.parameterCenter‖ < parameterSlack
  input_identity : ∀ x ∈ K.domain,
    let (_, _, _, z, _) := layout x
    K.input x = z
  trajectory_room : ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |K.solution x t - S.base.stateCenter| < S.base.stateBound
  field_identity : ∀ x t z, (x, t, z) ∈ K.stateDomain → x ∈ K.domain →
    let (q, e, d, _, η) := layout x
    K.field (x, t, z) = S.base.field.realValue
      (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η) +
      q * S.field.realValue (Fin.append (Fin.append (Fin.append
        (Fin.append (fun _ : Fin 1 => t) (layerProfiles S.left q t e))
          (layerProfiles S.right q (1 - t) d)) (fun _ : Fin 1 => z)) η)

/-- A stable generator with bounded slow forcing. Source: 07-regular.tex:41–45. -/
structure StableSpec where
  ordinaryDimension : ℕ
  field : BoundedAnalyticField (1 + 1 + ordinaryDimension)
  stateRadius : ℝ
  stateRadius_positive : 0 < stateRadius
  parameterCenter : Space ordinaryDimension
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  timeSlack : ℝ
  timeSlack_positive : 0 < timeSlack
  larger_room : ∀ (t v : ℂ) (η : ComplexSpace ordinaryDimension),
    (∃ r ∈ Set.Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < timeSlack) →
    ‖v‖ < stateRadius → ‖η - complexify parameterCenter‖ < parameterRadius →
    Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)) η ∈ field.domain

structure StableCertificate {a : ℕ} (K : ScalarKernel a) (S : StableSpec) where
  kind_eq : K.kind = .oneRate
  layout : Space a ≃L[ℝ] StableArguments S.ordinaryDimension
  threshold : ℝ
  threshold_positive : 0 < threshold
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_small : amplitude < S.stateRadius
  parameterSlack : ℝ
  parameterSlack_positive : 0 < parameterSlack
  parameterSlack_small : parameterSlack < S.parameterRadius
  admitted : ∀ x : Space a,
    let (q, v, η) := layout x
    x ∈ K.domain ↔ threshold < q ∧ |v| < amplitude ∧
      ‖η - S.parameterCenter‖ < parameterSlack
  input_identity : ∀ x ∈ K.domain,
    let (_, v, _) := layout x
    K.input x = v
  trajectory_room : ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |K.solution x t| < S.stateRadius
  field_identity : ∀ x t v, (x, t, v) ∈ K.stateDomain → x ∈ K.domain →
    let (q, _, η) := layout x
    K.field (x, t, v) = -q * v + S.field.realValue
      (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)) η)

/-- Affine-in-slope layer rates with a designated fast subset. -/
structure MixedRateList where
  count : ℕ
  intercept : Fin count → ℚ
  slope : Fin count → ℚ
  fast : Finset (Fin count)

def MixedRateList.rate (R : MixedRateList) (c : ℝ) (j : Fin R.count) : ℝ :=
  (R.intercept j : ℝ) + (R.slope j : ℝ) * c

def mixedProfiles (R : MixedRateList) (L W t : ℝ) (e : Space R.count) : Space R.count :=
  fun j => e j * Real.exp (-R.rate (W / L) j * L * t)

/-- The two mixed models, with the exact clock ratio in every layer and
homogeneous term. Source: 08-mixed.tex:3–65. -/
structure MixedSpec where
  damped : Bool
  left : MixedRateList
  right : MixedRateList
  ordinaryDimension : ℕ
  field : BoundedAnalyticField (left.count + right.count + 1 + ordinaryDimension)
  slopeLimit : ℝ
  slopeLimit_nonnegative : 0 ≤ slopeLimit
  fastLower : ℝ
  fastLower_positive : 0 < fastLower
  damped_rates : damped = true →
    (∀ j, left.slope j = 0 ∧ 0 < left.intercept j ∧ j ∈ left.fast) ∧
    (∀ j, right.slope j = 0 ∧ 0 < right.intercept j ∧ j ∈ right.fast)
  positive_limit_rates : damped = false → 0 < slopeLimit →
    (∀ j, 0 < left.rate slopeLimit j) ∧ (∀ j, 0 < right.rate slopeLimit j)
  zero_limit_rates : damped = false → slopeLimit = 0 →
    (∀ j, 0 ≤ left.intercept j ∧ (left.intercept j = 0 → 0 < left.slope j)) ∧
    (∀ j, 0 ≤ right.intercept j ∧ (right.intercept j = 0 → 0 < right.slope j))
  fast_rates : (∀ j ∈ left.fast, fastLower ≤ left.rate slopeLimit j) ∧
    (∀ j ∈ right.fast, fastLower ≤ right.rate slopeLimit j)
  stateCenter : ℝ
  damped_center : damped = true → stateCenter = 0
  stateRadius : ℝ
  stateRadius_positive : 0 < stateRadius
  parameterCenter : Space ordinaryDimension
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  larger_room : ∀ (E : ComplexSpace left.count) (H : ComplexSpace right.count)
    (z : ℂ) (η : ComplexSpace ordinaryDimension),
    ‖E‖ < profileRadius → ‖H‖ < profileRadius →
    ‖z - (stateCenter : ℂ)‖ < stateRadius →
    ‖η - complexify parameterCenter‖ < parameterRadius →
      Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η ∈ field.domain
  fast_vanishing : ∀ (E : ComplexSpace left.count) (H : ComplexSpace right.count)
    (z : ℂ) (η : ComplexSpace ordinaryDimension),
    ‖E‖ < profileRadius → ‖H‖ < profileRadius →
    ‖z - (stateCenter : ℂ)‖ < stateRadius →
    ‖η - complexify parameterCenter‖ < parameterRadius →
    (∀ j ∈ left.fast, E j = 0) → (∀ j ∈ right.fast, H j = 0) →
      field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) = 0

/-- A full independent family for the mixed normalized ODE. Other bounded
field parameters are not replaced by the clock ratio.
Source: 08-mixed.tex:8–39,209–343. -/
structure MixedCertificate {a : ℕ} (K : ScalarKernel a) (S : MixedSpec) where
  kind_eq : K.kind = .mixed
  layout : Space a ≃L[ℝ] MixedArguments S.left.count S.right.count S.ordinaryDimension
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_small : amplitude < S.profileRadius
  inputRadius : ℝ
  inputRadius_positive : 0 < inputRadius
  inputRadius_small : inputRadius < S.stateRadius
  parameterSlack : ℝ
  parameterSlack_positive : 0 < parameterSlack
  parameterSlack_small : parameterSlack < S.parameterRadius
  maxSlope : ℝ
  maxSlope_large : S.slopeLimit + 1 < maxSlope
  admitted : ∀ x : Space a,
    let (L, W, e, d, z, η) := layout x
    x ∈ K.domain ↔ 0 < L ∧ 0 < W ∧
      (S.damped = false → W / L < maxSlope) ∧
      (∀ j, 0 < S.left.rate (W / L) j) ∧ (∀ j, 0 < S.right.rate (W / L) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate (W / L) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate (W / L) j) ∧
      ‖e‖ < amplitude ∧ ‖d‖ < amplitude ∧ |z - S.stateCenter| < inputRadius ∧
      ‖η - S.parameterCenter‖ < parameterSlack
  input_identity : ∀ x ∈ K.domain,
    let (_, _, _, _, z, _) := layout x
    K.input x = z
  trajectory_room : ∀ x ∈ K.domain, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |K.solution x t - S.stateCenter| < S.stateRadius
  field_identity : ∀ x t z, (x, t, z) ∈ K.stateDomain → x ∈ K.domain →
    let (L, W, e, d, _, η) := layout x
    K.field (x, t, z) = (if S.damped then -W * z else 0) +
      L * S.field.realValue (Fin.append (Fin.append (Fin.append
        (mixedProfiles S.left L W t e) (mixedProfiles S.right L W (1 - t) d))
          (fun _ : Fin 1 => z)) η)

/-- A terminal kernel carries an actual normal-form certificate. -/
inductive PrimitiveCertificate {a : ℕ} (K : ScalarKernel a) : Type
  | additiveA (S : AdditiveASpec) (certificate : AdditiveACertificate K S)
  | additiveB (S : AdditiveBSpec) (certificate : AdditiveBCertificate K S)
  | layer (S : LayerSpec) (certificate : LayerCertificate K S)
  | stable (S : StableSpec) (certificate : StableCertificate K S)
  | mixed (S : MixedSpec) (certificate : MixedCertificate K S)

end Hilbert16.Blueprint

