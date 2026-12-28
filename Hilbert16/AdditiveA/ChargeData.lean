import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Charge data of an additive passage

For one kernel of an additive model (damped or residual), the data fixed before
any flag chart from which its canonical terminal packets are built:

* the word jets of the transfer as holomorphic functions of the inner clock `q`,
  the outer clock `Q` and the bounded arguments, of polynomial growth in `|Q|`, on
  a neighbourhood of fixed width of both lateral clock rooms and of the bounded
  room (the jet room), so that they have Cauchy estimates on the rooms themselves;
* on the fringe of the outer clock, their finite charge expansion through any
  charge budget: powers of the exact charge shift `P = exp (-(Q - q))`, finitely
  many explicit prefactors `q^{α/d} Q^{β/d} (log q)^e (log Q)^f`, and the outer
  kernels as optimal polynomials in `Q⁻¹` whose coefficients contain the inner
  kernels at `q` taken at a finite outer anchor `R` of the size of `|Q|`, with
  remainder `C (|Q|^C |P|^{K+1} + e^{-c|Q|})`;
* the two retirements of the anchor: the optimal `q⁻¹` series of the inner
  kernels (exponential accuracy in `|q|`), or the positive-profile Taylor
  expansion with infinite-anchor jets (accuracy a power of the profile ratios and
  of the anchor);
* the canonical formal coefficients, holomorphic in the bounded arguments,
  Gevrey in `Q⁻¹` and `q⁻¹` and convergent in the five analytic small
  arguments; for a bounded inner clock, the formal coefficients in `Q^{-1/d}` and
  `Q^{-1/d} log Q` reached at the outer retirement with power accuracy.

The small analytic arguments `(q/Q)^{1/d}`, `(q/Q)^{1/d} log (Q/q)`,
`Q^{-1/d} log Q`, `Q^{-1/d} log q`, `q^{-1/d} log q` are kept as independent
variables on a fixed polydisc, so that each can be Taylor-extracted at its own
first index while the anchor stays frozen.

Source: `06-additive.tex:1065–1208` (finite charge expansion),
`06-additive.tex:1209–1434` (dispersal and retirement).
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {a : ℕ}

/-- The two additive kernel models. -/
def IsAdditiveModel {K : ScalarKernel a} : PrimitiveCertificate K → Prop
  | .additiveA _ _ => True
  | .additiveB _ _ => True
  | _ => False

/-- The inner room of one lateral determination: real part beyond the threshold
and argument in the half-plane of the determination enlarged by a fixed angle. -/
def additiveInnerRoom (threshold angle : ℝ) (upper : Bool) : Set ℂ :=
  {q | threshold < q.re ∧ -(angle * q.re) < (if upper then q.im else -q.im)}

/-- The jet room of charge data on one lateral determination: clock pairs within `margin` of
the lateral clock room and bounded arguments within `margin` of the bounded room `room`.
Around every point of the clock room and the bounded room the ball of radius `margin` lies in
it. Source: `06-additive.tex:129–163,1197–1208`. -/
def additiveJetRoom (margin threshold slope angle : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) : Set (ℂ × ℂ × ComplexSpace a) :=
  {p | (p.1, p.2.1) ∈ Metric.thickening margin (additiveAClockRoom threshold slope angle upper) ∧
    p.2.2 ∈ Metric.thickening margin room}

/-- The clock room and the bounded room lie in the jet room of positive margin. -/
theorem subset_additiveJetRoom {margin : ℝ} (hmargin : 0 < margin) (threshold slope angle : ℝ)
    (room : Set (ComplexSpace a)) (upper : Bool) :
    {p : ℂ × ℂ × ComplexSpace a |
        (p.1, p.2.1) ∈ additiveAClockRoom threshold slope angle upper ∧ p.2.2 ∈ room} ⊆
      additiveJetRoom margin threshold slope angle room upper :=
  fun _ hp => ⟨Metric.self_subset_thickening hmargin _ hp.1,
    Metric.self_subset_thickening hmargin _ hp.2⟩

/-- The complex rational power `z^{j/d}` (principal branch). -/
def chargePower (d : ℕ) (j : ℤ) (z : ℂ) : ℂ := z ^ ((j : ℂ) / d)

/-- The explicit prefactor `q^{α/d} Q^{β/d} (log q)^e (log Q)^f` of the index
`π = (α, β, e, f)`. Source: `06-additive.tex:1173–1196`. -/
def chargePrefactor (d : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (q Q : ℂ) : ℂ :=
  chargePower d π.1 q * chargePower d π.2.1 Q * Complex.log q ^ π.2.2.1 *
    Complex.log Q ^ π.2.2.2

/-- The prefactor `Q^{β/d} (log Q)^f` of a bounded inner clock. -/
def chargeBoundedPrefactor (d : ℕ) (π : ℤ × ℕ) (Q : ℂ) : ℂ :=
  chargePower d π.1 Q * Complex.log Q ^ π.2

/-- The five analytic small arguments of a large inner clock: `(q/Q)^{1/d}`,
`(q/Q)^{1/d} log (Q/q)`, `Q^{-1/d} log Q`, `Q^{-1/d} log q`, `q^{-1/d} log q`
(the generators `0, 3, 4, 5, 6` of `AdditiveATerminalData.largeGenerator`).
Source: `06-additive.tex:1212–1252`. -/
def chargeArguments (d : ℕ) (q Q : ℂ) : Fin 5 → ℂ :=
  ![chargePower d 1 q * chargePower d (-1) Q,
    chargePower d 1 q * chargePower d (-1) Q * (Complex.log Q - Complex.log q),
    chargePower d (-1) Q * Complex.log Q,
    chargePower d (-1) Q * Complex.log q,
    chargePower d (-1) q * Complex.log q]

/-- The three analytic arguments that are not profile ratios. -/
def chargeTail (ζ : Fin 5 → ℂ) : Fin 3 → ℂ := ![ζ 2, ζ 3, ζ 4]

/-- The terminal generator exponent of an analytic multi-index `κ` together with
the degrees `jQ` in `Q⁻¹ = (Q^{-1/d})^d` and `jq` in `q⁻¹ = (q^{-1/d})^d`. -/
def chargeIndex (d jQ jq : ℕ) (κ : Fin 5 → ℕ) : Fin 7 → ℕ :=
  ![κ 0, d * jQ, d * jq, κ 1, κ 2, κ 3, κ 4]

/-- The monomial `ζ^κ`. -/
def chargeMonomial {r : ℕ} (ζ : Fin r → ℂ) (κ : Fin r → ℕ) : ℂ := ∏ i, ζ i ^ κ i

/-- The power series `∑ c κ ζ^κ`. -/
def chargeSeries {r : ℕ} (c : (Fin r → ℕ) → ℂ) (ζ : Fin r → ℂ) : ℂ :=
  ∑' κ, c κ * chargeMonomial ζ κ

/-- The fringe term of one charge: `∑_π π(q, Q) ∑_{j < J} c_{π,j}(R, q, ζ(q, Q), w) Q^{-j}`. -/
def chargeFringeTerm (d : ℕ) (prefactors : Finset (ℤ × ℤ × ℕ × ℕ))
    (fringe : ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (J : ℕ) (R : ℝ) (q Q : ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ π ∈ prefactors, chargePrefactor d π q Q *
    ∑ j ∈ Finset.range J, fringe π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j

/-- The finite charge expansion through the charge budget `K`, at optimal order
`J` in `Q⁻¹` and outer anchor `R`. Source: `06-additive.tex:1173–1183`. -/
def chargeFringeSum (d : ℕ) (prefactors : ℕ → Finset (ℤ × ℤ × ℕ × ℕ))
    (fringe : ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    (K J : ℕ) (R : ℝ) (q Q : ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ n ∈ Finset.range (K + 1), Complex.exp (-(n : ℂ) * (Q - q)) *
    chargeFringeTerm d (prefactors n) (fringe n) J R q Q w

/-- The profile Taylor polynomial of order `N` of infinite-anchor jets:
`∑_{α₀ + α₁ < N} c_α(q, ζ₂, ζ₃, ζ₄, w) ζ₀^{α₀} ζ₁^{α₁}`. -/
def chargeProfileSum (N : ℕ) (c : (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
    c ![i, j] q (chargeTail ζ) w * ζ 0 ^ i * ζ 1 ^ j

/-- The truncated formal expansion of one charge at a bounded inner clock:
`∑_π Q^{β/d} (log Q)^f ∑_{κ₀ + κ₁ < N} c_{π,κ}(q, w) (Q^{-1/d})^{κ₀} (Q^{-1/d} log Q)^{κ₁}`. -/
def chargeBoundedTerm (d N : ℕ) (prefactors : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ) (q Q : ℂ) (w : ComplexSpace a) : ℂ :=
  ∑ π ∈ prefactors, chargeBoundedPrefactor d π Q *
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i),
      c π ![i, j] q w * chargePower d (-1) Q ^ i * (chargePower d (-1) Q * Complex.log Q) ^ j

/-- Charge data of one additive kernel `K` with certificate `model`, fixed before
any flag chart. Indices: `word` an ambient derivative word, `upper` the lateral
determination, `n` the charge, `π` a prefactor, `j`/`jQ` the degree in `Q⁻¹`,
`jq` the degree in `q⁻¹`, `R` the finite outer anchor (any value between a
quarter and four times `|Q|`, frozen from the chart), `ζ` the five analytic
small arguments as independent variables.

* `jet word` is holomorphic and of polynomial growth in `|Q|` on the jet room of
  margin `jetMargin` (`additiveJetRoom`);
* `fringe … j R q ζ w` is the coefficient of `Q^{-j}` of the expansion on the
  outer fringe, with the actual finite-anchor inner kernels at `q`;
* `formal … jQ jq κ w` is the canonical coefficient of `Q^{-jQ} q^{-jq} ζ^κ`
  (the large terminal coefficients), and `chargeSeries` of it in `ζ` the
  rectangular coefficient reached at the inner retirement `l ≤ r`;
* `infinite … jQ α q ζ' w` is the profile Taylor coefficient `ζ₀^{α₀} ζ₁^{α₁}`
  with the infinite-anchor zero-profile jets (retirement at `r = s`);
* `boundedFormal` are the terminal coefficients of a bounded inner clock;
  `bounded_transition` compares them with the fringe to every positive order `N`
  (at a fixed transition budget, `06-additive.tex:1389–1400`).

Source: `06-additive.tex:1065–1208,1209–1434`. -/
structure AdditiveChargeData (K : ScalarKernel a) (model : PrimitiveCertificate K) where
  threshold : ℝ
  threshold_large : 1 < threshold
  slope : ℝ
  slope_large : 1 ≤ slope
  angle : ℝ
  angle_positive : 0 < angle
  room : Set (ComplexSpace a)
  room_open : IsOpen room
  real_room : ∀ x ∈ K.domain, complexify (model.withoutClocks x) ∈ room
  real_clocks : ∀ x ∈ K.domain, ∀ upper : Bool,
    (((model.clock 0 x : ℝ) : ℂ), ((model.clock 1 x : ℝ) : ℂ)) ∈
      additiveAClockRoom threshold slope angle upper
  jet : List (Fin a) → ℂ → ℂ → ComplexSpace a → ℂ
  jetMargin : ℝ
  jetMargin_positive : 0 < jetMargin
  jet_analytic : ∀ word (upper : Bool),
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ComplexSpace a => jet word p.1 p.2.1 p.2.2)
      (additiveJetRoom jetMargin threshold slope angle room upper)
  jet_growth : ∀ word, ∃ C : ℝ, 0 < C ∧ ∀ (upper : Bool) (q Q : ℂ) (w : ComplexSpace a),
    (q, Q, w) ∈ additiveJetRoom jetMargin threshold slope angle room upper →
      ‖jet word q Q w‖ ≤ C * (1 + ‖Q‖) ^ C
  jet_real : ∀ word, ∀ x ∈ K.domain,
    ((independentJet word K.transfer x : ℝ) : ℂ) =
      jet word (model.clock 0 x : ℂ) (model.clock 1 x : ℂ) (complexify (model.withoutClocks x))
  denominator : ℕ
  denominator_pos : 0 < denominator
  radius : ℝ
  radius_positive : 0 < radius
  arguments_mem : ∀ (upper : Bool) (q Q : ℂ), (q, Q) ∈ additiveAClockRoom threshold slope angle upper →
    chargeArguments denominator q Q ∈ Metric.ball 0 (radius / 2)
  prefactors : List (Fin a) → Bool → ℕ → Finset (ℤ × ℤ × ℕ × ℕ)
  fringe : List (Fin a) → Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) →
    ComplexSpace a → ℂ
  /-- The fringe coefficients at the anchor `R` are analytic where the ratio argument stays within
  a fixed factor of its actual size, `‖ζ 0‖ ^ d * R < 64 ‖q‖` (at the actual arguments
  `‖ζ 0‖ ^ d = ‖q‖ / ‖Q‖`): the ratio arguments vary only on fixed small discs, with the anchor frozen.
  Source: `06-additive.tex:1077–1078,1321–1335`. -/
  fringe_analytic : ∀ word (upper : Bool) n π j (R : ℝ),
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => fringe word upper n π j R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ additiveInnerRoom threshold angle upper ∧ ‖p.1‖ < R ∧
        p.2.1 ∈ Metric.ball 0 radius ∧ p.2.2 ∈ room ∧ ‖p.2.1 0‖ ^ denominator * R < 64 * ‖p.1‖}
  fringe_gevrey : ∀ word (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧
    ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom threshold angle upper → ‖q‖ < R → ζ ∈ Metric.ball 0 radius →
        w ∈ room → ‖ζ 0‖ ^ denominator * R < 64 * ‖q‖ →
          ‖fringe word upper n π j R q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)
  /-- Neighbouring finite anchors: the fringe coefficients at anchors `R ≤ R' ≤ 2 R` differ by
  `e^{-c R}`, with Gevrey growth in the `Q⁻¹`-degree and a fixed polynomial loss.
  Source: `06-additive.tex:780–781,970–976,1449–1450`. -/
  fringe_anchor_difference : ∀ word (upper : Bool) n π,
    ∃ G c A P : ℝ, 0 < G ∧ 0 < c ∧ 0 < A ∧ 0 < P ∧
      ∀ (j : ℕ) (R R' : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ)
        (w : ComplexSpace a),
        1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom threshold angle upper → ‖q‖ < R →
        ζ ∈ Metric.ball 0 radius → w ∈ room → ‖ζ 0‖ ^ denominator * R' < 64 * ‖q‖ →
        ‖fringe word upper n π j R q ζ w -
            fringe word upper n π j R' q ζ w‖ ≤
          A * G ^ (j + 1) * (j.factorial : ℝ) *
            (1 + R) ^ P * Real.exp (-c * R)
  fringe_remainder : ∀ word (upper : Bool) (K : ℕ), ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ additiveAClockRoom threshold slope angle upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * R → R ≤ 4 * ‖Q‖ →
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖jet word q Q w -
            chargeFringeSum denominator (prefactors word upper) (fringe word upper) K J R q Q w‖ ≤
          constant * ((1 + ‖Q‖) ^ constant * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
            Real.exp (-(decay * ‖Q‖)))
  formal : List (Fin a) → Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ
  formal_analytic : ∀ word (upper : Bool) n π jQ jq κ,
    AnalyticOnNhd ℂ (formal word upper n π jQ jq κ) room
  formal_bound : ∀ word (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧
    ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
      ‖formal word upper n π jQ jq κ w‖ ≤
        G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)
  inner_formal : ∀ word (upper : Bool) n π, ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom threshold angle upper → ‖q‖ < R → ζ ∈ Metric.ball 0 radius →
      w ∈ room → ‖ζ 0‖ ^ denominator * R < 64 * ‖q‖ →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖fringe word upper n π jQ R q ζ w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ => formal word upper n π jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
  infinite : List (Fin a) → Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) →
    ComplexSpace a → ℂ
  infinite_analytic : ∀ word (upper : Bool) n π jQ α,
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => infinite word upper n π jQ α p.1 p.2.1 p.2.2)
      (additiveInnerRoom threshold angle upper ×ˢ Metric.ball 0 radius ×ˢ room)
  infinite_anchor : ∀ word (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ,
    0 < constant ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom threshold angle upper → ‖q‖ < R → ζ ∈ Metric.ball 0 (radius / 2) →
      w ∈ room → ‖ζ 0‖ ^ denominator * R < 64 * ‖q‖ →
        ‖fringe word upper n π jQ R q ζ w - chargeProfileSum N (infinite word upper n π jQ) q ζ w‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)
  infinite_formal : ∀ word (upper : Bool) n π (α : Fin 2 → ℕ), ∃ G proportion₀ : ℝ, 0 < G ∧
    0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom threshold angle upper → ζ' ∈ Metric.ball 0 radius → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖infinite word upper n π jQ α q ζ' w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' => formal word upper n π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
                ζ' * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
  boundedPrefactors : List (Fin a) → Bool → ℕ → Finset (ℤ × ℕ)
  boundedFormal : List (Fin a) → Bool → ℕ → ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ
  boundedFormal_analytic : ∀ word (upper : Bool) n π κ,
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => boundedFormal word upper n π κ p.1 p.2)
      (additiveInnerRoom threshold angle upper ×ˢ room)
  bounded_transition : ∀ word (upper : Bool) n (B : ℝ) (N : ℕ), 0 < N → ∃ proportion₀ : ℝ,
    0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T constant : ℝ, 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ additiveAClockRoom threshold slope angle upper → ‖q‖ ≤ B → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * R → R ≤ 4 * ‖Q‖ →
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖chargeFringeTerm denominator (prefactors word upper n) (fringe word upper n) J R q Q w -
            chargeBoundedTerm denominator N (boundedPrefactors word upper n)
              (boundedFormal word upper n) q Q w‖ ≤
          constant * (‖Q‖ ^ (-(1 : ℝ) / denominator) * (1 + Real.log ‖Q‖)) ^ N

namespace AdditiveChargeData

variable {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- The canonical terminal data of charge data: the large coefficient of
`(n, π, κ)` is the formal coefficient of the analytic exponent read off `κ` at
`Q⁻¹`-degree `κ₁ / d` and `q⁻¹`-degree `κ₂ / d` (zero off these lattices and off
the listed prefactors); the bounded coefficients are the bounded formal ones.
Source: `06-additive.tex:1173–1252,1713–1748`. -/
def terminal (X : AdditiveChargeData K model) : AdditiveATerminalData a where
  denominator := X.denominator
  denominator_pos := X.denominator_pos
  large word upper n π κ y :=
    if π ∈ X.prefactors word upper n ∧ X.denominator ∣ κ 1 ∧ X.denominator ∣ κ 2 then
      X.formal word upper n π (κ 1 / X.denominator) (κ 2 / X.denominator)
        ![κ 0, κ 3, κ 4, κ 5, κ 6] (complexify y)
    else 0
  bounded word upper n π κ q y :=
    if π ∈ X.boundedPrefactors word upper n then
      X.boundedFormal word upper n π κ (q : ℂ) (complexify y)
    else 0

end AdditiveChargeData

end Hilbert16.AdditiveA
