import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Charge descriptions of one function, and the word jets

The charge data of a kernel are built in two steps. First the finite charge
expansion, the formal coefficients, the two anchor retirements and the bounded
transition are proved for one holomorphic function `F (q, Q, w)` of the clocks
and the bounded arguments (the continued passage), on rooms with margins. Then
they pass to every derivative word: a fixed derivative has the same description
with its own constants and polynomial losses (`06-additive.tex:1197–1208`).

* the descriptions live on `additiveWideClockRoom` (`AdditiveA/ComplexPassage.lean`): the clock
  room with the outer clock only beyond three times the inner one (a margin around
  the clock room of the charge data);
* `additiveWordJet model F word`: the word jets of `F` along the independent
  ambient directions, read through the model's clocks and clock-free part;
* `AdditiveChargeJetPart K model`: the rooms and the word jets of charge data, the jets on the
  jet room `additiveJetRoom` (a neighbourhood of fixed width of the clock rooms and the bounded
  room);
* `AdditiveChargeDescription d radius clocks inner room spread ratioCap F`: the fields of
  `AdditiveChargeData` without the word index, for the single function `F`, on
  given clock rooms, with the outer anchor `R` in `[|Q|/(4s), 4s|Q|]` and the
  inner kernels analytic for `‖q‖ < s R` (`s = spread`; `s = 1` is the form read
  by `AdditiveChargeData`);
* `additiveChargeDataOfParts`: the assembly;
* `additiveBComplexBounded`, `additiveBChargeBase`: the complex bounded point of
  a residual certificate and the continued passage as a function of
  `(q, Q, w)`.

Source: `06-additive.tex:1065–1208,1279–1434`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (AdditiveChargeData additiveAClockRoom additiveInnerRoom additiveJetRoom
  chargeArguments
  chargeFringeSum chargeFringeTerm chargeSeries chargeProfileSum chargeBoundedTerm)
open scoped BigOperators

variable {a : ℕ}

/-- The word jets of a function of the clocks and the bounded arguments: the
complex derivative along the image of the ambient direction `j` under the
model's clocks and clock-free part, outermost letter last applied, as in
`independentJet`. -/
def additiveWordJet {K : ScalarKernel a} (model : PrimitiveCertificate K)
    (F : ℂ → ℂ → ComplexSpace a → ℂ) : List (Fin a) → ℂ → ℂ → ComplexSpace a → ℂ
  | [] => F
  | j :: rest => fun q Q w =>
      fderiv ℂ (fun p : ℂ × ℂ × ComplexSpace a => additiveWordJet model F rest p.1 p.2.1 p.2.2)
        (q, Q, w)
        (((model.clock 0 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
          ((model.clock 1 (Pi.single j (1 : ℝ)) : ℝ) : ℂ),
          complexify (model.withoutClocks (Pi.single j (1 : ℝ))))

/-- The rooms and word jets of charge data (the first fields of
`AdditiveChargeData`). -/
structure AdditiveChargeJetPart (K : ScalarKernel a) (model : PrimitiveCertificate K) where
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

/-- The unrestricted form of `AdditiveChargeDescription` (no ratio cap), used by the word-jet
construction of `ChargeDescriptionDeriv.lean`. A charge description of one
function `F` on the clock rooms `clocks` (inner
rooms `inner`) and the bounded room `room`: the fields of `AdditiveChargeData`
after `jet_real`, without the word index, with `F` in place of the jet. The outer
anchor `R` ranges over `[|Q|/(4s), 4s|Q|]` and the inner kernels are analytic and
bounded for `‖q‖ < s R`, `s = spread`.
Source: `06-additive.tex:1173–1208,1279–1434`. -/
structure AdditiveChargeDescriptionFull (d : ℕ) (radius : ℝ) (clocks : Bool → Set (ℂ × ℂ))
    (inner : Bool → Set ℂ) (room : Set (ComplexSpace a)) (spread : ℝ)
    (F : ℂ → ℂ → ComplexSpace a → ℂ) where
  prefactors : Bool → ℕ → Finset (ℤ × ℤ × ℕ × ℕ)
  fringe : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ
  fringe_analytic : ∀ (upper : Bool) n π j (R : ℝ),
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => fringe upper n π j R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ inner upper ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius ∧ p.2.2 ∈ room}
  fringe_gevrey : ∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧
    ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner upper → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
        w ∈ room → ‖fringe upper n π j R q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)
  fringe_remainder : ∀ (upper : Bool) (K : ℕ), ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ clocks upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * spread * R → R ≤ 4 * spread * ‖Q‖ →
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖F q Q w - chargeFringeSum d (prefactors upper) (fringe upper) K J R q Q w‖ ≤
          constant * ((1 + ‖Q‖) ^ constant * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
            Real.exp (-(decay * ‖Q‖)))
  formal : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ
  formal_analytic : ∀ (upper : Bool) n π jQ jq κ, AnalyticOnNhd ℂ (formal upper n π jQ jq κ) room
  formal_bound : ∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧
    ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
      ‖formal upper n π jQ jq κ w‖ ≤
        G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)
  inner_formal : ∀ (upper : Bool) n π, ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner upper → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
      w ∈ room → ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖fringe upper n π jQ R q ζ w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ => formal upper n π jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
  infinite : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) →
    ComplexSpace a → ℂ
  infinite_analytic : ∀ (upper : Bool) n π jQ α,
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => infinite upper n π jQ α p.1 p.2.1 p.2.2)
      (inner upper ×ˢ Metric.ball 0 radius ×ˢ room)
  infinite_anchor : ∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ,
    0 < constant ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner upper → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 (radius / 2) →
      w ∈ room →
        ‖fringe upper n π jQ R q ζ w - chargeProfileSum N (infinite upper n π jQ) q ζ w‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)
  infinite_formal : ∀ (upper : Bool) n π (α : Fin 2 → ℕ), ∃ G proportion₀ : ℝ, 0 < G ∧
    0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
      q ∈ inner upper → ζ' ∈ Metric.ball 0 radius → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖infinite upper n π jQ α q ζ' w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' => formal upper n π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
                ζ' * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
  boundedPrefactors : Bool → ℕ → Finset (ℤ × ℕ)
  boundedFormal : Bool → ℕ → ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ
  boundedFormal_analytic : ∀ (upper : Bool) n π κ,
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => boundedFormal upper n π κ p.1 p.2)
      (inner upper ×ˢ room)
  bounded_transition : ∀ (upper : Bool) n (B : ℝ) (N : ℕ), 0 < N → ∃ proportion₀ : ℝ,
    0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T constant : ℝ, 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ clocks upper → ‖q‖ ≤ B → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * spread * R → R ≤ 4 * spread * ‖Q‖ →
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖chargeFringeTerm d (prefactors upper n) (fringe upper n) J R q Q w -
            chargeBoundedTerm d N (boundedPrefactors upper n) (boundedFormal upper n) q Q w‖ ≤
          constant * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N

/-- Neighbouring finite anchors of a charge description: the fringe coefficients at anchors
`R ≤ R' ≤ 2 R` differ by `e^{-c R}`, with Gevrey growth in the `Q⁻¹`-degree and a fixed
polynomial loss, for inner clocks `‖q‖ < spread * R`. Kept apart from the structure so that a
construction of the description and the proof of this bound may be given separately.
Source: `06-additive.tex:780–781,970–976,1449–1450`. -/
def AdditiveChargeDescriptionFull.FringeAnchorStable {d : ℕ} {radius : ℝ}
    {clocks : Bool → Set (ℂ × ℂ)} {inner : Bool → Set ℂ} {room : Set (ComplexSpace a)}
    {spread : ℝ} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (D : AdditiveChargeDescriptionFull d radius clocks inner room spread F) : Prop :=
  ∀ (upper : Bool) n π,
    ∃ G c A P : ℝ, 0 < G ∧ 0 < c ∧ 0 < A ∧ 0 < P ∧
      ∀ (j : ℕ) (R R' : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ)
        (w : ComplexSpace a),
        1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ inner upper → ‖q‖ < spread * R →
        ζ ∈ Metric.ball 0 radius → w ∈ room →
        ‖D.fringe upper n π j R q ζ w -
            D.fringe upper n π j R' q ζ w‖ ≤
          A * G ^ (j + 1) * (j.factorial : ℝ) *
            (1 + R) ^ P * Real.exp (-c * R)


/-- A charge description of one function `F` on the clock rooms `clocks` (inner
rooms `inner`) and the bounded room `room`: the fields of `AdditiveChargeData`
after `jet_real`, without the word index, with `F` in place of the jet. The outer
anchor `R` ranges over `[|Q|/(4s), 4s|Q|]` and the inner kernels are analytic and
bounded for `‖q‖ < s R`, `s = spread`; the charge remainder is read at the anchors with `‖q‖ < s R`
as well, where the fringe fields control the fringe (the source anchor is comparable to `|Q|`, and
`|Q| ≫ |q|`). The ratio argument varies only within a fixed factor of its
actual size: the fringe fields are read where `‖ζ 0‖ ^ d * R < ratioCap * ‖q‖` (at the actual arguments
`‖ζ 0‖ ^ d = ‖q‖ / ‖Q‖`, so the premise reads `R < ratioCap * ‖Q‖`), with the anchor frozen.
Source: `06-additive.tex:1077–1078,1173–1208,1279–1434`. -/
structure AdditiveChargeDescription (d : ℕ) (radius : ℝ) (clocks : Bool → Set (ℂ × ℂ))
    (inner : Bool → Set ℂ) (room : Set (ComplexSpace a)) (spread ratioCap : ℝ)
    (F : ℂ → ℂ → ComplexSpace a → ℂ) where
  prefactors : Bool → ℕ → Finset (ℤ × ℤ × ℕ × ℕ)
  fringe : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ
  fringe_analytic : ∀ (upper : Bool) n π j (R : ℝ),
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => fringe upper n π j R p.1 p.2.1 p.2.2)
      {p | p.1 ∈ inner upper ∧ ‖p.1‖ < spread * R ∧ p.2.1 ∈ Metric.ball 0 radius ∧ p.2.2 ∈ room ∧
        ‖p.2.1 0‖ ^ d * R < ratioCap * ‖p.1‖}
  fringe_gevrey : ∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧
    ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner upper → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
        w ∈ room → ‖ζ 0‖ ^ d * R < ratioCap * ‖q‖ →
          ‖fringe upper n π j R q ζ w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)
  fringe_remainder : ∀ (upper : Bool) (K : ℕ), ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ clocks upper → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * spread * R → R ≤ 4 * spread * ‖Q‖ → ‖q‖ < spread * R →
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖F q Q w - chargeFringeSum d (prefactors upper) (fringe upper) K J R q Q w‖ ≤
          constant * ((1 + ‖Q‖) ^ constant * ‖Complex.exp (-(Q - q))‖ ^ (K + 1) +
            Real.exp (-(decay * ‖Q‖)))
  formal : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → ℕ → (Fin 5 → ℕ) → ComplexSpace a → ℂ
  formal_analytic : ∀ (upper : Bool) n π jQ jq κ, AnalyticOnNhd ℂ (formal upper n π jQ jq κ) room
  formal_bound : ∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧
    ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ room,
      ‖formal upper n π jQ jq κ w‖ ≤
        G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * radius) ^ (∑ i, κ i)
  inner_formal : ∀ (upper : Bool) n π, ∃ G proportion₀ : ℝ, 0 < G ∧ 0 < proportion₀ ∧
    ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner upper → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 radius →
      w ∈ room → ‖ζ 0‖ ^ d * R < ratioCap * ‖q‖ →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖fringe upper n π jQ R q ζ w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ => formal upper n π jQ jq κ w) ζ * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
  infinite : Bool → ℕ → ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) →
    ComplexSpace a → ℂ
  infinite_analytic : ∀ (upper : Bool) n π jQ α,
    AnalyticOnNhd ℂ
      (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => infinite upper n π jQ α p.1 p.2.1 p.2.2)
      (inner upper ×ˢ Metric.ball 0 radius ×ˢ room)
  infinite_anchor : ∀ (upper : Bool) n π, ∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, ∃ constant : ℝ,
    0 < constant ∧ ∀ (jQ : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ inner upper → ‖q‖ < spread * R → ζ ∈ Metric.ball 0 (radius / 2) →
      w ∈ room → ‖ζ 0‖ ^ d * R < ratioCap * ‖q‖ →
        ‖fringe upper n π jQ R q ζ w - chargeProfileSum N (infinite upper n π jQ) q ζ w‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)
  infinite_formal : ∀ (upper : Bool) n π (α : Fin 2 → ℕ), ∃ G proportion₀ : ℝ, 0 < G ∧
    0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
    ∀ (jQ : ℕ) (q : ℂ) (ζ' : Fin 3 → ℂ) (w : ComplexSpace a),
      q ∈ inner upper → ζ' ∈ Metric.ball 0 radius → w ∈ room →
      ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖infinite upper n π jQ α q ζ' w -
            ∑ jq ∈ Finset.range J,
              chargeSeries (fun κ' => formal upper n π jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w)
                ζ' * q⁻¹ ^ jq‖ ≤
          constant * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(decay * ‖q‖))
  boundedPrefactors : Bool → ℕ → Finset (ℤ × ℕ)
  boundedFormal : Bool → ℕ → ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ
  boundedFormal_analytic : ∀ (upper : Bool) n π κ,
    AnalyticOnNhd ℂ (fun p : ℂ × ComplexSpace a => boundedFormal upper n π κ p.1 p.2)
      (inner upper ×ˢ room)
  bounded_transition : ∀ (upper : Bool) n (B : ℝ) (N : ℕ), 0 < N → ∃ proportion₀ : ℝ,
    0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
    ∃ T constant : ℝ, 0 < constant ∧
    ∀ q Q : ℂ, (q, Q) ∈ clocks upper → ‖q‖ ≤ B → T < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * spread * R → R ≤ 4 * spread * ‖Q‖ →
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖chargeFringeTerm d (prefactors upper n) (fringe upper n) J R q Q w -
            chargeBoundedTerm d N (boundedPrefactors upper n) (boundedFormal upper n) q Q w‖ ≤
          constant * (‖Q‖ ^ (-(1 : ℝ) / d) * (1 + Real.log ‖Q‖)) ^ N

/-- Neighbouring finite anchors of a charge description: the fringe coefficients at anchors
`R ≤ R' ≤ 2 R` differ by `e^{-c R}`, with Gevrey growth in the `Q⁻¹`-degree and a fixed
polynomial loss, for inner clocks `‖q‖ < spread * R`. Kept apart from the structure so that a
construction of the description and the proof of this bound may be given separately.
Source: `06-additive.tex:780–781,970–976,1449–1450`. -/
def AdditiveChargeDescription.FringeAnchorStable {d : ℕ} {radius : ℝ}
    {clocks : Bool → Set (ℂ × ℂ)} {inner : Bool → Set ℂ} {room : Set (ComplexSpace a)}
    {spread ratioCap : ℝ} {F : ℂ → ℂ → ComplexSpace a → ℂ}
    (D : AdditiveChargeDescription d radius clocks inner room spread ratioCap F) : Prop :=
  ∀ (upper : Bool) n π,
    ∃ G c A P : ℝ, 0 < G ∧ 0 < c ∧ 0 < A ∧ 0 < P ∧
      ∀ (j : ℕ) (R R' : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ)
        (w : ComplexSpace a),
        1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ inner upper → ‖q‖ < spread * R →
        ζ ∈ Metric.ball 0 radius → w ∈ room → ‖ζ 0‖ ^ d * R' < ratioCap * ‖q‖ →
        ‖D.fringe upper n π j R q ζ w -
            D.fringe upper n π j R' q ζ w‖ ≤
          A * G ^ (j + 1) * (j.factorial : ℝ) *
            (1 + R) ^ P * Real.exp (-c * R)

/-- Charge data from its rooms and jets, a denominator and a radius of the
analytic small arguments, and a charge description of every word jet on the
rooms of the charge data with spread `1` and ratio cap `64`, stable under neighbouring finite anchors.
Source: `06-additive.tex:780–781,1065–1434`. -/
def additiveChargeDataOfParts {K : ScalarKernel a} {model : PrimitiveCertificate K}
    (J : AdditiveChargeJetPart K model) (d : ℕ) (hd : 0 < d) (radius : ℝ) (hr : 0 < radius)
    (harg : ∀ (upper : Bool) (q Q : ℂ),
      (q, Q) ∈ additiveAClockRoom J.threshold J.slope J.angle upper →
        chargeArguments d q Q ∈ Metric.ball 0 (radius / 2))
    (D : ∀ word, AdditiveChargeDescription d radius
      (additiveAClockRoom J.threshold J.slope J.angle) (additiveInnerRoom J.threshold J.angle)
      J.room 1 64 (J.jet word))
    (hD : ∀ word, (D word).FringeAnchorStable) :
    AdditiveChargeData K model where
  threshold := J.threshold
  threshold_large := J.threshold_large
  slope := J.slope
  slope_large := J.slope_large
  angle := J.angle
  angle_positive := J.angle_positive
  room := J.room
  room_open := J.room_open
  real_room := J.real_room
  real_clocks := J.real_clocks
  jet := J.jet
  jetMargin := J.jetMargin
  jetMargin_positive := J.jetMargin_positive
  jet_analytic := J.jet_analytic
  jet_growth := J.jet_growth
  jet_real := J.jet_real
  denominator := d
  denominator_pos := hd
  radius := radius
  radius_positive := hr
  arguments_mem := harg
  prefactors word := (D word).prefactors
  fringe word := (D word).fringe
  fringe_analytic word upper n π j R :=
    ((D word).fringe_analytic upper n π j R).mono fun p hp =>
      ⟨hp.1, by simpa only [one_mul] using hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  fringe_gevrey word upper n π := by
    obtain ⟨G, hG, h⟩ := (D word).fringe_gevrey upper n π
    exact ⟨G, hG, fun j R q ζ w hq hqR hζ hw hrat =>
      h j R q ζ w hq (by simpa only [one_mul] using hqR) hζ hw hrat⟩
  fringe_anchor_difference word upper n π := by
    obtain ⟨G, c, A, P, hG, hc, hA, hP, h⟩ := hD word upper n π
    exact ⟨G, c, A, P, hG, hc, hA, hP, fun j R R' q ζ w h1 h2 h3 hq hqR hζ hw hrat =>
      h j R R' q ζ w h1 h2 h3 hq (by simpa only [one_mul] using hqR) hζ hw hrat⟩
  fringe_remainder word upper k := by
    obtain ⟨p₀, hp₀, h⟩ := (D word).fringe_remainder upper k
    refine ⟨p₀, hp₀, fun pr hpr hpr' => ?_⟩
    obtain ⟨T, dec, C, hdec, hC, h'⟩ := h pr hpr hpr'
    refine ⟨T, dec, C, hdec, hC, fun q Q hqQ hT w hw R hR1 hR2 J hJ1 hJ2 => ?_⟩
    have hqQ' : 4 * ‖q‖ < ‖Q‖ := hqQ.2.1
    exact h' q Q hqQ hT w hw R (by simpa only [mul_one] using hR1)
      (by simpa only [mul_one] using hR2) (by linarith) J hJ1 hJ2
  formal word := (D word).formal
  formal_analytic word := (D word).formal_analytic
  formal_bound word := (D word).formal_bound
  inner_formal word upper n π := by
    obtain ⟨G, p₀, hG, hp₀, h⟩ := (D word).inner_formal upper n π
    exact ⟨G, p₀, hG, hp₀, fun pr hpr hpr' => by
      obtain ⟨dec, C, hdec, hC, h'⟩ := h pr hpr hpr'
      exact ⟨dec, C, hdec, hC, fun jQ R q ζ w hq hqR hζ hw hrat =>
        h' jQ R q ζ w hq (by simpa only [one_mul] using hqR) hζ hw hrat⟩⟩
  infinite word := (D word).infinite
  infinite_analytic word := (D word).infinite_analytic
  infinite_anchor word upper n π := by
    obtain ⟨G, hG, h⟩ := (D word).infinite_anchor upper n π
    exact ⟨G, hG, fun N => by
      obtain ⟨C, hC, h'⟩ := h N
      exact ⟨C, hC, fun jQ R q ζ w hq hqR hζ hw hrat =>
        h' jQ R q ζ w hq (by simpa only [one_mul] using hqR) hζ hw hrat⟩⟩
  infinite_formal word := (D word).infinite_formal
  boundedPrefactors word := (D word).boundedPrefactors
  boundedFormal word := (D word).boundedFormal
  boundedFormal_analytic word := (D word).boundedFormal_analytic
  bounded_transition word upper n B N hN := by
    simpa only [mul_one] using (D word).bounded_transition upper n B N hN

/-- The complex bounded point of a residual certificate at a complex ambient point
`w`: the bounded slots `(δ, χ, e, d, z, η)` of `layout (Re w) + i · layout (Im w)`,
the complex-linear extension of the layout. -/
def additiveBComplexBounded {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (w : ComplexSpace a) : AdditiveBBoundedPoint S :=
  let x := C.layout (fun j => (w j).re)
  let y := C.layout (fun j => (w j).im)
  ((x.2.2.1 : ℂ) + Complex.I * (y.2.2.1 : ℂ),
    complexify x.2.2.2.1 + Complex.I • complexify y.2.2.2.1,
    complexify x.2.2.2.2.1 + Complex.I • complexify y.2.2.2.2.1,
    complexify x.2.2.2.2.2.1 + Complex.I • complexify y.2.2.2.2.2.1,
    (x.2.2.2.2.2.2.1 : ℂ) + Complex.I * (y.2.2.2.2.2.2.1 : ℂ),
    complexify x.2.2.2.2.2.2.2 + Complex.I • complexify y.2.2.2.2.2.2.2)

/-- The bounded room of a residual certificate: complex ambient points whose complex bounded
point lies in the box of radii `r` (correction and amplitudes), `σ` (input state) and `ρ`
(parameters). -/
def additiveBChargeRoom {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (r σ ρ : ℝ) : Set (ComplexSpace a) :=
  additiveBComplexBounded C ⁻¹' additiveBBoundedBox S r σ ρ

/-- The continued residual passage as a function of the clocks and a complex
ambient point (its clock slots are not read). -/
def additiveBChargeBase {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c θ : ℝ}
    (Pc : AdditiveBComplexPassage P c θ) {K : ScalarKernel a} (C : AdditiveBCertificate K S)
    (q Q : ℂ) (w : ComplexSpace a) : ℂ :=
  Pc.output q Q (additiveBComplexBounded C w)

end Hilbert16.AdditiveB
