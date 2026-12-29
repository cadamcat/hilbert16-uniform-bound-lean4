import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayIndependent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayExternalTransfer
/-! # Exact placement after deferred promotion -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}


open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}


namespace Lower.External

variable {R} {B : Lower E p q} (U : B.External)

/-- A parameter already inserted on the lower chart contributes
its own record column. The required accuracy depends only on
the lower inverse power and the desired precision at the corrected
hit. The calibration may use approximate records.
Source: `05-elimination.tex:333–400,836–868`. -/
theorem placement (R : ScheduledComparedLift E D p X ν r s order target)
    (member : p ∈ E.path) (orderPos : 1 ≤ order)
    (form : ScheduledRatio r) (formation : ScheduledPreparedFormationOn source) (positive : 0 < ν)
    (calibrated : ∀ a, scheduledSamples D (X.slot w) a =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a))
    (direction : Space (D.n+D.k))
    (bound : ‖direction‖ ≤ 1) (axis : direction (Fin.castAdd D.k X.axis) = 0)
    (physical : ∀ i, direction (row X (B.rows i)) = 0)
    {c : ℝ} (pos : 0 < c)
    (direct : ∀ᶠ y in D.sourceFilter,
      c * D.field.monomial ν y ≤ |fderiv ℝ (ScheduledRatio.amplitude D ν r) y direction|)
    {ρ : ℕ → ℝ} {N t : ℕ} (depth : target = (4*N+4+t) + 4*N)
    (conditioned : B.Conditioned ρ N)
    (record : U.Accurate (fun i => direction (row X i)) ρ (4*N+4+t))
    (limit : Tendsto (fun a => R.referenceWidth a / ρ (R.pair.clock a)) atTop (𝓝 1))
    {ε : ℕ → ℝ} {M : ℝ} (nonneg : 0 ≤ M)
    (error : ∀ᶠ a in atTop, 0 ≤ ε a ∧ ε a ≤ R.referenceWidth a ∧ R.ReferenceError a (ε a))
    (cost : ∀ᶠ a in atTop, ε a ≤ M * R.referenceWidth a ^ target) :
    ∃ (d : ℕ) (C : R.Coordinates q d), C.Frozen ∧ C.lower = B.rows ∧
      C.direct = direction ∧ (∀ v, R.pair.input (C.includeInputs v) = U.vary v) ∧
      ∃ (L : ℝ) (y : ℕ → Space (R.result.n+R.result.k)), 0 < L ∧ R.result.NearSamples id y ∧
        ∀ᶠ a in atTop, C.Corrected (4*N+1) t L a (y a) := by
  obtain ⟨d, C, fixed, rows, dir, projected⟩ := U.extend R member direction bound axis physical
  have compare := (R.calibrated_gap member form formation positive calibrated (by omega) error).1
  have trial : Tendsto (fun a => R.trialWidth a / ρ (R.pair.clock a)) atTop (𝓝 1) := by
    have product := compare.mul limit
    rw [one_mul] at product
    exact product.congr fun a => div_mul_div_cancel₀ (show R.referenceWidth a ≠ 0 from (Real.exp_pos _).ne')
  obtain ⟨K, lower⟩ := U.transfer C rows projected (t := 4*N+4+t) conditioned
    (by rw [dir]; exact record) trial
  exact ⟨d, C, fixed, rows, dir, projected,
    C.placement member orderPos fixed form formation positive calibrated pos nonneg depth
      (by rw [dir]; exact direct) lower error cost⟩

end Lower.External

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
