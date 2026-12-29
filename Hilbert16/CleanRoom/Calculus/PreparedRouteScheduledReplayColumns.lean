import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
/-! # First derivatives of the completed replay outputs -/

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

theorem scalar_comparison (member : p ∈ E.path) (positive : 1 ≤ order) :
    ∀ᶠ x in R.result.sourceFilter,
      ∀ (i : Fin p.before.n) (l : Fin D.n), i.val + 1 < p.before.n → l.val = extra + i.val →
        |R.complete.map x (Fin.castAdd D.k l) - p.input (R.pair.input x) (Fin.castAdd p.before.k i)| ≤
          monomialValue R.result.field R.pair.width x ^ target ∧
        ∀ v, |fderiv ℝ R.complete.map x v (Fin.castAdd D.k l) -
          fderiv ℝ p.input (R.pair.input x) (R.pair.input v) (Fin.castAdd p.before.k i)| ≤
            monomialValue R.result.field R.pair.width x ^ target * ‖v‖ := by
  have before := (R.pair.maps.tendsto_source R.pair.strict).eventually R.pair.center.source_inside
  filter_upwards [R.jets, before, R.pair.uncut.source_inside] with x jets old here i l earlier eq
  have zero := jets i l earlier eq 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at zero
  refine ⟨zero, ?_⟩
  let L : Space (D.n+D.k) →L[ℝ] ℝ := .proj (Fin.castAdd D.k l)
  let I : Space (p.before.n+p.before.k) →L[ℝ] ℝ := .proj (Fin.castAdd p.before.k i)
  have f := (R.complete.analytic x here).differentiableAt
  have g := (E.position_analytic member _ old).differentiableAt
  have diff := (L.hasFDerivAt.comp x f.hasFDerivAt).sub
    (I.hasFDerivAt.comp x (g.hasFDerivAt.comp x R.pair.input.hasFDerivAt))
  have one := jets i l earlier eq 1 positive
  change ‖iteratedFDeriv ℝ 1 ((L ∘ R.complete.map) - (I ∘ p.input ∘ R.pair.input)) x‖ ≤ _ at one
  erw [norm_iteratedFDeriv_one, diff.fderiv] at one
  intro v
  rw [← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_of_opNorm_le _ one v

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
