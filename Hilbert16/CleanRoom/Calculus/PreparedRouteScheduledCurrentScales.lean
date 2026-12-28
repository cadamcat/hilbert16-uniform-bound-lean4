import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationNumerics.MonomialTools
/-! # Exact scale calibration at the selected current inputs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledPromotionReplay

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers Hilbert16.Retest
open scoped Topology

private theorem scale_identity {m k M K : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
    (scales : m = M) (frees : k = K) (signature : HEq F G)
    (X : FlagSequence F) (Y : FlagSequence G) (a b : ℕ) (retained : Set (Fin M))
    (old : ∀ i ∈ retained, X.scale a (Fin.castLE scales.symm.le i) = Y.scale b i)
    (added : ∀ j, G.freeNode j ∉ retained →
      X.scale a (Fin.castLE scales.symm.le (G.freeNode j)) = Y.scale b (G.freeNode j))
    (rows : ∀ i ∉ retained, i ∉ range G.freeNode →
      X.background a (Fin.castLE scales.symm.le i) = Y.background b i) :
    ∀ i, X.scale a (Fin.castLE scales.symm.le i) = Y.scale b i := by
  subst M K
  cases eq_of_heq signature
  change ∀ i, X.scale a i = Y.scale b i
  intro first
  apply EliminationNumerics.downward_induction first (fun i => X.scale a i = Y.scale b i) _ first le_rfl
  intro i _ ih
  by_cases kept : i ∈ retained
  · exact old i kept
  by_cases free : i ∈ range F.freeNode
  · obtain ⟨j, rfl⟩ := free
    exact added j kept
  have row : X.background a i = Y.background b i := rows i kept free
  have log : Real.log (X.scale a i) = Real.log (Y.scale b i) := by
    rw [X.exact_dependency a i free, Y.exact_dependency b i free, row]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : i < j
    · rw [ih j hj]
    · rw [F.triangular i j (not_lt.mp hj), zero_mul, zero_mul]
  simpa only [Real.exp_log (X.positive a i), Real.exp_log (Y.positive b i)] using congrArg Real.exp log

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E : ScheduledPreparedEndpoint source} {r : ℕ} {O : OrdinaryFlag E.F r} {w : ℕ → ℝ}
  (R : ScheduledPromotionReplay E O w)

/-- The dependent rows of the relative extension are read at the
actual current backgrounds after all earlier corrections and solves.
Source: `05-elimination.tex:103–155,233–239,387–400`. -/
theorem current_backgrounds (uncut : E.NoCut) (prior : ScheduledRebasedStart R.extension R.result) :
    ∀ᶠ a in atTop, ∀ i ∉ range R.extension.oldNode, i ∉ range R.extension.signature.freeNode →
      R.result.anchors.flag.background a (R.scaleIndex i) =
        R.extension.flag.sequence.background (R.selected a) i := by
  apply eventually_all.mpr
  intro i
  by_cases active : i ∉ range R.extension.oldNode ∧ i ∉ range R.extension.signature.freeNode
  · obtain ⟨h, _, _, samples, δ, hδ, room⟩ := R.current_row uncut prior i active.1 active.2
    filter_upwards [samples, room] with a ha germ _ _
    have here : R.result.anchors.point a ∈ R.result.sourceBall δ a := ⟨mem_ball_self hδ, fun _ => rfl⟩
    have eq := R.result.field.core.realBackground_identity _ (R.result.anchors.admissible a) (R.scaleIndex i)
    exact (R.result.anchors.flag_background a _).trans ((congrArg Complex.re eq).trans
      ((germ _ here).self_of_nhds.trans ha.symm))
  exact Eventually.of_forall fun _ h h' => (active ⟨h, h'⟩).elim

/-- All current scale values, including the newly dependent ones,
agree on a single tail of the numerical promotion.
Source: `02-flags.tex:94–130`, `05-elimination.tex:103–155,233–239`. -/
theorem current_scales (uncut : E.NoCut) (old : R.RetainedScales)
    (prior : ScheduledRebasedStart R.extension R.result) :
    ∀ᶠ a in atTop, ∀ i, R.result.field.scale (R.result.anchors.point a) (R.scaleIndex i) =
      R.extension.flag.sequence.scale (R.selected a) i := by
  filter_upwards [R.current_backgrounds uncut prior] with a rows
  have same := scale_identity R.scale_count R.free_count R.signature R.result.anchors.flag
    R.extension.flag.sequence a (R.selected a) (range R.extension.oldNode)
  have matched : ∀ i, R.result.anchors.flag.scale a (R.scaleIndex i) =
      R.extension.flag.sequence.scale (R.selected a) i := by
    refine same ?_ ?_ rows
    · rintro _ ⟨i, rfl⟩
      exact (anchor_scale R.result.field R.result.anchors a _).symm.trans
        ((R.retained_scale a i).trans ((old a i).trans (R.extension.old_scale _ i).symm))
    · exact fun j fresh => (anchor_scale R.result.field R.result.anchors a _).symm.trans
        (R.inserted_free_scale a j fresh)
  exact fun i => (anchor_scale R.result.field R.result.anchors a _).trans (matched i)

#print axioms current_backgrounds
#print axioms current_scales

end Hilbert16.CleanRoom.Route.ScheduledPromotionReplay
