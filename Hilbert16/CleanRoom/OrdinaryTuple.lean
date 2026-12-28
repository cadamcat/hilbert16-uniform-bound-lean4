import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryJetsValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackedRegime
/-! # The uniform ordinary bound for a tuple

Use one spare power for the finitely many components. This gives
a common estimate also for the empty tuple. The real tuple and
its complexification use the same test points.
Source: `05-elimination.tex:264–281,319–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy B s pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
  {u : Space (U.n + U.k) → Space s} {v : Space (E.n + E.k) → Space s}

theorem bothEstimates.tuple (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    {loss : Fin s → ℕ}
    (prior : ∀ j, R.bothEstimates h dim p pw B order (accuracy + 1) (loss j)
      (fun x => u x j) (fun x => v x j)) :
    R.OrdinaryComparison p accuracy u v := by
  let check (x : Space (E.n + E.k)) :=
    let y := I.inputAt E h x
    x ∈ E.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
    y ∈ I.field.core.realDomain ∧ 0 < R.widthPower y ∧
    ‖v x - u (p.project x)‖ ≤ 1 * R.widthPower y ^ accuracy
  suffices box : ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < r →
      E.field.freeInput x = E.field.freeInput (E.anchors.point i) → check x by
    obtain ⟨r, hr, ev⟩ := box
    exact ⟨h, r, 1, hr, one_pos, ev⟩
  apply E.ordinary_of_suffix
  intro Z tail fixed
  obtain ⟨_, track⟩ := test.2.2.2.2.2.2
  obtain ⟨_, admitted⟩ := fixed.projection track test.admitted
  obtain ⟨lim, pos, _⟩ := equation.current calculus tail
  have bound := eventually_all.mpr fun j =>
    ((prior j).ordinary_scalar fixed).1.center_bound lim pos (frozenSlice_anchor _ _)
  filter_upwards [admitted, pos, bound] with i hi hp hb
  have here := tail.inside _ (Z.anchors.admissible i)
  unfold currentPower at hp hb
  rw [Endpoint.inputAt_trans h tail] at hp hb
  refine ⟨here, hi, h.inside _ here, hp, ?_⟩
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (pow_nonneg hp.le _)).mpr hb

theorem OrdinaryComparison.complexify_tuple (close : R.OrdinaryComparison p accuracy u v) :
    R.OrdinaryComparison p accuracy (complexify s ∘ u) (complexify s ∘ v) := by
  obtain ⟨init, d, K, hd, hK, bound⟩ := close
  refine ⟨init, d, K, hd, hK, ?_⟩
  filter_upwards [bound] with i hi x hx fixed
  obtain ⟨here, there, inside, pos, near⟩ := hi x hx fixed
  refine ⟨here, there, inside, pos, ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← map_sub]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le (pow_nonneg pos.le _))).mpr fun j => ?_
  rw [complexify_apply, Complex.norm_real]
  exact (norm_le_pi_norm _ j).trans near

#print axioms bothEstimates.tuple
#print axioms OrdinaryComparison.complexify_tuple

end Hilbert16.CleanRoom.LiftRequest
