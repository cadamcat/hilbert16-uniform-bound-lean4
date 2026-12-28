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
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.TrackedRegime
/-! # Restriction to a smaller request for a corrected divisor

The actual width tends to zero on every ordinary variation.
Restrict the ordinary neighborhood once so that decreasing
the comparison power is legitimate at every point. The
reference power is decreased at the transported indices of
the same continuation.
Source: `05-elimination.tex:295–317,425–435,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw o a : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {V : Segment X I Z}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k}

theorem openingEquation.width_small (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ x, dist (E.field.ordinaryInput x) E.b < r →
      E.field.freeInput x = E.field.freeInput (E.anchors.point i) →
      R.widthPower (I.inputAt E h x) ≤ 1 := by
  apply E.ordinary_of_suffix
  intro W tail _
  filter_upwards [equation.current_units calculus tail] with i hi
  unfold currentPower at hi
  rw [Endpoint.inputAt_trans h tail] at hi
  exact hi.2

theorem corrects.weaken (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)
    {γ : Space U.m} {δ : Space E.m} {H : E.Expression}
    (correct : R.corrects V R.ambientReferenceTransverse pw o a p γ δ H)
    (ho : order ≤ o) (ha : accuracy ≤ a) :
    R.corrects V R.ambientReferenceTransverse pw order accuracy p γ δ H := by
  obtain ⟨eq, unit, _, tail, r, ε, K, hr, he, hK, near, c, hc, far⟩ := correct
  obtain ⟨s, hs, small⟩ := equation.width_small calculus
  refine ⟨eq, unit, h, tail, min r s, ε, K, lt_min hr hs, he, hK, ?_, c, hc, ?_⟩
  · filter_upwards [near, small] with i hi hu x hx fixed
    obtain ⟨dom, target, inside, pos, low, high, err⟩ :=
      hi x (hx.trans_le (min_le_left _ _)) fixed
    have le := hu x (hx.trans_le (min_le_right _ _)) fixed
    exact ⟨dom, target, inside, pos, low, high, err.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le le ha) hK.le)⟩
  · have clock : V.hitScale R.ambientReferenceTransverse =
        (R.ambientReferenceTransverse ∘ I.indexAt E h) ∘ E.indexAt Z tail :=
      congrArg (fun s => R.ambientReferenceTransverse ∘ s) (Endpoint.indexAt_trans h tail)
    have units : ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceTransverse i ∧
        V.hitScale R.ambientReferenceTransverse i ≤ 1 := by
      rw [clock]
      exact (Endpoint.indexAt_strictMono tail).tendsto_atTop.eventually test.2.2.2.1
    filter_upwards [far, units] with i hi hu x hx
    obtain ⟨dom, target, pos, low, jets⟩ := hi x hx
    exact ⟨dom, target, pos, low, fun l hl => (jets l (hl.trans ho)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 ha) hK.le)⟩

#print axioms openingEquation.width_small
#print axioms corrects.weaken

end Hilbert16.CleanRoom.LiftRequest
