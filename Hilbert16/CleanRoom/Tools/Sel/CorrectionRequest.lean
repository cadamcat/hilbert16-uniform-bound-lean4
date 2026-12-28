import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionRequest
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.CleanRoom.TrackedRegime
/-! # Restriction to a smaller request for a corrected divisor, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:295–317,425–435,439–493`.  -/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem correctsSel.weaken (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (test : R.testInputsSel fr h dim p pw)
    {γ : Space U.m} {δ : Space E.m} {H : E.Expression}
    (correct : R.correctsSel fr V R.ambientReferenceTransverse pw o a p γ δ H)
    (ho : order ≤ o) (ha : accuracy ≤ a) :
    R.correctsSel fr V R.ambientReferenceTransverse pw order accuracy p γ δ H := by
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

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.correctsSel.weaken
