import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparePlaced
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Comparisons at the opening pair of charts, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–281,319–332,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

/-- The opening comparison holds also when this pair is read as a
prefix of a later segment with the same retained free coordinates. -/

theorem LiftRequest.inputsAtAnchor_opening_sel (R : LiftRequest X I L) (V : Segment X I E)
    (start : I.Earlier W) (p : CommonInputs J W 1) (proj : CommonInputs J I 1)
    (thick : R.mode.fresh = 1) (hp : p.retains) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (inputs : ∀ x, proj.project (I.inputAt W start x) = p.project x)
    {ρ : ℕ → ℝ} {pw : ℕ} (nonneg : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W start) i)
    (hk : I.k = W.k)
    (rooms : let slice := frozenSlice (fun j => Fin.cast hk (V.retention.free (fr j))) W.anchors.point
      RoomIn W.anchors.point (ρ ∘ I.indexAt W start) pw slice W.field.core.realDomain ∧
        RoomIn W.anchors.point (ρ ∘ I.indexAt W start) pw slice (p.project ⁻¹' J.field.core.realDomain))
    (order accuracy : ℕ) : R.inputsAtAnchorSel fr V J W ρ pw order accuracy := by
  let q : CommonInputs J W R.mode.fresh :=
    ⟨p.ordinary, by rw [thick]; exact p.count, p.base, p.free⟩
  have retains : q.retains := by
    intro i
    exact (hp i).trans (congrArg (· + i.val) thick.symm)
  have hw (j : Fin kF) : (V.retention.free (fr j)).val < W.k := (Fin.cast hk (V.retention.free (fr j))).isLt
  have h : J.Earlier J := Or.inl rfl
  refine R.inputsAtAnchor_of_near_sel V h start q proj retains lower hw ?_ rooms.1 rooms.2 nonneg
  intro l
  have same : (fun _ : ℕ => fun x => proj.project (I.inputAt W start x) l) =
      fun _ x => J.inputAt J h (q.project x) l := by
    funext i x
    rw [inputs, Endpoint.inputAt_refl h]
    rfl
  rw [same, Endpoint.inputAt_refl h]
  refine NearIn.refl (fun i x => ?_) nonneg
  change ContDiffAt ℝ order (fun x => q.project x l) x
  simp only [CommonInputs.project_eq_select]
  exact ((ContinuousLinearMap.proj l : Space (J.n + J.k) →L[ℝ] ℝ).comp
    (select q.ordinary (Fin.cast q.free.symm))).contDiff.contDiffAt

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.inputsAtAnchor_opening_sel
