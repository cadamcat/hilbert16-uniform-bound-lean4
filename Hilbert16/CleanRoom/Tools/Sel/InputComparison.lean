import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.FrozenSegment
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The input comparison carried by a replay, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–269,319–332,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r l k' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem InputsNear.inputsAtAnchor_sel {R : LiftRequest X I L} (V : Segment X I E)
    {old : J.Earlier U} {new : I.Earlier W} {p : CommonInputs U W R.mode.fresh}
    {proj : CommonInputs J I 1} (retains : p.retains) (lower : ∀ i, (proj.ordinary i).val = i.val)
    {ρ : ℕ → ℝ} {pw budget o a : ℕ} (hk : I.k = W.k)
    (near : InputsNear old new p proj (fun j => Fin.cast hk (V.retention.free (fr j))) ρ pw budget)
    (rooms : let slice := frozenSlice (fun j => Fin.cast hk (V.retention.free (fr j))) W.anchors.point
      RoomIn W.anchors.point (ρ ∘ I.indexAt W new) pw slice W.field.core.realDomain ∧
        RoomIn W.anchors.point (ρ ∘ I.indexAt W new) pw slice (p.project ⁻¹' U.field.core.realDomain))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W new) i) (le : o + a ≤ budget) :
    R.inputsAtAnchorSel fr V U W ρ pw o a := by
  have hw (j : Fin kF) : (V.retention.free (fr j)).val < W.k := (Fin.cast hk (V.retention.free (fr j))).isLt
  refine R.inputsAtAnchor_of_near_sel V old new p proj retains lower hw ?_ rooms.1 rooms.2 nonneg
  intro j
  rw [show V.frozenSel fr W = frozenSlice (fun j => Fin.cast hk (V.retention.free (fr j))) W.anchors.point
    from funext (V.frozen_eq_frozenSlice_sel W hw)]
  induction j using Fin.addCases with
  | left j => exact near o a le j
  | right j =>
    have hju := proj.free.symm.trans (hk.trans p.free)
    simp only [CommonInputs.project, Fin.append_right, new.read_free hk, old.read_free hju,
      Fin.cast_cast]
    exact NearIn.refl (fun _ _ =>
      (ContinuousLinearMap.proj _ : Space (W.n + W.k) →L[ℝ] ℝ).contDiff.contDiffAt)
      nonneg

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.InputsNear.inputsAtAnchor_sel
