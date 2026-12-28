import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrialBlock
/-! # The independent equation test at a replayed solve

The common projection preserves the order of the final unknown block.
Componentwise comparison of the selected slots at frozen points yields
the differentiated equation comparison on the whole trial ball.
Source: `05-elimination.tex:319–332,425–435,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r l l' q d d' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

theorem CommonInputs.retains.unknown {extra : ℕ} {p : CommonInputs U W extra}
    (h : p.retains) (du : U.n = l + q) (dw : W.n = l' + q) (j : Fin q) :
    p.ordinary (Fin.cast du.symm (Fin.natAdd l j)) = Fin.cast dw.symm (Fin.natAdd l' j) := by
  apply Fin.ext
  rw [h]
  simp only [Fin.val_cast, Fin.val_natAdd]
  have := p.count
  omega

theorem LiftRequest.trialAtAnchor_of_near (R : LiftRequest X I L) (V : Segment X I E)
    (start : I.Earlier W) (p : CommonInputs U W R.mode.fresh) (retained : p.retains)
    (du : U.n = l + q) (dw : W.n = l' + q)
    (idx : Fin q → Fin (d + 1)) (idx' : Fin q → Fin (d' + 1))
    (hu : d = U.d) (hw : d' = W.d)
    {ρ : ℕ → ℝ} {power order accuracy : ℕ}
    (nn : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W start) i)
    (hk : I.k = W.k)
    (roomW : RoomIn W.anchors.point (ρ ∘ I.indexAt W start) power
      (frozenSlice (fun j => Fin.cast hk (V.retention.free j)) W.anchors.point)
      W.field.core.realDomain)
    (roomU : RoomIn W.anchors.point (ρ ∘ I.indexAt W start) power
      (frozenSlice (fun j => Fin.cast hk (V.retention.free j)) W.anchors.point)
      (p.project ⁻¹' U.field.core.realDomain))
    (near : ∀ j, NearIn W.anchors.point (ρ ∘ I.indexAt W start) power
      (frozenSlice (fun j => Fin.cast hk (V.retention.free j)) W.anchors.point) order accuracy
      (fun _ x => W.equations idx' hw x j)
      (fun _ x => U.equations idx hu (p.project x) j)) :
    R.trialAtAnchor V U W ρ power order accuracy l l' idx idx' := by
  have hw' (j : Fin X.k) : (V.retention.free j).val < W.k := (Fin.cast hk (V.retention.free j)).isLt
  refine ⟨start, p, du, dw, hu, hw, retained, retained.unknown du dw,
    V.closeOn_freeze (f := fun _ => W.equations idx' hw)
      (g := fun _ x => U.equations idx hu (p.project x)) ?_
      (V.compare_admitted p hw' roomW roomU nn) nn⟩
  have eq : V.frozen W = frozenSlice (fun j => Fin.cast hk (V.retention.free j)) W.anchors.point :=
    funext (V.frozen_eq_frozenSlice W hw')
  rw [eq]
  exact near

/-- The order requirement uniquely determines the common projection. -/
theorem CommonInputs.retains.project_eq {extra : ℕ} {p p' : CommonInputs U W extra}
    (h : p.retains) (h' : p'.retains) : p.project = p'.project := by
  have eq : p.ordinary = p'.ordinary := by
    ext j
    exact (h j).trans (h' j).symm
  funext x
  simp only [CommonInputs.project, eq]

theorem LiftRequest.trialAtAnchor.close {R : LiftRequest X I L} {V : Segment X I E}
    {ρ : ℕ → ℝ} {power order accuracy : ℕ}
    {idx : Fin q → Fin (d + 1)} {idx' : Fin q → Fin (d' + 1)}
    (h : R.trialAtAnchor V U W ρ power order accuracy l l' idx idx')
    (start : I.Earlier W) (p : CommonInputs U W R.mode.fresh) (retained : p.retains)
    (hu : d = U.d) (hw : d' = W.d) :
    CloseOn W.anchors.point (ρ ∘ I.indexAt W start) power order accuracy
      (fun a => {x | let y := V.freeze W a x
                     y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain})
      (fun a x => W.equations idx' hw (V.freeze W a x))
      (fun a x => U.equations idx hu (p.project (V.freeze W a x))) := by
  obtain ⟨_, p', _, _, _, _, hp', _, close⟩ := h
  rw [retained.project_eq hp']
  exact close

#print axioms LiftRequest.trialAtAnchor.close
#print axioms CommonInputs.retains.unknown
#print axioms LiftRequest.trialAtAnchor_of_near

end Hilbert16.CleanRoom
