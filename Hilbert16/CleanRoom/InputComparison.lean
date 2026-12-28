import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.ComparePlaced
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.FrozenSegment
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PairedRead
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The input comparison carried by a replay

At each pair of stages compare the ordinary inputs of the two prefix
maps at the common argument. All free inputs agree exactly because
the charts preserve their indices. The combined comparison gives the
one on the frozen balls of the final segment.
Source: `05-elimination.tex:233–245,254–269,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r l k' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

/-- The ordinary components of the two actual prefix maps. -/
def InputsNear (old : J.Earlier U) (new : I.Earlier W)
    (p : CommonInputs U W l) (proj : CommonInputs J I 1)
    (free : Fin k' → Fin W.k) (ρ : ℕ → ℝ) (pw budget : ℕ) : Prop :=
  ∀ o a, o + a ≤ budget → ∀ j : Fin J.n,
    NearIn W.anchors.point (ρ ∘ I.indexAt W new) pw (frozenSlice free W.anchors.point) o a
      (fun _ x => proj.project (I.inputAt W new x) (Fin.castAdd J.k j))
      (fun _ x => J.inputAt U old (p.project x) (Fin.castAdd J.k j))

theorem InputsNear.opening (new : I.Earlier W) (p : CommonInputs J W l)
    (proj : CommonInputs J I 1) (input : ∀ x, proj.project (I.inputAt W new x) = p.project x)
    (free : Fin k' → Fin W.k) {ρ : ℕ → ℝ} (pos : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W new) i)
    (pw budget : ℕ) : InputsNear (Or.inl rfl : J.Earlier J) new p proj free ρ pw budget := by
  intro o a _ j
  have eq : J.inputAt J (Or.inl rfl : J.Earlier J) = id := Endpoint.inputAt_refl _
  have same : (fun _ : ℕ => fun x => proj.project (I.inputAt W new x) (Fin.castAdd J.k j)) =
      fun _ x => p.project x (Fin.castAdd J.k j) :=
    funext fun _ => funext fun x => congrFun (input x) _
  erw [eq, same]
  refine NearIn.refl (fun _ x => ?_) pos
  simp only [CommonInputs.project, Fin.append_left]
  exact (ContinuousLinearMap.proj (Fin.castAdd W.k (p.ordinary j)) :
    Space (W.n + W.k) →L[ℝ] ℝ).contDiff.contDiffAt

theorem Endpoint.Earlier.read_free {D E : Endpoint source} (h : D.Earlier E)
    (hk : D.k = E.k) (x : Space (E.n + E.k)) (j : Fin D.k) :
    D.inputAt E h x (Fin.natAdd D.n j) = x (Fin.natAdd E.n (Fin.cast hk j)) := by
  obtain ⟨_, flow⟩ := Endpoint.inputAt_free h
  simpa only [Fin.cast_cast, Fin.cast_eq_self] using flow x (Fin.cast hk j)

theorem InputsNear.inputsAtAnchor {R : LiftRequest X I L} (V : Segment X I E)
    {old : J.Earlier U} {new : I.Earlier W} {p : CommonInputs U W R.mode.fresh}
    {proj : CommonInputs J I 1} (retains : p.retains) (lower : ∀ i, (proj.ordinary i).val = i.val)
    {ρ : ℕ → ℝ} {pw budget o a : ℕ} (hk : I.k = W.k)
    (near : InputsNear old new p proj (fun j => Fin.cast hk (V.retention.free j)) ρ pw budget)
    (rooms : let slice := frozenSlice (fun j => Fin.cast hk (V.retention.free j)) W.anchors.point
      RoomIn W.anchors.point (ρ ∘ I.indexAt W new) pw slice W.field.core.realDomain ∧
        RoomIn W.anchors.point (ρ ∘ I.indexAt W new) pw slice (p.project ⁻¹' U.field.core.realDomain))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W new) i) (le : o + a ≤ budget) :
    R.inputsAtAnchor V U W ρ pw o a := by
  have hw (j : Fin X.k) : (V.retention.free j).val < W.k := (Fin.cast hk (V.retention.free j)).isLt
  refine R.inputsAtAnchor_of_near V old new p proj retains lower hw ?_ rooms.1 rooms.2 nonneg
  intro j
  rw [show V.frozen W = frozenSlice (fun j => Fin.cast hk (V.retention.free j)) W.anchors.point
    from funext (V.frozen_eq_frozenSlice W hw)]
  induction j using Fin.addCases with
  | left j => exact near o a le j
  | right j =>
    have hju := proj.free.symm.trans (hk.trans p.free)
    simp only [CommonInputs.project, Fin.append_right, new.read_free hk, old.read_free hju,
      Fin.cast_cast]
    exact NearIn.refl (fun _ _ =>
      (ContinuousLinearMap.proj _ : Space (W.n + W.k) →L[ℝ] ℝ).contDiff.contDiffAt)
      nonneg

#print axioms InputsNear.opening
#print axioms Endpoint.Earlier.read_free
#print axioms InputsNear.inputsAtAnchor

end Hilbert16.CleanRoom
