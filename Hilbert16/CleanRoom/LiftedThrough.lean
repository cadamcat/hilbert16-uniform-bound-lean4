import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparedReadings
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.OpeningReadings
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionReadings
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThinSteps
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
/-! # The transverse equation along a chronological comparison

At each pair of positions the opening equation is still read
through the actual map to the start chart. The paired comparisons
are indexed by the number of old changes already treated. All
their independent domains are measured from the selected opening.
Source: `05-elimination.tex:233–245,254–269,319–332,345–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r order accuracy budget pw cnt t : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ} {dim : I.k = O.k}

def openingEquation (R : LiftRequest X I L) (h : I.Earlier E) (time : ℕ → ℕ) : Prop :=
  match R.mode with
  | .thickness _ u _ => ∃ j, R.ThicknessEquation h (u 0) time j
  | .promotion _ _ q _ => R.PromotionEquation h q.sign

def liftedThrough (R : LiftRequest X I L) (V : Segment X I E) (dim : I.k = O.k)
    (time : ℕ → ℕ) (ρ : ℕ → ℝ) (pw order accuracy t : ℕ) : Prop :=
  V.InitialReadings ∧ V.StoredStart ∧
  (∀ i c, V.changes[i]? = some c → V.validChange i c) ∧
  R.orderedThrough V t ∧ R.pairedThrough V O ρ pw order accuracy t ∧
  I.Earlier O ∧ O.Earlier E ∧
  O.StableThrough E (fun j => Fin.cast dim (R.retention.free j)) (V.hitScale ρ) pw ∧
  R.openingEquation V.earlier time ∧ V.ReadsRoom ∧
  (X.history.chain.cutsKeepSlices → I.history.chain.cutsKeepSlices → E.history.chain.cutsKeepSlices)

theorem liftedThrough.skip (prev : R.liftedThrough V dim time ρ pw order accuracy t)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (inactive : c.shape = none) :
    R.liftedThrough V dim time ρ pw order accuracy (t + 1) := by
  obtain ⟨reads, stored, valid, ordered, paired, rest⟩ := prev
  exact ⟨reads, stored, valid, ordered.skip hc inactive, paired.skip hc inactive, rest⟩

theorem openingEquation.extend_kept {h : I.Earlier E} (eq : R.openingEquation h time)
    (tail : E.Earlier Z) (kept : E.AnchorsKept Z tail)
    (fixed : R.mode.fresh = 1 → ∀ j : Fin E.n, j.val = 0 → ∃ l : Fin Z.n, l.val = j.val ∧
      ∀ x, E.inputAt Z tail x (Fin.castAdd E.k j) = x (Fin.castAdd Z.k l)) :
    R.openingEquation (h.trans tail) (time ∘ E.indexAt Z tail) := by
  unfold openingEquation at eq ⊢
  cases mode : R.mode with
  | thickness =>
    rw [mode] at eq
    obtain ⟨j, heq⟩ := eq
    obtain ⟨l, same, read⟩ := fixed (by rw [mode]; rfl) j heq.1
    exact ⟨l, heq.extend_kept tail kept same.symm read⟩
  | promotion =>
    rw [mode] at eq
    exact PromotionEquation.extend eq tail

theorem liftedThrough.extend_empty (prev : R.liftedThrough V dim time ρ pw order accuracy t)
    (S : Segment E E Z) (empty : S.shape = [])
    (plain : ∀ (i : ℕ) (c : Change E.m E.k), S.changes[i]? = some c → c.Structural)
    (kept : E.AnchorsKept Z S.earlier) (step : Z.path.length ≤ E.path.length + 1)
    (pos : ∀ᶠ i in atTop, 0 < V.hitScale ρ i)
    (fixed : R.mode.fresh = 1 → ∀ j : Fin E.n, j.val = 0 → ∃ l : Fin Z.n, l.val = j.val ∧
      ∀ x, S.atStart x (Fin.castAdd E.k j) = x (Fin.castAdd Z.k l))
    (uncut : ∀ i ∈ Z.instructions.drop E.instructions.length, i.noCut) :
    R.liftedThrough (V.extend S) dim (time ∘ E.indexAt Z S.earlier) ρ pw order accuracy t := by
  obtain ⟨reads, stored, valid, ordered, paired, init, start, stable, equation, room, slices⟩ := prev
  refine ⟨reads.extend S, stored.extend S, V.extend_valid S valid plain, ordered.append_empty S empty,
    paired.append_empty empty, init, start.trans S.earlier, ?_,
    equation.extend_kept S.earlier kept fixed, room.extend S uncut,
    fun hX hI => S.earlier.cutsKeepSlices_uncut (slices hX hI) uncut⟩
  rw [Segment.hitScale, Endpoint.indexAt_trans V.earlier S.earlier]
  exact stable.extend_kept kept step pos

#print axioms liftedThrough.skip
#print axioms openingEquation.extend_kept
#print axioms liftedThrough.extend_empty

end Hilbert16.CleanRoom.LiftRequest
