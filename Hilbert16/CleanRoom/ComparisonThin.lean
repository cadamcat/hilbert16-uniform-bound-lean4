import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RetainedSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessSolve
/-! # Transport of the first ordinary coordinate in thickness replay

The placement is followed by changes that keep the additional
ordinary coordinate independent. The affine extension fixes it,
a store only changes its index, and a passive extension inserts
the new unknowns after it.
Source: `05-elimination.tex:233–245,254–269,319–332,389–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W Z O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {u : ℝ} {pw : ℕ} {ρ : ℕ → ℝ} {dim : I.k = O.k}

def thinAt (R : LiftRequest X I L) (dim : I.k = O.k) (h : I.Earlier W)
    (time : ℕ → ℕ) (u : ℝ) (ρ : ℕ → ℝ) (pw : ℕ) : Prop :=
  O.Earlier W ∧
  O.StableThrough W (fun j => Fin.cast dim (R.retention.free j)) (ρ ∘ I.indexAt W h) pw ∧
  ∃ j, R.ThicknessEquation h u time j

theorem thinAt.extend_kept {h : I.Earlier W}
    (thin : R.thinAt dim h time u ρ pw) (tail : W.Earlier Z)
    (kept : W.AnchorsKept Z tail) {i : Instruction} (step : Z.instructions = W.instructions ++ [i])
    (pos : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt W h) i)
    (fixed : ∀ j : Fin W.n, j.val = 0 → ∃ l : Fin Z.n, l.val = j.val ∧
      ∀ x, W.inputAt Z tail x (Fin.castAdd W.k j) = x (Fin.castAdd Z.k l)) :
    R.thinAt dim (h.trans tail) (time ∘ W.indexAt Z tail) u ρ pw := by
  obtain ⟨prior, stable, j, eq⟩ := thin
  obtain ⟨l, same, read⟩ := fixed j eq.1
  refine ⟨prior.trans tail, ?_, l, eq.extend_kept tail kept same.symm read⟩
  rw [Endpoint.indexAt_trans h tail]
  intro U start last hk
  exact stable.extend_kept kept (Endpoint.one_step_length step).le pos start last hk

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {A₀ : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (A₀ 0).core}

theorem thinAt.store (H : StageHistory source A₀ B) {h : I.Earlier H.endpoint}
    (thin : R.thinAt dim h time u ρ pw)
    (f : PacketFormula (d + 1) N M K) (adm : Stage.wellFormed A₀ B f)
    (ok : (H.packet f).isSome) (positive : ((H.packet f).get ok).Positive)
    (can : Stage.canStore A₀ B f ok)
    (pos : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt H.endpoint h) i) :
    let S := H.storeSegment f adm ok positive can
    R.thinAt dim (h.trans S.earlier)
      (time ∘ H.endpoint.indexAt (H.absorb f adm ok positive can).endpoint S.earlier) u ρ pw := by
  let tail := (H.storeSegment f adm ok positive can).earlier
  refine thin.extend_kept tail (H.absorb_anchorsKept f adm ok positive can tail)
    (H.absorb_instructions f adm ok positive can) pos ?_
  intro j _
  refine ⟨j, rfl, fun x => ?_⟩
  rw [H.absorb_inputAt f adm ok positive can tail]
  rfl

theorem thinAt.passive (H : StageHistory source A₀ B) {h : I.Earlier H.endpoint}
    (thin : R.thinAt dim h time u ρ pw)
    {q : ℕ} {v : Space q} {A' : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c v)}
    {B' : PacketRegimeWitness (A' 0).core} (H' : StageHistory source A' B')
    (tail : H.endpoint.Earlier H'.endpoint) (step : H'.endpoint.instructions =
      H.endpoint.instructions ++ [.passive v]) (idx : H.endpoint.indexAt H'.endpoint tail = id)
    (read : H.endpoint.inputAt H'.endpoint tail =
      (passiveInputProjection N q K : Space ((N + q) + K) → Space (N + K)))
    (kept : H.endpoint.AnchorsKept H'.endpoint tail)
    (pos : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt H.endpoint h) i) :
    R.thinAt dim (h.trans tail) time u ρ pw := by
  have move := thin.extend_kept tail kept step pos
  rw [idx, Function.comp_id] at move
  refine move fun j _ => ⟨Fin.castAdd q j, rfl, fun x => ?_⟩
  rw [read]
  change passiveInputProjection N q K x (Fin.castAdd K j) = x (Fin.castAdd K (Fin.castAdd q j))
  change Fin N at j
  change Space ((N + q) + K) at x
  simp only [passiveInputProjection, coordinateSelector_apply, passiveInputIndex, Fin.addCases_left]
  rfl

#print axioms thinAt.extend_kept
#print axioms thinAt.store
#print axioms thinAt.passive

end Hilbert16.CleanRoom.LiftRequest
