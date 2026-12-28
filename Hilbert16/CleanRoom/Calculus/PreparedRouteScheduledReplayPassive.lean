import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestMoveArrays
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPairedMove
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
/-! # Passive input samples on the selected output clock -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D R S : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)

theorem project_select (x : Space (D.n + D.k)) :
    p.project x = select p.ordinary p.free x := congrFun p.project_eq x

/-- The extra ordinary parameters are inserted after both old blocks.
The specified new passive values use the output index of the old
move, while the input anchors use its incoming index.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269`. -/
theorem replayAt_passive_pair (g : ScheduledPreparedRetention R S)
    {r : Space q} {z z' : ℕ → Space q} {hz : Tendsto z atTop (𝓝 r)} {hz' : Tendsto z' atTop (𝓝 r)}
    (old : Move.ScheduledPreparedMove (.passive E.b r z hz) E.slots E.anchors)
    (new : Move.ScheduledPreparedMove (.passive D.b r z' hz') D.slots D.anchors)
    {u v w : ℕ → ℕ} (hv : StrictMono v) (hw : StrictMono w)
    (ins : p.sameInsertion g)
    (prior : p.Chronological (old.clock ∘ (v ∘ w)) (fun _ _ h => h.zeroCoefficients))
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (old.clock (v (w a))))
    (keep : p.KeepsAddedAt S (u ∘ w) (old.clock ∘ v ∘ w))
    (sample : ∀ a, z' a = z (v (w (new.clock a)))) :
    g.ReplayAt (E.chain.move (.passive E.b r z hz) old).endpoint u v := by
  let σ : Fin (E.n + q) ↪ Fin (D.n + q) :=
    ⟨passiveSigma p.ordinary q, passiveSigma_injective p.ordinary.injective q⟩
  have base : ∀ i, (Fin.append D.b r) (σ i) = (Fin.append E.b r) i := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      simpa only [σ, Function.Embedding.coeFn_mk, passiveSigma, Fin.addCases_left, Fin.append_left]
        using p.base j
    | right j =>
      change Fin.append D.b r (passiveSigma p.ordinary q (Fin.natAdd E.n j)) = _
      rw [passiveSigma, Fin.addCases_right, Fin.append_right, Fin.append_right]
  let out := p.afterPairedMove old new σ base
  have le : E.n ≤ D.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have diff : D.n + q - (E.n + q) = D.n - E.n := by omega
  have shift : ∀ i, (p.ordinary i).val = (D.n - E.n) + i.val := prior.2.1.1
  have pass : out.Passive := by
    constructor
    · intro i
      change Fin (E.n + q) at i
      change (σ i).val = (D.n + q - (E.n + q)) + i.val
      induction i using Fin.addCases with
      | left j =>
        simp only [σ, Function.Embedding.coeFn_mk, passiveSigma, Fin.addCases_left, Fin.val_castAdd]
        rw [shift, diff]
      | right j =>
        simp only [σ, Function.Embedding.coeFn_mk, passiveSigma, Fin.addCases_right, Fin.val_natAdd]
        omega
    · intro j fresh
      change Fin (D.n + q) at j
      change j ∉ range σ at fresh
      induction j using Fin.addCases with
      | left l =>
        have added : l ∉ range p.ordinary := by
          rintro ⟨i, rfl⟩
          exact fresh ⟨Fin.castAdd q i, by simp [σ, passiveSigma]⟩
        change (Fin.append D.b r) (Fin.castAdd q l) = 0
        rw [Fin.append_left]
        exact prior.2.1.2 l added
      | right l => exact (fresh ⟨Fin.natAdd E.n l, by simp [σ, passiveSigma]⟩).elim
  have point (a : ℕ) : old.regime.point a =
      passiveInputInsert E.n q E.k (E.anchors.point (old.clock a)) (z a) :=
    congrFun old.along.choose_spec a
  have point' (a : ℕ) : new.regime.point a =
      passiveInputInsert D.n q D.k (D.anchors.point (new.clock a)) (z' a) :=
    congrFun new.along.choose_spec a
  refine p.replayAt_move old new σ base g hv hw ins prior keep
    ⟨HEq.rfl, HEq.rfl, pass, diff⟩ (Or.inr (Or.inr (Or.inl ⟨q, r, rfl, rfl⟩))) ?_ ?_ ?_
  · intro x
    erw [p.project_select, out.project_select]
    exact select_passiveProjection p.ordinary p.free x
  · intro a
    erw [point' a, point, out.project_select]
    change select (passiveSigma p.ordinary q) p.free _ = _
    rw [select_passiveInsert, ← p.project_select, hit, sample]
  · intro a i j eq _
    have same : i = Fin.castAdd q j := Fin.ext eq
    rw [same, point', passiveInputInsert, Fin.append_left, Fin.append_left]

#print axioms project_select
#print axioms replayAt_passive_pair

end Hilbert16.CleanRoom.ScheduledPreparedRetention
