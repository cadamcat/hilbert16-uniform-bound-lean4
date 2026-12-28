import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPassive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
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
/-! # Matched zero sections at the retained last ordinary input -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem select_insert_section {n N k K : ℕ} (σ : Fin n → Fin N) (τ : Fin k → Fin K)
    (x : Space (N+K)) :
    select (passiveSigma σ 1) τ (Move.insert N K x) = Move.insert n k (select σ τ x) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    rw [select_ordinary]
    unfold Move.insert
    rw [Fin.append_left,Fin.append_left]
    induction j using Fin.lastCases with
    | last =>
      have idx : passiveSigma σ 1 (Fin.last n) = Fin.last N := by
        change passiveSigma σ 1 (Fin.natAdd n (0 : Fin 1)) = _
        rw [passiveSigma,Fin.addCases_right]
        rfl
      rw [idx,Fin.snoc_last,Fin.snoc_last]
    | cast j =>
      have idx : passiveSigma σ 1 j.castSucc = (σ j).castSucc := by
        change passiveSigma σ 1 (Fin.castAdd 1 j) = Fin.castAdd 1 (σ j)
        simp [passiveSigma]
      rw [idx,Fin.snoc_castSucc,Fin.snoc_castSucc,select_ordinary]
  | right j => simp [select,selectIndex,coordinateSelector_apply,Move.insert]

private theorem select_remove_section {n N k K : ℕ} (σ : Fin n → Fin N) (τ : Fin k → Fin K)
    (x : Space ((N + 1) + K)) :
    select σ τ (Move.remove N K x) = Move.remove n k (select (passiveSigma σ 1) τ x) := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    have idx : passiveSigma σ 1 i.castSucc = (σ i).castSucc := by
      change passiveSigma σ 1 (Fin.castAdd 1 i) = Fin.castAdd 1 (σ i)
      simp [passiveSigma]
    simp only [select_ordinary, Move.remove, Fin.append_left, idx]
  | right i => simp only [select_free, Move.remove, Fin.append_right]

variable {T TU TW : Type} {m n k MU KU NU MW KW NW dU dW : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+1) 0}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+1) 0}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {freeU : Fin k ↪o Fin KU} {freeW : Fin k ↪o Fin KW}
  {HU : ScheduledPreparedChain source freeU YU BU} {HW : ScheduledPreparedChain source freeW YW BW}
  {R S : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention R S)
  {u v w : ℕ → ℕ}

/-- The retained last input is the last input in the enlarged chart.
Removing it at the anchors and inserting zero in the physical maps
therefore commute with the retained projection.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:710–748`. -/
theorem replayAt_section_pair (p : ScheduledPreparedRetention HU.endpoint HW.endpoint)
    (old : Move.ScheduledPreparedMove (.section NU) YU BU)
    (new : Move.ScheduledPreparedMove (.section NW) YW BW)
    (hv : StrictMono v) (hw : StrictMono w) (ins : p.sameInsertion g)
    (prior : p.Chronological (old.clock ∘ (v ∘ w)) (fun _ _ h => h.zeroCoefficients))
    (hit : ∀ a, p.project (BW.point a) = BU.point (old.clock (v (w a))))
    (keep : p.KeepsAddedAt S (u ∘ w) (old.clock ∘ v ∘ w)) :
    g.ReplayAt (HU.move (.section NU) old).endpoint u v := by
  let emb : Fin (NU+1) ↪ Fin (NW+1) := p.ordinary
  have le : NU+1 ≤ NW+1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding emb
  have shift : ∀ i : Fin (NU+1), (emb i).val = (NW+1-(NU+1))+i.val := prior.2.1.1
  let σ : Fin NU ↪ Fin NW :=
    ⟨fun i => ⟨(emb i.castSucc).val, by rw [shift, Fin.val_castSucc]; omega⟩,
      fun i j eq => Fin.castSucc_injective _ (emb.injective (Fin.ext (congrArg (fun a : Fin NW => a.val) eq)))⟩
  have first (i : Fin NU) : (σ i).val = NW - NU + i.val := by
    change (emb i.castSucc).val = _
    rw [shift, Fin.val_castSucc]
    omega
  have ord : (emb : Fin (NU+1) → Fin (NW+1)) = passiveSigma σ 1 := by
    funext j
    induction j using Fin.addCases with
    | left i =>
      rw [passiveSigma, Fin.addCases_left]
      exact Fin.ext rfl
    | right i =>
      rw [passiveSigma, Fin.addCases_right]
      apply Fin.ext
      rw [shift, Fin.val_natAdd, Fin.val_natAdd]
      omega
  let out := p.afterPairedMove old new σ (fun _ => rfl)
  have insert : p.sameInsertion out :=
    ⟨HEq.rfl, HEq.rfl, ⟨first, fun _ _ => rfl⟩, by change NW - NU = NW+1 - (NU+1); omega⟩
  have action : p.step (.restrict NU) (.restrict NW) := by
    right; right; right; left
    refine ⟨NU, NW, rfl, rfl, rfl, rfl, ?_⟩
    change (emb (Fin.last NU)).val = NW
    rw [shift, Fin.val_last]
    omega
  refine p.replayAt_move old new σ (fun _ => rfl) g hv hw ins prior keep insert action ?_ ?_ ?_
  · intro x
    erw [p.project_select, out.project_select]
    change select emb p.free (Move.insert NW KW x) = Move.insert NU KU (select σ p.free x)
    erw [ord]
    exact select_insert_section σ p.free x
  · intro a
    change out.project (new.along.choose.point a) = old.along.choose.point (v (w (new.clock a)))
    rw [new.along.choose_spec, old.along.choose_spec]
    have read := hit (new.clock a)
    erw [out.project_select]
    erw [p.project_select] at read
    change select emb p.free (BW.point (new.clock a)) = _ at read
    erw [ord] at read
    change select σ p.free (Move.remove NW KW (BW.point (new.clock a))) =
      Move.remove NU KU (BU.point (old.clock (v (w (new.clock a)))))
    erw [← read]
    exact select_remove_section σ p.free _
  · intro a i j eq _
    have same : j = i.castSucc := Fin.ext eq.symm
    change new.along.choose.point a (Fin.castAdd KW i) = BW.point (new.clock a) (Fin.castAdd KW j)
    rw [new.along.choose_spec, same]
    simp only [Move.sample, Function.comp_apply, Move.remove, Fin.append_left]

#print axioms replayAt_section_pair

end Hilbert16.CleanRoom.ScheduledPreparedRetention
