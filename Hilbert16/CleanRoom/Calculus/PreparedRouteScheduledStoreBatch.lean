import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainTaylor
/-! # Finite simultaneous formation of the ambient Taylor formulas -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d t : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Each step stores one bounded formula and reindexes the
remaining ones. All the previous values and coefficient trees
survive on the final chart, including the empty family case.
Source: `04-calculus.tex:197–241,623–652`, `05-elimination.tex:264–281,307–332`. -/
theorem ScheduledPreparedFormationOn.store_batch (formation : ScheduledPreparedFormationOn source)
    (H : ScheduledPreparedChain source free Y B) (f : Fin t → PacketFormula (d+1) n m k)
    (valid : ∀ i, Stage.wellFormed Y B (f i)) (bound : ∀ i, BoundedNear B.point b (value Y (f i)))
    (safe : ∀ i, ∀ γ ∈ (f i).Monomials, 0 ≤ exponentOfCoordinates m γ) :
    Nonempty (ScheduledBatch H (fun i => value Y (f i))) := by
  induction t generalizing d with
  | zero =>
    exact ⟨⟨d, Y, AnchoredPacketMap.identity _ B, H, rfl, fun _ => rfl, fun _ => rfl,
      rfl, rfl, id, id, id, id, fun _ _ => rfl, (OrderIso.refl _).toOrderEmbedding,
      fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, Fin.elim0, .refl H.endpoint, fun i => i.elim0⟩⟩
  | succ t ih =>
    let j := Fin.last t
    obtain ⟨R⟩ := formation (ScheduledPreparedRawStack.start H) (f j) (valid j)
    have pos := R.positive_of_bound (bound j)
    let K := H.absorb (f j) (valid j) R pos
    let g (i : Fin t) := (f i.castSucc).map Fin.castSucc id id id
    obtain ⟨S⟩ := ih K g (fun i => R.replayed_formula_wellFormed _ (valid i.castSucc))
      (fun i => scheduled_bound_after_store R _ (bound i.castSucc))
      (fun i => by unfold g; rw [monomials_map]; exact safe i.castSucc)
    have inside (x) (hx : x ∈ (S.fields 0).core.realDomain) : x ∈ (R.stored 0).core.realDomain := by
      have := S.pull.admissible x hx
      rwa [S.identity] at this
    refine ⟨{
      count := S.count
      fields := S.fields
      pull := R.storedMap.comp S.pull
      history := S.history
      identity := S.identity
      nodes := S.nodes
      frees := S.frees
      initial := S.initial
      index := S.index
      graph := fun h => S.graph (H.graphRecipe_absorb _ (valid j) R pos h)
      uncut := ?_
      hit := fun h => S.hit (H.through_absorb _ (valid j) R pos h)
      fixed := fun h => S.fixed (H.fixedFreeAlong_comp (v := id) (t := R.storedMap.subsequence)
        h R.storedMap.strictMono)
      root := S.root
      kept := Fin.castSuccOrderEmb.trans S.kept
      name := fun i => S.name i.castSucc
      oldValues := fun i x hx => (S.oldValues i.castSucc hx).trans (R.stored_old_value i (inside x hx))
      oldTrees := fun i => (S.oldTrees i.castSucc).trans (R.stored_old_tree i)
      output := Fin.snoc S.output (S.kept (Fin.last (d+1)))
      plain := (PlainExtension.store H (f j) (valid j) R pos (safe j)).trans S.plain
      literal := ?_ }⟩
    · intro old
      apply S.uncut
      simp only [K, ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
        ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
      exact ⟨old, True.intro⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact fun x hx => (S.oldValues _ hx).trans (R.stored_result_value (inside x hx))
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact fun x hx => (S.literal i hx).trans (R.replayed_formula_value _ (inside x hx))

/-- The depth can be chosen separately for every operand. In particular
a formula for a derivative can be included as its own operand.
Source: `05-elimination.tex:264–281,307–317`. -/
theorem ScheduledPreparedFormationOn.store_taylors (formation : ScheduledPreparedFormationOn source)
    (H : ScheduledPreparedChain source free Y B) (f : Fin t → PacketFormula (d+1) n m k)
    (valid : ∀ i, Stage.wellFormed Y B (f i)) (bound : ∀ i, BoundedNear B.point b (value Y (f i)))
    (safe : ∀ i, ∀ γ ∈ (f i).Monomials, 0 ≤ exponentOfCoordinates m γ)
    (axis : Fin n) (depth : Fin t → ℕ) :
    Nonempty (ScheduledBatch H (fun i => reverseTaylor (Fin.castAdd k axis) (depth i) (value Y (f i)))) := by
  let g (i : Fin t) := (f i).reverseTaylor axis (depth i)
  have pay (i : Fin t) : BoundedNear B.point b (value Y (g i)) := by
    obtain ⟨R⟩ := formation (ScheduledPreparedRawStack.start H) (f i) (valid i)
    exact scheduled_reverseTaylor_bounded _ R (R.positive_of_bound (bound i)) axis (depth i)
  have eq (i : Fin t) : reverseTaylor (Fin.castAdd k axis) (depth i) (value Y (f i)) = value Y (g i) :=
    (funext (eval_reverseTaylor _ _ (fun j => (Y j).value) (Y 0).scale (depth i))).symm
  simp only [eq]
  exact formation.store_batch H g (fun i => admissible_reverseTaylor _ axis (valid i) (depth i)) pay
    (fun i γ h => safe i γ ((f i).reverse_monomials _ _ h))

end Hilbert16.CleanRoom.Route
