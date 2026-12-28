import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChronologyDatumSwap
import Hilbert16.CleanRoom.Calculus.HistoryDatumSwap
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
/-! # Retaining the retest comparisons after replacement of installed data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (datum : PacketData P.core) (paths : PacketPathSupply P.core datum)

@[simp] theorem Endpoint.input_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).input = E.input :=
  (E.history.chain.replaceRootDatum_observations datum paths).1

@[simp] theorem Endpoint.index_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).index = E.index :=
  congrArg Prod.snd (E.history.chain.replaceRootDatum_observations datum paths).2.1

@[simp] theorem Endpoint.oldNode_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).oldNode = E.oldNode :=
  congrArg Prod.fst (E.history.chain.replaceRootDatum_observations datum paths).2.1

@[simp] theorem Endpoint.path_replaceRootDatum (E : Endpoint origin) :
    (E.replaceRootDatum datum paths).path = E.path.map (Position.replaceRootDatum datum paths) :=
  E.history.chain.path_replaceRootDatum datum paths

private theorem Position.replacedInstructions {N : ℕ} (ps : List (Position origin N)) :
    (ps.map (Position.replaceRootDatum datum paths)).map Position.instruction =
      ps.map Position.instruction := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons p.instruction) ih

private theorem Position.drop_replaceRootDatum {N : ℕ} (skip : ℕ)
    (ps : List (Position origin N)) :
    (ps.map (Position.replaceRootDatum datum paths)).drop skip =
      (ps.drop skip).map (Position.replaceRootDatum datum paths) := by
  induction skip generalizing ps with
  | zero => rfl
  | succ skip ih =>
    cases ps with
    | nil => rfl
    | cons p ps => exact ih ps

namespace Retention

variable {E D : Endpoint origin}

/-- The retested field and every retained coordinate are observations
of the same chronological stages. Source: `04-calculus.tex:1107–1137`. -/
def replaceRootDatum (r : Retention E D) :
    Retention (E.replaceRootDatum datum paths) (D.replaceRootDatum datum paths) where
  node := r.node
  free := r.free
  ordinary := r.ordinary
  slot := r.slot
  zero := r.zero
  base := r.base
  original i := (congrArg (fun f => r.node (f i)) (E.oldNode_replaceRootDatum datum paths)).trans
    ((r.original i).trans (congrArg (fun f : Fin m ↪o Fin D.m => f i) (D.oldNode_replaceRootDatum datum paths)).symm)
  oldFree := r.oldFree
  freeNode := r.freeNode
  dependent := r.dependent
  coefficients := r.coefficients
  unused := r.unused

theorem sameStage_replaceRootDatum (r : Retention E D) (sub : ℕ → ℕ) :
    (r.replaceRootDatum datum paths).SameStage sub ↔ r.SameStage sub := by
  unfold SameStage
  rw [Endpoint.input_replaceRootDatum, Endpoint.input_replaceRootDatum,
    Endpoint.index_replaceRootDatum, Endpoint.index_replaceRootDatum]
  rfl

/-- The given retest receipts are still receipts for the same actual
prefixes and independent-input maps after changing the installed datum.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:256–269`. -/
theorem chronological_replaceRootDatum (r : Retention E D) {sub : ℕ → ℕ}
    (h : r.chronological sub) : (r.replaceRootDatum datum paths).chronological sub := by
  refine ⟨(r.sameStage_replaceRootDatum datum paths sub).2 h.1, h.2.1, ?_⟩
  obtain ⟨skip, bound, selected, matched⟩ := h.2.2
  refine ⟨skip, bound, ?_, ?_⟩
  · intro hs
    unfold Endpoint.instructions
    erw [Endpoint.path_replaceRootDatum, Position.replacedInstructions]
    exact selected hs
  · erw [Endpoint.path_replaceRootDatum, Endpoint.path_replaceRootDatum,
      Position.drop_replaceRootDatum]
    refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (matched.imp ?_))
    intro old new proof
    obtain ⟨g, seq, same, insertion, step, clock, maps⟩ := proof
    exact ⟨g.replaceRootDatum datum paths, seq, (g.sameStage_replaceRootDatum datum paths seq).2 same,
      insertion, step, clock, maps⟩

end Retention

#print axioms Retention.chronological_replaceRootDatum

end Hilbert16.CleanRoom
