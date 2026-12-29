import Hilbert16.CleanRoom.Calculus.RealIndependentJets
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
/-! # Angular raw bounds on the independent frame of the real square -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationNumerics Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped ContDiff

private theorem squareOldIndex_free_iff (n k q : ℕ) (j : Fin ((n + k) + q)) (l : Fin k) :
    squareOldIndex n k q j = Fin.natAdd (n + q) l ↔ j = timePacketFreeSlots n k q l := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) j
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;>
      simp only [squareOldIndex, timePacketFreeSlots, Function.Embedding.trans_apply,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.addCases_left, Fin.addCases_right,
        Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] <;> omega
  · simp only [squareOldIndex, timePacketFreeSlots, Function.Embedding.trans_apply,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.addCases_left, Fin.addCases_right,
      Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega

/-- The real square frame word in the old packet’s independent coordinate order. -/
def squareRealRawWord {n k q a : ℕ} (word : Fin a → Fin ((n + k) + q)) :
    List (ComplexDerivativeSlot ((n + q) + k)) :=
  List.ofFn (fun j => (squareOldIndex n k q (word j), false))

private def squareRealJetWords (n k q d : ℕ) : Finset (List (ComplexDerivativeSlot ((n + q) + k))) := by
  classical
  exact ((Finset.range (d + 1)).biUnion fun a =>
    (Finset.univ : Finset (Fin a → Fin ((n + k) + q))).image squareRealRawWord).biUnion
      fun w => w.sublists.toFinset

/-- Request both actual root raws and every independent real frame word needed
for differentiating the real square through the finite order.
Source: `04-calculus.tex:34–50,90–109,588–605,675–687`. -/
def squareRealJetDemand {m n k q : ℕ} {b : Space (n + q)}
    (R : PacketRequest m (n + q) k b) (d : ℕ) : PacketRequest m (n + q) k b := by
  classical
  exact { R with
    labels := R.labels ∪ (Finset.univ : Finset Bool).image (fun sign => (sign, PacketLabel.root m))
    derivatives := R.derivatives ∪ squareRealJetWords n k q d
    derivatives_sublist := R.derivatives_sublist.union (SublistClosed.biUnion_sublists _)
    jetOrder := max d R.jetOrder }

theorem squareRealJetDemand_mem {m n k q a d : ℕ} {b : Space (n + q)}
    (R : PacketRequest m (n + q) k b) (order : a ≤ d) (word : Fin a → Fin ((n + k) + q)) :
    squareRealRawWord word ∈ (squareRealJetDemand R d).derivatives := by
  classical
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨squareRealRawWord word, ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le order),
      Finset.mem_image.mpr ⟨word, Finset.mem_univ _, rfl⟩⟩
  · exact List.mem_toFinset.mpr (List.mem_sublists.mpr (List.Sublist.refl _))

theorem squareRealRawWord_ordinary {n k q a : ℕ} {word : Fin a → Fin ((n + k) + q)}
    (ordinary : ∀ j, word j ∉ range (timePacketFreeSlots n k q)) :
    OrdinaryDerivativeWord (squareRealRawWord word) := by
  intro l member
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
  change (squareOldIndex n k q (word j)).val < n + q
  generalize he : word j = x
  have fresh := ordinary j
  rw [he] at fresh
  refine Fin.addCases (fun t h => ?_) (fun t _ => ?_) x fresh
  · refine Fin.addCases (fun t _ => ?_) (fun t h => ?_) t h
    · simp only [squareOldIndex, Fin.addCases_left, Fin.val_castAdd]
      omega
    · exact (h ⟨t, rfl⟩).elim
  · simp only [squareOldIndex, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
    omega

theorem squareRealRawWord_earliest {m n k q a : ℕ} {F : FlagSignature m k}
    {word : Fin a → Fin ((n + k) + q)} (l : Fin k)
    (usesFree : ∃ j, word j = timePacketFreeSlots n k q l)
    (earliest : ∀ s j, word j = timePacketFreeSlots n k q s → l ≤ s) :
    EarliestFreeDerivative (F := F) (squareRealRawWord word) l := by
  obtain ⟨j, hit⟩ := usesFree
  refine ⟨⟨false, List.mem_ofFn.mpr ⟨j, ?_⟩⟩, ?_⟩
  · exact Prod.ext ((squareOldIndex_free_iff n k q (word j) l).mpr hit) rfl
  · intro s sign member
    obtain ⟨v, atSlot⟩ := List.mem_ofFn.mp member
    exact F.freeNode.monotone (earliest s v
      ((squareOldIndex_free_iff n k q (word v) s).mp (congrArg Prod.fst atSlot)))

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

end Hilbert16.CleanRoom
