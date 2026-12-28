import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularJetThresholds
import Hilbert16.CleanRoom.Calculus.RealIndependentJets
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SampledPacketTimeJets
import Hilbert16.ImplicitRoots.Frames
import Hilbert16.TerminalModels.RealFactorCharts
/-! # Angular raw bounds on the independent frame of the real square -/

set_option autoImplicit false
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

theorem squareRealJetDemand_root {m n k q : ℕ} {b : Space (n + q)}
    (R : PacketRequest m (n + q) k b) (d : ℕ) (sign : Bool) :
    (sign, PacketLabel.root m) ∈ (squareRealJetDemand R d).labels := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨sign, Finset.mem_univ _, rfl⟩)

theorem squareRealJetDemand_mem {m n k q a d : ℕ} {b : Space (n + q)}
    (R : PacketRequest m (n + q) k b) (order : a ≤ d) (word : Fin a → Fin ((n + k) + q)) :
    squareRealRawWord word ∈ (squareRealJetDemand R d).derivatives := by
  classical
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨squareRealRawWord word, ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le order),
      Finset.mem_image.mpr ⟨word, Finset.mem_univ _, rfl⟩⟩
  · exact List.mem_toFinset.mpr (List.mem_sublists.mpr (List.Sublist.refl _))

/-- A demand of higher order asks every word of a lower one. -/
theorem squareRealJetDemand_derivatives_mono {m n k q d e : ℕ} {b : Space (n + q)}
    (R : PacketRequest m (n + q) k b) (le : d ≤ e) :
    (squareRealJetDemand R d).derivatives ⊆ (squareRealJetDemand R e).derivatives := by
  classical
  intro w hw
  rcases Finset.mem_union.mp hw with h | h
  · exact Finset.mem_union_left _ h
  · refine Finset.mem_union_right _ ?_
    obtain ⟨w', hw', sub⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a, ha, img⟩ := Finset.mem_biUnion.mp hw'
    exact Finset.mem_biUnion.mpr ⟨w', Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp ha) (Nat.succ_le_succ le)), img⟩, sub⟩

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

/-- The actual old first-band root raws pay the ordinary and weighted free
derivatives of the real square at the same independent point. Each component
uses its own selected representative and the fixed coordinate permutation.
Source: `04-calculus.tex:90–109,540–605,675–687,839–855`. -/
theorem squareRealEquation_frameBounds (S : RealSquarePacketSystem P)
    {point : Space ((n + k) + q)} (inside : point ∈ squareRealDomain S)
    {R : PacketRequest m (n + q) k (Fin.append b u)}
    {tests : Fin q → PacketTest F (n + q) (Fin.append b u) R}
    (evaluation : ∀ i, PacketEvaluation (S.field i).core (tests i))
    (sign : Bool) (z : ℂ)
    (admitted : ∀ i, z ∈ (evaluation i).domain sign (PacketLabel.root m))
    (input : ∀ i, (tests i).input z = complexifyLinear ((n + q) + k) (squareRealProjection n k q point))
    (mark : ∀ i, (evaluation i).lift sign (S.field i).core.firstBand =
      (S.field i).core.realLift (squareRealProjection n k q point))
    {a : ℕ} (word : Fin a → Fin ((n + k) + q)) :
    let jet := iteratedFDeriv ℝ a S.equation point (fun j => (realFrame ((n + k) + q)).vec (word j))
    let raw := fun i => ((evaluation i).raw sign (PacketLabel.root m)).jet (squareRealRawWord word) z
    (∀ {C : ℝ}, 0 ≤ C → (∀ j, word j ∉ range (timePacketFreeSlots n k q)) →
      (OrdinaryDerivativeWord (squareRealRawWord word) → ∀ i, ‖raw i‖ ≤ C) → ‖jet‖ ≤ C) ∧
    ∀ l, (∃ j, word j = timePacketFreeSlots n k q l) →
      (∀ s j, word j = timePacketFreeSlots n k q s → l ≤ s) → ∀ power : ℝ,
      (EarliestFreeDerivative (F := F) (squareRealRawWord word) l →
        ∀ i, Real.exp power * ‖raw i‖ ≤ 1) → Real.exp power * ‖jet‖ ≤ 1 := by
  intro jet raw
  have read (i : Fin q) : ‖jet i‖ = ‖raw i‖ := by
    have same := squareRealEquation_frameJet_eq_raw S inside i
      (evaluation i) sign (admitted i) (input i) (mark i) word
    simpa only [jet, raw, squareRealRawWord, Complex.norm_real] using congrArg (fun w : ℂ => ‖w‖) same
  refine ⟨?_, ?_⟩
  · intro C hC ordinary paid
    exact (pi_norm_le_iff_of_nonneg hC).mpr (fun i =>
      (read i).trans_le (paid (squareRealRawWord_ordinary ordinary) i))
  · intro l hit first power paid
    have pos := Real.exp_pos power
    have h (i : Fin q) := paid (squareRealRawWord_earliest (F := F) l hit first) i
    have each (i : Fin q) : ‖jet i‖ ≤ 1 / Real.exp power := by
      apply (le_div_iff₀ pos).mpr
      simpa only [read i, mul_comm] using h i
    have bound := (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one pos.le)).mpr each
    exact (by simpa only [mul_comm] using ((le_div_iff₀ pos).mp bound))

#print axioms squareRealRawWord
#print axioms squareRealJetDemand
#print axioms squareRealJetDemand_root
#print axioms squareRealJetDemand_mem
#print axioms squareRealEquation_frameBounds

end Hilbert16.CleanRoom
