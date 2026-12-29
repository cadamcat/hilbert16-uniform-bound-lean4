import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteOrdinarySegment
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactEquations
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularPointJets
import Hilbert16.CleanRoom.Calculus.BranchLimit
/-! # Bounds for the forward derivatives of prepared steps -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

/-- The positive-order derivatives of an affine map are bounded by its
linear part, even where the value of the map is unbounded. -/
theorem prepared_affine_positive_jets {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →L[ℝ] V) (offset : V) (x : E)
    (j : ℕ) (hj : 0 < j) : ‖iteratedFDeriv ℝ j (fun y => offset + L y) x‖ ≤ ‖L‖ := by
  have derivative : fderiv ℝ (fun y => offset + L y) = fun _ => L :=
    funext fun y => (L.hasFDerivAt.const_add offset).fderiv
  cases j with
  | zero => omega
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv, derivative]
    cases j with
    | zero => simp
    | succ j => simp [iteratedFDeriv_succ_const]

private theorem prepared_section_input_affine (r k : ℕ) :
    ∃ (L : Space (r + k) →L[ℝ] Space ((r + 1) + k)), Move.insert r k = L := by
    let ord : Space (r + k) →L[ℝ] Space r := coordinateSelector (Fin.castAdd k)
    let free : Space (r + k) →L[ℝ] Space k := coordinateSelector (Fin.natAdd r)
    let snoc : Space r →L[ℝ] Space (r + 1) :=
      ContinuousLinearMap.pi (Fin.lastCases 0 fun j => ContinuousLinearMap.proj j)
    let L := (appendL ℝ ℝ (r + 1) k).comp ((snoc.comp ord).prod free)
    refine ⟨L, funext fun x => ?_⟩
    change Move.insert r k x = appendL ℝ ℝ (r + 1) k (snoc (ord x), free x)
    rw [appendL_apply]
    change Fin.append (Fin.snoc _ 0) _ = Fin.append (snoc (ord x)) (free x)
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun h => ?_) j <;> simp [snoc, ord, coordinateSelector_apply]

/-- Ordinary rearrangements of a prepared history have fixed affine
input maps. Source: `05-elimination.tex:35–58,254–269`. -/
theorem prepared_move_input_affine {n l k : ℕ} {b : Space n} {c : Space l} (move : Move b c) :
    ∃ (L : Space (l + k) →L[ℝ] Space (n + k)) (offset : Space (n + k)),
      move.input k = fun x => offset + L x := by
  cases move with
  | affine b c L => exact ⟨ordinaryBlockLinear k L.toContinuousLinearMap, Fin.append (b - L c) 0, rfl⟩
  | @passive n q b r u converges => exact ⟨passiveInputProjection n q k, 0, by ext x i; simp [Move.input]⟩
  | «section» _ =>
    obtain ⟨L, linear⟩ := prepared_section_input_affine _ k
    refine ⟨L, 0, ?_⟩
    simpa only [Move.input, zero_add] using linear

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {idx : Fin q → Fin (d + 1)}
  {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx} {later : LaterWordsFamily}

end Hilbert16.CleanRoom.Route
