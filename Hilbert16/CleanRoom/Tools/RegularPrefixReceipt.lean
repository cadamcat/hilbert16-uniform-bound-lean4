import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PhysicalPrefixCharge
import Hilbert16.CleanRoom.Tools.PhysicalPrefixJacobian
import Hilbert16.CleanRoom.Tools.PhysicalPrefixLeadingCharge
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularPrefixShape
import Hilbert16.CleanRoom.Tools.RegularRetainedPlaces
/-! # The complete structural conditioning of the regular prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y W U Z : Endpoint source}
  {i : Fin (X.d+1)} {p l a : ℕ} {z : Fin Y.n}

/-- The regular prefix on the original physical chart has a uniform
ordinary inverse Jacobian. Its only charges are the original leading
normalization and the rows of that monomial, moderate in the samples and in
the leading size. Its operations contain no explicit cut. -/
structure RegularPrefixReceipt (C : Segment X X U) (i : Fin (X.d+1)) (p : ℕ) where
  plain : C.Plain
  hits : C.Hits
  dimension : U.n=X.n
  full : C.noRestriction
  active : 0 < C.shape.length
  jacobian : (C.plain_layout plain dimension).JacobianBound id
    (C.plain_layout plain dimension).anchor (fun _ => 1) 0
  charges : Packages.FormulaPacketClosure source → leadingOrder X i p → 0 < p → ¬ X.UnitAt i →
    C.chargesAtHits (fun a => min 1 |X.samples i (C.clock a)|)
  leadCharges : Packages.FormulaPacketClosure source → ¬ X.UnitAt i →
    ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      C.chargesAtHits (fun a => min 1 (X.leadingSize i nz (C.clock a)))
  uncut : ∀ q ∈ U.instructions.drop X.instructions.length, q.noCut

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Construct the conditioning receipt directly from the actual
regular history and its physical reanchoring, before the lower lift. -/
theorem regular_prefix_receipt (C : Segment X X U) (plain : C.Plain) (hits : C.Hits)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (ax : axis X i p Y z) (start : Y.Earlier W) (later : W.Earlier U)
    (sec : SectionOf U Z) (b : Space a) (u : Space 1)
    (dimY : Y.n=a+1) (dimU : U.n=a+1)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (tail : List Instruction) (final : U.instructions = W.instructions ++ tail)
    (only : ∀ q ∈ tail, q = .select ∨ q = .adjust)
    (equation : ∀ x ∈ U.field.core.realDomain,
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt U (start.trans later) x) = x sec.transverseIndex) :
    Nonempty (RegularPrefixReceipt C i p) := by
  obtain ⟨dim,full,active⟩ := regular_prefix_shape C ax b u dimY dimU steps tail final only
  have last : sec.transverseIndex = Fin.castAdd U.k (Fin.cast dimU.symm (Fin.last a)) := by
    unfold SectionOf.transverseIndex
    apply congrArg (Fin.castAdd U.k)
    apply Fin.ext
    have d := sec.1
    simp only [Fin.val_cast,Fin.val_last]
    omega
  have retained : ∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
      ∃ j : Fin (U.n+U.k), j ≠ sec.transverseIndex ∧
        InputPlace.ofIndex j = InputPlace.ofIndex i ∧ ∀ x, Y.inputAt U (start.trans later) x i = x j := by
    rw [last]
    apply Endpoint.regular_retained_other_places b u ax.2.2.2.1 dimY dimU start later steps
    intro q mem place
    rw [final,List.drop_left] at mem
    rcases only q mem with rfl | rfl <;> rfl
  have uncut : ∀ q ∈ U.instructions.drop X.instructions.length, q.noCut := by
    obtain ⟨_,_,_,_,nz,c,L,hY⟩ := ax
    intro q hq
    cases q with
    | narrow V₁ V₂ =>
      exfalso
      rw [final,steps,hY] at hq
      simp [List.append_assoc,Replacement.regular,Replacement.withFresh] at hq
      rcases only _ hq with h | h <;> cases h
    | _ => trivial
  exact ⟨⟨plain,hits,dim,full,active,
    physical_prefix_jacobian C plain hits dim ax (start.trans later) sec equation retained,
    fun calculus order hp nonunit => physical_prefix_charges calculus C plain hits structural order hp nonunit
      ax (start.trans later) b u steps tail final only,
    fun calculus nonunit nz => physical_prefix_leading_charges calculus C plain hits structural nonunit
      ax (start.trans later) b u steps tail final only nz,uncut⟩⟩

#print axioms regular_prefix_receipt

end Hilbert16.CleanRoom.InductionCases
