import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionEquation
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The normalized directional chart of a nonzero leading term -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalized_axis_exists (calculus : Packages.FormulaPacketClosure source)
    (X : Endpoint source) (i : Fin (X.d+1)) (r : ℕ) (positive : 0 < r)
    (order : leadingOrder X i r) :
    Reached source fun Y => ∃ z, axis X i r Y z ∧ Y.b = 0 := by
  rcases X with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  let X := H.endpoint
  obtain ⟨nz,g,an,coeff,lower,v,hv⟩ := order
  have vn : v ≠ 0 := by
    intro hz
    exact hv ((iteratedFDeriv ℝ r g c).map_coord_zero (⟨0,positive⟩ : Fin r) hz)
  have dim : 0 < N := by
    by_contra! h
    obtain rfl : N = 0 := Nat.eq_zero_of_le_zero h
    exact vn (Subsingleton.elim _ _)
  obtain ⟨l,rfl⟩ : ∃ l, N = l+1 := ⟨N-1,by omega⟩
  obtain ⟨L,hL⟩ := last_axis v vn
  obtain ⟨ok,pos,can,_,normalized,_⟩ := X.leading_normalization calculus i nz
  let f := X.division i nz
  let H₁ := H.absorb f (X.division_wellFormed i nz) ok pos can
  let h₁ := (H.storeSegment f (X.division_wellFormed i nz) ok pos can).earlier
  have coeff₁ (sg : Bool) : ((H₁.endpoint.slots (Fin.last (d+1))).core.tree.array sg).coeff 0 =
      realCoefficientGerm g an := by
    change ((Stage.store Y B f ok can (Fin.last (d+1))).core.tree.array sg).coeff 0 = _
    simp only [Stage.store, Stage.cut, Stage.stored, Fin.snoc_last]
    exact (normalized sg).trans (coeff sg)
  let M₁ := Move.affine c 0 L
  obtain ⟨good,points⟩ := H₁.affine_step (calculus.1 H₁.endpoint).2.1 0 L
  let H₂ := H₁.move M₁ good points
  let D := H₂.endpoint
  let start := h₁.trans (H₁.move_earlier M₁ good points)
  let g₂ := g ∘ affineOrdinaryMap c 0 L
  have an₂ : AnalyticAt ℝ g₂ 0 :=
    an.comp_of_eq (affineOrdinaryMap_analytic c 0 L 0) (affineOrdinaryMap_base _ _ _)
  have coeff₂ (sg : Bool) : ((D.slots (Fin.last (d+1))).core.tree.array sg).coeff 0 =
      realCoefficientGerm g₂ an₂ :=
    Move.slots_real_coefficient M₁ H₁.endpoint.slots good (Fin.last (d+1)) rfl sg (coeff₁ sg)
  have steps : D.instructions = X.instructions ++ [.absorb (X.division i nz), .affine c 0 L] := by
    erw [H₁.move_instructions M₁ good points, H.absorb_instructions f (X.division_wellFormed i nz)]
    simp [X,f,M₁,Move.instruction,List.append_assoc]
  have norm : D.NormalizedDirection i.val (Fin.last l) r := by
    refine ⟨X.reached _ ⟨start,rfl,i,nz,0,L,rfl,steps⟩,g₂,an₂,coeff₂,?_,?_⟩
    · intro p hp
      change iteratedFDeriv ℝ p g₂ 0 (fun _ => Pi.single (Fin.last l) 1) = 0
      rw [← ambientJet_replicate an₂ (Fin.last l) p]
      change ambientJet (List.replicate p (Fin.last l)) (g ∘ affineOrdinaryMap c 0 L) 0 = 0
      rw [affine_diagonal an L, hL]
      exact lower p hp v
    · change iteratedFDeriv ℝ r g₂ 0 (fun _ => Pi.single (Fin.last l) 1) ≠ 0
      rw [← ambientJet_replicate an₂ (Fin.last l) r]
      change ambientJet (List.replicate r (Fin.last l)) (g ∘ affineOrdinaryMap c 0 L) 0 ≠ 0
      rw [affine_diagonal an L, hL]
      exact hv
  apply D.reached
  exact ⟨Fin.last l,⟨start,rfl,norm,by rfl,nz,0,L,steps⟩,rfl⟩

#print axioms normalized_axis_exists

end Hilbert16.CleanRoom.InductionCases
