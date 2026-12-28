import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedTerms
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FactorSets
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.ActualNonnegativeCharges
import Hilbert16.CleanRoom.Tools.PhysicalPrefixCharge
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularPrefixCharges
import Hilbert16.CleanRoom.Tools.RegularPrefixNoCharge
import Hilbert16.Retest.PrefixSupport
/-! # The charges of the physical regular calculation in the leading size

The only inverted factor of the structural regular history is the original
normalization, with the rows of its logarithmic derivatives. The normalization
monomial is the leading monomial, which is at most one at the anchors. So the
history pays its charges in every scale in which that monomial is moderate,
and in particular in the leading size itself, cut at one.
Source: `05-elimination.tex:264–281,419–423,687–705,750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Function Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y W U : Endpoint source}
  {i : Fin (X.d+1)} {p l a : ℕ} {z : Fin Y.n}

/-- The leading monomial is moderate in the leading size cut at one. -/
theorem leading_normalization_moderate (nz : ¬ (X.slots i).core.tree.array.IsZero) :
    Factors.moderate (exponentCoordinates X.m (X.firstExponent i nz)) (X.field.scale ∘ X.anchors.point)
      (fun a => min 1 (X.leadingSize i nz a)) := by
  have bound := monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz)
  refine ⟨1, ?_⟩
  filter_upwards [bound] with a hb
  have positive : 0 < X.leadingSize i nz a := Real.exp_pos _
  change min 1 (X.leadingSize i nz a) ^ 1 ≤ X.leadingSize i nz a ∧
    (min 1 (X.leadingSize i nz a)) ^ 1 ≤ (X.leadingSize i nz a)⁻¹
  rw [pow_one]
  exact ⟨min_le_right _ _, (min_le_left _ _).trans ((one_le_inv₀ positive).mpr ((le_abs_self _).trans hb))⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The only inverted factor of this structural history is the
original normalization, together with the rows of its current
logarithmic derivatives. So the history pays its charges in every
scale in which the normalization monomial is moderate. -/
theorem physical_prefix_charges_in (calculus : Packages.FormulaPacketClosure source)
    (C : Segment X X U) (plain : C.Plain) (hits : C.Hits)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (nonunit : ¬ X.UnitAt i)
    (ax : axis X i p Y z) (prior : Y.Earlier U)
    (b : Space a) (u : Space 1)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (tail : List Instruction) (final : U.instructions = W.instructions ++ tail)
    (only : ∀ q ∈ tail, q = .select ∨ q = .adjust) {ρ : ℕ → ℝ}
    (normalized : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      Factors.moderate (exponentCoordinates X.m (X.firstExponent i nz)) (X.field.scale ∘ X.anchors.point) ρ) :
    C.chargesAtHits (fun a => ρ (C.clock a)) := by
  obtain ⟨_,_,_,_,nz,c,L,axisSteps⟩ := ax
  let β := exponentCoordinates X.m (X.firstExponent i nz)
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k :=
    (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
  let g : PacketFormula (Y.d+2) (a+1) Y.m Y.k :=
    (PacketFormula.deriv (Fin.last a))^[p-1] (.base (Fin.last Y.d).castSucc)
  let tail₀ := U.instructions.drop Y.instructions.length
  have readTail : tail₀ = [.absorb f] ++ Replacement.regular b u 0 g ++ tail := by
    unfold tail₀
    rw [final,steps,List.append_assoc,List.append_assoc,List.drop_left]
    simp only [f,g,List.append_assoc]
  have zero : 0 ≤ exponentOfCoordinates Y.m (0 : Space Y.m) := by simp [exponentOfCoordinates_zero]
  have all (ins : Instruction) (mem : ins ∈ tail₀) : ins.nonnegativeReadings := by
    rw [readTail] at mem
    rcases List.mem_append.mp mem with left | right
    · simp only [Replacement.regular,Replacement.withFresh,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at left
      rcases left with rfl | rfl | rfl | rfl | rfl | rfl
      · exact PacketFormula.allReadings.center_sum_nonnegative _
          (PacketFormula.allReadings.base zero _) z p l (p-1)
      · change g.allReadings (fun γ => 0 ≤ exponentOfCoordinates Y.m γ)
        have base : (PacketFormula.base (Fin.last Y.d).castSucc :
            PacketFormula (Y.d+2) (a+1) Y.m Y.k).allReadings
              (fun γ => 0 ≤ exponentOfCoordinates Y.m γ) := PacketFormula.allReadings.base zero _
        have jet (q : ℕ) : (((PacketFormula.deriv (Fin.last a))^[q])
            (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)).allReadings
              (fun γ => 0 ≤ exponentOfCoordinates Y.m γ) := by
          induction q with
          | zero => exact base
          | succ q ih =>
            rw [Function.iterate_succ_apply']
            exact ih.deriv zero _
        exact jet (p-1)
      · trivial
      · trivial
      · simp only [Instruction.nonnegativeReadings,Replacement.regularEquation,PacketFormula.diff]
        exact (PacketFormula.allReadings.ordinary zero _).add
          ((PacketFormula.allReadings.const zero _).mul (PacketFormula.allReadings.base zero _)
            (fun a b ha hb => by rw [exponent_sum]; exact add_nonneg ha hb))
      · trivial
    · rcases only _ right with rfl | rfl <;> trivial
  have noCharge : Factors.scan X.F Y.instructions tail₀ = [] :=
    Factors.scan_actual_nonnegative_suffix X.F prior all
  have read : C.changes.flatMap Change.instructions =
      [.absorb (X.division i nz),.affine X.b c L] ++ tail₀ := by
    calc
      C.changes.flatMap Change.instructions = U.instructions.drop X.instructions.length := by
        rw [← C.expands,List.drop_left]
      _ = _ := by
        rw [readTail,final,steps,axisSteps,List.append_assoc,List.append_assoc,List.append_assoc,List.drop_left]
        simp only [f,g,List.append_assoc]
  have notNamed := not_named_of_nonunit calculus nz nonunit
  have first : Factors.charge X.F X.instructions (.absorb (X.division i nz)) =
      Factors.costs X.F (-β) := by
    simp [Factors.charge,Endpoint.division,PacketFormula.exposed,PacketFormula.expose,notNamed,
      PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,PacketFormula.joinTerm,β]
  have charges : Factors.inventory X.F X.instructions C.changes = Factors.costs X.F (-β) := by
    rw [Factors.inventory_structural _ _ _ structural,read,Factors.scan_append,← axisSteps,noCharge,List.append_nil]
    change Factors.charge X.F X.instructions (.absorb (X.division i nz)) ++ [] = _
    rw [List.append_nil,first]
  have paid := normalized nz
  have negPaid := paid.neg
  have allPaid (γ : Space X.m) (mem : γ ∈ Factors.costs X.F (-β)) :
      Factors.moderate γ (X.field.scale ∘ X.anchors.point) ρ := by
    unfold Factors.costs at mem
    split at mem
    · rcases List.mem_cons.mp mem with eq | tail
      · rw [eq,neg_neg]
        exact paid
      · apply negPaid.rows X.anchors.flag rfl
        · intro a j
          change (X.slots 0).scale (X.anchors.point a) j = _
          rw [RealPacketField.scale,dite_eq_left (X.anchors.admissible a)]
          exact (X.anchors.flag_scale a j).symm
        · exact tail
    · exact False.elim (List.not_mem_nil mem)
  intro γ member
  rw [charges] at member
  obtain ⟨N,hN⟩ := allPaid γ member
  refine ⟨N,?_⟩
  filter_upwards [hits.strict.tendsto_atTop.eventually hN] with a ha
  have point : C.atStart (U.anchors.point a) = X.anchors.point (C.index a) := by
    rw [← plain.input,hits.exact_hit]
  have width : C.hitScale (fun a => ρ (C.clock a)) a = ρ (C.index a) := rfl
  rw [point,width]
  exact ha

/-- The regular history pays its charges in its leading size, cut at one. -/
theorem physical_prefix_leading_charges (calculus : Packages.FormulaPacketClosure source)
    (C : Segment X X U) (plain : C.Plain) (hits : C.Hits)
    (structural : ∀ c ∈ C.changes, c.Structural) (nonunit : ¬ X.UnitAt i)
    (ax : axis X i p Y z) (prior : Y.Earlier U)
    (b : Space a) (u : Space 1)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (tail : List Instruction) (final : U.instructions = W.instructions ++ tail)
    (only : ∀ q ∈ tail, q = .select ∨ q = .adjust) (nz : ¬ (X.slots i).core.tree.array.IsZero) :
    C.chargesAtHits (fun a => min 1 (X.leadingSize i nz (C.clock a))) :=
  physical_prefix_charges_in calculus C plain hits structural nonunit ax prior b u steps tail final only
    fun _ => leading_normalization_moderate nz

#print axioms leading_normalization_moderate
#print axioms physical_prefix_charges_in
#print axioms physical_prefix_leading_charges

end Hilbert16.CleanRoom.InductionCases
