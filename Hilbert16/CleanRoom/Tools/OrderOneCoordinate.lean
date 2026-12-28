import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectAxis
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.RestrictionDerivative
import Hilbert16.CleanRoom.Tools.RestrictionDescent
import Hilbert16.CleanRoom.Tools.SimpleRegularCoordinate
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The normalized field as an exact regular ordinary coordinate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The actual ordered changes consist of the directional normalization
followed by the regular replacement of the last coordinate. -/
def OrderOneTrace {X Y W : Endpoint source} (C : Segment X X W) : Prop :=
  ∃ (l : ℕ), Y.n = l+1 ∧
    C.changes.flatMap Change.instructions = Y.instructions.drop X.instructions.length ++
      Replacement.regular (0 : Space l) (0 : Space 1) (0 : Space 1)
        (PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) (l+1) Y.m Y.k)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order-one coordinate is the normalized original scalar at all
points of the new real room. Its anchors hit the original chart exactly.
Source: `05-elimination.tex:691–729`. -/
theorem order_one_coordinate (calculus : Packages.FormulaPacketClosure source)
    (X Y₀ : Endpoint source) (i : Fin (X.d+1)) (z : Fin Y₀.n)
    (direction : axis X i 1 Y₀ z) (center : Y₀.b = 0) :
    Reached source fun W =>
      ∃ (C : Segment X X W) (l : ℕ) (dim : W.n = l+1)
        (nz : ¬ (X.slots i).core.tree.array.IsZero),
        C.Plain ∧ C.Hits ∧ W.n = X.n ∧ W.b = 0 ∧
        (∀ c ∈ C.changes, c.Structural) ∧ OrderOneTrace (Y := Y₀) C ∧
        ∀ x ∈ W.field.core.realDomain,
          X.history.value (X.division i nz) (C.input x) =
            x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) := by
  rcases Y₀ with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  change Fin N at z
  have last : z.val+1 = N := direction.2.2.2.1
  obtain ⟨l,rfl⟩ : ∃ l, N = l+1 := ⟨z.val,last.symm⟩
  obtain rfl : z = Fin.last l := Fin.ext (by simp; omega)
  have cb : c = Fin.append (0 : Space l) (0 : Space 1) := by
    change c = 0 at center
    rw [center]
    funext j
    induction j using Fin.addCases <;> simp
  subst c
  let Y₀ := H.endpoint
  have norm : Y₀.NormalizedDirection i.val (Fin.last l) 1 := direction.2.2.1
  obtain ⟨g,an,coeff,lower,top⟩ := norm.2
  have vanish : g (Fin.append (0 : Space l) (0 : Space 1)) = 0 := by
    change g Y₀.b = 0
    simpa only [iteratedFDeriv_zero_apply] using lower 0 Nat.zero_lt_one
  have reg : fderiv ℝ (fun x : Space 1 => g (Fin.append (0 : Space l) x)) 0 (fun _ => 1) ≠ 0 := by
    rw [derivative_last_unknown an]
    change ambientJet (List.replicate 1 (Fin.last l)) g Y₀.b ≠ 0
    rw [ambientJet_replicate an]
    exact top
  let f : PacketFormula (d+1) (l+1) M K := .base (Fin.last d)
  have lim : Tendsto (H.value f ∘ B.point) atTop (𝓝 0) := by
    change Tendsto (Y₀.history.value (.base (Fin.last Y₀.d)) ∘ Y₀.anchors.point) atTop (𝓝 0)
    simpa only [derivativeValues, Nat.sub_self, Function.iterate_zero, id_eq] using
      derivativeValues_tendsto_zero norm Nat.one_pos
  have adm : Stage.wellFormed Y B f := trivial
  obtain ⟨ok,_,pay⟩ := (calculus.1 Y₀).1 f adm
  have pos : ((H.packet f).get ok).Positive := H.positive (Fin.last d)
  have hcoeff : ∀ sign, (((H.packet f).get ok).core.tree.array sign).coeff 0 = realCoefficientGerm g an := coeff
  obtain ⟨Tag',Y',B',H',R,plainR,hitsR,stepsR,valueR⟩ :=
    H.regular_coordinate_at_values calculus f adm ok pos (pay pos).1 g an hcoeff vanish reg lim
  obtain ⟨S,plainS,hitsS,_,_,structural⟩ := axis_segment direction
  obtain ⟨prior,dim,_,_,nz,old,L,steps⟩ := direction
  change X.Earlier Y₀ at prior
  change Y₀.instructions = X.instructions ++ [.absorb (X.division i nz),.affine X.b old L] at steps
  have count : Y₀.d = X.d+1 := by
    obtain ⟨Tag₀,M₀,K₀,N₀,d₀,G₀,b₀,Y₁,A₁,H₁,ancestor,number,j,hz,c₁,L₁,index,steps₁⟩ := norm.1
    have a := congrArg List.length steps
    have b := congrArg List.length steps₁
    simp only [List.length_append,List.length_cons,List.length_nil,Endpoint.instructions,List.length_map] at a b
    have len : X.path.length = H₁.endpoint.path.length := by omega
    have same : X = H₁.endpoint := by
      rw [← prior.atStep_length, len, ancestor.atStep_length]
    rw [same]
    exact number
  have first : Y₀.instructions[X.instructions.length]? = some (.absorb (X.division i nz)) := by
    rw [steps,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have read (x : Space (Y₀.n+Y₀.k)) (hx : x ∈ Y₀.field.core.realDomain) :
      (Y₀.slots (Fin.last Y₀.d)).value x = X.history.value (X.division i nz) (S.input x) := by
    rw [plainS.input]
    exact S.earlier.stored (X.division i nz) first (Fin.last Y₀.d) count x hx
  let C := S.extend R
  have base : H'.endpoint.b = 0 := by
    change Fin.append (0 : Space l) (0 : Space 1) = 0
    funext j
    induction j using Fin.addCases <;> simp
  apply H'.endpoint.reached
  refine ⟨C,l,rfl,nz,plainS,hitsS.extend hitsR plainR,dim,base,?_,?_,?_⟩
  · intro step mem
    rcases List.mem_append.mp mem with old | later
    · exact structural step old
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp later
      rw [stepsR] at hv
      obtain rfl := List.mem_singleton.mp hv
      exact Change.Structural.cast _ _ trivial
  · refine ⟨l,rfl,?_⟩
    have priorSteps : S.changes.flatMap Change.instructions = Y₀.instructions.drop X.instructions.length := by
      have expand : X.instructions ++ S.changes.flatMap Change.instructions = Y₀.instructions := S.expands
      rw [← expand, List.drop_left]
    rw [Segment.extend_changes,List.flatMap_append,Change.flatMap_cast,stepsR,priorSteps]
    try rfl
  · intro x hx
    rw [Segment.extend_input, Function.comp_apply]
    have old := R.earlier.inside x hx
    exact (read _ old).symm.trans (valueR x hx)

#print axioms order_one_coordinate

end Hilbert16.CleanRoom.InductionCases
