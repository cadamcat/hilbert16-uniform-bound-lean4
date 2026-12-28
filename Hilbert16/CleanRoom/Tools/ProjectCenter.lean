import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.ProjectAxis
import Hilbert16.CleanRoom.Tools.ProjectCenterSum
import Hilbert16.CleanRoom.Tools.ProjectSection
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionDerivative
import Hilbert16.CleanRoom.Tools.RestrictionDescent
import Hilbert16.CleanRoom.Tools.RestrictionPrepare
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The computed even sum on the projected derivative center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Perform the center calculation with the previously fixed multiple,
including the same even sum and its literal zero section. -/
theorem project_center_from_axis_with_multiple (calculus : Packages.FormulaPacketClosure source)
    (X Y : Endpoint source) (i : Fin (X.d+1)) (r : ℕ) (z : Fin Y.n)
    (high : 1 < r) (direction : axis X i r Y z) (center : Y.b = 0)
    (L : ℕ) (Lpos : 0 < L) (multiple : ∀ p, 1 ≤ p → p ≤ r → p ∣ L) :
    Reached source fun J => ∃ j s w, projected X i r J j L s w := by
  rcases Y with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  change Fin N at z
  have last : z.val+1 = N := direction.2.2.2.1
  obtain ⟨a,rfl⟩ : ∃ a, N = a+1 := ⟨z.val,last.symm⟩
  obtain rfl : z = Fin.last a := Fin.ext (by simp; omega)
  have cb : c = Fin.append (0 : Space a) (0 : Space 1) := by
    change c = 0 at center
    rw [center]
    funext j
    induction j using Fin.addCases <;> simp
  subst c
  let Y₀ := H.endpoint
  have norm : Y₀.NormalizedDirection i.val (Fin.last a) r := direction.2.2.1
  obtain ⟨g,an,coeff,lower,top⟩ := norm.2
  let sum : PacketFormula (d+1) (a+1) M K := (PacketFormula.base (Fin.last d)).centerSum (Fin.last a) r L (r-1)
  have adm : Stage.wellFormed Y B sum := H.centerSum_admissible (Fin.last d) (Fin.last a) r L (r-1)
  obtain ⟨ok,_,pay⟩ := (calculus.1 Y₀).1 sum adm
  have pos := H.centerSum_positive (Fin.last d) (Fin.last a) r L (r-1) g an coeff ok
  let can := (pay pos).1
  let H₁ := H.absorb sum adm ok pos can
  let before := (H.storeSegment sum adm ok pos can).earlier
  have coeff₁ (sg : Bool) : ((H₁.endpoint.slots (Fin.last d).castSucc).core.tree.array sg).coeff 0 =
      realCoefficientGerm g an := by
    change ((Stage.store Y B sum ok can (Fin.last d).castSucc).core.tree.array sg).coeff 0 = _
    simp only [Stage.store, Stage.cut, Stage.stored, Fin.snoc_castSucc]
    exact coeff sg
  let f : PacketFormula (d+2) (a+1) M K :=
    (PacketFormula.deriv (Fin.last a))^[r-1] (.base (Fin.last d).castSucc)
  have adm₁ : Stage.wellFormed H₁.endpoint.slots H₁.endpoint.anchors f :=
    PacketFormula.admissible_iterate_deriv (.base (Fin.last d).castSucc) (Fin.last a) trivial (r-1)
  obtain ⟨ok₁,_,pay₁⟩ := (calculus.1 H₁.endpoint).1 f adm₁
  obtain ⟨pos₁,hcoeff⟩ := H₁.derivative_power_read (Fin.last d).castSucc (Fin.last a) g an coeff₁
    (r-1) (Option.some_get ok₁).symm
  let can₁ := (pay₁ pos₁).1
  let h := ambientJet (List.replicate (r-1) (Fin.last a)) g
  have han := analyticAt_ambientJet an (List.replicate (r-1) (Fin.last a))
  have hz : h (Fin.append (0 : Space a) (0 : Space 1)) = 0 :=
    (ambientJet_replicate an (Fin.last a) (r-1)).trans (lower _ (by omega))
  have hreg : fderiv ℝ (fun x : Space 1 => h (Fin.append (0 : Space a) x)) 0 (fun _ => 1) ≠ 0 := by
    rw [derivative_last_unknown han]
    change ambientJet (Fin.last a :: List.replicate (r-1) (Fin.last a)) g
      (Fin.append (0 : Space a) (0 : Space 1)) ≠ 0
    rw [← List.replicate_succ]
    have an' : AnalyticAt ℝ g (Fin.append (0 : Space a) (0 : Space 1)) := an
    rw [ambientJet_replicate an', show r-1+1 = r by omega]
    exact top
  obtain ⟨Y₂,B₂,H₂,h₂,steps₂,_,reg,_,fresh⟩ :=
    H₁.prepare_regular calculus f adm₁ ok₁ pos₁ can₁ h han hcoeff hz hreg
  let idx : Fin 1 → Fin (d+3+1) := fun _ => Fin.last (d+3)
  obtain ⟨_,good,s₀,strict₀,along⟩ := calculus.2.1 H₂ idx reg
  let HW := H₂.implicit idx reg good s₀ strict₀ along
  let W := HW.endpoint
  let start : Y₀.Earlier W := (before.trans h₂).trans (H₂.implicit_earlier idx reg good s₀ strict₀ along)
  have steps : W.instructions = Y₀.instructions ++ [.absorb sum] ++
      Replacement.regular (0 : Space a) (0 : Space 1) 0 f := by
    conv_lhs => erw [H₂.implicit_instructions idx reg good s₀ strict₀ along,steps₂,
      H.absorb_instructions sum adm ok pos can]
    simp [Replacement.regular,Replacement.withFresh,idx,List.append_assoc]
    rfl
  have centerW : W.b = 0 := by
    change Fin.append (0 : Space a) (0 : Space 1) = 0
    funext j
    induction j using Fin.addCases <;> simp
  have zerosW (q : ℕ) : W.anchors.point q (Fin.castAdd W.k (Fin.cast (rfl : W.n = a+1).symm (Fin.last a))) = 0 := by
    erw [H₂.implicit_anchors idx reg good s₀ strict₀ along]
    change eraseGraphState (B₂.point (s₀ q)) (Fin.castAdd K (Fin.last a)) = 0
    simp only [eraseGraphState, Fin.append_left]
    change B₂.point (s₀ q) (Fin.castAdd K (Replacement.fresh a)) = 0
    exact fresh _
  obtain ⟨J,C,_,hits,chs,dim⟩ := W.exact_section_of_last_zero calculus rfl centerW zerosW
  let step := C.earlier
  have stepsJ : J.instructions = W.instructions ++ [.restrict a] := by
    rw [← C.expands,chs]
    simp [Change.instructions]
  let j₀ : Fin (J.d+1) := ⟨d+1,by
    have le := hits.slots
    change d+3 ≤ J.d at le
    omega⟩
  have centerCall : W.DerivativeCenter J i.val j₀ L := by
    apply Y₀.reached
    apply W.reached
    refine ⟨r,a,Fin.last a,0,0,high,Lpos,multiple,rfl,rfl,norm,start,step,Or.inl rfl,dim,rfl,steps,stepsJ,[],?_,?_⟩ <;> simp
  let clock := X.indexAt J ((direction.1.trans start).trans step)
  have clockMono := (Endpoint.ancestor_clock ((direction.1.trans start).trans step)).1
  let w := derivativeValues Y₀ (Fin.last a) r ∘ Y₀.indexAt J (start.trans step)
  have wn : Tendsto w atTop (𝓝 0) :=
    (derivativeValues_tendsto_zero norm (by omega)).comp (Endpoint.ancestor_clock (start.trans step)).1.tendsto_atTop
  apply J.reached
  refine ⟨j₀,clock,w,?_,clockMono,?_,Lpos,multiple,wn,?_⟩
  · have xy : Y₀.n = X.n := direction.2.1
    change a+1 = X.n at xy
    rw [dim, ← xy]
    omega
  · intro q
    exact (congrFun (Endpoint.ancestor_clock ((direction.1.trans start).trans step)).2 q).symm
  · apply Y₀.reached
    apply W.reached
    apply J.reached
    let pick : J.Earlier J := Or.inl rfl
    refine ⟨Fin.last a,j₀,a,0,0,start,step,pick,direction,centerCall,dim,rfl,rfl,rfl,steps,stepsJ,⟨[],by simp,by simp⟩,?_⟩
    intro q
    change derivativeValues Y₀ (Fin.last a) r (Y₀.indexAt J (start.trans step) q) = _
    rw [Endpoint.indexAt_trans start step, Function.comp_apply, Endpoint.indexAt_refl pick]
    rfl

theorem project_center_from_axis (calculus : Packages.FormulaPacketClosure source)
    (X Y : Endpoint source) (i : Fin (X.d+1)) (r : ℕ) (z : Fin Y.n)
    (high : 1 < r) (direction : axis X i r Y z) (center : Y.b = 0) :
    Reached source fun J => ∃ j L s w, projected X i r J j L s w := by
  have multiple (p : ℕ) (lo : 1 ≤ p) (hi : p ≤ r) : p ∣ r.factorial :=
    Nat.dvd_factorial (by omega) hi
  apply Reached.elim (project_center_from_axis_with_multiple calculus X Y i r z high direction center
    r.factorial (Nat.factorial_pos r) multiple)
  intro J data
  obtain ⟨j,s,w,projection⟩ := data
  apply J.reached
  exact ⟨j,r.factorial,s,w,projection⟩

#print axioms project_center_from_axis_with_multiple
#print axioms project_center_from_axis

end Hilbert16.CleanRoom.InductionCases
