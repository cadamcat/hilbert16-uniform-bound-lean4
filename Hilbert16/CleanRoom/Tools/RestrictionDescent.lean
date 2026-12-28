import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionAssembly
import Hilbert16.CleanRoom.Tools.RestrictionDerivative
import Hilbert16.CleanRoom.Tools.RestrictionFinish
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact descent at the frequent zeros of a regular derivative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

/-- The derivative in the old last coordinate is the derivative with
respect to a single appended unknown. -/
theorem derivative_last_unknown {l : ℕ} {c : Space l} {u : Space 1}
    {g : Space (l + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append c u)) :
    fderiv ℝ (fun x : Space 1 => g (Fin.append c x)) u (fun _ => 1) =
      fderiv ℝ g (Fin.append c u) (Pi.single (Fin.last l) 1) := by
  let L : Space 1 →L[ℝ] Space (l+1) :=
    ContinuousLinearMap.pi (Fin.addCases (fun _ : Fin l => 0)
      (fun j : Fin 1 => ContinuousLinearMap.proj j))
  have eq : (fun x : Space 1 => Fin.append c x) = fun x => Fin.append c (0 : Space 1) + L x := by
    funext x i
    induction i using Fin.addCases with
    | left j => simp [L]
    | right j => simp [L]
  have deriv : HasFDerivAt (fun x : Space 1 => Fin.append c x) L u := by
    rw [eq]
    exact L.hasFDerivAt.const_add _
  have unit : L (fun _ => 1) = Pi.single (Fin.last l) 1 := by
    funext j
    induction j using Fin.lastCases with
    | last =>
      rw [show (Fin.last l : Fin (l+1)) = Fin.natAdd l (0 : Fin 1) from rfl]
      simp [L]
    | cast j =>
      have ne : j.castSucc ≠ Fin.last l := Fin.ne_of_lt j.castSucc_lt_last
      have idx : j.castSucc = Fin.castAdd 1 j := rfl
      simp [L, idx, Pi.single_apply, show Fin.castAdd 1 j ≠ Fin.last l from ne]
  have read := (an.differentiableAt.hasFDerivAt.comp u deriv).fderiv
  rw [show (fun x : Space 1 => g (Fin.append c x)) = g ∘ fun x => Fin.append c x from rfl,
    read, ContinuousLinearMap.comp_apply, unit]

namespace InductionCases

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem sectionDescent_keepsSlices (calculus : Packages.FormulaPacketClosure source)
    (Y : Endpoint source) (z : Fin Y.n) (r parent : ℕ) (high : 1 < r)
    (norm : Y.NormalizedDirection parent z r) (last : z.val + 1 = Y.n)
    (zeros : ∃ᶠ a in atTop, derivativeValues Y z r a = 0) :
    Reached source fun Z => ∃ C : Segment Y Y Z,
      C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧ Z.n < Y.n ∧
      (Y.history.chain.cutsKeepSlices → Z.history.chain.cutsKeepSlices) := by
  rcases Y with ⟨Tag,M,K,N,d,G,b,Y,B,H⟩
  change Fin N at z
  change z.val + 1 = N at last
  obtain ⟨l,rfl⟩ : ∃ l, N = l+1 := ⟨z.val,last.symm⟩
  obtain rfl : z = Fin.last l := Fin.ext (by simp; omega)
  obtain ⟨c,u,rfl⟩ : ∃ (c : Space l) (u : Space 1), b = Fin.append c u := by
    exact ⟨fun i => b (Fin.castAdd 1 i), fun j => b (Fin.natAdd l j), Fin.append_castAdd_natAdd.symm⟩
  obtain ⟨_,g,an,coeff,lower,top⟩ := norm
  obtain ⟨s,strict,vanish⟩ := extraction_of_frequently_atTop zeros
  let H₁ := H.subsequence s strict
  let f : PacketFormula (d+1) (l+1) M K := (PacketFormula.deriv (Fin.last l))^[r-1] (.base (Fin.last d))
  have adm : Stage.wellFormed H₁.endpoint.slots H₁.endpoint.anchors f :=
    PacketFormula.admissible_iterate_deriv (PacketFormula.base (Fin.last d)) (Fin.last l) trivial (r-1)
  obtain ⟨ok,_,pay⟩ := (calculus.1 H₁.endpoint).1 f adm
  obtain ⟨pos,coeff'⟩ := H₁.derivative_power_read (Fin.last d) (Fin.last l) g an coeff
    (r-1) (Option.some_get ok).symm
  have can := (pay pos).1
  let h := ambientJet (List.replicate (r-1) (Fin.last l)) g
  have han := analyticAt_ambientJet an (List.replicate (r-1) (Fin.last l))
  have hz : h (Fin.append c u) = 0 := by
    exact (ambientJet_replicate an (Fin.last l) (r-1)).trans (lower _ (by omega))
  have hreg : fderiv ℝ (fun x : Space 1 => h (Fin.append c x)) u (fun _ => 1) ≠ 0 := by
    rw [derivative_last_unknown han]
    change ambientJet (Fin.last l :: List.replicate (r-1) (Fin.last l)) g (Fin.append c u) ≠ 0
    rw [← List.replicate_succ, ambientJet_replicate an, show r-1+1 = r by omega]
    exact top
  have hzero (a : ℕ) : H₁.value f (H₁.endpoint.anchors.point a) = 0 := vanish a
  obtain ⟨Z,S,sp,sh,struct,dim,keeps⟩ :=
    H₁.regular_zero_section calculus f adm ok pos can h han coeff' hz hreg hzero
  let earlier := H.subsequence_earlier s strict
  have steps : H.endpoint.instructions ++ (Change.select (m := M) (k := K)).instructions =
      H₁.endpoint.instructions := (H.subsequence_instructions s strict).symm
  let C := Segment.single earlier rfl rfl .select steps
  have cp : C.Plain := ⟨rfl,rfl⟩
  have ch : C.Hits := by
    apply cp.hits
    intro a
    rw [cp.input, cp.index]
    have read := Endpoint.at_last_step (E := H₁.endpoint) (D := H.endpoint)
      (i := .select) (f := id) (s := s) rfl
    change H.endpoint.inputAt H₁.endpoint earlier (H₁.endpoint.anchors.point a) =
      B.point (H.endpoint.indexAt H₁.endpoint earlier a)
    rw [read.choose_spec.1, read.choose_spec.2]
    rfl
  apply Z.reached
  refine ⟨C.extend S,cp,ch.extend sh sp,?_,by change Z.n < l+1; rw [dim]; omega,?_⟩
  swap
  · intro before
    exact keeps (earlier.cutsKeepSlices_uncut before (C.uncut_of_single rfl (by intro bad; cases bad)))
  intro v hv
  rcases List.mem_append.mp hv with prior | later
  · obtain rfl := List.mem_singleton.mp prior
    trivial
  · obtain ⟨v',hv',rfl⟩ := List.mem_map.mp later
    exact (struct v' hv').cast _ _

theorem sectionDescent : SectionDescent source := by
  intro calculus Y z r parent high norm last zeros
  obtain ⟨_,_,_,_,_,_,_,_,_,H,C,plain,hits,struct,dim,_⟩ :=
    sectionDescent_keepsSlices calculus Y z r parent high norm last zeros
  exact H.endpoint.reached _ ⟨C,plain,hits,struct,dim⟩

#print axioms sectionDescent_keepsSlices
#print axioms sectionDescent

end InductionCases
end Hilbert16.CleanRoom
