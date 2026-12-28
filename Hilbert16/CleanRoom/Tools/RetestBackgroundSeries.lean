import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
import Hilbert16.CleanRoom.Tools.RetestChartBackgrounds
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The retained dependent backgrounds of a primitive comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D J : Endpoint source} (p : Retention D J)

/-- The matching retained scales determine their dependent
backgrounds, using the retained triangular coefficient matrix. -/
theorem matched_background_value_RetestBackgroundSeries {x : Space (J.n+J.k)}
    (hx : x ∈ J.field.core.realDomain) (hy : p.project x ∈ D.field.core.realDomain)
    (same : p.matchesAt x) (i : Fin D.m) (dep : i ∉ range D.F.freeNode) :
    J.field.core.realBackgroundFunction x (p.node i) =
      D.field.core.realBackgroundFunction (p.project x) i := by
  have actual (j : Fin D.m) : J.field.core.realScaleFunction x (p.node j) =
      D.field.core.realScaleFunction (p.project x) j := by
    have eq := same.1 j
    rwa [RealPacketField.scale_eq_real _ _ hx,RealPacketField.scale_eq_real _ _ hy] at eq
  have new := Target.dependent J.field.core x hx (p.node i) (p.dependent i dep)
  have old := Target.dependent D.field.core (p.project x) hy i dep
  have sum : (∑ j, J.F.coefficient (p.node i) j * J.field.core.realScaleFunction x j) =
      ∑ j, D.F.coefficient i j * J.field.core.realScaleFunction x (p.node j) := by
    classical
    let nodes := Finset.univ.map p.node.toEmbedding
    calc
      _ = ∑ j ∈ nodes, J.F.coefficient (p.node i) j * J.field.core.realScaleFunction x j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ nodes)
        intro j _ outside
        have fresh : j ∉ range p.node := by
          rintro ⟨a,rfl⟩
          exact outside (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
        rw [p.unused i dep j fresh,zero_mul]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (· * J.field.core.realScaleFunction x (p.node j)) (p.coefficients i dep j)
  rw [sum] at new
  simp_rw [actual] at new
  linarith


/-- The formal arrays of every retained dependent background have the
same terminal germs and no new exponent terms. -/
def BackgroundSeries : Prop :=
  ∀ i ∉ range D.F.freeNode, ∀ sign,
    ((J.field.core.backgroundAtlas (p.node i)).tree.array sign).toHahnSeries =
      p.reindexSeries ((D.field.core.backgroundAtlas i).tree.array sign).toHahnSeries

end Hilbert16.CleanRoom.Retention

namespace Hilbert16.CleanRoom
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem frame_background_series {C : RealFlagCoordinates F n b}
    {K : PacketCore T F n b} (frame : RootFrame C K) (i : Fin m)
    (an : AnalyticAt ℝ (fun t => C.background t i) b) (sign : Bool) :
    ((K.backgroundAtlas i).tree.array sign).toHahnSeries = HahnSeries.single 0
      (realCoefficientGerm (fun t => C.background t i) an) := by
  obtain ⟨tag,E,reg,_,atlas,_⟩ := frame
  subst T
  rw [eq_of_heq atlas]
  apply HahnSeries.ext
  funext ν
  change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
    (ordinaryGermAt b (fun t => (C.background t i : ℂ)))).coeff ν = _
  have germ : ordinaryGermAt b (fun t => (C.background t i : ℂ)) =
      realCoefficientGerm (fun t => C.background t i) an := by
    have hg : AnalyticAt ℝ (fun t => (C.background t i : ℂ)) b :=
      (Complex.ofRealCLM.analyticAt _).comp an
    unfold ordinaryGermAt
    rw [dite_eq_left hg]
    apply Subtype.ext
    rfl
  rw [Retest.CoefficientArray.coeff_constantHom,germ,HahnSeries.coeff_single]
  by_cases h : ν = 0 <;> simp [h]

/-- The primitive background is both a real ordinary function and the
constant-exponent signed array of its actual root frame. -/
theorem Endpoint.empty_background_series (E : Endpoint source) (empty : E.path = []) (i : Fin E.m) :
    ∃ (f : Space E.n → ℝ) (an : AnalyticAt ℝ f E.b),
      (∀ x ∈ E.field.core.realDomain, E.field.core.realBackgroundFunction x i = f (E.field.ordinaryInput x)) ∧
      ∀ sign, ((E.field.core.backgroundAtlas i).tree.array sign).toHahnSeries =
        HahnSeries.single 0 (realCoefficientGerm f an) := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.path = [] at empty
  cases H
  case start O same =>
    obtain ⟨C,s,hs,points,frame,domain,read⟩ := O.frame
    let f := fun t => C.background t i
    have an : AnalyticAt ℝ f c :=
      ((ContinuousLinearMap.proj i : Space M →L[ℝ] ℝ).analyticAt (C.background c)).comp
        (C.background_analytic c C.ordinary_contains)
    refine ⟨f,an,fun x hx => congrFun (read x hx).2 i,?_⟩
    exact frame_background_series frame i an
  all_goals simp [StageChain.path,Position.append] at empty

set_option backward.isDefEq.respectTransparency false in
/-- The original comparison of the actual primitive slots also
compares every retained dependent background's constant germ. -/
theorem Retention.Primitive.backgroundSeries {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    (prim : p.Primitive sub) : p.BackgroundSeries := by
  intro i dep sign
  obtain ⟨f,anF,readF,arrayF⟩ := E.empty_background_series prim.1 i
  obtain ⟨g,anG,readG,arrayG⟩ := D.empty_background_series prim.2.1 (p.node i)
  rw [arrayF,arrayG,p.reindexSeries_single,show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero]
  congr 1
  apply Subtype.ext
  rw [p.coefficientPullback_val]
  let pi := coordinateSelector (𝕜 := ℝ) p.ordinary
  have atBase : pi D.b = E.b := funext p.base
  have tend : Tendsto pi (𝓝 D.b) (𝓝 E.b) := by
    have h := pi.continuous.continuousAt (x := D.b) |>.tendsto
    rwa [atBase] at h
  obtain ⟨r,hr,room⟩ := prim.2.2.2.1.2.2.2.1
  obtain ⟨a,ε,hε,compare⟩ := room.exists
  let ref := D.field.freeInput (D.anchors.point a)
  have real : ∀ t ∈ ball D.b r, g t = f (pi t) := by
    intro t ht
    let x : Space (D.n+D.k) := Fin.append t ref
    have ord : D.field.ordinaryInput x = t := funext fun _ => Fin.append_left _ _ _
    have free : D.field.freeInput x = ref := funext fun _ => Fin.append_right _ _ _
    have proj : E.field.ordinaryInput (p.project x) = pi t := by
      funext j
      simp [Retention.project,RealPacketField.ordinaryInput,pi,coordinateSelector_apply,x]
    obtain ⟨hx,hy,_,scale,slots⟩ := compare x (by rw [ord]; exact mem_ball.mp ht) (by rw [free,dist_self]; exact hε)
    have value := p.matched_background_value_RetestBackgroundSeries hx hy ⟨scale,slots⟩ i dep
    rw [readG _ hx,readF _ hy,ord,proj] at value
    exact value
  change ((fun t : Space D.n => (g t : ℂ)) : Germ (𝓝 D.b) ℂ) =
    ((Quotient.out ((fun t : Space E.n => (f t : ℂ)) : Germ (𝓝 E.b) ℂ) ∘ pi : Space D.n → ℂ) : Germ (𝓝 D.b) ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [ball_mem_nhds D.b hr,tend.eventually (Germ.coe_eq.mp (Quotient.out_eq ((fun t : Space E.n => (f t : ℂ)) : Germ (𝓝 E.b) ℂ)))] with x inside hx
  exact (congrArg Complex.ofReal (real x inside)).trans hx.symm

#print axioms Retention.matched_background_value_RetestBackgroundSeries
#print axioms Endpoint.empty_background_series
#print axioms Retention.Primitive.backgroundSeries

end Hilbert16.CleanRoom
