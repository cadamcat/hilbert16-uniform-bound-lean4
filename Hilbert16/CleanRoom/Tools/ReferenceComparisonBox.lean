import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Transport
/-! # The common comparison box at a completed reference regime -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The actual map from a chart to the root inputs is analytic on
its own admitted real room. -/
theorem StageChain.root_input_analytic {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K}
    {c : Space N} {Y : Fin (d+1) → RealPacketField Tag G N c}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin K}
    (H : StageChain source free Y B) : AnalyticOnNhd ℝ H.input (Y 0).core.realDomain := by
  induction H with
  | start O same =>
    obtain ⟨⟨L,eq⟩,_⟩ := O.linear_input
    change AnalyticOnNhd ℝ O.input _
    rw [eq]
    exact fun x _ => L.analyticAt x
  | @absorb _ _ _ _ Y B H ready f _ ok pos can ih =>
    exact ih.mono (Stage.store_restriction Y B f ok ready can).real_subset
  | @move _ _ _ _ _ _ Y B H M ok points ih =>
    intro x hx
    exact (ih _ (M.actual Y ok 0 hx).1).comp (M.analytic x)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ along ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    intro x hx
    exact (ih _ (J.actual 0 hx).1).comp (J.analytic hx)
  | adjust H _ _ _ _ ih => exact ih
  | narrow H U W h _ ih => exact ih.mono (h.choose 0).2.2.2
  | subsequence H _ _ ih => exact ih

namespace Endpoint

theorem root_input_analytic (E : Endpoint source) : AnalyticOnNhd ℝ E.input E.field.core.realDomain :=
  E.history.chain.root_input_analytic

end Endpoint

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local comparison along every regime, conditional on its retained
free-room admission, gives an entire common ordinary box of fixed
radius. Analytic identity extends the local equalities inside each
admitted convex ordinary/free product about the new reference. -/
theorem MatchesAlongFree.boxAt_ReferenceComparisonBox {p : Retention E D} (h : p.MatchesAlongFree)
    (W : PacketRegimeWitness D.field.core)
    (admission : ∀ᶠ a in atTop, p.FreeAdmitted (W.point a)) : p.BoxAt W.point := by
  let O : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
  let F' : Space D.k →L[ℝ] Space E.k := coordinateSelector p.free
  have obase : O D.b = E.b := funext fun i => p.base i
  let ord := D.field.core.ordinaryDomain ∩ O ⁻¹' E.field.core.ordinaryDomain
  have ordOpen : IsOpen ord := D.field.core.ordinaryDomain_open.inter
    (E.field.core.ordinaryDomain_open.preimage O.continuous)
  have ob : D.b ∈ ord := ⟨D.field.core.ordinary_contains,by change O D.b ∈ E.field.core.ordinaryDomain; rw [obase]; exact E.field.core.ordinary_contains⟩
  obtain ⟨r,hr,ordBall⟩ := Metric.mem_nhds_iff.mp (ordOpen.mem_nhds ob)
  let fr := D.field.core.freeDomain ∩ F' ⁻¹' E.field.core.freeDomain
  have frOpen : IsOpen fr := D.field.core.freeDomain_open.inter
    (E.field.core.freeDomain_open.preimage F'.continuous)
  have fProj (x : Space (D.n+D.k)) : E.field.freeInput (p.project x) = F' (D.field.freeInput x) := by
    funext j
    simp [F',Retention.project,RealPacketField.freeInput]
  have oProj (x : Space (D.n+D.k)) : E.field.ordinaryInput (p.project x) = O (D.field.ordinaryInput x) := by
    funext j
    simp [O,Retention.project,RealPacketField.ordinaryInput]
  refine ⟨r,hr,?_⟩
  filter_upwards [h W,admission,W.ordinary_converges.eventually (ball_mem_nhds D.b hr)] with a cmp free near
  let z := W.point a
  have fc : D.field.freeInput z ∈ fr := by
    refine ⟨((D.field.core.real_domain_product _).mp (W.admissible a)).2,?_⟩
    change F' (D.field.freeInput z) ∈ E.field.core.freeDomain
    rw [← fProj]
    exact free
  obtain ⟨ε,hε,freeBall⟩ := Metric.mem_nhds_iff.mp (frOpen.mem_nhds fc)
  let U := productSet (ball D.b r) (ball (D.field.freeInput z) ε)
  have convex : Convex ℝ U := by
    let L : Space (D.n+D.k) →L[ℝ] Space D.n := coordinateSelector (Fin.castAdd D.k)
    let M : Space (D.n+D.k) →L[ℝ] Space D.k := coordinateSelector (Fin.natAdd D.n)
    change Convex ℝ (L.toLinearMap ⁻¹' ball D.b r ∩ M.toLinearMap ⁻¹' ball (D.field.freeInput z) ε)
    exact ((convex_ball _ _).linear_preimage L.toLinearMap).inter ((convex_ball _ _).linear_preimage M.toLinearMap)
  have hz : z ∈ U := ⟨near,mem_ball_self hε⟩
  have room (x : Space (D.n+D.k)) (hx : x ∈ U) : x ∈ D.field.core.realDomain ∧ p.project x ∈ E.field.core.realDomain := by
    have ordinary := ordBall hx.1
    have free' := freeBall hx.2
    refine ⟨(D.field.core.real_domain_product x).mpr ⟨ordinary.1,free'.1⟩,
      (E.field.core.real_domain_product (p.project x)).mpr ?_⟩
    change E.field.ordinaryInput (p.project x) ∈ E.field.core.ordinaryDomain ∧
      E.field.freeInput (p.project x) ∈ E.field.core.freeDomain
    rw [oProj,fProj]
    exact ⟨ordinary.2,free'.2⟩
  let Pj : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k) := coordinateSelector p.position
  have PjEq : (Pj : Space (D.n+D.k) → Space (E.n+E.k)) = p.project := p.project_eq.symm
  have projAn (x : Space (D.n+D.k)) : AnalyticAt ℝ p.project x := PjEq ▸ Pj.analyticAt x
  have localEq := cmp free
  have lhs : AnalyticOnNhd ℝ D.input U := fun x hx => D.root_input_analytic x (room x hx).1
  have rhs : AnalyticOnNhd ℝ (E.input ∘ p.project) U := fun x hx =>
    (E.root_input_analytic _ (room x hx).2).comp (projAn x)
  have original : EqOn D.input (E.input ∘ p.project) U :=
    lhs.eqOn_of_preconnected_of_eventuallyEq rhs convex.isPreconnected hz (localEq.mono fun _ eq => eq.2.2.1)
  have current (i : Fin E.m) : EqOn
      (fun x => D.field.core.realScaleFunction x (p.node i))
      (fun x => E.field.core.realScaleFunction (p.project x) i) U := by
    have lhs : AnalyticOnNhd ℝ (fun x => D.field.core.realScaleFunction x (p.node i)) U := by
      intro x hx
      exact ((ContinuousLinearMap.proj (p.node i) : Space D.m →L[ℝ] ℝ).analyticAt _).comp
        (D.field.core.realScale_analytic x (room x hx).1)
    have rhs : AnalyticOnNhd ℝ (fun x => E.field.core.realScaleFunction (p.project x) i) U := by
      intro x hx
      exact ((ContinuousLinearMap.proj i : Space E.m →L[ℝ] ℝ).analyticAt _).comp
        ((E.field.core.realScale_analytic _ (room x hx).2).comp (projAn x))
    apply lhs.eqOn_of_preconnected_of_eventuallyEq rhs convex.isPreconnected hz
    filter_upwards [localEq] with x eq
    have read := eq.2.2.2.1 i
    rwa [RealPacketField.scale_eq_real _ _ eq.1,RealPacketField.scale_eq_real _ _ eq.2.1] at read
  have slots (i : Fin (E.d+1)) : EqOn (D.slots (p.slot i)).value ((E.slots i).value ∘ p.project) U := by
    have lhs : AnalyticOnNhd ℝ (D.slots (p.slot i)).value U := by
      intro x hx
      exact (D.slots (p.slot i)).analytic x (by rw [D.history.ready.2.2.2]; exact (room x hx).1)
    have rhs : AnalyticOnNhd ℝ ((E.slots i).value ∘ p.project) U := by
      intro x hx
      exact ((E.slots i).analytic _ (by rw [E.history.ready.2.2.2]; exact (room x hx).2)).comp (projAn x)
    exact lhs.eqOn_of_preconnected_of_eventuallyEq rhs convex.isPreconnected hz (localEq.mono fun _ eq => eq.2.2.2.2 i)
  refine ⟨ε,hε,fun x ho hf => ?_⟩
  have mem : x ∈ U := ⟨ho,hf⟩
  refine ⟨(room x mem).1,(room x mem).2,original mem,?_,fun i => slots i mem⟩
  intro i
  rw [RealPacketField.scale_eq_real _ _ (room x mem).1,RealPacketField.scale_eq_real _ _ (room x mem).2]
  exact current i mem

#print axioms StageChain.root_input_analytic
#print axioms MatchesAlongFree.boxAt_ReferenceComparisonBox

end Retention
end Hilbert16.CleanRoom
