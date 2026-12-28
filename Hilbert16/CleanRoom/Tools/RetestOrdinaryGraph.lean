import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RetestRegularSquare
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The unique limiting ordinary graph under retention -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.OrdinaryImplicitLimit
open Set Filter Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q l : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} (L : OrdinaryImplicitLimit P)

/-- The actual limiting analytic graph is unique along any parameter
map approaching the original regular root. -/
theorem real_unique_along {c : Space l} (v : Space l → Space (n+q)) (f : Space l → Space n)
    (limit : Tendsto v (𝓝 c) (𝓝 (Fin.append b u)))
    (source : ∀ t j, v t (Fin.castAdd q j) = f t j)
    (zero : ∀ᶠ t in 𝓝 c, P.limitingEquation (v t) = 0) :
    v =ᶠ[𝓝 c] L.realInput ∘ f := by
  let K := fun p : Space n × Space q => P.limitingEquation (Fin.append p.1 p.2)
  let a : Space n × Space q := (b,u)
  have an : AnalyticAt ℝ K a := by
    simpa only [K,a,appendL_apply,Function.comp_def] using
      P.limiting_analytic.comp_of_eq ((appendL ℝ ℝ n q).analyticAt a) (appendL_apply ℝ ℝ n q a)
  let J := fderiv ℝ K a ∘L ContinuousLinearMap.inr ℝ (Space n) (Space q)
  have derivative : HasFDerivAt (fun x => K (b,x)) J u :=
    an.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
  have bij : Function.Bijective J := by
    rw [← derivative.fderiv]
    exact P.limiting_regular
  let e := (LinearEquiv.ofBijective J.toLinearMap bij).toContinuousLinearEquiv
  have invertible : J.IsInvertible := ⟨e,rfl⟩
  let cd : ContDiffAt ℝ ω K a := an.contDiffAt
  let h := cd.implicitFunction (by simp) invertible
  have baseZero : K a = 0 := P.limiting_zero
  have unique : ∀ᶠ p in 𝓝 a, K p = 0 ↔ h p.1 = p.2 := by
    simpa only [baseZero] using cd.eventually_apply_eq_iff_implicitFunction (by simp) invertible
  let split (x : Space (n+q)) : Space n × Space q :=
    (fun j => x (Fin.castAdd q j),fun j => x (Fin.natAdd n j))
  have splitContinuous : Continuous split := (continuous_pi fun j => continuous_apply _).prodMk
    (continuous_pi fun j => continuous_apply _)
  have splitBase : split (Fin.append b u) = a := by
    apply Prod.ext <;> funext j <;> simp [split,a]
  have splitAppend (x : Space (n+q)) : Fin.append (split x).1 (split x).2 = x := by
    funext j
    induction j using Fin.addCases <;> simp [split]
  have splitLimit : Tendsto (split ∘ v) (𝓝 c) (𝓝 a) := by
    have H := (splitContinuous.tendsto (Fin.append b u)).comp limit
    rwa [splitBase] at H
  have fLimit : Tendsto f (𝓝 c) (𝓝 b) := by
    have H := (continuous_fst.tendsto a).comp splitLimit
    exact H.congr' (Eventually.of_forall fun t => funext (source t))
  have Llimit : Tendsto (split ∘ L.realInput) (𝓝 b) (𝓝 a) := by
    have H := (splitContinuous.tendsto (L.realInput b)).comp L.real_analytic.continuousAt
    rwa [L.real_base,splitBase] at H
  filter_upwards [splitLimit.eventually unique,(Llimit.comp fLimit).eventually unique,
    fLimit.eventually (L.real_open.mem_nhds L.real_contains),zero] with t hv hl room hz
  have newEq : K (split (v t)) = 0 := by simpa only [K,splitAppend] using hz
  have oldEq : K (split (L.realInput (f t))) = 0 := by
    simpa only [K,splitAppend] using L.real_equation (f t) room
  have left : (split (v t)).1 = f t := funext (source t)
  have right : (split (L.realInput (f t))).1 = f t := funext (L.real_source (f t))
  have hn := hv.mp newEq
  have ho := hl.mp oldEq
  simp only [Function.comp_apply] at hn ho
  rw [left] at hn
  rw [right] at ho
  have eq := hn.symm.trans ho
  change v t = L.realInput (f t)
  rw [← splitAppend (v t),← splitAppend (L.realInput (f t)),left,right,eq]

end Hilbert16.Blueprint.OrdinaryImplicitLimit

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T TU TW : Type} {m n k MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- The zero-coefficient equations of two actual retained regular
squares are equal as ordinary germs under the retained input map. -/
theorem Retention.limitingEquation_series {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint)
    {s : ℕ → ℕ} (same : p.SameStage s) (idx : Fin q → Fin (dU+1))
    (regU : Stage.Regular YU idx) (regW : Stage.Regular YW (p.slot ∘ idx)) :
    (Stage.problem YW (p.slot ∘ idx) HW.ready regW).limitingEquation =ᶠ[𝓝 (Fin.append bW u)]
      (Stage.problem YU idx HU.ready regU).limitingEquation ∘ coordinateSelector (𝕜 := ℝ) p.ordinary := by
  let U := Stage.problem YU idx HU.ready regU
  let W := Stage.problem YW (p.slot ∘ idx) HW.ready regW
  let pi := coordinateSelector (𝕜 := ℝ) p.ordinary
  have atBase : pi (Fin.append bW u) = Fin.append bU u := funext p.base
  have tpi : Tendsto pi (𝓝 (Fin.append bW u)) (𝓝 (Fin.append bU u)) := by
    have h := pi.continuous.tendsto (Fin.append bW u)
    rwa [atBase] at h
  have each (i : Fin q) : (fun t => W.limitingEquation t i) =ᶠ[𝓝 (Fin.append bW u)]
      (fun t => U.limitingEquation (pi t) i) := by
    have eq := congrArg (fun z => z.coeff (raiseExponent p.node 0))
      (Retention.arrays.reindexSeries p (same.2.2.2.2 (idx i)) true)
    rw [p.reindexSeries_retained,show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero] at eq
    change ((W.equation i).tree.array true).coeff 0 =
      p.coefficientPullback (((U.equation i).tree.array true).coeff 0) at eq
    rw [← W.zero_coefficient i true,← U.zero_coefficient i true] at eq
    have vals := congrArg Subtype.val eq
    rw [p.coefficientPullback_val] at vals
    change ((fun t : Space (NW+q) => (W.limitingEquation t i : ℂ)) : Germ (𝓝 (Fin.append bW u)) ℂ) =
      ((Quotient.out ((fun t : Space (NU+q) => (U.limitingEquation t i : ℂ)) : Germ (𝓝 (Fin.append bU u)) ℂ) ∘ pi : Space (NW+q) → ℂ) : Germ (𝓝 (Fin.append bW u)) ℂ) at vals
    filter_upwards [Germ.coe_eq.mp vals,tpi.eventually (Germ.coe_eq.mp
      (Quotient.out_eq ((fun t : Space (NU+q) => (U.limitingEquation t i : ℂ)) : Germ (𝓝 (Fin.append bU u)) ℂ)))] with t h g
    exact Complex.ofReal_injective (h.trans g)
  exact (eventually_all.mpr each).mono fun _ h => funext h

set_option backward.isDefEq.respectTransparency false in
/-- The selected ordinary implicit graph commutes with the retained
ordinary coordinates, for arbitrary selected actual solutions. -/
theorem Retention.limitingGraph_commutes {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint)
    {s : ℕ → ℕ} (same : p.SameStage s) (idx : Fin q → Fin (dU+1))
    (regU : Stage.Regular YU idx) (regW : Stage.Regular YW (p.slot ∘ idx))
    (JU : Stage.Solution YU idx HU.ready regU) (JW : Stage.Solution YW (p.slot ∘ idx) HW.ready regW)
    (sigma : Fin NU → Fin NW)
    (select : ∀ t : Space NW, ∀ x : Space q,
      coordinateSelector (𝕜 := ℝ) p.ordinary (Fin.append t x) = Fin.append (t ∘ sigma) x) :
    coordinateSelector (𝕜 := ℝ) p.ordinary ∘ JW.2.2.1.ordinary.realInput =ᶠ[𝓝 bW]
      JU.2.2.1.ordinary.realInput ∘ (fun t => t ∘ sigma) := by
  let pi := coordinateSelector (𝕜 := ℝ) p.ordinary
  let L := JU.2.2.1.ordinary
  let L' := JW.2.2.1.ordinary
  have atBase : pi (Fin.append bW u) = Fin.append bU u := funext p.base
  have tpi : Tendsto pi (𝓝 (Fin.append bW u)) (𝓝 (Fin.append bU u)) := by
    have h := pi.continuous.tendsto (Fin.append bW u)
    rwa [atBase] at h
  have tend : Tendsto L'.realInput (𝓝 bW) (𝓝 (Fin.append bW u)) := by
    have ht := L'.real_analytic.continuousAt.tendsto
    rwa [L'.real_base] at ht
  have source : ∀ t j, (pi ∘ L'.realInput) t (Fin.castAdd q j) = (t ∘ sigma) j := by
    intro t j
    have shape : L'.realInput t = Fin.append t (fun j => L'.realInput t (Fin.natAdd NW j)) := by
      funext i
      induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using L'.real_source t i
      | right i => simp only [Fin.append_right]
    change pi (L'.realInput t) (Fin.castAdd q j) = _
    rw [shape,select,Fin.append_left]
  apply L.real_unique_along _ _ (tpi.comp tend) source
  filter_upwards [tend.eventually (p.limitingEquation_series same idx regU regW), L'.real_open.mem_nhds L'.real_contains] with t h room
  exact h.symm.trans (L'.real_equation t room)

#print axioms OrdinaryImplicitLimit.real_unique_along
#print axioms Retention.limitingGraph_commutes

end Hilbert16.CleanRoom
