import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained limiting equations on the selected prepared graphs -/

set_option autoImplicit false

namespace Hilbert16.Blueprint.OrdinaryImplicitLimit

open Filter Hilbert16.ImplicitRoots
open scoped Topology ContDiff

section Uniqueness

variable {Tag : Type} {m n k q l : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} (L : OrdinaryImplicitLimit P)

/-- The actual limiting analytic graph is unique along any parameter
map approaching the original regular root. -/
private theorem unique_on_retained_inputs {c : Space l} (v : Space l → Space (n+q)) (f : Space l → Space n)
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


end Uniqueness

variable {TU TW : Type} {MU KU NU MW KW NW q : ℕ} {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {PU : OrdinaryImplicitProblem TU GU NU q bU u} {PW : OrdinaryImplicitProblem TW GW NW q bW u}

/-- The retained zero coefficients identify the two limiting equation
germs on the actual independent inputs.
Source: `04-calculus.tex:1090–1101,1107–1133`. -/
theorem limitingEquation_of_retained_coefficients
    (π : Space (NW + q) →L[ℝ] Space (NU + q))
    (base : π (Fin.append bW u) = Fin.append bU u)
    (equationGerms : ∀ i, ((PW.equation i).tree.array true).coeff 0 =
      ComplexOrdinaryGerm.pullback π (π.analyticAt _) base (((PU.equation i).tree.array true).coeff 0)) :
    PW.limitingEquation =ᶠ[𝓝 (Fin.append bW u)] PU.limitingEquation ∘ π := by
  have tπ : Tendsto π (𝓝 (Fin.append bW u)) (𝓝 (Fin.append bU u)) := by
    have h := π.continuous.tendsto (Fin.append bW u)
    rwa [base] at h
  have each (i : Fin q) : (fun t => PW.limitingEquation t i) =ᶠ[𝓝 (Fin.append bW u)]
      (fun t => PU.limitingEquation (π t) i) := by
    have h := equationGerms i
    rw [← PW.zero_coefficient i true, ← PU.zero_coefficient i true] at h
    have vals := congrArg Subtype.val h
    change ((fun t : Space (NW + q) => (PW.limitingEquation t i : ℂ)) : Germ (𝓝 (Fin.append bW u)) ℂ) =
      ((fun t : Space (NU + q) => (PU.limitingEquation t i : ℂ)) : Germ (𝓝 (Fin.append bU u)) ℂ).compTendsto π tπ at vals
    rw [Germ.coe_compTendsto] at vals
    exact (Germ.coe_eq.mp vals).mono fun _ eq => Complex.ofReal_injective eq
  exact (eventually_all.mpr each).mono fun _ h => funext h

/-- On the selected pair of limiting graphs the ordinary projection
commutes with regular solution, because the unknown slots and their
zero-coefficient equations are the same in these coordinates.
Source: `04-calculus.tex:210–241,1090–1101,1107–1133`;
`05-elimination.tex:254–269,319–332`. -/
theorem commutes_of_retained_coefficients (old : OrdinaryImplicitLimit PU) (new : OrdinaryImplicitLimit PW)
    (π : Space (NW + q) →L[ℝ] Space (NU + q)) (base : π (Fin.append bW u) = Fin.append bU u)
    (sigma : Fin NU → Fin NW)
    (select : ∀ t : Space NW, ∀ x : Space q, π (Fin.append t x) = Fin.append (t ∘ sigma) x)
    (equationGerms : ∀ i, ((PW.equation i).tree.array true).coeff 0 =
      ComplexOrdinaryGerm.pullback π (π.analyticAt _) base (((PU.equation i).tree.array true).coeff 0)) :
    π ∘ new.realInput =ᶠ[𝓝 bW] old.realInput ∘ (fun t => t ∘ sigma) := by
  have tπ : Tendsto π (𝓝 (Fin.append bW u)) (𝓝 (Fin.append bU u)) := by
    have h := π.continuous.tendsto (Fin.append bW u)
    rwa [base] at h
  have tend : Tendsto new.realInput (𝓝 bW) (𝓝 (Fin.append bW u)) := by
    have h := new.real_analytic.continuousAt.tendsto
    rwa [new.real_base] at h
  have source : ∀ t j, (π ∘ new.realInput) t (Fin.castAdd q j) = (t ∘ sigma) j := by
    intro t j
    have shape : new.realInput t = Fin.append t (fun i => new.realInput t (Fin.natAdd NW i)) := by
      funext i
      induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using new.real_source t i
      | right i => simp only [Fin.append_right]
    change π (new.realInput t) (Fin.castAdd q j) = _
    rw [shape, select, Fin.append_left]
  apply old.unique_on_retained_inputs _ _ (tπ.comp tend) source
  filter_upwards [tend.eventually (limitingEquation_of_retained_coefficients π base equationGerms),
    new.real_open.mem_nhds new.real_contains] with t eq room
  exact eq.symm.trans (new.real_equation t room)

end Hilbert16.Blueprint.OrdinaryImplicitLimit

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.PreparedRegularStep

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {TU TW : Type} {MU KU NU MW KW NW dU dW q : ℕ} {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}
  {PU : OrdinaryImplicitProblem TU GU NU q bU u} {PW : OrdinaryImplicitProblem TW GW NW q bW u}
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}
  {later : LaterWordsFamily}

/-- Read commuting limiting roots from the actual prepared solve pair.
The same pair supplies the retained calculated arrays separately.
Source: `04-calculus.tex:1090–1101,1107–1133`. -/
theorem limitingGraph_commutes (old : PreparedRegularStep (@later MU NU KU bU) SU YU BU)
    (new : PreparedRegularStep (@later MW NW KW bW) SW YW BW)
    (π : Space (NW + q) →L[ℝ] Space (NU + q)) (base : π (Fin.append bW u) = Fin.append bU u)
    (sigma : Fin NU → Fin NW)
    (select : ∀ t : Space NW, ∀ x : Space q, π (Fin.append t x) = Fin.append (t ∘ sigma) x)
    (equationGerms : ∀ i, ((PW.equation i).tree.array true).coeff 0 =
      ComplexOrdinaryGerm.pullback π (π.analyticAt _) base (((PU.equation i).tree.array true).coeff 0)) :
    π ∘ new.graph.ordinary.realInput =ᶠ[𝓝 bW] old.graph.ordinary.realInput ∘ (fun t => t ∘ sigma) :=
  old.graph.ordinary.commutes_of_retained_coefficients new.graph.ordinary π base sigma select equationGerms

#print axioms limitingGraph_commutes

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.PreparedRegularStep
