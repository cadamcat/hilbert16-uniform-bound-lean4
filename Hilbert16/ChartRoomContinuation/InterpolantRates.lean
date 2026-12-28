import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.ReferenceBackground
import Hilbert16.ChartRoomContinuation.ReferenceRates
/-! # Chart rates after ordinary interpolation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Filter Set Hilbert16.Blueprint
open scoped Topology

private theorem ordinary_hasDerivAt_realAxis
    {n N : ℕ} {b : Space n} (T : OrdinaryTest n b N) {u : ℝ}
    (hu : (u : ℂ) ∈ T.domain) :
    HasDerivAt (fun v : ℝ => T.value (v : ℂ))
      (fun j => realJet 1 (fun v => (T.real_reference v j : ℂ)) u) u := by
  have realAxis : DifferentiableAt ℝ (fun v : ℝ => T.value (v : ℂ)) u :=
    (((T.holomorphic (u : ℂ) hu).differentiableAt).restrictScalars ℝ).comp
      u Complex.ofRealCLM.differentiableAt
  have domain : ∀ᶠ v : ℝ in 𝓝 u, (v : ℂ) ∈ T.domain :=
    Complex.ofRealCLM.continuous.continuousAt.eventually_mem (T.domain_open.mem_nhds hu)
  apply hasDerivAt_pi.mpr
  intro j
  have same : (fun v : ℝ => T.value (v : ℂ) j) =ᶠ[𝓝 u]
      (fun v : ℝ => (T.real_reference v j : ℂ)) := by
    filter_upwards [domain] with v hv
    exact congrFun (T.real_agreement v hv) j
  have component := ((hasDerivAt_pi.mp realAxis.hasDerivAt) j).differentiableAt.hasDerivAt
  rw [same.deriv_eq] at component
  simpa only [realJet, Function.iterate_one] using component

/-- Keeping the ordinary value and first real jet also keeps the real
reference logarithms and rates at the interpolation coordinate. The new
path uses the chart background along the interpolant and retains the free
logarithms. Source: `02-flags.tex:338–364,735–773`,
`04-calculus.tex:695–705,795–812`. -/
theorem chartInterpolant_referenceLogs_rates_eq_at_sample
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (i : ι) (rooms : ChartTestRooms E (A.test i))
    (first : Fin m) (first_zero : first.val = 0)
    {u : ℝ} (past : (A.test i).workingAnchor - R.backstep < u)
    {N : ℕ} (O : OrdinaryTest n b N) (realDomain : (u : ℂ) ∈ O.domain)
    (chartDomain : (A.test i).ordinary.value (u : ℂ) ∈ E.domain)
    (value : (A.test i).ordinary.value (u : ℂ) = O.value (u : ℂ))
    (firstJet : ∀ j, realJet 1 (fun v => ((A.test i).ordinary.real_reference v j : ℂ)) u =
      realJet 1 (fun v => (O.real_reference v j : ℂ)) u)
    (P : FreePath F) (pathPast : P.start < u)
    (freeLog : (A.test i).path.freeLog = P.freeLog)
    (reference : (fun v => P.referenceBackground v) =ᶠ[𝓝 u]
      (fun v j => (E.background (O.value (v : ℂ)) j).re)) :
    ∀ j, (A.test i).path.referenceLog j u = P.referenceLog j u ∧
      (A.test i).path.rate j u = P.rate j u := by
  let T := A.test i
  have room := T.root_ray_of_cut_lt first first_zero true past
  have oldDomain := (T.full_ordinary_range true first (u : ℂ) room
    (by simpa only [Complex.ofReal_re] using past.le)).1
  have pathStart : T.path.start < u := T.path_backstep.trans_lt past
  have oldReference := referenceBackground_eventually_eq_chart E A i rooms first first_zero past
  refine referenceLogs_rates_eq_at_sample T.path P pathStart pathPast freeLog ?_ ?_
  · calc
      T.path.referenceBackground u = (fun j => (E.background (T.ordinary.value (u : ℂ)) j).re) :=
        oldReference.eq_of_nhds
      _ = (fun j => (E.background (O.value (u : ℂ)) j).re) :=
        congrArg (fun x j => (E.background x j).re) value
      _ = P.referenceBackground u := reference.eq_of_nhds.symm
  · intro l
    let background := fun x => (E.background x l).re
    have dBackground : DifferentiableAt ℝ background (T.ordinary.value (u : ℂ)) :=
      Complex.reCLM.differentiableAt.comp _
        (((E.background_analytic l _ chartDomain).differentiableAt).restrictScalars ℝ)
    have oldOrd := ordinary_hasDerivAt_realAxis T.ordinary oldDomain
    have newOrd := ordinary_hasDerivAt_realAxis O realDomain
    have velocityEq :
        (fun j => realJet 1 (fun v => (T.ordinary.real_reference v j : ℂ)) u) =
          (fun j => realJet 1 (fun v => (O.real_reference v j : ℂ)) u) :=
      funext firstJet
    have oldChain := dBackground.hasFDerivAt.comp_hasDerivAt u oldOrd
    have newChain := dBackground.hasFDerivAt.comp_hasDerivAt_of_eq u newOrd value
    have oldBG : (fun v => T.path.referenceBackground v l) =ᶠ[𝓝 u]
        (background ∘ fun v : ℝ => T.ordinary.value (v : ℂ)) := by
      filter_upwards [oldReference] with v hv
      exact congrFun hv l
    have newBG : (fun v => P.referenceBackground v l) =ᶠ[𝓝 u]
        (background ∘ fun v : ℝ => O.value (v : ℂ)) := by
      filter_upwards [reference] with v hv
      exact congrFun hv l
    rw [oldBG.deriv_eq, newBG.deriv_eq, oldChain.deriv, newChain.deriv, velocityEq]

#print axioms chartInterpolant_referenceLogs_rates_eq_at_sample

end Hilbert16.OneRateLayers
