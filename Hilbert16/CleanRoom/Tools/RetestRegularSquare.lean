import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Tools.RestrictionFreeSolve
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained regular square at the ordinary limiting hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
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
/-- The extra ordinary variables are passive at the limiting equation,
so the regular square uses the same unknown block and Jacobian. -/
theorem Retention.regular_of_retained {HU : StageHistory source YU BU}
    {HW : StageHistory source YW BW} (p : Retention HU.endpoint HW.endpoint)
    {s : ℕ → ℕ} (same : p.SameStage s) (idx : Fin q → Fin (dU+1))
    (reg : Stage.Regular YU idx)
    (sigma : Fin NU → Fin NW)
    (select : ∀ t : Space NW, ∀ x : Space q,
      coordinateSelector (𝕜 := ℝ) p.ordinary (Fin.append t x) = Fin.append (t ∘ sigma) x) :
    Stage.Regular YW (p.slot ∘ idx) := by
  obtain ⟨L,analytic,coeff,zero,jac⟩ := reg
  let pi := coordinateSelector (𝕜 := ℝ) p.ordinary
  have atBase : pi (Fin.append bW u) = Fin.append bU u := funext p.base
  let L' := L ∘ pi
  have an : AnalyticAt ℝ L' (Fin.append bW u) :=
    (show AnalyticAt ℝ L (pi (Fin.append bW u)) from atBase.symm ▸ analytic).comp (pi.analyticAt _)
  have prefixEq : bW ∘ sigma = bU := by
    have read := (select bW u).symm.trans atBase
    funext j
    simpa only [Fin.append_left] using congrFun read (Fin.castAdd q j)
  refine ⟨L',an,?_,by change L (pi (Fin.append bW u)) = 0; rw [atBase,zero],?_⟩
  · intro j sign
    have pair := (same.2.2.2.2 (idx j)).1 sign 0
    have extZero : extendScaleCoefficient p.node 0 = 0 := by
      funext i
      by_cases h : i ∈ range p.node
      · obtain ⟨l,rfl⟩ := h
        simp [extendScaleCoefficient_old]
      · rw [extendScaleCoefficient_new _ _ _ h]
        rfl
    rw [extZero,exponentOfCoordinates_zero,exponentOfCoordinates_zero] at pair
    apply Subtype.ext
    change Subtype.val (((YW (p.slot (idx j))).core.tree.array sign).coeff 0) =
      ((Quotient.out (Subtype.val (((YU (idx j)).core.tree.array sign).coeff 0)) ∘ pi : Space (NW+q) → ℂ) : Germ (𝓝 (Fin.append bW u)) ℂ) at pair
    rw [show Subtype.val (((YU (idx j)).core.tree.array sign).coeff 0) = _ from (congrArg Subtype.val (coeff j sign)).symm] at pair
    refine Eq.trans ?_ pair.symm
    change ((fun y : Space (NW+q) => (L' y j : ℂ)) : Germ (𝓝 (Fin.append bW u)) ℂ) = _
    let germ : Germ (𝓝 (Fin.append bU u)) ℂ := fun y => (L y j : ℂ)
    have germEq := Germ.coe_eq.mp (Quotient.out_eq germ)
    have tend : Tendsto pi (𝓝 (Fin.append bW u)) (𝓝 (Fin.append bU u)) :=
      by have h := pi.continuous.continuousAt (x := Fin.append bW u) |>.tendsto; rwa [atBase] at h
    apply Germ.coe_eq.mpr
    filter_upwards [tend.eventually germEq] with t ht
    exact ht.symm
  · have eq : (fun x : Space q => L' (Fin.append bW x)) = fun x => L (Fin.append bU x) := by
      funext x
      change L (pi (Fin.append bW x)) = _
      rw [select,prefixEq]
    rwa [eq]

#print axioms Retention.regular_of_retained

end Hilbert16.CleanRoom
