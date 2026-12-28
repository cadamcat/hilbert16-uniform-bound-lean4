import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionAxisAffine
import Hilbert16.CleanRoom.Tools.PromotionRegularBack
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.FlagSequences.LinearReduction
/-! # The back reading of the regular physical chart

The original physical input first recovers the normalized affine
coordinates, then the regular derivative coordinate. The selected
physical chart has unchanged fields and input map. The derivative
of its ordinary back reading has a fixed bound on the actual
physical sequence. Source: `05-elimination.tex:184–201,710–748,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y W : Endpoint source} {i : Fin (X.d+1)} {r l a : ℕ} {z : Fin Y.n}

set_option maxHeartbeats 3200000 in
/-- The selected physical regular chart has a uniform smooth back
reading at its actual original physical hits. -/
theorem physical_back_reading (axisH : axis X i r Y z)
    (b : Space a) (guess : Space 1) (dimY : Y.n = a+1) (dimW : W.n = a+1) (start : Y.Earlier W)
    {B : PacketRegimeWitness W.field.core} (H : StageHistory source W.slots B)
    (physical : W.Earlier H.endpoint) (physicalInput : W.inputAt H.endpoint physical = id)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) :
    ∃ back : Space (X.n+X.k) → Space W.n,
      (∀ x ∈ H.endpoint.field.core.realDomain,
        back (X.inputAt H.endpoint ((axisH.1.trans start).trans physical) x) = H.endpoint.field.ordinaryInput x) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
        let x := X.inputAt H.endpoint ((axisH.1.trans start).trans physical) (B.point a)
        DifferentiableAt ℝ back x ∧ ‖fderiv ℝ back x‖ ≤ K := by
  obtain ⟨aff,D,inv,affDeriv⟩ := axis_affine_back axisH
  let e := spaceCongr dimW.symm
  let back := e ∘ regularBack Y dimY z r ∘ aff
  let later := start.trans physical
  let original := (axisH.1.trans start).trans physical
  have pull (x : Space (W.n+W.k)) : Y.inputAt H.endpoint later x = Y.inputAt W start x :=
    (congrFun (Endpoint.inputAt_trans start physical) x).trans
      (congrArg (Y.inputAt W start) (congrFun physicalInput x))
  have read (x : Space (W.n+W.k)) : aff (X.inputAt H.endpoint original x) = Y.inputAt W start x := by
    calc
      _ = aff (X.inputAt Y axisH.1 (Y.inputAt H.endpoint later x)) :=
        congrArg aff (congrFun (Endpoint.inputAt_trans axisH.1 later) x)
      _ = Y.inputAt H.endpoint later x := inv _
      _ = _ := pull x
  refine ⟨back,?_,?_⟩
  · intro x hx
    change e (regularBack Y dimY z r (aff (X.inputAt H.endpoint original x))) = H.endpoint.field.ordinaryInput x
    refine (congrArg (fun y => e (regularBack Y dimY z r y)) (read x)).trans ?_
    refine (congrArg e (regularBack_input b guess dimY axisH.2.2.2.1 dimW start steps x hx)).trans ?_
    funext j
    rw [spaceCongr_apply,Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]
    rfl
  obtain ⟨K,hK,bound⟩ := regularBack_bound Y dimY z r
  let input := Y.inputAt H.endpoint later ∘ B.point
  have track := later.tracks_anchors
  have dom : ∀ᶠ a in atTop, input a ∈ Y.field.core.realDomain :=
    Eventually.of_forall fun a => later.inside _ (H.endpoint.anchors.admissible a)
  have all := bound track dom
  refine ⟨‖e.toContinuousLinearMap‖*K*‖D‖+1,by positivity,?_⟩
  filter_upwards [all] with a ha
  let x := X.inputAt H.endpoint original (B.point a)
  have point : aff x = input a := by
    exact (read (B.point a)).trans (pull (B.point a)).symm
  have d₁ := affDeriv x
  have d₂ : HasFDerivAt (regularBack Y dimY z r) (fderiv ℝ (regularBack Y dimY z r) (input a)) (aff x) := by
    rw [point]
    exact ha.1.hasFDerivAt
  have d₃ := e.toContinuousLinearMap.hasFDerivAt.comp x (d₂.comp x d₁)
  change HasFDerivAt back _ x at d₃
  refine ⟨d₃.differentiableAt,?_⟩
  change ‖fderiv ℝ back x‖ ≤ _
  rw [d₃.fderiv]
  calc
    _ ≤ ‖e.toContinuousLinearMap‖ *
      ‖(fderiv ℝ (regularBack Y dimY z r) (input a)) ∘L D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.toContinuousLinearMap‖*(‖fderiv ℝ (regularBack Y dimY z r) (input a)‖*‖D‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖e.toContinuousLinearMap‖*(K*‖D‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)) (norm_nonneg _)
    _ ≤ ‖e.toContinuousLinearMap‖*K*‖D‖+1 := by rw [← mul_assoc]; exact le_add_of_nonneg_right zero_le_one

#print axioms physical_back_reading

end Hilbert16.CleanRoom.InductionCases
