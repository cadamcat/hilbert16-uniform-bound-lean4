import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffinePosition
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionPhysicalBack
import Hilbert16.CleanRoom.Tools.PromotionRegularBack
import Hilbert16.CleanRoom.Tools.ReplayedRegularBlock
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.UnchangedSteps
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.FlagSequences.LinearReduction
/-! # The back reading of a stored regular chart

The back reading of the regular physical chart uses of the normalization
only that it stores one scalar and then moves affinely from the origin:
the input of such a pair is the indicated affine map, and its inverse has
a fixed linear derivative. Every chart whose center block is the regular
block after such a pair, in particular the replay of the regular physical
chart, therefore has the same back reading, exact on its whole real domain
and differentiable at every image point.
Source: `05-elimination.tex:184–201,710–748,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y W : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The input of a store followed by an affine move from the origin is
exactly the indicated affine map. -/
theorem stored_affine_input (prior : X.Earlier Y) (f : X.Expression) (c : Space X.n)
    (L : Space X.n ≃L[ℝ] Space X.n)
    (steps : Y.instructions = X.instructions ++ [.absorb f,.affine X.b c L]) :
    HEq (X.inputAt Y prior) (affinePacketInput X.k X.b c L) := by
  let j := X.path.length
  have pos₀ : Y.atStep j = X := prior.atStep_length
  have len : Y.path.length = j+2 := by
    simpa only [j,Endpoint.instructions,List.length_map,List.length_append,List.length_cons,List.length_nil]
      using congrArg List.length steps
  have pos₂ : Y.atStep (j+2) = Y := by rw [← len,Y.atStep_length]
  have first : Y.instructions[j]? = some (.absorb f) := by
    rw [steps,List.getElem?_append_right (by simp [j,Endpoint.instructions])]
    rw [show j-X.instructions.length = 0 by simp [j,Endpoint.instructions]]
    rfl
  have second : Y.instructions[j+1]? = some (.affine X.b c L) := by
    rw [steps,List.getElem?_append_right (by simp [j,Endpoint.instructions])]
    rw [show j+1-X.instructions.length = 1 by simp [j,Endpoint.instructions]]
    rfl
  have store := Y.each_store j _ first
  rw [pos₀] at store
  obtain ⟨adm,ok,pos,can,after⟩ := store _ rfl
  let H := X.history.absorb f adm ok pos can
  have atH : H.endpoint = Y.atStep (j+1) := after
  have move := Y.each_affine (j+1) _ second
  rw [← atH,show j+1+1 = j+2 by omega,pos₂] at move
  obtain ⟨c',L',ok',points,instr,atY⟩ := move X.n X.b c L rfl
  obtain ⟨_,_,hc,hL⟩ := Instruction.affine.inj instr
  have cEq : c = c' := eq_of_heq hc
  have lEq : L = L' := eq_of_heq hL
  subst c
  subst L
  subst Y
  let h₁ : X.Earlier H.endpoint := (X.history.storeSegment f adm ok pos can).earlier
  let M := Move.affine H.endpoint.b c' L'
  let h₂ := H.move_earlier M ok' points
  change HEq (X.inputAt (H.move M ok' points).endpoint (h₁.trans h₂)) (affinePacketInput X.k X.b c' L')
  apply heq_of_eq
  have firstMap : X.inputAt H.endpoint h₁ = id := X.history.absorb_inputAt f adm ok pos can h₁
  have nextMap : H.endpoint.inputAt (H.move M ok' points).endpoint h₂ = affinePacketInput X.k X.b c' L' :=
    H.move_inputAt M ok' points h₂
  calc
    _ = X.inputAt H.endpoint h₁ ∘ H.endpoint.inputAt (H.move M ok' points).endpoint h₂ :=
      Endpoint.inputAt_trans h₁ h₂
    _ = id ∘ affinePacketInput X.k X.b c' L' := congrArg₂ (· ∘ ·) firstMap nextMap
    _ = _ := rfl

private theorem stored_read_cast {N M K : ℕ} (h : N = M)
    {f : Space N → Space K} {g : Space M → Space K}
    (eq : HEq f g) (x : Space N) : f x = g (spaceCongr h x) := by
  subst M
  obtain rfl := eq_of_heq eq
  rfl

/-- The affine inverse of a store followed by an affine move has a fixed
linear derivative throughout the entire ordinary and free space. -/
theorem stored_affine_back (prior : X.Earlier Y) (dim : Y.n = X.n) (f : X.Expression) (c : Space X.n)
    (L : Space X.n ≃L[ℝ] Space X.n)
    (steps : Y.instructions = X.instructions ++ [.absorb f,.affine X.b c L]) :
    ∃ (back : Space (X.n+X.k) → Space (Y.n+Y.k))
      (D : Space (X.n+X.k) →L[ℝ] Space (Y.n+Y.k)),
      Function.LeftInverse back (X.inputAt Y prior) ∧ ∀ x, HasFDerivAt back D x := by
  obtain ⟨free,_⟩ := Endpoint.inputAt_free prior
  let eq : Y.n+Y.k = X.n+X.k := congrArg₂ (· + ·) dim free.symm
  let e := spaceCongr eq
  let linear := ordinaryBlockLinear X.k L.symm.toContinuousLinearMap
  let back := e.symm ∘ affinePacketInput X.k c X.b L.symm
  let D := e.symm.toContinuousLinearMap.comp linear
  refine ⟨back,D,?_,?_⟩
  · intro x
    change e.symm (affinePacketInput X.k c X.b L.symm (X.inputAt Y prior x)) = x
    rw [stored_read_cast eq (stored_affine_input prior f c L steps) x]
    have inv : affinePacketInput X.k c X.b L.symm (affinePacketInput X.k X.b c L (e x)) = e x := by
      simpa only [ContinuousLinearEquiv.symm_symm] using
        affinePacketInput_inverse (k := X.k) c X.b L.symm (e x)
    exact (congrArg e.symm inv).trans (e.symm_apply_apply x)
  · intro x
    have affine : HasFDerivAt (affinePacketInput X.k c X.b L.symm) linear x := by
      change HasFDerivAt (fun y => Fin.append (c-L.symm X.b) 0 + linear y) linear x
      exact linear.hasFDerivAt.const_add _
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x affine

/-- The back reading of the regular chart is differentiable at every point
of the real domain of the normalized chart. -/
theorem regularBack_differentiableAt {a : ℕ} (Y : Endpoint source) (dim : Y.n = a+1) (z : Fin Y.n)
    (r : ℕ) {y : Space (Y.n+Y.k)} (hy : y ∈ Y.field.core.realDomain) :
    DifferentiableAt ℝ (regularBack Y dim z r) y := by
  have dom : y ∈ (Y.slots (Fin.last Y.d)).core.realDomain := by rw [Y.history.slot_domain]; exact hy
  have analytic := analyticAt_ambientJet ((Y.slots (Fin.last Y.d)).analytic _ dom)
    (List.replicate (r-1) (Fin.castAdd Y.k z))
  apply differentiableAt_pi.mpr
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [regularBack,Fin.snoc_last] using analytic.differentiableAt
  · simpa only [regularBack,Fin.snoc_castSucc] using
      (differentiableAt_apply (𝕜 := ℝ) (Fin.castAdd Y.k (Fin.cast dim.symm j.castSucc)) y)

set_option maxHeartbeats 3200000 in
/-- A regular chart after a store and an affine move from the origin has a
back reading of its ordinary inputs from the original inputs: exact on the
whole real domain of a later chart with the same input, differentiable at
every image point, and with a fixed derivative bound at the anchors. -/
theorem stored_back_reading (prior : X.Earlier Y) (dimYX : Y.n = X.n) (f : X.Expression) (c : Space X.n)
    (L : Space X.n ≃L[ℝ] Space X.n)
    (axisSteps : Y.instructions = X.instructions ++ [.absorb f,.affine X.b c L])
    {r l a : ℕ} {z : Fin Y.n} (lastz : z.val+1 = Y.n)
    (b : Space a) (guess : Space 1) (dimY : Y.n = a+1) (dimW : W.n = a+1) (start : Y.Earlier W)
    {B : PacketRegimeWitness W.field.core} (H : StageHistory source W.slots B)
    (physical : W.Earlier H.endpoint) (physicalInput : W.inputAt H.endpoint physical = id)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) :
    ∃ back : Space (X.n+X.k) → Space W.n,
      (∀ x ∈ H.endpoint.field.core.realDomain,
        back (X.inputAt H.endpoint ((prior.trans start).trans physical) x) = H.endpoint.field.ordinaryInput x) ∧
      (∀ x ∈ H.endpoint.field.core.realDomain,
        DifferentiableAt ℝ back (X.inputAt H.endpoint ((prior.trans start).trans physical) x)) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
        let x := X.inputAt H.endpoint ((prior.trans start).trans physical) (B.point a)
        DifferentiableAt ℝ back x ∧ ‖fderiv ℝ back x‖ ≤ K := by
  obtain ⟨aff,D,inv,affDeriv⟩ := stored_affine_back prior dimYX f c L axisSteps
  let e := spaceCongr dimW.symm
  let back := e ∘ regularBack Y dimY z r ∘ aff
  let later := start.trans physical
  let original := (prior.trans start).trans physical
  have pull (x : Space (W.n+W.k)) : Y.inputAt H.endpoint later x = Y.inputAt W start x :=
    (congrFun (Endpoint.inputAt_trans start physical) x).trans
      (congrArg (Y.inputAt W start) (congrFun physicalInput x))
  have read (x : Space (W.n+W.k)) : aff (X.inputAt H.endpoint original x) = Y.inputAt W start x := by
    calc
      _ = aff (X.inputAt Y prior (Y.inputAt H.endpoint later x)) :=
        congrArg aff (congrFun (Endpoint.inputAt_trans prior later) x)
      _ = Y.inputAt H.endpoint later x := inv _
      _ = _ := pull x
  have smoothAt (x : Space (W.n+W.k)) (inside : Y.inputAt W start x ∈ Y.field.core.realDomain) :
      DifferentiableAt ℝ back (X.inputAt H.endpoint original x) := by
    have d₂ : HasFDerivAt (regularBack Y dimY z r) (fderiv ℝ (regularBack Y dimY z r) (Y.inputAt W start x))
        (aff (X.inputAt H.endpoint original x)) := by
      rw [read]
      exact (regularBack_differentiableAt Y dimY z r inside).hasFDerivAt
    exact (e.toContinuousLinearMap.hasFDerivAt.comp _ (d₂.comp _ (affDeriv _))).differentiableAt
  refine ⟨back,?_,?_,?_⟩
  · intro x hx
    change e (regularBack Y dimY z r (aff (X.inputAt H.endpoint original x))) = H.endpoint.field.ordinaryInput x
    refine (congrArg (fun y => e (regularBack Y dimY z r y)) (read x)).trans ?_
    refine (congrArg e (regularBack_input b guess dimY lastz dimW start steps x hx)).trans ?_
    funext j
    rw [spaceCongr_apply,Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]
    rfl
  · intro x hx
    have inW : x ∈ W.field.core.realDomain := by
      have h := physical.inside _ hx
      rw [physicalInput] at h
      exact h
    exact smoothAt x (start.inside _ inW)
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
    _ ≤ ‖e.toContinuousLinearMap‖*K*‖D‖+1 := by
      rw [← mul_assoc]; exact le_add_of_nonneg_right zero_le_one


set_option maxHeartbeats 4000000 in
/-- The back reading of all inputs of a later chart with the same inputs as
a regular chart after a store and an affine move from the origin: exact on
its whole real domain, differentiable at every image point, and with a
fixed derivative bound at the images of its anchors. -/
theorem stored_full_back (prior : X.Earlier Y) (dimYX : Y.n = X.n) (f : X.Expression) (c : Space X.n)
    (L : Space X.n ≃L[ℝ] Space X.n)
    (axisSteps : Y.instructions = X.instructions ++ [.absorb f,.affine X.b c L])
    {r l a : ℕ} {z : Fin Y.n} (lastz : z.val+1 = Y.n)
    (b : Space a) (guess : Space 1) (dimY : Y.n = a+1) (dimW : W.n = a+1) (start : Y.Earlier W)
    {K : Endpoint source} (same : W.SameInputs K)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k))) :
    ∃ (h : X.Earlier K) (back : Space (X.n+X.k) → Space (K.n+K.k)),
      (∀ x ∈ K.field.core.realDomain, back (X.inputAt K h x) = x) ∧
      (∀ x ∈ K.field.core.realDomain, DifferentiableAt ℝ back (X.inputAt K h x)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop,
        DifferentiableAt ℝ back (X.inputAt K h (K.anchors.point q)) ∧
          ‖fderiv ℝ back (X.inputAt K h (K.anchors.point q))‖ ≤ C := by
  obtain ⟨physical,dimK,sameRead⟩ := same
  obtain ⟨aff,D,inv,affDeriv⟩ := stored_affine_back prior dimYX f c L axisSteps
  let h : X.Earlier K := (prior.trans start).trans physical
  obtain ⟨hkX,freeRead⟩ := Endpoint.inputAt_free h
  obtain ⟨hkW,_⟩ := Endpoint.inputAt_free physical
  have dimKn : K.n = a+1 := by omega
  let ord : Space (X.n+X.k) → Space (a+1) := regularBack Y dimY z r ∘ aff
  let E₁ : Space (a+1) →L[ℝ] Space (K.n+K.k) := ContinuousLinearMap.pi fun j =>
    if hj : j.val < K.n then ContinuousLinearMap.proj (⟨j.val,by omega⟩ : Fin (a+1)) else 0
  let E₂ : Space (X.n+X.k) →L[ℝ] Space (K.n+K.k) := ContinuousLinearMap.pi fun j =>
    if hj : j.val < K.n then 0 else
      ContinuousLinearMap.proj (Fin.natAdd X.n (⟨j.val-K.n,by have := j.isLt; omega⟩ : Fin X.k))
  let back : Space (X.n+X.k) → Space (K.n+K.k) := fun y => E₁ (ord y) + E₂ y
  have read (x : Space (K.n+K.k)) :
      aff (X.inputAt K h x) = Y.inputAt W start (W.inputAt K physical x) := by
    have split : X.inputAt K h x = X.inputAt Y prior (Y.inputAt W start (W.inputAt K physical x)) := by
      change X.inputAt K ((prior.trans start).trans physical) x = _
      rw [Endpoint.inputAt_trans (prior.trans start) physical,Endpoint.inputAt_trans prior start]
      rfl
    rw [split]
    exact inv _
  have inW (x : Space (K.n+K.k)) (hx : x ∈ K.field.core.realDomain) :
      W.inputAt K physical x ∈ W.field.core.realDomain := physical.inside _ hx
  have ordDiff (x : Space (K.n+K.k)) (hx : x ∈ K.field.core.realDomain) :
      HasFDerivAt ord ((fderiv ℝ (regularBack Y dimY z r) (Y.inputAt W start (W.inputAt K physical x))).comp D)
        (X.inputAt K h x) := by
    have d₂ : HasFDerivAt (regularBack Y dimY z r)
        (fderiv ℝ (regularBack Y dimY z r) (Y.inputAt W start (W.inputAt K physical x)))
        (aff (X.inputAt K h x)) := by
      rw [read]
      exact (regularBack_differentiableAt Y dimY z r (start.inside _ (inW x hx))).hasFDerivAt
    exact d₂.comp _ (affDeriv _)
  have backDiff (x : Space (K.n+K.k)) (hx : x ∈ K.field.core.realDomain) :
      HasFDerivAt back (E₁.comp ((fderiv ℝ (regularBack Y dimY z r)
        (Y.inputAt W start (W.inputAt K physical x))).comp D) + E₂) (X.inputAt K h x) :=
    (E₁.hasFDerivAt.comp _ (ordDiff x hx)).add E₂.hasFDerivAt
  refine ⟨h,back,?_,fun x hx => (backDiff x hx).differentiableAt,?_⟩
  · intro x hx
    funext j
    change E₁ (ord (X.inputAt K h x)) j + E₂ (X.inputAt K h x) j = x j
    by_cases hj : j.val < K.n
    · have e₁ : E₁ (ord (X.inputAt K h x)) j = ord (X.inputAt K h x) ⟨j.val,by omega⟩ := by
        simp [E₁,hj]
      have e₂ : E₂ (X.inputAt K h x) j = 0 := by simp [E₂,hj]
      rw [e₁,e₂,add_zero]
      change regularBack Y dimY z r (aff (X.inputAt K h x)) ⟨j.val,by omega⟩ = x j
      rw [read,regularBack_input b guess dimY lastz dimW start steps _ (inW x hx)]
      change W.inputAt K physical x (Fin.castAdd W.k (Fin.cast dimW.symm ⟨j.val,by omega⟩)) = x j
      rw [sameRead]
      congr 1
    · have e₁ : E₁ (ord (X.inputAt K h x)) j = 0 := by simp [E₁,hj]
      have e₂ : E₂ (X.inputAt K h x) j =
          X.inputAt K h x (Fin.natAdd X.n ⟨j.val-K.n,by have := j.isLt; omega⟩) := by
        simp [E₂,hj]
      rw [e₁,e₂,zero_add]
      have jk : j.val - K.n < K.k := by have := j.isLt; omega
      have fr := freeRead x ⟨j.val-K.n,jk⟩
      have i₁ : Fin.natAdd X.n (Fin.cast hkX.symm ⟨j.val-K.n,jk⟩) =
          Fin.natAdd X.n ⟨j.val-K.n,by have := j.isLt; omega⟩ := Fin.ext rfl
      have i₂ : Fin.natAdd K.n (⟨j.val-K.n,jk⟩ : Fin K.k) = j := Fin.ext (by simp; omega)
      rw [i₁,i₂] at fr
      exact fr
  · obtain ⟨Kb,hKb,bound⟩ := regularBack_bound Y dimY z r
    let later := start.trans physical
    let input := Y.inputAt K later ∘ K.anchors.point
    have track := later.tracks_anchors
    have dom : ∀ᶠ q in atTop, input q ∈ Y.field.core.realDomain :=
      Eventually.of_forall fun q => later.inside _ (K.anchors.admissible q)
    have all := bound track dom
    refine ⟨‖E₁‖*(Kb*‖D‖)+‖E₂‖+1,by positivity,?_⟩
    filter_upwards [all] with q hq
    let x := K.anchors.point q
    have point : Y.inputAt W start (W.inputAt K physical x) = input q := by
      change _ = Y.inputAt K (start.trans physical) x
      rw [Endpoint.inputAt_trans start physical]
      rfl
    have der := backDiff x (K.anchors.admissible q)
    refine ⟨der.differentiableAt,?_⟩
    rw [der.fderiv,point]
    calc
      _ ≤ ‖E₁.comp ((fderiv ℝ (regularBack Y dimY z r) (input q)).comp D)‖ + ‖E₂‖ := norm_add_le _ _
      _ ≤ ‖E₁‖*(‖fderiv ℝ (regularBack Y dimY z r) (input q)‖*‖D‖) + ‖E₂‖ := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖E₁‖*(Kb*‖D‖) + ‖E₂‖ := by
        gcongr
        exact hq.2
      _ ≤ _ := le_add_of_nonneg_right zero_le_one

#print axioms stored_affine_input
#print axioms stored_affine_back
#print axioms regularBack_differentiableAt
#print axioms stored_back_reading
#print axioms stored_full_back

end Hilbert16.CleanRoom.InductionCases
