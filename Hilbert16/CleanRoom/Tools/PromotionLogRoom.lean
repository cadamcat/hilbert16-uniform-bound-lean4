import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratorRoom
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScaleLogJets
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StartRoomTransfer
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionLogScale
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.CleanRoom.WidthScale
/-! # A logarithmic calibration room on the actual augmented start

The strict monomial of a regular width is moderate in its own
width. Its charged derivative estimate on the fixed-free power
room, together with the bounded affine logarithm, gives the
required logarithmic jet loss before choosing record accuracy.
Source: `05-elimination.tex:120–131,156–173,383–401,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Real Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I : Endpoint source} {w : StageWidth I}

namespace Width.Regular

/-- A regular width's strict monomial is a moderate generator at
its actual selected anchors. -/
theorem moderate_self (calculus : Packages.FormulaPacketClosure source) (reg : w.Regular I) :
    Factors.moderate w.exponent (fun a => I.field.scale (I.anchors.point a))
      (w.current I ∘ I.anchors.point) := by
  let h : I.Earlier I := Or.inl rfl
  have powers := h.width_power_bounds (v := w) calculus reg (power := 1) one_pos 1
  have small := strict_monomial_decay I.field I.anchors w.strict
  refine ⟨2,?_⟩
  filter_upwards [powers,small.eventually (gt_mem_nhds one_pos)] with a ha hd
  have bound := ha.2
  rw [I.inputAt_self h] at bound
  simp only [Function.id_def,pow_one] at bound
  change (w.current I (I.anchors.point a)) ^ 2 ≤ monomialValue I.field w.exponent (I.anchors.point a) at bound
  have leOne : monomialValue I.field w.exponent (I.anchors.point a) ≤ 1 := by
    simpa only [RealPacketField.monomial,exponentCoordinates_ofCoordinates,monomialValue,Function.comp_apply] using hd.le
  have inv : 1 ≤ (monomialValue I.field w.exponent (I.anchors.point a))⁻¹ := by
    have pos : 0 < monomialValue I.field w.exponent (I.anchors.point a) := Real.exp_pos _
    simpa only [inv_one] using inv_anti₀ pos leOne
  exact ⟨bound,bound.trans (leOne.trans inv)⟩

end Width.Regular

namespace Width

/-- The actual logarithm of the prescribed width is an affine
ordinary term plus its strict scale combination. -/
theorem log_current_affine (h : w.logRemainder I) :
    ∃ (c : ℝ) (v : Space I.n), Real.log ∘ w.current I = fun x =>
      -(c+∑ j, v j * x (Fin.castAdd I.k j)) + -(∑ j, w.exponent j * I.field.scale x j) := by
  rcases h with one | ⟨c,v,form⟩
  · refine ⟨0,0,funext fun x => ?_⟩
    rw [Function.comp_apply,Width.current_product,one]
    simp [StageHistory.value,PacketFormula.value,PacketFormula.eval,RealPacketField.monomial,
      exponentCoordinates_ofCoordinates,monomialValue]
  · refine ⟨c,v,funext fun x => ?_⟩
    rw [Function.comp_apply,Width.current_product,form]
    simp only [StageHistory.value,PacketFormula.value,FloorPlan.logUnit_value,RealPacketField.monomial,
      exponentCoordinates_ofCoordinates,monomialValue,← Real.exp_add,Real.log_exp]

end Width

namespace Segment

variable (C : Segment X I I)

set_option maxHeartbeats 3200000 in
/-- The logarithmic derivative on the actual starting power room
has a fixed logarithmic loss. Only the original free positions
are frozen; in particular added free records may vary. -/
theorem start_log_width_room (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular I) (form : w.logRemainder I) (power : 1 ≤ pw)
    (room : C.HitRoom I C.earlier (w.current I ∘ I.anchors.point) pw) :
    let ρ := w.current I ∘ I.anchors.point
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ a in atTop, C.boxAt I (C.atStart (I.anchors.point a)) (c * C.hitScale ρ a ^ pw) ⊆ I.field.core.realDomain) ∧
      LogJetBound (fun a => C.boxAt I (C.atStart (I.anchors.point a)) (c * C.hitScale ρ a ^ pw))
        (C.hitScale ρ) 1 (Real.log ∘ w.current I) := by
  let ρ := w.current I ∘ I.anchors.point
  have start : C.atStart = id := I.inputAt_self C.earlier
  have scale : C.hitScale ρ = ρ := by rw [Segment.hitScale,Endpoint.indexAt_refl C.earlier,Function.comp_id]
  have lim : Tendsto (C.hitScale ρ) atTop (𝓝 0) := by rw [scale]; exact reg.vanishes.2
  have pos : ∀ᶠ a in atTop, 0 < C.hitScale ρ a := by rw [scale]; exact reg.vanishes.1
  have moderate : Factors.moderate w.exponent (fun a => I.field.core.realScaleFunction (C.hitAt I C.earlier a)) (C.hitScale ρ) := by
    rw [scale]
    have eq : (fun a => I.field.core.realScaleFunction (C.hitAt I C.earlier a)) = fun a => I.field.scale (I.anchors.point a) := by
      funext a
      change I.field.core.realScaleFunction (C.atStart (I.anchors.point a)) = I.field.scale (I.anchors.point a)
      rw [start,id_eq]
      have inside : I.anchors.point a ∈ I.field.core.realDomain := I.anchors.admissible a
      exact (RealPacketField.scale_eq_real I.field _ inside).symm
    rw [eq]
    exact reg.moderate_self calculus
  obtain ⟨c,K,hc,hK,N,bound⟩ := C.chargedRoom calculus.2.2.2 lim pos power room moderate 1
  let S := fun a => C.boxAt I (C.atStart (I.anchors.point a)) (c * C.hitScale ρ a ^ pw)
  let f := fun x => -(∑ j, w.exponent j * I.field.scale x j)
  have dom : ∀ᶠ a in atTop, S a ⊆ I.field.core.realDomain := bound.mono fun _ h _ hx => (h _ hx).1
  have logJet : LogJetBound S (C.hitScale ρ) 1 f := by
    refine ⟨K,hK.le,N,?_⟩
    filter_upwards [bound] with a ha x hx j lo hi
    exact (ha x hx).2.2 j lo (by omega)
  obtain ⟨d,v,eq⟩ := Width.log_current_affine form
  let ℓ : Space (I.n+I.k) →L[ℝ] ℝ := ∑ j : Fin I.n, (-v j) • ContinuousLinearMap.proj (Fin.castAdd I.k j)
  let g := fun x => -d + ℓ x
  have affine : (fun x : Space (I.n+I.k) => -(d+∑ j, v j * x (Fin.castAdd I.k j))) = g := by
    funext x
    simp only [g,ℓ,ContinuousLinearMap.sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,neg_mul,Finset.sum_neg_distrib,neg_add]
  have affineJet : LogJetBound S (C.hitScale ρ) 1 g := by
    refine ⟨‖ℓ‖,norm_nonneg _,0,Eventually.of_forall fun _ x _ j lo hi => ?_⟩
    obtain rfl : j = 1 := by omega
    rw [norm_iteratedFDeriv_one,pow_zero,mul_one]
    change ‖fderiv ℝ (fun x => -d + ℓ x) x‖ ≤ ‖ℓ‖
    rw [fderiv_const_add,ContinuousLinearMap.fderiv]
  have smooth : ∀ᶠ a in atTop, ∀ x ∈ S a, ContDiffAt ℝ 1 g x ∧ ContDiffAt ℝ 1 f x := by
    filter_upwards [dom] with a ha x hx
    refine ⟨(contDiffAt_const.add ℓ.contDiff.contDiffAt),?_⟩
    have scaleSmooth (j : Fin I.m) : ContDiffAt ℝ 1 (fun y => I.field.scale y j) x := by
      apply (((LogJetBound.scale_smooth I.field.core j).contDiffAt
        (I.field.core.realDomain_open.mem_nhds (ha hx))).of_le (by simp)).congr_of_eventuallyEq
      filter_upwards [I.field.core.realDomain_open.mem_nhds (ha hx)] with y hy
      exact congrFun (RealPacketField.scale_eq_real I.field y hy) j
    exact (ContDiffAt.sum (s := Finset.univ) fun j _ => contDiffAt_const.mul (scaleSmooth j)).neg
  refine ⟨c,hc,dom,?_⟩
  have full : Real.log ∘ w.current I = fun x => g x + f x := by
    rw [eq]
    funext x
    exact congrArg (· + f x) (congrFun affine x)
  rw [full]
  exact affineJet.add logJet smooth

#print axioms Width.Regular.moderate_self
#print axioms Width.log_current_affine
#print axioms Segment.start_log_width_room

end Segment
end Hilbert16.CleanRoom
