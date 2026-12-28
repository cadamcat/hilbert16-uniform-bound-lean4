import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.EndpointGerm
import Hilbert16.Challenge
/-!
# Transverse derivative of an endpoint mismatch

The flow of an endpoint germ depends on a proposed endpoint through its
initial point and its duration. Moving only the transverse coordinate of
the proposed right endpoint leaves the initial point fixed. The hitting
condition then keeps the duration fixed, because the hitting clock of the
proposed endpoint does not move and the vector field is transverse to that
clock. The flow hit is stationary, while the proposed transverse clock
moves at speed one, so the mismatch has transverse derivative one.
Source: 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {V : PolynomialVectorField}

/-- Coordinate of the proposed right endpoint transverse to the hitting clock. -/
def transverseRightIndex (horizontal : Bool) : Fin 4 :=
  if horizontal then 3 else 2

theorem leftEndpoint_add_transverseRight (horizontal : Bool) (x : Space 4) (s : ℝ) :
    leftEndpoint (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ)) =
      leftEndpoint x := by
  cases horizontal <;>
    ext <;>
      simp [leftEndpoint, transverseRightIndex, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_of_ne]

theorem physicalClock_smul (horizontal : Bool) (c : ℝ) (z : Plane) :
    physicalClock horizontal (c • z) = c * physicalClock horizontal z := by
  cases horizontal <;> simp [physicalClock]

theorem physicalClock_zero (horizontal : Bool) :
    physicalClock horizontal (0 : Plane) = 0 := by
  cases horizontal <;> simp [physicalClock]

theorem physicalClock_right_line_const (horizontal : Bool) (x : Space 4) (s : ℝ) :
    physicalClock horizontal
        (rightEndpoint (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ))) =
      physicalClock horizontal (rightEndpoint x) := by
  cases horizontal <;>
    simp [physicalClock, rightEndpoint, transverseRightIndex, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_of_ne]

theorem hasDerivAt_transverse_right_clock (horizontal : Bool) (x : Space 4) :
    HasDerivAt
      (fun s : ℝ => physicalClock (!horizontal)
        (rightEndpoint (x + s • Pi.single (transverseRightIndex horizontal) (1 : ℝ))))
      1 0 := by
  cases horizontal
  · have hfun : (fun s : ℝ => physicalClock (!false)
        (rightEndpoint (x + s • Pi.single (transverseRightIndex false) (1 : ℝ)))) =
        fun s => x 2 + s := by
      funext s
      simp [physicalClock, rightEndpoint, transverseRightIndex, Pi.add_apply,
        Pi.smul_apply, Pi.single_eq_same]
    rw [hfun]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
  · have hfun : (fun s : ℝ => physicalClock (!true)
        (rightEndpoint (x + s • Pi.single (transverseRightIndex true) (1 : ℝ)))) =
        fun s => x 3 + s := by
      funext s
      simp [physicalClock, rightEndpoint, transverseRightIndex, Pi.add_apply,
        Pi.smul_apply, Pi.single_eq_same]
    rw [hfun]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 3)

/-- The transverse mismatch is analytic on the germ room. -/
theorem germ_mismatch_analytic {e : Space 4} (G : EndpointFlowGerm V e)
    {x : Space 4} (hx : x ∈ G.room) : AnalyticAt ℝ G.mismatch x := by
  let hit : Space 4 → Plane := fun z => G.flow z (G.time z)
  have hhit : AnalyticAt ℝ hit x := by
    simpa [hit] using G.endpoint_analytic x hx
  have hright : AnalyticAt ℝ rightEndpoint x := rightEndpoint_analytic x
  have hThit :=
    (physicalClock_analytic (!G.horizontalClock) (hit x)).comp_of_eq hhit rfl
  have hTright :=
    (physicalClock_analytic (!G.horizontalClock) (rightEndpoint x)).comp_of_eq hright rfl
  rw [Function.comp_def] at hThit hTright
  have hsub := hTright.sub hThit
  have hEq : (fun z => physicalClock (!G.horizontalClock) (rightEndpoint z)) -
      (fun z => physicalClock (!G.horizontalClock) (hit z)) = G.mismatch := by
    ext z
    simp [EndpointFlowGerm.mismatch, hit, Pi.sub_apply]
  rw [hEq] at hsub
  exact hsub

/-- If the flow ignores the proposed right endpoint except through the left
endpoint, the mismatch has derivative one in that transverse coordinate. -/
theorem germ_mismatch_transverse_partial_ne {e : Space 4}
    (G : EndpointFlowGerm V e) {x : Space 4} (hx : x ∈ G.room)
    (hleft : ∀ y ∈ G.room, leftEndpoint y = leftEndpoint x →
      ∀ t, G.flow y t = G.flow x t) :
    fderiv ℝ G.mismatch x
      (Pi.single (transverseRightIndex G.horizontalClock) (1 : ℝ)) ≠ 0 := by
  let i := transverseRightIndex G.horizontalClock
  let dir : Space 4 := Pi.single i (1 : ℝ)
  let γ : ℝ → Space 4 := fun s => x + s • dir
  have hγ0 : γ 0 = x := by simp [γ, dir]
  have hγ : HasDerivAt γ dir 0 := by
    simpa [γ, dir, zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add x
  have hroomγ : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ G.room :=
    hγ.continuousAt.tendsto.eventually (G.room_open.mem_nhds (by simpa [hγ0] using hx))
  have hleftγ : ∀ s, leftEndpoint (γ s) = leftEndpoint x :=
    fun s => leftEndpoint_add_transverseRight G.horizontalClock x s
  let τ : ℝ → ℝ := fun s => G.time (γ s)
  let τ' : ℝ := fderiv ℝ G.time x dir
  have hτ0 : τ 0 = G.time x := by simp [τ, hγ0]
  have hτ : HasDerivAt τ τ' 0 := by
    have hftime : HasFDerivAt G.time (fderiv ℝ G.time x) x :=
      (G.time_analytic x hx).differentiableAt.hasFDerivAt
    simpa [τ, τ', γ, Function.comp_def] using
      hftime.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  let y : ℝ → Plane := fun t => G.flow x t
  have hy : HasDerivAt y (V.toFun (y (τ 0))) (τ 0) := by
    simpa [y, hτ0] using
      G.solution x hx (G.time x) ⟨(G.time_positive x hx).le, le_rfl⟩
  let ψ : ℝ → Plane := fun s => G.flow (γ s) (τ s)
  have hψeq : ψ =ᶠ[𝓝 0] fun s => y (τ s) := by
    filter_upwards [hroomγ] with s hs
    exact hleft (γ s) hs (hleftγ s) (τ s)
  have hψ' : HasDerivAt ψ (τ' • V.toFun (G.flow x (G.time x))) 0 := by
    have hchain : HasDerivAt (fun s => y (τ s)) (τ' • V.toFun (y (τ 0))) 0 := by
      simpa [Function.comp_def] using hy.scomp 0 hτ
    have hcongr := hchain.congr_of_eventuallyEq hψeq
    simpa [ψ, y, hτ0] using hcongr
  have hconst : ∀ s, physicalClock G.horizontalClock (rightEndpoint (γ s)) =
      physicalClock G.horizontalClock (rightEndpoint x) :=
    fun s => by simpa [γ, dir, i] using
      physicalClock_right_line_const G.horizontalClock x s
  have hhitEq : (fun s => physicalClock G.horizontalClock (ψ s)) =ᶠ[𝓝 0]
      fun _ => physicalClock G.horizontalClock (rightEndpoint x) := by
    filter_upwards [hroomγ] with s hs
    rw [G.hitting (γ s) hs]
    exact hconst s
  have hHzero : HasDerivAt (fun s => physicalClock G.horizontalClock (ψ s)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (physicalClock G.horizontalClock (rightEndpoint x))).congr_of_eventuallyEq
      hhitEq
  have hHchain : HasDerivAt (fun s => physicalClock G.horizontalClock (ψ s))
      (physicalClock G.horizontalClock (τ' • V.toFun (G.flow x (G.time x)))) 0 :=
    physicalClock_derivative G.horizontalClock hψ'
  have hproduct : τ' * physicalClock G.horizontalClock (V.toFun (G.flow x (G.time x))) = 0 := by
    have hclock := hHzero.unique hHchain
    simpa [physicalClock_smul] using hclock.symm
  have hτzero : τ' = 0 :=
    (mul_eq_zero.mp hproduct).resolve_right (G.transverse_hit x hx)
  have hψzero : HasDerivAt ψ (0 : Plane) 0 := by
    simpa [hτzero, zero_smul] using hψ'
  have hT : HasDerivAt
      (fun s => physicalClock (!G.horizontalClock) (rightEndpoint (γ s))) 1 0 := by
    simpa [γ, dir, i] using hasDerivAt_transverse_right_clock G.horizontalClock x
  have hThit : HasDerivAt
      (fun s => physicalClock (!G.horizontalClock) (ψ s)) 0 0 := by
    simpa [physicalClock_zero] using
      physicalClock_derivative (!G.horizontalClock) hψzero
  have hmis : HasDerivAt (fun s => G.mismatch (γ s)) 1 0 := by
    have hsub := hT.sub hThit
    have hfun : HasDerivAt (fun s =>
        physicalClock (!G.horizontalClock) (rightEndpoint (γ s)) -
          physicalClock (!G.horizontalClock) (ψ s)) (1 - 0) 0 := by
      apply hsub.congr_of_eventuallyEq
      filter_upwards with s
      simp [Pi.sub_apply]
    simpa [EndpointFlowGerm.mismatch, ψ, τ, sub_zero] using hfun
  have hfderiv : HasFDerivAt G.mismatch (fderiv ℝ G.mismatch x) x :=
    (germ_mismatch_analytic G hx).differentiableAt.hasFDerivAt
  have hcomp := hfderiv.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hvalue : fderiv ℝ G.mismatch x dir = 1 := by
    have hmanual := hmis
    simpa [γ, Function.comp_def] using hcomp.unique hmanual
  rw [hvalue]
  exact one_ne_zero

/-- A germ flow that depends on the proposed endpoint only through its left
endpoint has nonzero transverse mismatch derivative at every room point. -/
theorem germ_mismatch_transverse_partial_of_left {e : Space 4}
    (G : EndpointFlowGerm V e)
    (hleft : ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room, leftEndpoint e₁ = leftEndpoint e₂ →
      ∀ t, G.flow e₁ t = G.flow e₂ t)
    {x : Space 4} (hx : x ∈ G.room) :
    fderiv ℝ G.mismatch x
      (Pi.single (transverseRightIndex G.horizontalClock) (1 : ℝ)) ≠ 0 :=
  germ_mismatch_transverse_partial_ne G hx
    (fun y hy hyleft t => hleft y hy x hx hyleft t)

#print axioms germ_mismatch_analytic
#print axioms germ_mismatch_transverse_partial_ne
#print axioms germ_mismatch_transverse_partial_of_left

end Hilbert16.BoxKernels
