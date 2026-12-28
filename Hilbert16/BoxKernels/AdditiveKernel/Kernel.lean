import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Pending.RoomSolution
import Hilbert16.BoxKernels.AdditiveKernel.Pending.RoomState
import Hilbert16.BoxKernels.AdditiveKernel.Pending.RoomUnique
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.DampedMixed.Pending.FlowDeriv
import Hilbert16.Flows.ODEDependence
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# The damped additive kernel, its certificate and its library

For every damped additive spec and every numerical room, the admitted domain,
its affine margins, the damped passage and its analytic transfer form an
actual independent scalar kernel whose additive certificate holds literally.
The transfer has nonzero derivative in the input state, and a fixed tube
about every passage stays in the analytic state domain.
Source: 06-additive.tex:28–61,129–170.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {S : AdditiveASpec}

theorem addWithInput_blocks (x : APoint S) (y : ℝ) :
    addInner (addWithInput x y) = addInner x ∧ addOuter (addWithInput x y) = addOuter x ∧
      addDelta (addWithInput x y) = addDelta x ∧ addAmp (addWithInput x y) = addAmp x ∧
      addInput (addWithInput x y) = y ∧ addParam (addWithInput x y) = addParam x :=
  addPoint_blocks _ _ _ _ _ _

theorem addField_withInput (x : APoint S) (y t z : ℝ) :
    addField S (addWithInput x y) t z = addField S x t z := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := addWithInput_blocks x y
  simp only [addField, addArg, addW, addEnd, h1, h2, h3, h4, h6]

theorem addWithInput_continuous (x : APoint S) : Continuous (addWithInput x) :=
  continuous_iff_continuousAt.mpr fun y => (addWithInput_analytic x y).continuousAt

namespace AddRoom

variable (M : AddRoom S)

open Classical in
/-- The chosen passage of a point. -/
def solution (x : APoint S) (t : ℝ) : ℝ :=
  if hx : x ∈ M.domain then (M.exists_solution hx).choose t else 0

theorem solution_spec {x : APoint S} (hx : x ∈ M.domain) :
    M.solution x 0 = addInput x ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (M.solution x) (addField S x t (M.solution x t)) t ∧
        |M.solution x t| ≤ S.stateRadius / 4 := by
  have h := (M.exists_solution hx).choose_spec
  have he : M.solution x = (M.exists_solution hx).choose := by
    funext t; simp only [solution, dif_pos hx]
  rw [he]
  exact h

/-- Every passage in the state disk with the admitted input is the chosen one. -/
theorem actual_unique {x : APoint S} (hx : x ∈ M.domain) (y : ℝ → ℝ) (hy0 : y 0 = addInput x)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (addField S x t (y t)) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |y t| < S.stateRadius) :
    EqOn y (M.solution x) (Icc 0 1) := by
  obtain ⟨hs0, hs⟩ := M.solution_spec hx
  refine M.solution_unique hx (by rw [hy0, hs0]) hy (fun t ht => (hs t ht).1) hb
    (fun t ht => ?_)
  have := (hs t ht).2
  linarith [S.stateRadius_positive]

/-- The kernel state domain: the field's state domain within the state disk. -/
def stateDom : Set (APoint S × ℝ × ℝ) :=
  {w | w ∈ addStateDomain S ∧ |w.2.2| < S.stateRadius}

theorem stateDom_open : IsOpen (stateDom (S := S)) :=
  (addStateDomain_open S).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)

/-- The state-domain lift to vector states of dimension one. -/
def vecDomain : Set (APoint S × ℝ × Space 1) :=
  {w | (w.1, w.2.1, w.2.2 0) ∈ stateDom (S := S)}

theorem vecProj_analytic (w : APoint S × ℝ × Space 1) :
    AnalyticAt ℝ (fun w : APoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0)) w :=
  analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
    (AnalyticAt.comp (g := fun v : Space 1 => v 0)
      (f := fun w : APoint S × ℝ × Space 1 => w.2.2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt _)
      (analyticAt_snd.comp analyticAt_snd)))

theorem vecDomain_open : IsOpen (vecDomain (S := S)) :=
  stateDom_open.preimage
    (continuous_iff_continuousAt.mpr fun w => (vecProj_analytic w).continuousAt)

theorem vecField_analytic :
    AnalyticOnNhd ℝ (fun (w : APoint S × ℝ × Space 1) (_ : Fin 1) =>
      addField S w.1 w.2.1 (w.2.2 0)) (vecDomain (S := S)) := by
  intro w hw
  apply AnalyticAt.pi
  intro _
  exact AnalyticAt.comp (g := fun w : APoint S × ℝ × ℝ => addField S w.1 w.2.1 w.2.2)
    (f := fun w : APoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0))
    (addField_analytic S _ hw.1) (vecProj_analytic w)

theorem solution_stateDom {x : APoint S} (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (x, t, M.solution x t) ∈ stateDom (S := S) := by
  have hb := ((M.solution_spec hx).2 t ht).2
  have hlt : |M.solution x t| < S.stateRadius := by linarith [S.stateRadius_positive]
  exact ⟨M.stateDomain_mem hx ht hlt, hlt⟩

/-- The analytic flow around the chosen passage of a point. -/
theorem exists_flow {x₀ : APoint S} (hx₀ : x₀ ∈ M.domain) :
    ∃ (U : Set (APoint S × Space 1)) (Φ : (APoint S × Space 1) × ℝ → Space 1),
      IsOpen U ∧ (x₀, fun _ : Fin 1 => addInput x₀) ∈ U ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p x, (p, x) ∈ U → Φ ((p, x), 0) = x) ∧
      (∀ p x, (p, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) 1,
        (p, t, Φ ((p, x), t)) ∈ vecDomain (S := S) ∧
        HasDerivAt (fun s => Φ ((p, x), s))
          ((fun (w : APoint S × ℝ × Space 1) (_ : Fin 1) => addField S w.1 w.2.1 (w.2.2 0))
            (p, t, Φ ((p, x), t))) t) := by
  obtain ⟨hs0, hs⟩ := M.solution_spec hx₀
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      (x₀, t, fun _ : Fin 1 => M.solution x₀ t) ∈ vecDomain (S := S) :=
    fun t ht => M.solution_stateDom hx₀ ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s (_ : Fin 1) => M.solution x₀ s)
      ((fun (w : APoint S × ℝ × Space 1) (_ : Fin 1) => addField S w.1 w.2.1 (w.2.2 0))
        (x₀, t, fun _ : Fin 1 => M.solution x₀ t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro _
    exact (hs t ht).1
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    Packages.analytic_ode_dependence_proof _ 1 vecDomain vecDomain_open _ vecField_analytic
      x₀ (fun s _ => M.solution x₀ s) hroom hderiv
  refine ⟨U, Φ, hU, ?_, hΦ, hinit, hode⟩
  have : (fun _ : Fin 1 => M.solution x₀ 0) = fun _ : Fin 1 => addInput x₀ := by
    funext _; rw [hs0]
  rw [← this]; exact hbase

/-- The flow agrees with the chosen passages of nearby admitted points. -/
theorem flow_eq {U : Set (APoint S × Space 1)} {Φ : (APoint S × Space 1) × ℝ → Space 1}
    (hinit : ∀ p x, (p, x) ∈ U → Φ ((p, x), 0) = x)
    (hode : ∀ p x, (p, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) 1,
        (p, t, Φ ((p, x), t)) ∈ vecDomain (S := S) ∧
        HasDerivAt (fun s => Φ ((p, x), s))
          ((fun (w : APoint S × ℝ × Space 1) (_ : Fin 1) => addField S w.1 w.2.1 (w.2.2 0))
            (p, t, Φ ((p, x), t))) t)
    {x : APoint S} (hx : x ∈ M.domain) (hxU : (x, fun _ : Fin 1 => addInput x) ∈ U) :
    Φ ((x, fun _ : Fin 1 => addInput x), 1) 0 = M.solution x 1 := by
  have huniq := M.actual_unique hx (fun s => Φ ((x, fun _ => addInput x), s) 0)
    (by rw [hinit x _ hxU])
    (fun t ht => hasDerivAt_pi.mp (hode x _ hxU t ht).2 0)
    (fun t ht => (hode x _ hxU t ht).1.2)
  exact huniq (right_mem_Icc.mpr zero_le_one)

/-- The transfer is analytic on the admitted domain. -/
theorem transfer_analytic : AnalyticOnNhd ℝ (fun x => M.solution x 1) M.domain := by
  intro x₀ hx₀
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ := M.exists_flow hx₀
  have hinp_an : ∀ x, AnalyticAt ℝ (fun x : APoint S => (x, fun _ : Fin 1 => addInput x)) x :=
    fun x => analyticAt_id.prod (AnalyticAt.pi fun _ => addInput_analytic S x)
  have hinp_c : Continuous (fun x : APoint S => (x, fun _ : Fin 1 => addInput x)) :=
    continuous_iff_continuousAt.mpr fun x => (hinp_an x).continuousAt
  set V : Set (APoint S) := M.domain ∩ (fun x => (x, fun _ : Fin 1 => addInput x)) ⁻¹' U with hV
  have hVopen : IsOpen V := M.domain_open.inter (hU.preimage hinp_c)
  have hx₀V : x₀ ∈ V := ⟨hx₀, hbase⟩
  have hloc : (fun x => Φ ((x, fun _ : Fin 1 => addInput x), 1) 0) =ᶠ[𝓝 x₀]
      fun x => M.solution x 1 := by
    filter_upwards [hVopen.mem_nhds hx₀V] with x hx
    exact M.flow_eq hinit hode hx.1 hx.2
  have han : AnalyticAt ℝ (fun x => Φ ((x, fun _ : Fin 1 => addInput x), 1) 0) x₀ := by
    have hpair : AnalyticAt ℝ (fun x : APoint S => ((x, fun _ : Fin 1 => addInput x), (1 : ℝ)))
        x₀ := (hinp_an x₀).prod analyticAt_const
    have hcomp := AnalyticAt.comp (g := Φ)
      (f := fun x : APoint S => ((x, fun _ : Fin 1 => addInput x), (1 : ℝ)))
      (hΦ _ ⟨hx₀V.2, right_mem_Icc.mpr zero_le_one⟩) hpair
    exact analyticAt_pi_iff.mp hcomp 0
  exact han.congr hloc

/-- The input derivative of the transfer is nonzero. -/
theorem transfer_input_deriv_ne {x₀ : APoint S} (hx₀ : x₀ ∈ M.domain) :
    deriv (fun y => M.solution (addWithInput x₀ y) 1) (addInput x₀) ≠ 0 := by
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ := M.exists_flow hx₀
  set y₀ := addInput x₀ with hy₀
  have hne := flow_state_deriv_ne vecDomain _ vecField_analytic U Φ hU hΦ hinit hode x₀ y₀ hbase
  have hcU : Continuous fun y : ℝ => (x₀, fun _ : Fin 1 => y) :=
    continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have hev : ∀ᶠ y in 𝓝 y₀, (x₀, fun _ : Fin 1 => y) ∈ U ∧ addWithInput x₀ y ∈ M.domain := by
    have h0 : addWithInput x₀ y₀ ∈ M.domain := by rw [hy₀, addWithInput_self]; exact hx₀
    have h1 : ∀ᶠ y in 𝓝 y₀, (x₀, fun _ : Fin 1 => y) ∈ U :=
      hcU.continuousAt.preimage_mem_nhds (hU.mem_nhds hbase)
    have h2 : ∀ᶠ y in 𝓝 y₀, addWithInput x₀ y ∈ M.domain :=
      (addWithInput_continuous x₀).continuousAt.preimage_mem_nhds (M.domain_open.mem_nhds h0)
    exact h1.and h2
  have hloc : (fun y => Φ ((x₀, fun _ : Fin 1 => y), 1) 0) =ᶠ[𝓝 y₀]
      fun y => M.solution (addWithInput x₀ y) 1 := by
    filter_upwards [hev] with y hy
    obtain ⟨hyU, hyD⟩ := hy
    have hin : addInput (addWithInput x₀ y) = y := (addWithInput_blocks x₀ y).2.2.2.2.1
    have huniq := M.actual_unique hyD (fun s => Φ ((x₀, fun _ => y), s) 0)
      (by rw [hinit x₀ _ hyU, hin])
      (fun t ht => by
        rw [addField_withInput]
        exact hasDerivAt_pi.mp (hode x₀ _ hyU t ht).2 0)
      (fun t ht => (hode x₀ _ hyU t ht).1.2)
    exact huniq (right_mem_Icc.mpr zero_le_one)
  rw [← hloc.deriv_eq]
  exact hne

end AddRoom

end Hilbert16.BoxKernels
