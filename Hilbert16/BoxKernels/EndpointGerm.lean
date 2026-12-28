import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.RotationTransfer
import Hilbert16.Challenge
import Hilbert16.Flows.AnalyticReturn
import Hilbert16.Flows.Basic
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.ParameterFlow
import Hilbert16.Rotation.ParameterImplicit
/-! # Physical flow germs at independently proposed endpoints -/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Filter
open scoped Topology

theorem leftEndpoint_analytic (e : Space 4) : AnalyticAt ℝ leftEndpoint e :=
  ((ContinuousLinearMap.proj 0 : Space 4 →L[ℝ] ℝ).analyticAt e).prod
    ((ContinuousLinearMap.proj 1 : Space 4 →L[ℝ] ℝ).analyticAt e)

theorem rightEndpoint_analytic (e : Space 4) : AnalyticAt ℝ rightEndpoint e :=
  ((ContinuousLinearMap.proj 2 : Space 4 →L[ℝ] ℝ).analyticAt e).prod
    ((ContinuousLinearMap.proj 3 : Space 4 →L[ℝ] ℝ).analyticAt e)

theorem physicalClock_analytic (horizontal : Bool) (x : Plane) :
    AnalyticAt ℝ (physicalClock horizontal) x := by
  cases horizontal
  · exact analyticAt_snd
  · exact analyticAt_fst

theorem physicalClock_derivative (horizontal : Bool) {z : ℝ → Plane} {v : Plane} {t : ℝ}
    (hz : HasDerivAt z v t) :
    HasDerivAt (fun s => physicalClock horizontal (z s)) (physicalClock horizontal v) t := by
  cases horizontal
  · exact (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hz
  · exact (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t hz

/-- A compact physical trajectory with a transverse final clock admits a
flow germ for independently proposed endpoints, with its actual duration.
Source: 10-terminal.tex:764–844. -/
theorem exists_endpoint_flow_germ_in_region (V : PolynomialVectorField) (curve : ℝ → Plane)
    (hcurve : IsSolution V curve) (start finish : ℝ) (horder : start < finish)
    (region : Set Plane) (hregion : IsOpen region)
    (hadmissible : ∀ t ∈ Icc start finish, curve t ∈ region)
    (horizontal : Bool) (htrans : physicalClock horizontal (V.toFun (curve finish)) ≠ 0) :
    ∃ G : EndpointFlowGerm V (endpointPair (curve start) (curve finish)),
      (G.time (endpointPair (curve start) (curve finish)) = finish - start ∧
        ∀ t ∈ Icc (0 : ℝ) (finish - start),
          G.flow (endpointPair (curve start) (curve finish)) t = curve (start + t)) ∧
      (∀ e ∈ G.room, ∀ t ∈ Icc (0 : ℝ) (G.time e), G.flow e t ∈ region) ∧
      G.horizontalClock = horizontal ∧
      ∀ e₁ ∈ G.room, ∀ e₂ ∈ G.room, leftEndpoint e₁ = leftEndpoint e₂ →
        ∀ t, G.flow e₁ t = G.flow e₂ t := by
  let L := finish - start
  have hL : 0 < L := sub_pos.mpr horder
  let shifted := fun t => curve (start + t)
  have hshift : IsSolution V shifted := by
    intro t
    simpa [shifted, Function.comp_def] using
      (hcurve (start + t)).scomp t ((hasDerivAt_id t).const_add start)
  obtain ⟨U, Φ, hU, hbase, hΦ, hinitial, hode, hactual⟩ :=
    exists_analytic_rotation_flow V hshift (show 0 < L + 1 by linarith)
  let e₀ := endpointPair (curve start) (curve finish)
  have hleft : leftEndpoint e₀ = curve start := by simp [e₀, leftEndpoint, endpointPair]
  have hright : rightEndpoint e₀ = curve finish := by simp [e₀, rightEndpoint, endpointPair]
  have hbaseU : ((0 : ℝ), leftEndpoint e₀) ∈ U := by
    simpa [hleft, shifted] using hbase
  let H : Space 4 × ℝ → Plane := fun w => Φ ((0, leftEndpoint w.1), w.2)
  have hH : AnalyticAt ℝ H (e₀, L) := by
    have hleftmap : AnalyticAt ℝ (fun w : Space 4 × ℝ => leftEndpoint w.1) (e₀, L) :=
      AnalyticAt.comp (g := leftEndpoint) (f := fun w : Space 4 × ℝ => w.1)
        (leftEndpoint_analytic e₀) analyticAt_fst
    have hmap : AnalyticAt ℝ (fun w : Space 4 × ℝ => (((0 : ℝ), leftEndpoint w.1), w.2))
        (e₀, L) :=
      (analyticAt_const.prod hleftmap).prod analyticAt_snd
    exact AnalyticAt.comp (g := Φ) (f := fun w : Space 4 × ℝ => (((0 : ℝ), leftEndpoint w.1), w.2))
      (hΦ (((0 : ℝ), leftEndpoint e₀), L) ⟨hbaseU, by constructor <;> linarith⟩) hmap
  have hHactual (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (L + 1)) :
      H (e₀, t) = curve (start + t) := by
    simpa [H, hleft, shifted] using hactual t ht
  have hHL : H (e₀, L) = curve finish := by
    simpa [L] using hHactual L (by constructor <;> linarith)
  let equation : Space 4 × ℝ → ℝ := fun w =>
    physicalClock horizontal (H w) - physicalClock horizontal (rightEndpoint w.1)
  have heq : AnalyticAt ℝ equation (e₀, L) := by
    have hrightmap : AnalyticAt ℝ (fun w : Space 4 × ℝ => rightEndpoint w.1) (e₀, L) :=
      AnalyticAt.comp (g := rightEndpoint) (f := fun w : Space 4 × ℝ => w.1)
        (rightEndpoint_analytic e₀) analyticAt_fst
    exact ((physicalClock_analytic horizontal _).comp hH).sub
      ((physicalClock_analytic horizontal _).comp hrightmap)
  have hzero : equation (e₀, L) = 0 := by simp [equation, hHL, hright]
  have hderiv : HasDerivAt (fun t => H (e₀, t)) (V.toFun (H (e₀, L))) L := by
    simpa [H, Hilbert16.Rotation.rotate_toFun] using
      hode 0 (leftEndpoint e₀) hbaseU L (by constructor <;> linarith)
  have hline : HasDerivAt (fun t => equation (e₀, t))
      (physicalClock horizontal (V.toFun (curve finish))) L := by
    simpa [equation, hHL] using
      (physicalClock_derivative horizontal hderiv).sub_const
        (physicalClock horizontal (rightEndpoint e₀))
  let A : ℝ →L[ℝ] ℝ := fderiv ℝ equation (e₀, L) ∘L ContinuousLinearMap.inr ℝ (Space 4) ℝ
  have hcomp : HasFDerivAt (fun t => equation (e₀, t)) A L := by
    simpa [A, Function.comp_def] using
      heq.differentiableAt.hasFDerivAt.comp L (hasFDerivAt_prodMk_right e₀ L)
  have hA : A 1 = physicalClock horizontal (V.toFun (curve finish)) :=
    hcomp.hasDerivAt.unique hline
  have hinv : A.IsInvertible := by
    apply Hilbert16.Flows.ContinuousLinearMap.isInvertible_of_apply_one_ne_zero
    rwa [hA]
  obtain ⟨τ, hτ, hτbase, hroot⟩ :=
    Hilbert16.Rotation.exists_analytic_parameter_root heq hinv hzero
  have hHτ : AnalyticAt ℝ H (e₀, τ e₀) := by rwa [hτbase]
  have hend : AnalyticAt ℝ (fun e : Space 4 => H (e, τ e)) e₀ :=
    AnalyticAt.comp (g := H) (f := fun e : Space 4 => (e, τ e))
      hHτ (analyticAt_id.prod hτ)
  have hinput : ∀ᶠ e in 𝓝 e₀, ((0 : ℝ), leftEndpoint e) ∈ U :=
    (analyticAt_const.prod (leftEndpoint_analytic e₀)).continuousAt
      (hU.mem_nhds hbaseU)
  have htime : ∀ᶠ e in 𝓝 e₀, τ e ∈ Ioo (0 : ℝ) (L + 1) :=
    hτ.continuousAt (isOpen_Ioo.mem_nhds (by rw [hτbase]; constructor <;> linarith))
  have htrans₀ : physicalClock horizontal (V.toFun (H (e₀, τ e₀))) ≠ 0 := by
    simpa [hτbase, hHL] using htrans
  have htransnear : ∀ᶠ e in 𝓝 e₀,
      physicalClock horizontal (V.toFun (H (e, τ e))) ≠ 0 :=
    (((physicalClock_analytic horizontal _).comp
      ((Hilbert16.Flows.PolynomialVectorField.analyticAt V _).comp hend)).continuousAt)
        (eventually_ne_nhds htrans₀)
  have hretention : ∀ᶠ e in 𝓝 e₀, ∀ s ∈ Icc (0 : ℝ) 1,
      H (e, τ e * s) ∈ region := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hLs : L * s ∈ Icc (0 : ℝ) (L + 1) := by
      constructor
      · exact mul_nonneg hL.le hs.1
      · nlinarith [mul_le_mul_of_nonneg_left hs.2 hL.le]
    have hHpoint : AnalyticAt ℝ H (e₀, L * s) := by
      have hleftmap : AnalyticAt ℝ (fun w : Space 4 × ℝ => leftEndpoint w.1)
          (e₀, L * s) := AnalyticAt.comp (g := leftEndpoint)
            (f := fun w : Space 4 × ℝ => w.1) (leftEndpoint_analytic e₀) analyticAt_fst
      exact AnalyticAt.comp (g := Φ)
        (f := fun w : Space 4 × ℝ => (((0 : ℝ), leftEndpoint w.1), w.2))
        (hΦ (((0 : ℝ), leftEndpoint e₀), L * s) ⟨hbaseU, hLs⟩)
        ((analyticAt_const.prod hleftmap).prod analyticAt_snd)
    have hτfst : AnalyticAt ℝ (fun w : Space 4 × ℝ => τ w.1) (e₀, s) :=
      AnalyticAt.comp (g := τ) (f := fun w : Space 4 × ℝ => w.1) hτ analyticAt_fst
    have hmap : AnalyticAt ℝ (fun w : Space 4 × ℝ => (w.1, τ w.1 * w.2)) (e₀, s) :=
      analyticAt_fst.prod (hτfst.mul analyticAt_snd)
    have hcontinuous : ContinuousAt (fun w : Space 4 × ℝ => H (w.1, τ w.1 * w.2))
        (e₀, s) := by
      have hp : AnalyticAt ℝ H (e₀, τ e₀ * s) := by
        simpa only [hτbase] using hHpoint
      exact (AnalyticAt.comp (g := H) (f := fun w : Space 4 × ℝ => (w.1, τ w.1 * w.2))
        (x := (e₀, s)) hp hmap).continuousAt
    apply hcontinuous (hregion.mem_nhds ?_)
    simp only [hτbase, hHactual (L * s) hLs]
    apply hadmissible
    constructor
    · nlinarith [mul_nonneg hL.le hs.1]
    · dsimp [L] at *
      nlinarith [mul_le_mul_of_nonneg_left hs.2 hL.le]
  have hnear : ∀ᶠ e in 𝓝 e₀,
      ((0 : ℝ), leftEndpoint e) ∈ U ∧ τ e ∈ Ioo (0 : ℝ) (L + 1) ∧
      equation (e, τ e) = 0 ∧ physicalClock horizontal (V.toFun (H (e, τ e))) ≠ 0 ∧
      AnalyticAt ℝ τ e ∧ AnalyticAt ℝ (fun e : Space 4 => H (e, τ e)) e ∧
      ∀ s ∈ Icc (0 : ℝ) 1, H (e, τ e * s) ∈ region := by
    filter_upwards [hinput, htime, hroot, htransnear, hτ.eventually_analyticAt,
      hend.eventually_analyticAt, hretention] with e h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨room, hroom, hopen, hcontains⟩ := eventually_nhds_iff.mp hnear
  let G : EndpointFlowGerm V e₀ := {
    room := room
    room_open := hopen
    contains := hcontains
    horizontalClock := horizontal
    time := τ
    time_analytic := fun e he => (hroom e he).2.2.2.2.1
    time_positive := fun e he => (hroom e he).2.1.1
    flow := fun e t => H (e, t)
    initial := by
      intro e he
      exact hinitial 0 (leftEndpoint e) (hroom e he).1
    solution := by
      intro e he t ht
      have ht' : t ∈ Icc (0 : ℝ) (L + 1) :=
        ⟨ht.1, ht.2.trans (hroom e he).2.1.2.le⟩
      simpa [H, Hilbert16.Rotation.rotate_toFun] using hode 0 (leftEndpoint e) (hroom e he).1 t ht'
    hitting := fun e he => sub_eq_zero.mp (hroom e he).2.2.1
    transverse_hit := fun e he => (hroom e he).2.2.2.1
    endpoint_analytic := fun e he => (hroom e he).2.2.2.2.2.1 }
  refine ⟨G, ⟨hτbase, ?_⟩, ?_, rfl, ?_⟩
  · intro t ht
    exact hHactual t ⟨ht.1, ht.2.trans (by linarith)⟩
  · intro e he t ht
    have hτpos : 0 < τ e := (hroom e he).2.1.1
    have hs : t / τ e ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hτpos.le, (div_le_one hτpos).mpr ht.2⟩
    simpa [G, mul_div_cancel₀ t hτpos.ne'] using
      (hroom e he).2.2.2.2.2.2 (t / τ e) hs
  · intro e₁ he₁ e₂ he₂ hleft t
    simp [G, H, hleft]

/-- A compact physical trajectory with a transverse final clock admits a
flow germ for independently proposed endpoints, with its actual duration. -/
theorem exists_endpoint_flow_germ (V : PolynomialVectorField) (curve : ℝ → Plane)
    (hcurve : IsSolution V curve) (start finish : ℝ) (horder : start < finish)
    (horizontal : Bool) (htrans : physicalClock horizontal (V.toFun (curve finish)) ≠ 0) :
    ∃ G : EndpointFlowGerm V (endpointPair (curve start) (curve finish)),
      G.time (endpointPair (curve start) (curve finish)) = finish - start ∧
      ∀ t ∈ Icc (0 : ℝ) (finish - start),
        G.flow (endpointPair (curve start) (curve finish)) t = curve (start + t) := by
  obtain ⟨G, hactual, _⟩ := exists_endpoint_flow_germ_in_region V curve hcurve start finish horder
    univ isOpen_univ (fun _ _ => mem_univ _) horizontal htrans
  exact ⟨G, hactual⟩

#print axioms exists_endpoint_flow_germ_in_region
#print axioms exists_endpoint_flow_germ

end Hilbert16.BoxKernels
