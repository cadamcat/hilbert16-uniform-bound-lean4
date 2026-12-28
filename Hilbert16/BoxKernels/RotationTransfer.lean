import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.ODEDependence
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.CompactUniqueness
import Hilbert16.Rotation.PolynomialVariation
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Analytic transfers for the rotation parameter

The compact-trajectory analytic dependence theorem supplies a jointly analytic transfer in
rotation parameter, initial state, and normalized time. Pair coordinates are converted to the
finite coordinate spaces used by that theorem.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Rotation Set

private def fromCoordinates (x : Space 2) : Plane := (x 0, x 1)

private theorem fromCoordinates_toCoordinates (x : Plane) :
    fromCoordinates (Hilbert16.Flows.planeCoordinates x) = x := by
  simp [fromCoordinates, Hilbert16.Flows.planeCoordinates]

private theorem toCoordinates_fromCoordinates (x : Space 2) :
    Hilbert16.Flows.planeCoordinates (fromCoordinates x) = x := by
  funext i
  fin_cases i <;> simp [fromCoordinates, Hilbert16.Flows.planeCoordinates]

/-- The rotated polynomial vector field is jointly analytic in parameter and state. -/
theorem analyticAt_rotation_family (V : PolynomialVectorField) (p : ℝ × Plane) :
    AnalyticAt ℝ (fun q : ℝ × Plane => (rotate V q.1).toFun q.2) p := by
  have hv := (Hilbert16.Flows.PolynomialVectorField.analyticAt V p.2).comp
    (analyticAt_snd (𝕜 := ℝ) (p := p))
  have h₁ := analyticAt_fst.comp hv
  have h₂ := analyticAt_snd.comp hv
  simpa [rotate_toFun, Function.comp_def, Pi.sub_apply, Pi.add_apply, Pi.mul_apply] using
    (h₁.sub (analyticAt_fst.mul h₂)).prod (h₂.add (analyticAt_fst.mul h₁))

/-- A compact segment of a solution admits an analytic nearby family for the rotated field.
Time is normalized so that the original segment has duration `L`. -/
theorem exists_analytic_rotation_transfer (V : PolynomialVectorField)
    {z : ℝ → Plane} (hz : IsSolution V z) (L : ℝ) :
    ∃ (U : Set (ℝ × Plane)) (Φ : (ℝ × Plane) × ℝ → Plane),
      IsOpen U ∧ (0, z 0) ∈ U ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ μ x, (μ, x) ∈ U → Φ ((μ, x), 0) = x) ∧
      (∀ μ x, (μ, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => Φ ((μ, x), s))
          (L • (rotate V μ).toFun (Φ ((μ, x), t))) t) := by
  let encode : ℝ × Plane → Space 1 × Space 2 := fun p =>
    (fun _ => p.1, Hilbert16.Flows.planeCoordinates p.2)
  let decode : Space 1 × ℝ × Space 2 → ℝ × Plane := fun p =>
    (p.1 0, fromCoordinates p.2.2)
  let f : Space 1 × ℝ × Space 2 → Space 2 := fun p =>
    Hilbert16.Flows.planeCoordinates (L • (rotate V (decode p).1).toFun (decode p).2)
  have hdecode (p : Space 1 × ℝ × Space 2) : AnalyticAt ℝ decode p := by
    apply AnalyticAt.prod
    · exact (analyticAt_pi_iff.mp analyticAt_fst) 0
    · exact ((analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd)) 0).prod
        ((analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd)) 1)
  have hf : AnalyticOnNhd ℝ f univ := by
    intro p _
    have hfield := (analyticAt_rotation_family V (decode p)).comp (hdecode p)
    have hscaled := hfield.const_smul (c := L)
    have hcoords : AnalyticAt ℝ Hilbert16.Flows.planeCoordinates
        (L • (rotate V (decode p).1).toFun (decode p).2) := by
      apply AnalyticAt.pi
      intro i
      by_cases hi : i = 0
      · simpa [Hilbert16.Flows.planeCoordinates, hi, Function.comp_def] using
          (analyticAt_fst (𝕜 := ℝ) (p := L • (rotate V (decode p).1).toFun (decode p).2))
      · simpa [Hilbert16.Flows.planeCoordinates, hi, Function.comp_def] using
          (analyticAt_snd (𝕜 := ℝ) (p := L • (rotate V (decode p).1).toFun (decode p).2))
    exact AnalyticAt.comp (g := Hilbert16.Flows.planeCoordinates)
      (f := fun q => L • (rotate V (decode q).1).toFun (decode q).2) (x := p) hcoords hscaled
  have hpath (t : ℝ) : HasDerivAt
      (fun s => Hilbert16.Flows.planeCoordinates (z (L * s)))
      (f ((fun _ => 0), t, Hilbert16.Flows.planeCoordinates (z (L * t)))) t := by
    have htime : HasDerivAt (fun s : ℝ => L * s) L t := by
      simpa using (hasDerivAt_id t).const_mul L
    have hzt := (hz (L * t)).scomp t htime
    have hz₀ := (hasFDerivAt_fst (𝕜 := ℝ) (p := z (L * t))).comp_hasDerivAt t hzt
    have hz₁ := (hasFDerivAt_snd (𝕜 := ℝ) (p := z (L * t))).comp_hasDerivAt t hzt
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · simpa [f, decode, fromCoordinates_toCoordinates, rotate_toFun,
        Hilbert16.Flows.planeCoordinates, hi, Function.comp_def] using hz₀
    · simpa [f, decode, fromCoordinates_toCoordinates, rotate_toFun,
        Hilbert16.Flows.planeCoordinates, hi, Function.comp_def] using hz₁
  obtain ⟨U, Ψ, hU, hbase, hΨ, hinitial, hode⟩ :=
    Packages.analytic_ode_dependence_proof 1 2 univ isOpen_univ f hf (fun _ => 0)
      (fun t => Hilbert16.Flows.planeCoordinates (z (L * t)))
      (fun _ _ => mem_univ _) (fun t _ => hpath t)
  let Φ : (ℝ × Plane) × ℝ → Plane := fun p => fromCoordinates (Ψ (encode p.1, p.2))
  have hencode (p : ℝ × Plane) : AnalyticAt ℝ encode p := by
    apply AnalyticAt.prod
    · exact AnalyticAt.pi (fun _ => analyticAt_fst)
    · apply AnalyticAt.pi
      intro i
      by_cases hi : i = 0
      · simpa [Hilbert16.Flows.planeCoordinates, hi, Function.comp_def] using
          (analyticAt_fst (𝕜 := ℝ) (p := p.2)).comp analyticAt_snd
      · simpa [Hilbert16.Flows.planeCoordinates, hi, Function.comp_def] using
          (analyticAt_snd (𝕜 := ℝ) (p := p.2)).comp analyticAt_snd
  refine ⟨encode ⁻¹' U, Φ, hU.preimage (continuous_iff_continuousAt.mpr (fun p => (hencode p).continuousAt)), ?_, ?_, ?_, ?_⟩
  · simpa [encode] using hbase
  · intro p hp
    have hinput : AnalyticAt ℝ (fun q : (ℝ × Plane) × ℝ => (encode q.1, q.2)) p :=
      ((hencode p.1).comp analyticAt_fst).prod analyticAt_snd
    have hΨp : AnalyticAt ℝ (fun q : (ℝ × Plane) × ℝ => Ψ (encode q.1, q.2)) p :=
      AnalyticAt.comp (g := Ψ) (f := fun q : (ℝ × Plane) × ℝ => (encode q.1, q.2))
        (x := p) (hΨ (encode p.1, p.2) ⟨hp.1, hp.2⟩) hinput
    exact ((analyticAt_pi_iff.mp hΨp) 0).prod ((analyticAt_pi_iff.mp hΨp) 1)
  · intro μ x hx
    change fromCoordinates (Ψ (encode (μ, x), 0)) = x
    rw [hinitial _ _ hx, fromCoordinates_toCoordinates]
  · intro μ x hx t ht
    have h := (hode _ _ hx t ht).2
    have h₀ := (hasDerivAt_pi.mp h) 0
    have h₁ := (hasDerivAt_pi.mp h) 1
    convert h₀.prodMk h₁ using 1 <;>
      simp [Φ, f, decode, encode, fromCoordinates, Hilbert16.Flows.planeCoordinates,
        smul_eq_mul]
    ext <;> rfl

/-- Uniqueness identifies the unperturbed transfer with the prescribed trajectory. -/
theorem rotation_transfer_eq_base {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) {L : ℝ} {Φ : (ℝ × Plane) × ℝ → Plane}
    (hinitial : Φ ((0, z 0), 0) = z 0)
    (hode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => Φ ((0, z 0), s))
        (L • (rotate V 0).toFun (Φ ((0, z 0), t))) t) :
    EqOn (fun t => Φ ((0, z 0), t)) (fun t => z (L * t)) (Icc 0 1) := by
  have hF : ContDiff ℝ 1 (fun x => L • V.toFun x) :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff V).of_le (by norm_num) |>.const_smul L
  apply eqOn_compact_solution_segments hF.locallyLipschitz
  · intro t ht
    simpa [rotate_toFun] using hode t ht
  · intro t _
    have htime : HasDerivAt (fun s : ℝ => L * s) L t := by
      simpa using (hasDerivAt_id t).const_mul L
    simpa [Function.comp_def] using (hz (L * t)).scomp t htime
  · simpa using hinitial

/-- Positive physical durations can be used directly, with the ordinary vector field as the
velocity of every member of the analytic rotation family. -/
theorem exists_analytic_rotation_flow (V : PolynomialVectorField)
    {z : ℝ → Plane} (hz : IsSolution V z) {L : ℝ} (hL : 0 < L) :
    ∃ (U : Set (ℝ × Plane)) (Φ : (ℝ × Plane) × ℝ → Plane),
      IsOpen U ∧ (0, z 0) ∈ U ∧
      AnalyticOnNhd ℝ Φ (U ×ˢ Icc (0 : ℝ) L) ∧
      (∀ μ x, (μ, x) ∈ U → Φ ((μ, x), 0) = x) ∧
      (∀ μ x, (μ, x) ∈ U → ∀ t ∈ Icc (0 : ℝ) L,
        HasDerivAt (fun s => Φ ((μ, x), s))
          ((rotate V μ).toFun (Φ ((μ, x), t))) t) ∧
      (∀ t ∈ Icc (0 : ℝ) L, Φ ((0, z 0), t) = z t) := by
  obtain ⟨U, Ψ, hU, hbase, hΨ, hinitial, hode⟩ := exists_analytic_rotation_transfer V hz L
  let Φ : (ℝ × Plane) × ℝ → Plane := fun p => Ψ (p.1, p.2 / L)
  have hnorm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) L) : t / L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  refine ⟨U, Φ, hU, hbase, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact AnalyticAt.comp (g := Ψ) (f := fun q : (ℝ × Plane) × ℝ => (q.1, q.2 / L))
      (x := p) (hΨ (p.1, p.2 / L) ⟨hp.1, hnorm hp.2⟩)
      (analyticAt_fst.prod (analyticAt_snd.div_const (c := L)))
  · intro μ x hx
    simpa [Φ] using hinitial μ x hx
  · intro μ x hx t ht
    have htime : HasDerivAt (fun s : ℝ => s / L) L⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const L
    have h := (hode μ x hx (t / L) (hnorm ht)).scomp t htime
    simpa [Φ, Function.comp_def, smul_smul, hL.ne'] using h
  · intro t ht
    have hbaseEq := rotation_transfer_eq_base hz (hinitial 0 (z 0) hbase)
      (hode 0 (z 0) hbase) (hnorm ht)
    simpa [Φ, mul_div_cancel₀, hL.ne'] using hbaseEq

#print axioms exists_analytic_rotation_transfer
#print axioms rotation_transfer_eq_base
#print axioms exists_analytic_rotation_flow

end Hilbert16.BoxKernels
