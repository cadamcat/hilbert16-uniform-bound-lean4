import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Challenge
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
noncomputable section

namespace Hilbert16.Scaling

open Set
open Hilbert16.Blueprint

private abbrev scaleVars (r : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  fun i => MvPolynomial.C r * MvPolynomial.X i

private lemma eval₂_scaleVars_monomial (r : ℝ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    MvPolynomial.eval₂ MvPolynomial.C (scaleVars r) (MvPolynomial.monomial s c) =
      MvPolynomial.monomial s (c * r ^ s.sum (fun _ e => e)) := by
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.monomial_eq]
  have hprod :
      s.prod (fun n e => (MvPolynomial.C r * MvPolynomial.X n) ^ e) =
        MvPolynomial.C (r ^ s.sum (fun _ e => e)) *
          s.prod (fun n e => MvPolynomial.X n ^ e) := by
    simp only [Finsupp.prod]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp [Finsupp.sum]
  simp only [scaleVars]
  rw [hprod]
  rw [← mul_assoc, ← MvPolynomial.C_mul]

private lemma support_eval₂_scaleVars_subset (r : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.eval₂ MvPolynomial.C (scaleVars r) p).support ⊆ p.support := by
  have heval :
      MvPolynomial.eval₂ MvPolynomial.C (scaleVars r) p =
        ∑ s ∈ p.support,
          MvPolynomial.monomial s (p.coeff s * r ^ s.sum (fun _ e => e)) := by
    calc
      MvPolynomial.eval₂ MvPolynomial.C (scaleVars r) p =
          MvPolynomial.eval₂ MvPolynomial.C (scaleVars r)
            (∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s)) :=
          congrArg _ (MvPolynomial.as_sum p)
      _ = _ := by
        change (MvPolynomial.eval₂Hom MvPolynomial.C (scaleVars r)) _ = _
        rw [map_sum]
        simp only [MvPolynomial.coe_eval₂Hom, eval₂_scaleVars_monomial]
  rw [heval]
  refine (MvPolynomial.support_sum).trans ?_
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨s, hs, hxs⟩
  have hx' : x = s := by
    exact Finset.mem_singleton.mp
      (MvPolynomial.support_monomial_subset (s := s)
        (a := p.coeff s * r ^ s.sum (fun _ e => e)) hxs)
  simpa [hx'] using hs

private lemma totalDegree_eval₂_scaleVars_le (r : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.eval₂ MvPolynomial.C (scaleVars r) p).totalDegree ≤ p.totalDegree := by
  exact MvPolynomial.totalDegree_le_of_support_subset (support_eval₂_scaleVars_subset r p)

private lemma totalDegree_scaleComponent_le (r : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.C r⁻¹ * MvPolynomial.eval₂ MvPolynomial.C (scaleVars r) p).totalDegree ≤
      p.totalDegree := by
  calc
    (MvPolynomial.C r⁻¹ * MvPolynomial.eval₂ MvPolynomial.C (scaleVars r) p).totalDegree ≤
        (MvPolynomial.C r⁻¹).totalDegree +
          (MvPolynomial.eval₂ MvPolynomial.C (scaleVars r) p).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ p.totalDegree := by
      simpa using totalDegree_eval₂_scaleVars_le r p

private def coordinates (z : Plane) : Fin 2 → ℝ :=
  fun i => if i = 0 then z.1 else z.2

private def scaleHomeomorph (r : ℝ) (hr : r ≠ 0) : Plane ≃ₜ Plane :=
  Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr)

private lemma inverseScale_zero_smul (r : ℝ) :
    inverseScale (0 : Plane) r = fun z => r⁻¹ • z := by
  funext z
  ext <;> simp [inverseScale, div_eq_mul_inv, smul_eq_mul, mul_comm]

private lemma inverseScale_zero_homeo (r : ℝ) (hr : r ≠ 0) :
    inverseScale (0 : Plane) r = scaleHomeomorph r hr := by
  funext z
  rw [inverseScale_zero_smul r]
  simp only [scaleHomeomorph, Homeomorph.smulOfNeZero_apply]

private lemma eval_scaleVars (r : ℝ) (p : MvPolynomial (Fin 2) ℝ) (u : Plane) :
    MvPolynomial.eval (coordinates u) (MvPolynomial.eval₂ MvPolynomial.C (scaleVars r) p) =
      MvPolynomial.eval (coordinates (r • u)) p := by
  rw [MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval (coordinates u)).comp MvPolynomial.C = RingHom.id ℝ := by
    ext c
    simp
  rw [hcomp, MvPolynomial.eval₂_id]
  have hargs : (fun s => MvPolynomial.eval (coordinates u) (scaleVars r s)) =
      coordinates (r • u) := by
    funext i
    simp [scaleVars, coordinates, smul_eq_mul]
  rw [hargs]

private lemma eval_rescaleComponent (r : ℝ) (p : MvPolynomial (Fin 2) ℝ) (u : Plane) :
    MvPolynomial.eval (coordinates u)
        (MvPolynomial.C r⁻¹ * MvPolynomial.eval₂ MvPolynomial.C
          (fun i => MvPolynomial.C 0 + MvPolynomial.C r * MvPolynomial.X i) p) =
      r⁻¹ * MvPolynomial.eval (coordinates (r • u)) p := by
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C]
  have heval : MvPolynomial.eval (coordinates u)
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun i => MvPolynomial.C 0 + MvPolynomial.C r * MvPolynomial.X i) p) =
      MvPolynomial.eval (coordinates (r • u)) p := by
    simp only [MvPolynomial.C_0, zero_add]
    exact eval_scaleVars r p u
  exact congrArg (fun x : ℝ => r⁻¹ * x) heval

private lemma rescaleP_zero (V : PolynomialVectorField) (r : ℝ) :
    (rescale V (0 : Plane) r).P = MvPolynomial.C r⁻¹ *
      MvPolynomial.eval₂ MvPolynomial.C
        (fun i => MvPolynomial.C 0 + MvPolynomial.C r * MvPolynomial.X i) V.P := by
  simp [rescale]

private lemma rescaleQ_zero (V : PolynomialVectorField) (r : ℝ) :
    (rescale V (0 : Plane) r).Q = MvPolynomial.C r⁻¹ *
      MvPolynomial.eval₂ MvPolynomial.C
        (fun i => MvPolynomial.C 0 + MvPolynomial.C r * MvPolynomial.X i) V.Q := by
  simp [rescale]

private lemma rescale_toFun_zero (V : PolynomialVectorField) (r : ℝ) (u : Plane) :
    (rescale V (0 : Plane) r).toFun u = r⁻¹ • V.toFun (r • u) := by
  cases V with
  | mk P Q =>
    change (MvPolynomial.eval (coordinates u) (rescale ⟨P, Q⟩ (0 : Plane) r).P,
        MvPolynomial.eval (coordinates u) (rescale ⟨P, Q⟩ (0 : Plane) r).Q) =
      r⁻¹ • (MvPolynomial.eval (coordinates (r • u)) P,
        MvPolynomial.eval (coordinates (r • u)) Q)
    rw [rescaleP_zero, rescaleQ_zero]
    exact Prod.ext (eval_rescaleComponent r P u) (eval_rescaleComponent r Q u)

private lemma hasDerivAt_smul_plane {z : ℝ → Plane} {v : Plane} {t : ℝ}
    (hz : HasDerivAt z v t) (r : ℝ) :
    HasDerivAt (fun s => r • z s) (r • v) t := by
  have hz' := hz.hasFDerivAt
  have hfst : HasDerivAt (fun s => (z s).1) v.1 t := by
    simpa using hz'.fst.hasDerivAt
  have hsnd : HasDerivAt (fun s => (z s).2) v.2 t := by
    simpa using hz'.snd.hasDerivAt
  have hpair := (hfst.const_smul r).prodMk (hsnd.const_smul r)
  exact hpair

private lemma periodicOrbit_inverseScale (V : PolynomialVectorField) (r : ℝ)
    (hr : r ≠ 0) (C : Set Plane) (hC : IsPeriodicOrbit V C) :
    IsPeriodicOrbit (rescale V (0 : Plane) r) (inverseScale (0 : Plane) r '' C) := by
  rcases hC with ⟨z, T, hz, hT, hperiodic, hnonconstant, hCeq⟩
  refine ⟨fun t => inverseScale (0 : Plane) r (z t), T, ?_, hT, ?_, ?_, ?_⟩
  · intro t
    simpa [inverseScale_zero_smul, rescale_toFun_zero, smul_smul, hr] using
      hasDerivAt_smul_plane (hz t) (r⁻¹)
  · intro t
    exact congrArg (inverseScale (0 : Plane) r) (hperiodic t)
  · rcases hnonconstant with ⟨s, t, hst⟩
    refine ⟨s, t, ?_⟩
    intro heq
    apply hst
    rw [inverseScale_zero_homeo r hr] at heq
    exact (scaleHomeomorph r hr).injective heq
  · calc
      inverseScale (0 : Plane) r '' C = inverseScale (0 : Plane) r '' Set.range z :=
        congrArg _ hCeq
      _ = Set.range (fun t => inverseScale (0 : Plane) r (z t)) := (Set.range_comp' _ _).symm

private lemma periodicOrbit_scale (V : PolynomialVectorField) (r : ℝ)
    (hr : r ≠ 0) (C : Set Plane) (hC : IsPeriodicOrbit (rescale V (0 : Plane) r) C) :
    IsPeriodicOrbit V ((scaleHomeomorph r hr).symm '' C) := by
  rcases hC with ⟨z, T, hz, hT, hperiodic, hnonconstant, hCeq⟩
  let H := scaleHomeomorph r hr
  refine ⟨fun t => H.symm (z t), T, ?_, hT, ?_, ?_, ?_⟩
  · intro t
    simpa [H, scaleHomeomorph, rescale_toFun_zero, Homeomorph.smulOfNeZero_symm_apply,
      smul_smul, hr] using hasDerivAt_smul_plane (hz t) r
  · intro t
    exact congrArg H.symm (hperiodic t)
  · rcases hnonconstant with ⟨s, t, hst⟩
    refine ⟨s, t, ?_⟩
    intro heq
    apply hst
    exact H.symm.injective heq
  · calc
      H.symm '' C = H.symm '' Set.range z := congrArg _ hCeq
      _ = Set.range (fun t => H.symm (z t)) := (Set.range_comp' _ _).symm

private lemma limitCycle_inverseScale (V : PolynomialVectorField) (r : ℝ)
    (hr : r ≠ 0) (C : Set Plane) (hC : IsLimitCycle V C) :
    IsLimitCycle (rescale V (0 : Plane) r) (inverseScale (0 : Plane) r '' C) := by
  rcases hC with ⟨hperiodic, U, hUopen, hCsub, hunique⟩
  let H := scaleHomeomorph r hr
  refine ⟨periodicOrbit_inverseScale V r hr C hperiodic, ?_⟩
  refine ⟨inverseScale (0 : Plane) r '' U, ?_, Set.image_mono hCsub, ?_⟩
  · rw [inverseScale_zero_homeo r hr]
    exact H.isOpenMap U hUopen
  · intro D hDperiodic hDsub
    have hDold : IsPeriodicOrbit V (H.symm '' D) :=
      periodicOrbit_scale V r hr D hDperiodic
    have hDoldsub : H.symm '' D ⊆ U := by
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      rcases hDsub hy with ⟨u, hu, hyEq⟩
      rw [inverseScale_zero_homeo r hr] at hyEq
      have hxEq : H.symm y = u := by
        rw [← hyEq]
        exact H.symm_apply_apply u
      rw [hxEq]
      exact hu
    have hEq : H.symm '' D = C := hunique (H.symm '' D) hDold hDoldsub
    have himage : H '' (H.symm '' D) = D := by
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨H.symm x, ⟨x, hx, rfl⟩, H.apply_symm_apply x⟩
    calc
      D = H '' (H.symm '' D) := himage.symm
      _ = H '' C := by rw [hEq]
      _ = inverseScale (0 : Plane) r '' C := by rw [inverseScale_zero_homeo r hr]

private lemma limitCycle_compact {V : PolynomialVectorField} {C : Set Plane}
    (hC : IsLimitCycle V C) : IsCompact C := by
  rcases hC.1 with ⟨z, T, hz, hT, hperiodic, _, hCeq⟩
  have hzcont : Continuous z :=
    continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  rw [hCeq]
  exact hperiodic.compact_of_continuous hT.ne' hzcont

end Hilbert16.Scaling

namespace Hilbert16.Blueprint.Packages

open Set Hilbert16.Scaling

theorem finite_selection_scaling_proof : Hilbert16.Blueprint.FiniteSelectionScaling := by
  classical
  intro d V S hV hS
  let K : Set Hilbert16.Plane := ⋃ C ∈ (S : Set (Set Hilbert16.Plane)), C
  have hKcompact : IsCompact K := by
    dsimp [K]
    apply S.isCompact_biUnion
    intro C hC
    exact limitCycle_compact (hS C hC)
  obtain ⟨B, hBpos, hBnorm⟩ := hKcompact.isBounded.exists_pos_norm_le
  let R : ℝ := B + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith
  have hscaledSquare : ∀ C ∈ S,
      inverseScale (0 : Hilbert16.Plane) R '' C ⊆ Hilbert16.Blueprint.square := by
    intro C hC w hw
    rcases hw with ⟨y, hy, rfl⟩
    have hyK : y ∈ K := by
      exact Set.mem_iUnion₂.2 ⟨C, hC, hy⟩
    have hyNorm := hBnorm y hyK
    have hfst : |y.1| ≤ ‖y‖ := by
      simpa [Prod.norm_def] using (le_max_left ‖y.1‖ ‖y.2‖)
    have hsnd : |y.2| ≤ ‖y‖ := by
      simpa [Prod.norm_def] using (le_max_right ‖y.1‖ ‖y.2‖)
    have hfstR : |y.1| < R := by
      calc
        |y.1| ≤ ‖y‖ := hfst
        _ ≤ B := hyNorm
        _ < R := by dsimp [R]; linarith
    have hsndR : |y.2| < R := by
      calc
        |y.2| ≤ ‖y‖ := hsnd
        _ ≤ B := hyNorm
        _ < R := by dsimp [R]; linarith
    have hfstDiv : |(y.1 - (0 : ℝ)) / R| < 1 := by
      simpa [abs_div, abs_of_pos hR] using (div_lt_one hR).2 hfstR
    have hsndDiv : |(y.2 - (0 : ℝ)) / R| < 1 := by
      simpa [abs_div, abs_of_pos hR] using (div_lt_one hR).2 hsndR
    change |(y.1 - (0 : ℝ)) / R| < 1 ∧ |(y.2 - (0 : ℝ)) / R| < 1
    exact ⟨hfstDiv, hsndDiv⟩
  have hdegree : (Hilbert16.Blueprint.rescale V (0 : Hilbert16.Plane) R).DegreeLE d := by
    constructor
    · calc
        (Hilbert16.Blueprint.rescale V (0 : Hilbert16.Plane) R).P.totalDegree ≤ V.P.totalDegree := by
          simpa [Hilbert16.Blueprint.rescale, scaleVars] using totalDegree_scaleComponent_le R V.P
        _ ≤ d := hV.1
    · calc
        (Hilbert16.Blueprint.rescale V (0 : Hilbert16.Plane) R).Q.totalDegree ≤ V.Q.totalDegree := by
          simpa [Hilbert16.Blueprint.rescale, scaleVars] using totalDegree_scaleComponent_le R V.Q
        _ ≤ d := hV.2
  refine ⟨(0 : Hilbert16.Plane), R, hR, hdegree, ?_, ?_⟩
  · have hinjective : Function.Injective (inverseScale (0 : Hilbert16.Plane) R) := by
      rw [inverseScale_zero_homeo R hR.ne']
      exact (scaleHomeomorph R hR.ne').injective
    exact hinjective.image_injective
  · intro C hC
    exact ⟨limitCycle_inverseScale V R hR.ne' C (hS C hC), hscaledSquare C hC⟩

end Hilbert16.Blueprint.Packages

end
