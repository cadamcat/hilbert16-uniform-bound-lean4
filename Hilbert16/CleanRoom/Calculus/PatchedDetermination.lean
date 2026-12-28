import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ColumnPatch
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Determinations with a corrected background

The logarithms of a band determination are functions of the free logarithms and of the background at the same point. A
compactly supported correction of the background which vanishes to the first order on the real ray keeps the regular
data of a trial background, and its defect vanishes on the real ray.
Source: `02-flags.tex:352–364,389–407`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open scoped Topology ContDiff

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Two determinations over paths with one free logarithm at a point, whose backgrounds from a node on agree there,
have the same logarithms from this node on. Source: `02-flags.tex:352–364`. -/
theorem logarithm_eq_of_background {Q : FreePath F} {D : BandDetermination P} {D' : BandDetermination Q} {z : ℂ}
    (inside : z ∈ D.domain) (inside' : z ∈ D'.domain) (free : P.freeLog z = Q.freeLog z) {j : Fin m}
    (same : ∀ i, j ≤ i → D.background z i = D'.background z i) :
    ∀ i, j ≤ i → D.logarithm i z = D'.logarithm i z := by
  suffices step : ∀ (d : ℕ) (i : Fin m), m - i.val = d → j ≤ i → D.logarithm i z = D'.logarithm i z from
    fun i hi => step _ i rfl hi
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i depth hi
    by_cases node : i ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := node
      rw [D.free_identity z inside, D'.free_identity z inside', free]
    · rw [D.dependency_identity z inside i node, D'.dependency_identity z inside' i node, same i hi]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases later : i < l
      · rw [ih (m - l.val) (by have := Fin.lt_def.mp later; omega) l rfl (hi.trans later.le)]
      · rw [F.triangular i l (not_lt.mp later)]
        simp

/-- The defect of a corrected background vanishes on the real ray. Source: `02-flags.tex:352–364,401–405`. -/
theorem patched_defect {β E : ℂ → ComplexSpace m} (smooth : ContDiff ℝ ∞ β) (smoothE : ContDiff ℝ ∞ E)
    (compact : HasCompactSupport E) (flat : ∀ u : ℝ, fderiv ℝ E u = 0) (i : Fin m) {R : Set ℂ}
    (old : ∃ c : ℝ, ∀ z ∈ R, ‖fderiv ℝ (fun w => β w i) z 1 + Complex.I * fderiv ℝ (fun w => β w i) z Complex.I‖ ≤
      c * |z.im|) :
    ∃ c : ℝ, ∀ z ∈ R, ‖fderiv ℝ (fun w => (β w + E w) i) z 1 +
      Complex.I * fderiv ℝ (fun w => (β w + E w) i) z Complex.I‖ ≤ c * |z.im| := by
  obtain ⟨c, old⟩ := old
  obtain ⟨L, lipschitz⟩ := (compact.fderiv ℝ).exists_bound_of_continuous (f := fderiv ℝ E)
    (smoothE.continuous_fderiv (by simp)) |>.elim fun _ _ =>
      ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1) (compact.fderiv ℝ)
        (smoothE.fderiv_right (m := 1) (by norm_cast)) one_ne_zero
  refine ⟨c + 2 * L, fun z hz => ?_⟩
  have size : ‖fderiv ℝ E z‖ ≤ L * |z.im| := by
    have h := lipschitz.dist_le_mul z (z.re : ℂ)
    rw [dist_eq_norm, flat, sub_zero, dist_eq_norm] at h
    have e : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rwa [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  have dβ : HasFDerivAt (fun w => β w i) (fderiv ℝ (fun w => β w i) z) z :=
    (((contDiff_apply ℝ ℂ i).comp smooth).differentiable (by simp) z).hasFDerivAt
  have dE : HasFDerivAt (fun w => E w i) ((ContinuousLinearMap.proj (R := ℝ) i : ComplexSpace m →L[ℝ] ℂ).comp (fderiv ℝ E z)) z :=
    (ContinuousLinearMap.proj (R := ℝ) i : ComplexSpace m →L[ℝ] ℂ).hasFDerivAt.comp z
      ((smoothE.differentiable (by simp)) z).hasFDerivAt
  have part (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ E z v i‖ ≤ L * |z.im| := by
    refine (norm_le_pi_norm (fderiv ℝ E z v) i).trans (((fderiv ℝ E z).le_opNorm v).trans ?_)
    rw [hv, mul_one]
    exact size
  have sum := (dβ.add dE).fderiv
  change fderiv ℝ (fun w => (β w + E w) i) z = _ at sum
  rw [sum]
  have e₁ := part 1 (by simp)
  have e₂ := part Complex.I (by simp)
  have split : (fderiv ℝ (fun w => β w i) z + (ContinuousLinearMap.proj (R := ℝ) i : ComplexSpace m →L[ℝ] ℂ).comp (fderiv ℝ E z)) 1 +
      Complex.I * (fderiv ℝ (fun w => β w i) z + (ContinuousLinearMap.proj (R := ℝ) i : ComplexSpace m →L[ℝ] ℂ).comp (fderiv ℝ E z)) Complex.I =
      (fderiv ℝ (fun w => β w i) z 1 + Complex.I * fderiv ℝ (fun w => β w i) z Complex.I) +
        (fderiv ℝ E z 1 i + Complex.I * fderiv ℝ E z Complex.I i) := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    ring
  rw [split]
  refine (norm_add_le _ _).trans ?_
  have second : ‖fderiv ℝ E z 1 i + Complex.I * fderiv ℝ E z Complex.I i‖ ≤ 2 * L * |z.im| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  calc _ ≤ c * |z.im| + 2 * L * |z.im| := add_le_add (old z hz) second
    _ = _ := by ring

/-- The regular data of a trial background survive a correction which vanishes to the first order on the real ray.
Source: `02-flags.tex:352–364`. -/
theorem TrialBackground.patched {D D' : BandDetermination P} {E : ℂ → ComplexSpace m} {u M c width : ℝ}
    (old : TrialBackground P D u M width) (smooth : ContDiff ℝ ∞ D.background) (smoothE : ContDiff ℝ ∞ E)
    (whole : D'.domain = univ) (background : D'.background = fun z => D.background z + E z)
    (bound : ∀ (u t : ℝ) i, ∀ r ≤ 2, ‖iteratedDeriv r (fun w : ℝ => E ((u : ℂ) + Complex.I * (w : ℂ)) i) t‖ ≤ c)
    (flat : ∀ u : ℝ, E u = 0 ∧ fderiv ℝ E u = 0) : TrialBackground P D' u (M + c) width := by
  have line : ContDiff ℝ ∞ fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have vertical {f : ℂ → ComplexSpace m} (h : ContDiff ℝ ∞ f) (i : Fin m) :
      ContDiff ℝ ∞ fun w : ℝ => f ((u : ℂ) + Complex.I * (w : ℂ)) i := ((contDiff_apply ℝ ℂ i).comp h).comp line
  have split (i : Fin m) : (fun w : ℝ => D'.background ((u : ℂ) + Complex.I * (w : ℂ)) i) =
      (fun w : ℝ => D.background ((u : ℂ) + Complex.I * (w : ℂ)) i) + fun w : ℝ => E ((u : ℂ) + Complex.I * (w : ℂ)) i := by
    funext w
    rw [background]
    rfl
  refine ⟨fun w _ => by rw [whole]; exact mem_univ _, fun i w hw r h₁ h₂ => ?_, fun i => ?_, fun i => ?_⟩
  · rw [split i, iteratedDeriv_add (((vertical smooth i).of_le (by exact_mod_cast le_top)).contDiffAt)
      (((vertical smoothE i).of_le (by exact_mod_cast le_top)).contDiffAt)]
    exact (norm_add_le _ _).trans (add_le_add (old.jets i w hw r h₁ h₂) (bound u w i r h₂))
  · rw [background]
    change D.background (u : ℂ) i + E (u : ℂ) i = _
    rw [(flat u).1, old.value i]
    simp
  · have zero : (u : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = (u : ℂ) := by simp
    have dE : HasDerivAt (fun w : ℝ => E ((u : ℂ) + Complex.I * (w : ℂ)) i) 0 0 := by
      have h : HasFDerivAt (fun z => E z i) ((ContinuousLinearMap.proj (R := ℝ) i : ComplexSpace m →L[ℝ] ℂ).comp (fderiv ℝ E u))
          ((u : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
        rw [zero]
        exact (ContinuousLinearMap.proj (R := ℝ) i : ComplexSpace m →L[ℝ] ℂ).hasFDerivAt.comp (u : ℂ)
          ((smoothE.differentiable (by simp)) _).hasFDerivAt
      have l : HasDerivAt (fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) Complex.I 0 := by
        have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add (u : ℂ)
        simpa using h
      have h' := h.comp_hasDerivAt 0 l
      rw [(flat u).2, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_apply] at h'
      exact h'
    have dD := ((vertical smooth i).differentiable (by simp) 0).hasDerivAt
    rw [split i, (dD.add dE).deriv, add_zero]
    exact old.first i

#print axioms logarithm_eq_of_background
#print axioms patched_defect
#print axioms TrialBackground.patched

end Hilbert16.CleanRoom
