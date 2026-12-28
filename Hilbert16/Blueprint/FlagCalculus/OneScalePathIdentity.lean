import Hilbert16.Blueprint.FlagCalculus.OneScalePathIdentityGoal
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The free logarithm on a one-scale root band -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

private theorem isPreconnected_bandDomain {sign : Bool} (B : BandRoom sign)
    (hzero : ∀ u, B.start < u → B.lower u < 0 ∧ 0 < B.upper u) :
    IsPreconnected B.domain := by
  let S : Set (ℝ × ℝ) := Ioi B.start ×ˢ Ioo (0 : ℝ) 1
  let φ : ℝ × ℝ → ℂ := fun p =>
    (p.1 : ℂ) + Complex.I *
      ((lateralSign sign *
        (B.lower p.1 + p.2 * (B.upper p.1 - B.lower p.1)) : ℝ) : ℂ)
  have hsignsq : lateralSign sign * lateralSign sign = 1 := by
    cases sign <;> simp [lateralSign]
  have hwidth : ∀ u, B.start < u → 0 < B.upper u - B.lower u := by
    intro u hu
    linarith [(hzero u hu).1, (hzero u hu).2]
  have hlower : ContinuousOn B.lower (Ioi B.start) :=
    B.continuous_lower.continuousOn
  have hupper : ContinuousOn B.upper (Ioi B.start) :=
    B.continuous_upper.continuousOn
  have hfst : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) S :=
    Complex.continuous_ofReal.continuousOn.comp' continuous_fst.continuousOn
      (by intro p hp; exact Set.mem_univ _)
  have hl : ContinuousOn (fun p : ℝ × ℝ => (B.lower p.1 : ℂ)) S := by
    exact Complex.continuous_ofReal.continuousOn.comp'
      (hlower.comp' continuous_fst.continuousOn (by intro p hp; exact hp.1))
      (by intro p hp; exact Set.mem_univ _)
  have hu : ContinuousOn (fun p : ℝ × ℝ => (B.upper p.1 : ℂ)) S := by
    exact Complex.continuous_ofReal.continuousOn.comp'
      (hupper.comp' continuous_fst.continuousOn (by intro p hp; exact hp.1))
      (by intro p hp; exact Set.mem_univ _)
  have ht : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ)) S :=
    Complex.continuous_ofReal.continuousOn.comp' continuous_snd.continuousOn
      (by intro p hp; exact Set.mem_univ _)
  have hφ : ContinuousOn φ S := by
    have hinner : ContinuousOn
        (fun p : ℝ × ℝ => lateralSign sign *
          (B.lower p.1 + p.2 * (B.upper p.1 - B.lower p.1))) S := by
      exact (hlower.comp' continuous_fst.continuousOn (by intro p hp; exact hp.1)).add
        (continuous_snd.continuousOn.mul
          ((hupper.sub hlower).comp' continuous_fst.continuousOn
            (by intro p hp; exact hp.1))) |>.const_mul (lateralSign sign)
    exact hfst.add (continuousOn_const.mul
      (Complex.continuous_ofReal.continuousOn.comp' hinner
        (by intro p hp; exact Set.mem_univ _)))
  have himage : φ '' S = B.domain := by
    ext z
    constructor
    · rintro ⟨⟨u, t⟩, hp, rfl⟩
      change u ∈ Ioi B.start ∧ t ∈ Ioo (0 : ℝ) 1 at hp
      rcases hp with ⟨hu, ht⟩
      have hzre : (φ (u, t)).re = u := by simp [φ]
      have hzim : (φ (u, t)).im = lateralSign sign *
          (B.lower u + t * (B.upper u - B.lower u)) := by
        simp [φ]
      have hzheight : signedHeight sign (φ (u, t)) =
          B.lower u + t * (B.upper u - B.lower u) := by
        rw [signedHeight, hzim]
        rw [← mul_assoc, hsignsq, one_mul]
      change B.start < (φ (u, t)).re ∧ B.lower (φ (u, t)).re <
        signedHeight sign (φ (u, t)) ∧ signedHeight sign (φ (u, t)) <
        B.upper (φ (u, t)).re
      rw [hzre, hzheight]
      constructor
      · exact hu
      · constructor
        · nlinarith [hwidth u hu, ht.1]
        · nlinarith [hwidth u hu, ht.2]
    · intro hz
      change B.start < z.re ∧ B.lower z.re < signedHeight sign z ∧
        signedHeight sign z < B.upper z.re at hz
      rcases hz with ⟨hu, hlow, hupp⟩
      have hwd := hwidth z.re hu
      let t : ℝ := (signedHeight sign z - B.lower z.re) /
        (B.upper z.re - B.lower z.re)
      have ht : t ∈ Ioo (0 : ℝ) 1 := by
        constructor
        · dsimp [t]
          exact div_pos (by linarith) hwd
        · dsimp [t]
          apply (div_lt_one hwd).2
          linarith
      refine ⟨(z.re, t), ⟨hu, ht⟩, ?_⟩
      apply Complex.ext
      · simp [φ]
      · have hzheight : signedHeight sign z = B.lower z.re + t *
          (B.upper z.re - B.lower z.re) := by
          dsimp [t]
          field_simp
          ring
        have him : (φ (z.re, t)).im = lateralSign sign *
            (B.lower z.re + t * (B.upper z.re - B.lower z.re)) := by
          simp [φ]
        rw [him, ← hzheight, signedHeight]
        rw [← mul_assoc, hsignsq, one_mul]
  rw [← himage]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image φ hφ

private theorem rootRay_domain_bounds {P : FreePath singleFreeSignature}
    (G : AngularGeometry P) (sign : Bool) (u : ℝ)
    (hu : (G.room sign 0).start < u) :
    (G.room sign 0).lower u < 0 ∧ 0 < (G.room sign 0).upper u := by
  have h := G.root_ray 0 rfl sign u hu
  simpa [BandRoom.domain, signedHeight] using h.2

private theorem oneScale_freeLog_real {P : FreePath singleFreeSignature}
    (u : ℝ) (hu : P.start < u) :
    P.freeLog (u : ℂ) 0 = Complex.exp (u : ℂ) := by
  have hnode : singleFreeSignature.freeNode (0 : Fin 1) = P.smallestNode :=
    Subsingleton.elim _ _
  have hreal := P.free_agreement 0 u hu
  rw [hnode, P.smallest_log u hu] at hreal
  apply Complex.ext
  · simpa only [Complex.exp_ofReal_re] using hreal.symm
  · simp [P.freeLog_real u hu 0]

/-- On the one-node root band, the original free logarithm is the exponential.
The real ray fixes the value, and the whole band is connected to that ray. -/
theorem one_scale_path_identity_proof : OneScalePathIdentityStatement := by
  intro P G sign z hz
  let B := G.room sign 0
  have hstart : B.start = G.commonStart := by
    exact G.common_start sign 0
  have hPstart : P.start ≤ B.start := by
    rw [hstart]
    exact G.path_start
  have hzero : ∀ u, B.start < u → B.lower u < 0 ∧ 0 < B.upper u := by
    intro u hu
    exact rootRay_domain_bounds G sign u (by simpa [B] using hu)
  have hconn : IsPreconnected B.domain := isPreconnected_bandDomain B hzero
  have hf : AnalyticOnNhd ℂ (fun w => P.freeLog w 0) B.domain := by
    intro w hw
    exact analyticAt_pi_iff.1
      (P.freeLog_analytic w (G.path_domain sign 0 (by simpa [B] using hw))) 0
  have hg : AnalyticOnNhd ℂ Complex.exp B.domain := by
    intro w hw
    exact analyticAt_cexp
  let u₀ : ℝ := B.start + 1
  have hu₀ : B.start < u₀ := by dsimp [u₀]; linarith
  have hu₀P : P.start < u₀ := hPstart.trans_lt hu₀
  have h₀ : (u₀ : ℂ) ∈ B.domain := by
    have h := G.root_ray 0 rfl sign u₀ hu₀
    simpa [B] using h
  have hclosure : (u₀ : ℂ) ∈ closure
      ({w : ℂ | P.freeLog w 0 = Complex.exp w} \ {(u₀ : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ : ℝ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hδle : δ ≤ ε / 2 := min_le_left _ _
    let v : ℝ := u₀ + δ
    have hv : B.start < v := by dsimp [v]; linarith
    have hvalue := oneScale_freeLog_real (P := P) v (hPstart.trans_lt hv)
    have hneq : (v : ℂ) ≠ (u₀ : ℂ) := by
      intro heq
      have : v = u₀ := by exact_mod_cast heq
      dsimp [v] at this
      linarith
    have hdist : dist (u₀ : ℂ) (v : ℂ) < ε := by
      rw [dist_eq_norm, ← Complex.ofReal_sub]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      rw [show u₀ - v = -δ by dsimp [v]; ring, abs_neg, abs_of_pos hδ]
      dsimp [δ]
      linarith
    refine ⟨(v : ℂ), ⟨hvalue, hneq⟩, hdist⟩
  have hEq : EqOn (fun w => P.freeLog w 0) Complex.exp B.domain :=
    hf.eqOn_of_preconnected_of_mem_closure hg hconn h₀ hclosure
  exact hEq (by simpa [B] using hz)

#print axioms one_scale_path_identity_proof

end Hilbert16.Blueprint
