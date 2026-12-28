import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.GoodPhase
/-! # The common free phase through an entering band

For a free logarithm the phases on successive rooms are restrictions of
one function. Its phase increases from the real ray to its own good
contour even if the earlier contours of two tests are chosen separately.
Source: `02-flags.tex:352–364,581–619`; `03-separation.tex:115–118`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- The real ray to a good height is covered by rooms up to that band. -/
theorem AngularGeometry.cover_to_good (G : AngularGeometry P) (sign : Bool) {u v : ℝ}
    (past : G.commonStart < u) (v0 : 0 ≤ v) (j : Fin m) (below : v ≤ (G.room sign j).good u) :
    ∃ i ≤ j, atHeight sign u v ∈ (G.room sign i).domain := by
  let claim (j : Fin m) := v ≤ (G.room sign j).good u → ∃ i ≤ j, atHeight sign u v ∈ (G.room sign i).domain
  suffices claim j from this below
  refine (wellFounded_lt (α := Fin m)).induction (C := claim) j ?_
  intro j ih below
  have started : (G.room sign j).start < u := (G.common_start sign j).trans_lt past
  by_cases low : (G.room sign j).lower u < v
  · have upper := ((atHeight_mem_band_iff _ _ _).mp (good_height_mem_band (G.room sign j) started)).2.2
    exact ⟨j, le_rfl, (atHeight_mem_band_iff _ _ _).mpr ⟨started, low, below.trans_lt upper⟩⟩
  · by_cases root : j.val = 0
    · have h := (G.root_ray j root sign u started).2.1
      simp only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re] at h
      exact False.elim (low (h.trans_le v0))
    · have pos := Nat.pos_of_ne_zero root
      let i : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hi : i < j := Fin.lt_def.mpr (by dsimp [i]; omega)
      have before : v ≤ (G.room sign i).good u := by
        have h := le_of_not_gt low
        rw [G.entering_boundary sign j pos u past] at h
        have width := (G.room sign i).collar_positive u ((G.common_start sign i).trans_lt past)
        change v ≤ (G.room sign i).good u - (G.room sign i).collarWidth u at h
        linarith
      obtain ⟨a, ha, hmem⟩ := ih i hi before
      exact ⟨a, ha.trans hi.le, hmem⟩

/-- The free phase is strictly increasing on the whole vertical segment
from the real ray to its own good contour. -/
theorem AngularGeometry.freePhase_strictMonoOn (G : AngularGeometry P) (sign : Bool) {u : ℝ}
    (past : G.commonStart < u) (err : G.error.value u < 1) (l : Fin k) :
    StrictMonoOn (fun v => lateralSign sign * (P.freeLog (atHeight sign u v) l).im)
      (Icc 0 ((G.room sign (F.freeNode l)).good u)) := by
  let j := F.freeNode l
  let phase (v : ℝ) := lateralSign sign * (P.freeLog (atHeight sign u v) l).im
  have derivative (v : ℝ) (hv : v ∈ Icc 0 ((G.room sign j).good u)) :
      ∃ d > 0, HasDerivAt phase d v := by
    obtain ⟨i, hi, hz⟩ := AngularGeometry.cover_to_good G sign past hv.1 j hv.2
    let D := G.determination sign i
    let z := atHeight sign u v
    let d := fderiv ℝ (fun w => (D.logarithm j w).im) z Complex.I
    have inside : z ∈ D.domain := G.domain_inside sign i hz
    have speed := G.angular_speed sign i j z hi hz
    have zre : z.re = u := atHeight_re sign u v
    change |d - P.rate j z.re| ≤ G.error.value z.re * P.rate j z.re at speed
    rw [zre] at speed
    have rate := G.rates_positive sign j u ((G.common_start sign j).trans_lt past)
    have d0 : 0 < d := by nlinarith [(abs_le.mp speed).1, mul_lt_mul_of_pos_right err rate]
    have continuous : Continuous (atHeight sign u) := by unfold atHeight; fun_prop
    have eventually : phase =ᶠ[𝓝 v] signedPhase G sign i j u := by
      filter_upwards [continuous.continuousAt.eventually (D.domain_open.mem_nhds inside)] with t ht
      change lateralSign sign * (P.freeLog (atHeight sign u t) l).im =
        lateralSign sign * (D.logarithm j (atHeight sign u t)).im
      rw [D.free_identity _ ht l]
    exact ⟨d, d0, (hasDerivAt_signedPhase G (l := j) hz).congr_of_eventuallyEq eventually⟩
  change StrictMonoOn phase (Icc 0 ((G.room sign j).good u))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro v hv
    obtain ⟨d, _, h⟩ := derivative v hv
    exact h.continuousAt.continuousWithinAt
  · intro v hv
    obtain ⟨d, d0, h⟩ := derivative v (interior_subset hv)
    rwa [h.deriv]

/-- At the same rate and angle, tests with the same free logarithms have
the same good height at a free node. This uses all the earlier rooms of
each test up to that height and does not require the earlier contours to
have the same angles. -/
theorem free_good_contour_eq_of_common_path (G : AngularGeometry P) (H : AngularGeometry Q)
    (sign : Bool) {u : ℝ} {j : Fin m} (free : j ∈ Set.range F.freeNode)
    (startedG : G.commonStart < u) (startedH : H.commonStart < u)
    (same : P.freeLog = Q.freeLog) (angle : G.epsilon j = H.epsilon j) (rate : P.rate j u = Q.rate j u)
    (errorG : G.error.value u < 1) (errorH : H.error.value u < 1) :
    (G.room sign j).good u = (H.room sign j).good u := by
  obtain ⟨l, rfl⟩ := free
  let j := F.freeNode l
  let a := (G.room sign j).good u
  let b := (H.room sign j).good u
  let phase (v : ℝ) := lateralSign sign * (P.freeLog (atHeight sign u v) l).im
  have pastG : (G.room sign j).start < u := (G.common_start sign j).trans_lt startedG
  have pastH : (H.room sign j).start < u := (H.common_start sign j).trans_lt startedH
  have ag : phase a = signedPhase G sign j j u a := by
    have domain := G.domain_inside sign j (good_height_mem_band (G.room sign j) pastG)
    change _ = lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign u a)).im
    rw [(G.determination sign j).free_identity _ domain l]
  have bh : phase b = signedPhase H sign j j u b := by
    have domain := H.domain_inside sign j (good_height_mem_band (H.room sign j) pastH)
    change _ = lateralSign sign * ((H.determination sign j).logarithm j (atHeight sign u b)).im
    rw [(H.determination sign j).free_identity _ domain l, ← same]
  have cosG : Real.cos (signedPhase G sign j j u a) = G.epsilon j / P.rate j u := by
    cases sign <;> simpa [a, signedPhase, lateralSign, Real.cos_neg] using G.good_equation _ j u pastG
  have cosH : Real.cos (signedPhase H sign j j u b) = H.epsilon j / Q.rate j u := by
    cases sign <;> simpa [b, signedPhase, lateralSign, Real.cos_neg] using H.good_equation _ j u pastH
  have angles : phase a = phase b := by
    rw [ag, bh]
    have ga := G.good_phase sign j u pastG
    have hb := H.good_phase sign j u pastH
    apply Real.strictAntiOn_cos.injOn
    · exact ⟨ga.1.le, ga.2.le.trans (by linarith [Real.pi_pos])⟩
    · exact ⟨hb.1.le, hb.2.le.trans (by linarith [Real.pi_pos])⟩
    · rw [cosG, cosH, angle, rate]
  have a0 : 0 ≤ a := ((G.room sign j).collar_small u pastG).1.le
  have b0 : 0 ≤ b := ((H.room sign j).collar_small u pastH).1.le
  change a = b
  rcases le_total a b with hab | hba
  · have mono := AngularGeometry.freePhase_strictMonoOn H sign startedH errorH l
    rw [← same] at mono
    exact mono.injOn ⟨a0, hab⟩ ⟨b0, le_rfl⟩ angles
  · exact (AngularGeometry.freePhase_strictMonoOn G sign startedG errorG l).injOn ⟨a0, le_rfl⟩ ⟨b0, hba⟩ angles

#print axioms AngularGeometry.cover_to_good
#print axioms AngularGeometry.freePhase_strictMonoOn
#print axioms free_good_contour_eq_of_common_path

end Hilbert16.CleanRoom
