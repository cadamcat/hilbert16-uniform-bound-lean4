import Hilbert16.PackageProofs.RetainedContours.Construction.MonoRoot
/-! # Continuous contour roots starting at the prescribed cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.PackageProofs.RetainedContours
open scoped Topology

/-- The selected contour is continuous when its defining interval and root
conditions hold up to the prescribed endpoint. Its value for earlier real
arguments is its value at that endpoint. Source: `02-flags.tex:581–630`. -/
theorem initialContinuousContourRoot_at_cut {cut : ℝ} {lo hi : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (ordered : ∀ u, cut ≤ u → lo u < hi u)
    (loContinuous : ContinuousOn lo (Ici cut)) (hiContinuous : ContinuousOn hi (Ici cut))
    (joint : ∀ u t, cut ≤ u → lo u ≤ t → t ≤ hi u →
      ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (u, t))
    (mono : ∀ u, cut ≤ u → StrictMonoOn (F u) (Icc (lo u) (hi u)))
    (signs : ∀ u, cut ≤ u → (F u (lo u) < 0 ∧ 0 < F u (hi u)) ∨
      (F u (lo u) > 0 ∧ 0 > F u (hi u))) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ u, u ≤ cut → r u = r cut) ∧
      ∀ u, cut ≤ u → r u ∈ Ioo (lo u) (hi u) ∧ F u (r u) = 0 := by
  let clamp (u : ℝ) := max u cut
  have clampCut (u : ℝ) : cut ≤ clamp u := le_max_right _ _
  have clampContinuous : Continuous clamp := continuous_id.max continuous_const
  have lo' : Continuous (lo ∘ clamp) := loContinuous.comp_continuous clampContinuous (fun u => clampCut u)
  have hi' : Continuous (hi ∘ clamp) := hiContinuous.comp_continuous clampContinuous (fun u => clampCut u)
  have pairContinuous : Continuous (fun p : ℝ × ℝ => (clamp p.1, p.2)) :=
    (clampContinuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨root, eqRoot, continuousRoot⟩ := continuous_root (S := cut - 1)
    (lo := lo ∘ clamp) (hi := hi ∘ clamp) (F := fun u t => F (clamp u) t)
    (fun u _ => ordered (clamp u) (clampCut u)) lo'.continuousOn hi'.continuousOn
    (fun u t _ hLo hHi => ContinuousAt.comp'
      (f := fun p : ℝ × ℝ => (clamp p.1, p.2)) (x := (u, t))
      (joint (clamp u) t (clampCut u) hLo hHi) pairContinuous.continuousAt)
    (fun u _ => mono (clamp u) (clampCut u)) (fun u _ => signs (clamp u) (clampCut u))
  have clampAfter (u : ℝ) : cut - 1 < clamp u := (sub_lt_self _ one_pos).trans_le (clampCut u)
  refine ⟨root ∘ clamp, continuousRoot.comp_continuous clampContinuous clampAfter, ?_, ?_⟩
  · intro u hu
    change root (max u cut) = root (max cut cut)
    rw [max_eq_right hu, max_self]
  · intro u hu
    have after : cut - 1 < u := (sub_lt_self _ one_pos).trans_le hu
    simpa only [Function.comp_apply, clamp, max_eq_left hu] using eqRoot u after

#print axioms initialContinuousContourRoot_at_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly
