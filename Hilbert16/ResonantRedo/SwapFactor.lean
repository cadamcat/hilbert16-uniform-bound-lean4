import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.RealProfileNormalization
import Hilbert16.ScalarSubdivision.StateIndependentFactor
/-! # The reciprocal factor on the zero state slice

A bounded analytic field close to one at its real argument tuples has a
reciprocal on the zero slice of its last coordinate: on the set where the
field is within one half of one its reciprocal is bounded by two. A finite
family of balls whose doubles lie in this set covers every argument tuple.
Source: 09-subdivision.tex:233–261.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set Metric Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision
open Classical

/-- Appending a zero last coordinate. -/
def appendZero (n : ℕ) (w : ComplexSpace n) : ComplexSpace (n + 1) :=
  Fin.append w (0 : ComplexSpace 1)

theorem appendZero_analytic (n : ℕ) (w : ComplexSpace n) :
    AnalyticAt ℂ (appendZero n) w := by
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [appendZero, Fin.append_left]
    exact (ContinuousLinearMap.proj (R := ℂ) i).analyticAt w
  · simp only [appendZero, Fin.append_right]
    exact analyticAt_const

theorem appendZero_continuous (n : ℕ) : Continuous (appendZero n) := by
  apply continuous_pi
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [appendZero, Fin.append_left]
    exact continuous_apply i
  · simp only [appendZero, Fin.append_right]
    exact continuous_const

theorem complexify_appendZero {n : ℕ} (y : Space n) :
    appendZero n (complexify y) = complexify (Fin.append y (0 : Space 1)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp [appendZero, complexify, Fin.append_left]
  · simp [appendZero, complexify, Fin.append_right]

theorem dist_appendZero_le {n : ℕ} (w : ComplexSpace n) (c : ComplexSpace (n + 1)) :
    dist w (Fin.init c) ≤ dist (appendZero n w) c := by
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  have heq : k.castSucc = Fin.castAdd 1 k := by apply Fin.ext; rfl
  have h := norm_le_pi_norm (appendZero n w - c) (Fin.castAdd 1 k)
  simpa only [Pi.sub_apply, Fin.init, heq, appendZero, Fin.append_left] using h

/-- The zero-slice points where the field is within one half of one. -/
def invSliceDomain {n : ℕ} (E : BoundedAnalyticField (n + 1)) : Set (ComplexSpace n) :=
  appendZero n ⁻¹' (E.domain ∩ E.value ⁻¹' ball 1 (1 / 2))

theorem invSliceDomain_open {n : ℕ} (E : BoundedAnalyticField (n + 1)) :
    IsOpen (invSliceDomain E) := by
  have hc : ContinuousOn E.value E.domain := fun z hz =>
    (E.analytic z hz).continuousAt.continuousWithinAt
  have h : IsOpen (E.domain ∩ E.value ⁻¹' ball 1 (1 / 2)) :=
    hc.isOpen_inter_preimage E.domain_open isOpen_ball
  exact h.preimage (appendZero_continuous n)

theorem value_ne_zero_of_mem_invSlice {n : ℕ} {E : BoundedAnalyticField (n + 1)}
    {w : ComplexSpace n} (hw : w ∈ invSliceDomain E) : E.value (appendZero n w) ≠ 0 := by
  intro h0
  have h := hw.2
  rw [mem_preimage, h0, mem_ball, dist_eq_norm, zero_sub, norm_neg, norm_one] at h
  norm_num at h

/-- The reciprocal of a field on its zero slice. -/
def invSliceField {n : ℕ} (E : BoundedAnalyticField (n + 1)) : BoundedAnalyticField n where
  domain := invSliceDomain E
  domain_open := invSliceDomain_open E
  value := fun w => if w ∈ invSliceDomain E then (E.value (appendZero n w))⁻¹ else 1
  analytic := by
    intro w hw
    have hne := value_ne_zero_of_mem_invSlice hw
    have ha : AnalyticAt ℂ (fun v => (E.value (appendZero n v))⁻¹) w :=
      ((E.analytic _ hw.1).comp (appendZero_analytic n w)).inv hne
    refine ha.congr ?_
    filter_upwards [(invSliceDomain_open E).mem_nhds hw] with v hv
    simp only [if_pos hv]
  bound := 2
  bound_positive := two_pos
  bounded := by
    intro w hw
    simp only [if_pos hw]
    have h := hw.2
    rw [mem_preimage, mem_ball, dist_eq_norm] at h
    have hlow : 1 / 2 ≤ ‖E.value (appendZero n w)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (E.value (appendZero n w))
      rw [norm_one, norm_sub_rev] at this
      linarith
    rw [norm_inv]
    calc ‖E.value (appendZero n w)‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) hlow
      _ = 2 := by norm_num
  real_values := by
    intro x hx
    change (if complexify x ∈ invSliceDomain E then
      (E.value (appendZero n (complexify x)))⁻¹ else 1).im = 0
    have hx' : complexify x ∈ invSliceDomain E := hx
    rw [if_pos hx']
    have hmem : complexify (Fin.append x (0 : Space 1)) ∈ E.domain := by
      rw [← complexify_appendZero]; exact hx.1
    have him := E.real_values (Fin.append x (0 : Space 1)) hmem
    change (E.value (complexify (Fin.append x (0 : Space 1)))).im = 0 at him
    rw [complexify_appendZero, Complex.inv_im, him, neg_zero, zero_div]

/-- At a real point of the slice domain the reciprocal field has the
reciprocal real value. -/
theorem invSliceField_realValue {n : ℕ} (E : BoundedAnalyticField (n + 1)) (y : Space n)
    (hy : complexify y ∈ invSliceDomain E) :
    (invSliceField E).realValue y = (E.realValue (Fin.append y (0 : Space 1)))⁻¹ := by
  have hmem : complexify (Fin.append y (0 : Space 1)) ∈ E.domain := by
    rw [← complexify_appendZero]; exact hy.1
  have him := E.real_values (Fin.append y (0 : Space 1)) hmem
  change (E.value (complexify (Fin.append y (0 : Space 1)))).im = 0 at him
  change (if complexify y ∈ invSliceDomain E then
    (E.value (appendZero n (complexify y)))⁻¹ else 1).re =
      ((E.value (complexify (Fin.append y (0 : Space 1)))).re)⁻¹
  rw [if_pos hy, complexify_appendZero]
  set v := E.value (complexify (Fin.append y (0 : Space 1)))
  have hv : v = (v.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hv, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re]

/-- Away from the slice domain the reciprocal field is one. -/
theorem invSliceField_realValue_of_not_mem {n : ℕ} (E : BoundedAnalyticField (n + 1))
    (y : Space n) (hy : complexify y ∉ invSliceDomain E) :
    (invSliceField E).realValue y = 1 := by
  change (if complexify y ∈ invSliceDomain E then
    (E.value (appendZero n (complexify y)))⁻¹ else 1).re = 1
  rw [if_neg hy, Complex.one_re]

/-- Finitely many balls of one radius, whose doubles lie in the slice domain,
cover all real argument tuples of a set on which the field is within `ε < 1/2`
of one inside a ball of its room. Source: 09-subdivision.tex:233–261. -/
theorem exists_invSlice_cover {n : ℕ} (E : BoundedAnalyticField (n + 1))
    {c : ComplexSpace (n + 1)} {R ε : ℝ} (hroom : ball c (2 * R) ⊆ E.domain)
    (hε : ε < 1 / 2) (S : Set (Space n))
    (hS : ∀ y ∈ S, complexify (Fin.append y (0 : Space 1)) ∈ ball c R ∧
      |E.realValue (Fin.append y (0 : Space 1)) - 1| ≤ ε) :
    ∃ (q : ℕ) (center : Fin q → ComplexSpace n) (ρ : ℝ) (hρ : 0 < ρ),
      (∀ k, ball (center k) (2 * ρ) ⊆ invSliceDomain E) ∧
      ∀ y ∈ S, ∃ k, complexify y ∈ ball (center k) ρ := by
  let T : Set (ComplexSpace n) := complexify '' S
  let K := closure T
  have hTball : T ⊆ ball (Fin.init c) R := by
    rintro _ ⟨y, hy, rfl⟩
    have h := (hS y hy).1
    rw [← complexify_appendZero, mem_ball] at h
    exact (dist_appendZero_le _ c).trans_lt h
  have hKcl : K ⊆ closedBall (Fin.init c) R :=
    closure_minimal (hTball.trans ball_subset_closedBall) isClosed_closedBall
  have hKc : IsCompact K :=
    (isCompact_closedBall (Fin.init c) R).of_isClosed_subset isClosed_closure hKcl
  have hTimg : appendZero n '' T ⊆ closedBall c R := by
    rintro _ ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    rw [complexify_appendZero]
    exact ball_subset_closedBall (hS y hy).1
  have hKimg : appendZero n '' K ⊆ closedBall c R :=
    (image_closure_subset_closure_image (appendZero_continuous n)).trans
      (closure_minimal hTimg isClosed_closedBall)
  have hR : ∀ w ∈ K, appendZero n w ∈ E.domain := by
    intro w hw
    have h := hKimg ⟨w, hw, rfl⟩
    by_cases hR0 : R ≤ 0
    · -- an empty room: the set is empty
      have hT : T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        have := hTball hv
        rw [mem_ball] at this
        linarith [dist_nonneg (x := v) (y := Fin.init c)]
      simp only [K, hT, closure_empty, mem_empty_iff_false] at hw
    · push_neg at hR0
      apply hroom
      rw [mem_closedBall] at h
      rw [mem_ball]
      linarith
  have hgcont : ContinuousOn (fun w => E.value (appendZero n w)) K := by
    intro w hw
    exact ((E.analytic _ (hR w hw)).continuousAt.comp
      (appendZero_continuous n).continuousAt).continuousWithinAt
  have hgT : (fun w => E.value (appendZero n w)) '' T ⊆ closedBall 1 ε := by
    rintro _ ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    have hmem : complexify (Fin.append y (0 : Space 1)) ∈ E.domain := by
      have h := (hS y hy).1
      by_cases hR0 : R ≤ 0
      · rw [mem_ball] at h; linarith [dist_nonneg (x := complexify (Fin.append y (0 : Space 1))) (y := c)]
      · push_neg at hR0
        apply hroom
        rw [mem_ball] at h ⊢
        linarith
    have him := E.real_values (Fin.append y (0 : Space 1)) hmem
    change (E.value (complexify (Fin.append y (0 : Space 1)))).im = 0 at him
    simp only
    rw [complexify_appendZero, mem_closedBall, dist_eq_norm]
    set v := E.value (complexify (Fin.append y (0 : Space 1)))
    have hv : v = (v.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hS y hy).2
  have hgK : (fun w => E.value (appendZero n w)) '' K ⊆ closedBall 1 ε :=
    (hgcont.image_closure).trans (closure_minimal hgT isClosed_closedBall)
  have hKsub : K ⊆ invSliceDomain E := by
    intro w hw
    refine ⟨hR w hw, ?_⟩
    have h := hgK ⟨w, hw, rfl⟩
    rw [mem_closedBall] at h
    rw [mem_preimage, mem_ball]
    linarith
  obtain ⟨δ, hδ, hthick⟩ := hKc.exists_thickening_subset_open (invSliceDomain_open E) hKsub
  obtain ⟨t, htK, htfin, hcov⟩ := finite_cover_balls_of_compact hKc (half_pos hδ)
  let e := htfin.toFinset.equivFin
  refine ⟨htfin.toFinset.card, fun k => (e.symm k).val, δ / 2, half_pos hδ, ?_, ?_⟩
  · intro k
    have hk : (e.symm k).val ∈ K := htK ((Set.Finite.mem_toFinset htfin).mp (e.symm k).2)
    rw [show 2 * (δ / 2) = δ by ring]
    exact (ball_subset_thickening hk δ).trans hthick
  · intro y hy
    have hyK : complexify y ∈ K := subset_closure ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hcov hyK)
    refine ⟨e ⟨x, (Set.Finite.mem_toFinset htfin).mpr hx⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hxy

end Hilbert16.ResonantRedo
