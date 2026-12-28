import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.Tools.PromotionUniformTaylor
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Taylor coefficients at power-close ordinary centers

All independent derivatives of the normalized positive operand
are bounded on a fixed ordinary room. A power-small change of
its ordinary arguments thus preserves the lower Taylor bounds,
with one common constant before requesting the replay accuracy.
Source: `05-elimination.tex:439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  (Y : Endpoint source) (i : Fin (Y.d+1)) {x y : ℕ → Space (Y.n+Y.k)} {s : ℕ → ℕ}

/-- On the segment between nearby ordinary readings, the change in
every Taylor coefficient of bounded order is controlled by one
constant times the actual argument displacement. -/
theorem jet_variation_on_tracking (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x y : ℕ → Space (Y.n+Y.k)} {s : ℕ → ℕ},
      Tracks Y.anchors.point Y.b x s →
      (∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ frozenSlice id x a) →
      Tendsto (fun a => y a - x a) atTop (𝓝 0) →
      ∀ᶠ a in atTop, ∀ word : List (Fin (Y.n+Y.k)), word.length ≤ r →
      |ambientJet word (Y.slots i).value (y a) - ambientJet word (Y.slots i).value (x a)| ≤ K * dist (y a) (x a) := by
  obtain ⟨rad,K,hrad,hK,jets⟩ := Y.history.words_near (.base i) rfl (Y.history.positive i) (r+1) 1
  let K' := ((Y.n+Y.k : ℕ) + 1 : ℝ) * K
  refine ⟨K',by positivity,?_⟩
  intro x y s tr inside fixed near
  have geometry := tr.segment_near inside fixed near hrad
  filter_upwards [geometry,tr.1.eventually jets] with a hg hj word hw
  let f := ambientJet word (Y.slots i).value
  have analytic (z : Space (Y.n+Y.k)) (hz : z ∈ segment ℝ (x a) (y a)) : AnalyticAt ℝ f z :=
    analyticAt_ambientJet ((Y.slots i).analytic _ (by rw [Y.history.slot_domain]; exact (hg z hz).1)) word
  have derivative (z : Space (Y.n+Y.k)) (hz : z ∈ segment ℝ (x a) (y a)) : ‖fderiv ℝ f z‖ ≤ K' := by
    have read := hg z hz
    have hz' : z ∈ (Y.slots i).core.realDomain := by rw [Y.history.slot_domain]; exact read.1
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_le_words (analytic z hz) 1 K hK.le ?_).trans ?_
    · intro w hw'
      obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hw'
      change |ambientJet (j :: word) (Y.slots i).value z| ≤ K
      exact hj z hz' read.2.1 read.2.2 _ (by simp; omega)
    · rw [pow_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : ((Y.n+Y.k : ℕ) : ℝ) ≤ ((Y.n+Y.k : ℕ) : ℝ)+1) hK.le
  have result := (convex_segment (x a) (y a)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (analytic z hz).differentiableAt) derivative (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [← Real.dist_eq]
  exact result

theorem axis_line_end {N : ℕ} (j : Fin N) (x y : Space N)
    (same : ∀ i, i ≠ j → x i = y i) : coordinateLine j x 1 (y j-x j) = y := by
  funext i
  by_cases eq : i = j
  · subst i
    simp [coordinateLine]
  · simp [coordinateLine,Pi.single_eq_of_ne eq,same i eq]

theorem axis_line_segment {N : ℕ} (j : Fin N) (x y : Space N)
    (same : ∀ i, i ≠ j → x i = y i) {t : ℝ} (mem : t ∈ uIcc 0 (y j-x j)) :
    coordinateLine j x 1 t ∈ segment ℝ x y := by
  let h := y j-x j
  change t ∈ uIcc 0 h at mem
  by_cases zero : h = 0
  · have eq : t = 0 := by simpa [zero] using mem
    subst t
    simpa [coordinateLine] using left_mem_segment ℝ x y
  · have bounds : 0 ≤ t/h ∧ t/h ≤ 1 := by
      rcases lt_or_gt_of_ne zero with neg | pos
      · have ho : t ∈ Icc h 0 := by simpa [uIcc_of_ge neg.le] using mem
        exact ⟨div_nonneg_of_nonpos ho.2 neg.le,(div_le_iff_of_neg neg).mpr (by simpa using ho.1)⟩
      · have ho : t ∈ Icc 0 h := by simpa [uIcc_of_le pos.le] using mem
        exact ⟨div_nonneg ho.1 pos.le,(div_le_iff₀ pos).mpr (by simpa using ho.2)⟩
    refine ⟨1-t/h,t/h,sub_nonneg.mpr bounds.2,bounds.1,by ring,?_⟩
    rw [← axis_line_end j x y same]
    unfold coordinateLine
    change (1-t/h) • x + (t/h) • (x + h • ((1 : ℝ) • Pi.single j (1:ℝ))) = _
    rw [smul_add,smul_smul,div_mul_cancel₀ _ zero,← add_assoc,← add_smul,sub_add_cancel,one_smul]

set_option maxHeartbeats 2600000 in
/-- The uniform large-transverse estimate on arbitrary tracked
ordinary lines. A positive width controls the physical displacement
and all lower derivatives at the actual center. -/
theorem uniform_taylor_on_tracking (r : ℕ) (hr : 0 < r) (j : Fin Y.n)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x y : ℕ → Space (Y.n+Y.k)} {s : ℕ → ℕ}
      (ρ : ℕ → ℝ), (∀ᶠ a in atTop, 0 < ρ a) → Tendsto ρ atTop (𝓝 0) →
      Tracks Y.anchors.point Y.b x s → (∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain) →
      (∀ᶠ a in atTop, ∀ i, i ≠ Fin.castAdd Y.k j → x a i = y a i) →
      (∀ᶠ a in atTop, dist (y a) (x a) ≤ A * ρ a) →
      (∀ᶠ a in atTop, ∀ l < r, |ambientJet (List.replicate l (Fin.castAdd Y.k j)) (Y.slots i).value (x a)| ≤ B * ρ a^(r-l)) →
      ∀ᶠ a in atTop, |(Y.slots i).value (y a)| ≤ K * ρ a^r := by
  obtain ⟨rad,K,hrad,hK,jets⟩ := Y.history.words_near (.base i) rfl (Y.history.positive i) r 1
  refine ⟨(∑ l ∈ Finset.range r,B*A^l) + K*A^r + 1,by positivity,?_⟩
  intro x y s ρ positive lim tr inside same shift lower
  let z := Fin.castAdd Y.k j
  let f := (Y.slots i).value
  let G := fun a t => f (coordinateLine z (x a) 1 t)
  let h := fun a => y a z - x a z
  have fixed : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a := by
    filter_upwards [same] with a ha k
    exact (ha _ (by
      intro eq
      have val := congrArg Fin.val eq
      simp only [Fin.val_natAdd,Fin.val_castAdd,z] at val
      omega)).symm
  have near : Tendsto (fun a => y a-x a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using lim.const_mul A)
    exact shift.mono fun a ha => by rwa [dist_eq_norm] at ha
  have geo := tr.segment_near inside fixed near hrad
  filter_upwards [positive,geo,tr.1.eventually jets,same,shift,lower,inside] with a hp hg hj hs hd hb hi
  let U := (coordinateLine z (x a) 1) ⁻¹' (Y.slots i).core.realDomain
  have lineAn (t : ℝ) : AnalyticAt ℝ (coordinateLine z (x a) 1) t := by unfold coordinateLine; fun_prop
  have insideLine (t : ℝ) (ht : t ∈ uIcc 0 (h a)) : coordinateLine z (x a) 1 t ∈ (Y.slots i).core.realDomain := by
    rw [Y.history.slot_domain]
    exact (hg _ (axis_line_segment z _ _ hs ht)).1
  have lowerLine (l : ℕ) (hl : l < r) : |iteratedDeriv l (G a) 0| ≤ B * ρ a^(r-l) := by
    have raw : coordinateLine z (x a) 1 0 ∈ (Y.slots i).core.realDomain := by
      rw [Y.history.slot_domain]
      have eq : coordinateLine z (x a) 1 0 = x a := by simp [coordinateLine]
      rw [eq]
      exact hi
    have eq := VisibleCenter.line_derivative f z (x a) 0 l ((Y.slots i).analytic _ raw)
    rw [show G a = (fun t => f (coordinateLine z (x a) 1 t)) from rfl,eq]
    simpa only [coordinateLine,zero_smul,add_zero] using hb l hl
  have topLine (t : ℝ) (ht : t ∈ uIcc 0 (h a)) : |iteratedDeriv r (G a) t| ≤ K := by
    rw [VisibleCenter.line_derivative f z _ _ _ ((Y.slots i).analytic _ (insideLine t ht))]
    have hb' := hg _ (axis_line_segment z _ _ hs ht)
    exact hj _ (insideLine t ht) hb'.2.1 hb'.2.2 _ (by simp)
  have dis : |h a-0| ≤ A*ρ a := by
    rw [sub_zero,← Real.dist_eq]
    exact (dist_le_pi_dist (y a) (x a) z).trans hd
  have estimate := VisibleCenter.uniform_promoted_taylor_bound hr
    ((Y.slots i).core.realDomain_open.preimage (continuous_iff_continuousAt.mpr fun t => (lineAn t).continuousAt))
    (fun t ht => ((Y.slots i).analytic _ ht).comp (lineAn t)) hp hA hB hK.le
    (by intro t ht; exact insideLine t ht) dis lowerLine topLine
  change |G a (h a)| ≤ _ at estimate
  change |f (coordinateLine z (x a) 1 (h a))| ≤ _ at estimate
  rw [axis_line_end z _ _ hs] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hp.le r))

#print axioms jet_variation_on_tracking
#print axioms uniform_taylor_on_tracking

end Hilbert16.CleanRoom.Endpoint
