import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.TerminalValueClosure
/-!
# The two ends of a terminal window recede in the last logarithm

The real part of the last free logarithm is the last reference logarithm `e^u` up to the
common geometry error in every band. So the distances, measured in that real part, from
the anchor's vertical to both ends of the window grow like `e^{anchor}`, with no
injectivity of the logarithmic coordinate.
Source: 03-separation.tex:1168–1171; 02-flags.tex:288–364 (Lemma flags-path).
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

private lemma coordinate_re_sub_exp_le (A : ControlledTerminalFamily V p ell a last) (q : ℕ)
    (z : ℂ) (hz : z ∈ closure (A.window q)) :
    |(A.coordinate q z).re - Real.exp z.re| ≤ A.geometryError.value z.re := by
  have hwin_dom : A.window q ⊆ A.domain q := inter_subset_left
  have hz_dom : z ∈ closure (A.domain q) := closure_mono hwin_dom hz
  have hclosure := terminalFamily_value_closure A q
  have hleft : (A.isolated q).left < z.re := (hclosure.1 z hz_dom).1
  obtain ⟨sign, hcoup⟩ := (hclosure.1 z hz_dom).2
  let I := A.isolated q
  let G := I.narrowing.geometry
  let P := I.next.test.path
  have hcoup_dom : z ∈ coupledDomain G sign p := hcoup.1
  obtain ⟨j, hj, hj_room, _⟩ := hcoup_dom
  have h_inside : z ∈ (G.determination sign j).domain := G.domain_inside sign j hj_room
  have h_free : (G.determination sign j).logarithm (F.freeNode I.lastFree) z = P.freeLog z I.lastFree :=
    (G.determination sign j).free_identity z h_inside I.lastFree
  rw [I.last_free] at h_free
  have h_coord : (A.coordinate q z).re = ((G.determination sign j).logarithm p z).re := by
    dsimp [ControlledTerminalFamily.coordinate]
    rw [← h_free]
  rw [h_coord]
  have h_start : P.start < z.re := I.left_after_start.trans hleft
  have h_p_eq : P.smallestNode = p := by
    apply Fin.ext
    have h1 := P.smallest_last
    have h2 := last
    omega
  have h_ref : P.referenceLog p z.re = Real.exp z.re := by
    rw [← h_p_eq]
    exact P.smallest_log z.re h_start
  rw [← h_ref]
  have h_ang : |((G.determination sign j).logarithm p z).re - P.referenceLog p z.re| ≤ G.error.value z.re :=
    G.angular_real sign j p z hj hj_room
  have h_err : G.error.value z.re ≤ A.geometryError.value z.re :=
    A.geometry_error q z.re (G.commonStart_lt_of_mem_room hj_room)
  exact h_ang.trans h_err

private lemma geometryError_eventually_le_one (A : ControlledTerminalFamily V p ell a last) :
    ∀ᶠ q in atTop, ∀ u : ℝ, |u - A.anchor q| ≤ 1 → A.geometryError.value u ≤ 1 := by
  have h_ev : ∀ᶠ x in atTop, A.geometryError.value x < 1 :=
    A.geometryError.tends_zero (Iio_mem_nhds zero_lt_one)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp h_ev
  have h_far : ∀ᶠ q in atTop, U + 1 ≤ A.anchor q :=
    Filter.tendsto_atTop.mp A.anchors_far (U + 1)
  filter_upwards [h_far] with q hq u hu
  have hu_ge : U ≤ u := by
    have : A.anchor q - 1 ≤ u := by
      have := (abs_le.mp hu).1
      linarith
    linarith
  exact (hU u hu_ge).le

/-- Diverging logarithmic distances from the anchor's vertical to both ends of the closed
window. Source: 03-separation.tex:1168–1171; 02-flags.tex:288–364. -/
theorem terminalFamily_end_distances (A : ControlledTerminalFamily V p ell a last) :
    ∃ endDistance : ℕ → ℝ, Tendsto endDistance atTop atTop ∧
      (∀ᶠ q in atTop, ∀ z ∈ closure (A.window q), z.re = A.anchor q - 1 →
        ∀ w ∈ closure (A.window q), w.re = A.anchor q →
          endDistance q ≤ (A.coordinate q w).re - (A.coordinate q z).re) ∧
      (∀ᶠ q in atTop, ∀ z ∈ closure (A.window q), z.re = A.anchor q + 1 →
        ∀ w ∈ closure (A.window q), w.re = A.anchor q →
          endDistance q ≤ (A.coordinate q z).re - (A.coordinate q w).re) := by
  let endDistance : ℕ → ℝ := fun q => Real.exp (A.anchor q) * (1 - Real.exp (-1)) - 2
  refine ⟨endDistance, ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun q => Real.exp (A.anchor q)) atTop atTop :=
      Real.tendsto_exp_atTop.comp A.anchors_far
    have h_exp_neg : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr h_exp_neg
    have h2 := h1.atTop_mul_const h_pos
    have h3 := tendsto_atTop_add_const_right atTop (-2) h2
    have h4 : endDistance = fun q => Real.exp (A.anchor q) * (1 - Real.exp (-1)) + (-2) := by
      ext q; ring
    rw [h4]
    exact h3
  · filter_upwards [geometryError_eventually_le_one A] with q h_err_q z hz hz_re w hw hw_re
    have hz_dist : |(A.coordinate q z).re - Real.exp z.re| ≤ A.geometryError.value z.re :=
      coordinate_re_sub_exp_le A q z hz
    have hw_dist : |(A.coordinate q w).re - Real.exp w.re| ≤ A.geometryError.value w.re :=
      coordinate_re_sub_exp_le A q w hw
    have hz_u : |z.re - A.anchor q| ≤ 1 := by
      rw [hz_re]
      have : (A.anchor q - 1) - A.anchor q = -1 := by ring
      rw [this, abs_neg, abs_one]
    have hw_u : |w.re - A.anchor q| ≤ 1 := by
      rw [hw_re]
      have : A.anchor q - A.anchor q = 0 := by ring
      rw [this, abs_zero]
      exact zero_le_one
    have hz_err : A.geometryError.value z.re ≤ 1 := h_err_q z.re hz_u
    have hw_err : A.geometryError.value w.re ≤ 1 := h_err_q w.re hw_u
    have hz_bound : |(A.coordinate q z).re - Real.exp z.re| ≤ 1 := hz_dist.trans hz_err
    have hw_bound : |(A.coordinate q w).re - Real.exp w.re| ≤ 1 := hw_dist.trans hw_err
    rw [hz_re] at hz_bound
    rw [hw_re] at hw_bound
    have hz_le : (A.coordinate q z).re ≤ Real.exp (A.anchor q - 1) + 1 := by
      have := (abs_le.mp hz_bound).2
      linarith
    have hw_ge : Real.exp (A.anchor q) - 1 ≤ (A.coordinate q w).re := by
      have := (abs_le.mp hw_bound).1
      linarith
    have h_sub_exp : Real.exp (A.anchor q - 1) = Real.exp (A.anchor q) * Real.exp (-1) := by
      have : A.anchor q - 1 = A.anchor q + (-1) := sub_eq_add_neg _ _
      rw [this, Real.exp_add]
    have h_alg : Real.exp (A.anchor q) * (1 - Real.exp (-1)) - 2 =
        Real.exp (A.anchor q) - Real.exp (A.anchor q) * Real.exp (-1) - 2 := by ring
    dsimp [endDistance]
    rw [h_alg, ← h_sub_exp]
    linarith
  · filter_upwards [geometryError_eventually_le_one A] with q h_err_q z hz hz_re w hw hw_re
    have hz_dist : |(A.coordinate q z).re - Real.exp z.re| ≤ A.geometryError.value z.re :=
      coordinate_re_sub_exp_le A q z hz
    have hw_dist : |(A.coordinate q w).re - Real.exp w.re| ≤ A.geometryError.value w.re :=
      coordinate_re_sub_exp_le A q w hw
    have hz_u : |z.re - A.anchor q| ≤ 1 := by
      rw [hz_re]
      have : (A.anchor q + 1) - A.anchor q = 1 := by ring
      rw [this, abs_one]
    have hw_u : |w.re - A.anchor q| ≤ 1 := by
      rw [hw_re]
      have : A.anchor q - A.anchor q = 0 := by ring
      rw [this, abs_zero]
      exact zero_le_one
    have hz_err : A.geometryError.value z.re ≤ 1 := h_err_q z.re hz_u
    have hw_err : A.geometryError.value w.re ≤ 1 := h_err_q w.re hw_u
    have hz_bound : |(A.coordinate q z).re - Real.exp z.re| ≤ 1 := hz_dist.trans hz_err
    have hw_bound : |(A.coordinate q w).re - Real.exp w.re| ≤ 1 := hw_dist.trans hw_err
    rw [hz_re] at hz_bound
    rw [hw_re] at hw_bound
    have hz_ge : Real.exp (A.anchor q + 1) - 1 ≤ (A.coordinate q z).re := by
      have := (abs_le.mp hz_bound).1
      linarith
    have hw_le : (A.coordinate q w).re ≤ Real.exp (A.anchor q) + 1 := by
      have := (abs_le.mp hw_bound).2
      linarith
    have h_diff_ge : Real.exp (A.anchor q + 1) - Real.exp (A.anchor q) - 2 ≤
        (A.coordinate q z).re - (A.coordinate q w).re := by linarith
    have h_exp_add : Real.exp (A.anchor q + 1) = Real.exp (A.anchor q) * Real.exp 1 :=
      Real.exp_add _ _
    have h_alg2 : Real.exp (A.anchor q + 1) - Real.exp (A.anchor q) - 2 =
        Real.exp (A.anchor q) * (Real.exp 1 - 1) - 2 := by
      rw [h_exp_add]; ring
    rw [h_alg2] at h_diff_ge
    have h_exp_ineq : 1 - Real.exp (-1) ≤ Real.exp 1 - 1 := by
      have h1 : 1 - Real.exp (-1) ≤ 1 := by
        linarith [Real.exp_pos (-1)]
      have h2 : 1 ≤ Real.exp 1 - 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h1.trans h2
    have h_end_le : endDistance q ≤ Real.exp (A.anchor q) * (Real.exp 1 - 1) - 2 := by
      dsimp [endDistance]
      have h_mul := mul_le_mul_of_nonneg_left h_exp_ineq (Real.exp_pos (A.anchor q)).le
      linarith
    exact h_end_le.trans h_diff_ge

end Hilbert16.Separation
