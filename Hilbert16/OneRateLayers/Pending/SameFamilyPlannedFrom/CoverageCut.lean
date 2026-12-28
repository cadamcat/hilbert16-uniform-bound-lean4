import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
noncomputable section

namespace Hilbert16.OneRateLayers.PlannedFrom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- A strict margin on the same finite comparisons. -/
def margin (H : RateThreshold m) : RateThreshold m :=
  ⟨H.comparisons.map (fun e => (e.1, e.2 + 1))⟩

theorem comparison_regular (T : PacketTest F n b R)
    (e : RateExpression m × ℝ) (he : ChartComparison e) :
    Continuous (e.1.eval T.path) ∧
      MonotoneOn (e.1.eval T.path) (Ioi T.geometry.commonStart) ∧
      Tendsto (e.1.eval T.path) atTop atTop := by
  have hd (i : Fin m) := (T.path.referenceLog_smooth i).differentiable (by simp)
  have hmono (f : ℝ → ℝ) (hf : Differentiable ℝ f)
      (hp : ∀ u, T.geometry.commonStart < u → 0 < deriv f u) :
      MonotoneOn f (Ioi T.geometry.commonStart) := by
    apply StrictMonoOn.monotoneOn
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact hf.continuous.continuousOn
    · intro u hu
      exact hp u (by simpa using hu)
  rcases he with ⟨j, hj⟩ | ⟨i, j, hij, heq⟩
  · rw [hj]
    change Continuous (T.path.referenceLog j) ∧ _
    refine ⟨(T.path.referenceLog_smooth j).continuous, hmono _ (hd j) ?_,
      T.geometry.reference_diverges j⟩
    intro u hu
    have hstart : (T.geometry.room true j).start < u := by
      rwa [T.geometry.common_start]
    have hp := T.geometry.reference_positive true j j u hstart
    exact lt_of_lt_of_le (div_pos (by linarith) T.geometry.constant_positive)
      (T.geometry.real_rate_bounds true j j u hstart).1
  · rw [heq]
    have heval : (RateExpression.add (.logarithm i)
        (.mul (.constant (-1)) (.logarithm j))).eval T.path =
        fun u => T.path.referenceLog i u - T.path.referenceLog j u := by
      funext u
      simp [RateExpression.eval, sub_eq_add_neg]
    rw [heval]
    refine ⟨(hd i).continuous.sub (hd j).continuous,
      hmono _ ((hd i).sub (hd j)) ?_, T.geometry.gap_diverges i j hij⟩
    intro u hu
    change 0 < deriv (T.path.referenceLog i - T.path.referenceLog j) u
    rw [deriv_sub (hd i u) (hd j u)]
    exact sub_pos.mpr (T.geometry.real_rate_order true i i j u
      (by rwa [T.geometry.common_start]) hij)

/-- The strict margin is ready only where the threshold itself is ready. -/
theorem ready_of_margin {H : RateThreshold m} {P : FreePath F} {u : ℝ}
    (h : (margin H).Ready P u) : H.Ready P u := by
  intro e he
  have hm := h (e.1, e.2 + 1) (List.mem_map.mpr ⟨e, he, rfl⟩)
  simp only at hm
  linarith

/-- A finite increasing threshold has a left boundary, and a strict margin puts a point
strictly beyond it. -/
theorem coverage_cut (T : PacketTest F n b R) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ChartComparison e) :
    ∃ s : ℝ, T.geometry.commonStart ≤ s ∧
      (∀ u, s < u → H.Ready T.path u) ∧
      ∀ u, T.geometry.commonStart < u → (margin H).Ready T.path u → s < u := by
  let S : Set ℝ := {u | T.geometry.commonStart < u ∧
    ∀ e ∈ H.comparisons, e.2 < e.1.eval T.path u}
  have hfinite (es : List (RateExpression m × ℝ))
      (hes : ∀ e ∈ es, Tendsto (e.1.eval T.path) atTop atTop) :
      ∀ᶠ u in atTop, ∀ e ∈ es, e.2 < e.1.eval T.path u := by
    induction es with
    | nil => simp
    | cons e es ih =>
      have htail := ih (fun t ht => hes t (List.mem_cons_of_mem _ ht))
      have hhead := (hes e (List.mem_cons_self)).eventually_gt_atTop e.2
      filter_upwards [hhead, htail] with u hu hv
      simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hu hv
  have hne : S.Nonempty := by
    have hall := hfinite H.comparisons (fun e he => (comparison_regular T e (hH e he)).2.2)
    obtain ⟨u, hu, hr⟩ := ((eventually_gt_atTop T.geometry.commonStart).and hall).exists
    exact ⟨u, hu, hr⟩
  have hb : BddBelow S := ⟨T.geometry.commonStart, fun u hu => hu.1.le⟩
  have hopen : IsOpen S := by
    change IsOpen (Ioi T.geometry.commonStart ∩
      {u | ∀ e ∈ H.comparisons, e.2 < e.1.eval T.path u})
    apply isOpen_Ioi.inter
    have haux (es : List (RateExpression m × ℝ))
        (hes : ∀ e ∈ es, Continuous (e.1.eval T.path)) :
        IsOpen {u | ∀ e ∈ es, e.2 < e.1.eval T.path u} := by
      induction es with
      | nil => simpa using isOpen_univ (X := ℝ)
      | cons e es ih =>
        have hhead : IsOpen {u : ℝ | e.2 < e.1.eval T.path u} :=
          isOpen_lt continuous_const (hes e List.mem_cons_self)
        have htail := ih (fun t ht => hes t (List.mem_cons_of_mem _ ht))
        simpa only [List.mem_cons, forall_eq_or_imp, setOf_and] using hhead.inter htail
    exact haux H.comparisons (fun e he => (comparison_regular T e (hH e he)).1)
  refine ⟨sInf S, le_csInf hne (fun u hu => hu.1.le), ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt hne hu
    intro e he
    exact (hv.2 e he).le.trans ((comparison_regular T e (hH e he)).2.1
      hv.1 (lt_of_lt_of_le hv.1 hvu.le) hvu.le)
  · intro u hu hr
    have hmem : u ∈ S := by
      refine ⟨hu, fun e he => ?_⟩
      have hh := hr (e.1, e.2 + 1) (List.mem_map.mpr ⟨e, he, rfl⟩)
      dsimp at hh
      linarith
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u hmem
    have hv : u - ε / 2 ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |u - ε / 2 - u| = ε / 2 := by
        rw [show u - ε / 2 - u = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      rw [this]
      linarith)
    exact lt_of_le_of_lt (csInf_le hb hv) (by linarith)

end Hilbert16.OneRateLayers.PlannedFrom
