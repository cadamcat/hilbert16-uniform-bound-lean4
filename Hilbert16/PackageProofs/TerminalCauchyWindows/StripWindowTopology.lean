import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded
/-!
# Topology of a region between two continuous graphs

The open region past a left column between the graphs of `-f` and `g`, and its
finite window of half-width one about an anchor: openness, closures, the frontier
of the window (its two ends and the two graphs), and the graph points in the
closure. Used for the finite terminal windows of 03-separation.tex:1148–1209.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter
open scoped Topology

lemma continuous_mk {α : Type*} [TopologicalSpace α] {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => (⟨u x, v x⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hu.prodMk hv)

lemma abs_convex_combo_sub_lt_one_of_abs_le_one {u a t : ℝ}
    (hua : |u - a| ≤ 1) (h0 : 0 < t) (h1 : t < 1) :
    |(1 - t) * u + t * a - a| < 1 := by
  have ⟨h_le1, h_le2⟩ := abs_le.mp hua
  rw [abs_lt]
  have h_lin1 : -1 < (1 - t) * u + t * a - a := by nlinarith
  have h_lin2 : (1 - t) * u + t * a - a < 1 := by nlinarith
  exact ⟨h_lin1, h_lin2⟩

lemma graph_point_in_closure {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {l a : ℝ} (hla : l + 1 < a) (hfg : ∀ u, l < u → -f u < g u)
    {u : ℝ} (hua : |u - a| ≤ 1) :
    (⟨u, g u⟩ : ℂ) ∈ closure ({z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∩
      {z | |z.re - a| < 1}) ∧
    (⟨u, -f u⟩ : ℂ) ∈ closure ({z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∩
      {z | |z.re - a| < 1}) := by
  set W := {z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∩ {z | |z.re - a| < 1}
  set u_fun : ℝ → ℝ := fun t => (1 - t) * u + t * a
  have hu_cont : Continuous u_fun :=
    ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  set vg_fun : ℝ → ℝ := fun t => (1 - t) * g (u_fun t) + t * (-f (u_fun t))
  have hvg_cont : Continuous vg_fun :=
    ((continuous_const.sub continuous_id).mul (hg.comp hu_cont)).add
      (continuous_id.mul (hf.neg.comp hu_cont))
  set γg : ℝ → ℂ := fun t => ⟨u_fun t, vg_fun t⟩
  have hγg_cont : Continuous γg := continuous_mk hu_cont hvg_cont
  have hu0 : u_fun 0 = u := by dsimp [u_fun]; ring
  have hγg0 : γg 0 = (⟨u, g u⟩ : ℂ) := by
    apply Complex.ext
    · change u_fun 0 = u
      exact hu0
    · change (1 - 0) * g (u_fun 0) + 0 * (-f (u_fun 0)) = g u
      rw [hu0]
      ring
  have hγg_tendsto : Tendsto γg (𝓝[>] 0) (𝓝 ⟨u, g u⟩) := by
    have h1 : Tendsto γg (𝓝 0) (𝓝 (γg 0)) := hγg_cont.continuousAt.tendsto
    rw [hγg0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h_lt1 : ∀ᶠ t in 𝓝 0, t < (1 : ℝ) :=
    IsOpen.mem_nhds isOpen_Iio (by norm_num : (0 : ℝ) < 1)
  have hγg_ev : ∀ᶠ t in 𝓝[>] 0, γg t ∈ W := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h_lt1] with t ht (h0 : 0 < t)
    have ht1 : t < 1 := ht
    have h_abs : |u_fun t - a| < 1 :=
      abs_convex_combo_sub_lt_one_of_abs_le_one hua h0 ht1
    have ⟨h_le1, h_le2⟩ := abs_le.mp hua
    have h_lin1 : -1 < u_fun t - a := by
      change -1 < (1 - t) * u + t * a - a
      nlinarith
    have h_lin2 : l < u_fun t := by
      have : a - 1 < u_fun t := by linarith [h_lin1]
      linarith
    have h_fg : -f (u_fun t) < g (u_fun t) := hfg (u_fun t) h_lin2
    have h_im1 : -f (u_fun t) < vg_fun t := by
      change -f (u_fun t) < (1 - t) * g (u_fun t) + t * (-f (u_fun t))
      nlinarith
    have h_im2 : vg_fun t < g (u_fun t) := by
      change (1 - t) * g (u_fun t) + t * (-f (u_fun t)) < g (u_fun t)
      nlinarith
    exact ⟨⟨h_lin2, h_im1, h_im2⟩, h_abs⟩
  have h_g_in : (⟨u, g u⟩ : ℂ) ∈ closure W := mem_closure_of_tendsto hγg_tendsto hγg_ev

  set vf_fun : ℝ → ℝ := fun t => (1 - t) * (-f (u_fun t)) + t * g (u_fun t)
  have hvf_cont : Continuous vf_fun :=
    ((continuous_const.sub continuous_id).mul (hf.neg.comp hu_cont)).add
      (continuous_id.mul (hg.comp hu_cont))
  set γf : ℝ → ℂ := fun t => ⟨u_fun t, vf_fun t⟩
  have hγf_cont : Continuous γf := continuous_mk hu_cont hvf_cont
  have hγf0 : γf 0 = (⟨u, -f u⟩ : ℂ) := by
    apply Complex.ext
    · change u_fun 0 = u
      exact hu0
    · change (1 - 0) * (-f (u_fun 0)) + 0 * g (u_fun 0) = -f u
      rw [hu0]
      ring
  have hγf_tendsto : Tendsto γf (𝓝[>] 0) (𝓝 ⟨u, -f u⟩) := by
    have h1 : Tendsto γf (𝓝 0) (𝓝 (γf 0)) := hγf_cont.continuousAt.tendsto
    rw [hγf0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hγf_ev : ∀ᶠ t in 𝓝[>] 0, γf t ∈ W := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h_lt1] with t ht (h0 : 0 < t)
    have ht1 : t < 1 := ht
    have h_abs : |u_fun t - a| < 1 :=
      abs_convex_combo_sub_lt_one_of_abs_le_one hua h0 ht1
    have ⟨h_le1, h_le2⟩ := abs_le.mp hua
    have h_lin1 : -1 < u_fun t - a := by
      change -1 < (1 - t) * u + t * a - a
      nlinarith
    have h_lin2 : l < u_fun t := by
      have : a - 1 < u_fun t := by linarith [h_lin1]
      linarith
    have h_fg : -f (u_fun t) < g (u_fun t) := hfg (u_fun t) h_lin2
    have h_im1 : -f (u_fun t) < vf_fun t := by
      change -f (u_fun t) < (1 - t) * (-f (u_fun t)) + t * g (u_fun t)
      nlinarith
    have h_im2 : vf_fun t < g (u_fun t) := by
      change (1 - t) * (-f (u_fun t)) + t * g (u_fun t) < g (u_fun t)
      nlinarith
    exact ⟨⟨h_lin2, h_im1, h_im2⟩, h_abs⟩
  have h_f_in : (⟨u, -f u⟩ : ℂ) ∈ closure W := mem_closure_of_tendsto hγf_tendsto hγf_ev

  exact ⟨h_g_in, h_f_in⟩

lemma strip_window_bounded {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (l a : ℝ) :
    Bornology.IsBounded ({z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∩
      {z | |z.re - a| < 1}) := by
  set K := Icc (a - 1) (a + 1)
  have h_below : BddBelow ((-f) '' K) := isCompact_Icc.bddBelow_image hf.neg.continuousOn
  have h_above : BddAbove (g '' K) := isCompact_Icc.bddAbove_image hg.continuousOn
  obtain ⟨L, hL⟩ := h_below
  obtain ⟨U, hU⟩ := h_above
  have hK_bdd : Bornology.IsBounded K := Metric.isBounded_Icc (a - 1) (a + 1)
  have hLU_bdd : Bornology.IsBounded (Icc L U) := Metric.isBounded_Icc L U
  have hR_bdd : Bornology.IsBounded (K ×ℂ Icc L U) := hK_bdd.reProdIm hLU_bdd
  refine hR_bdd.subset fun z hz => ?_
  have hz_abs : |z.re - a| < 1 := hz.2
  have ⟨h1, h2⟩ := abs_lt.mp hz_abs
  have hz_re : z.re ∈ K := ⟨by linarith, by linarith⟩
  have hL_le : L ≤ -f z.re := hL (mem_image_of_mem (-f) hz_re)
  have hU_ge : g z.re ≤ U := hU (mem_image_of_mem g hz_re)
  have hz_im : z.im ∈ Icc L U := ⟨by linarith [hz.1.2.1], by linarith [hz.1.2.2]⟩
  exact ⟨hz_re, hz_im⟩


/-- Openness, closures, frontier and boundary graph points of the region between two
continuous graphs past a left column and of its window about an anchor.
Source: 03-separation.tex:1148–1209. -/
theorem strip_window_topology {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {l a : ℝ} (hla : l + 1 < a) (hfg : ∀ u, l < u → -f u < g u) :
    IsOpen {z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∧
    closure {z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ⊆
      {z : ℂ | l ≤ z.re ∧ -f z.re ≤ z.im ∧ z.im ≤ g z.re} ∧
    closure ({z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∩ {z | |z.re - a| < 1}) ⊆
      {z : ℂ | |z.re - a| ≤ 1 ∧ -f z.re ≤ z.im ∧ z.im ≤ g z.re} ∧
    (∀ z ∈ frontier ({z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∩
        {z | |z.re - a| < 1}),
      |z.re - a| = 1 ∨ z.im = g z.re ∨ z.im = -f z.re) ∧
    (∀ u, |u - a| ≤ 1 →
      (⟨u, g u⟩ : ℂ) ∈ closure ({z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∩
        {z | |z.re - a| < 1}) ∧
      (⟨u, -f u⟩ : ℂ) ∈ closure ({z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∩
        {z | |z.re - a| < 1})) ∧
    Bornology.IsBounded ({z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re} ∩
      {z | |z.re - a| < 1}) := by
  set S := {z : ℂ | l < z.re ∧ -f z.re < z.im ∧ z.im < g z.re}
  set W := S ∩ {z | |z.re - a| < 1}

  have h1 : IsOpen {z : ℂ | l < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | -f z.re < z.im} :=
    isOpen_lt (hf.comp Complex.continuous_re).neg Complex.continuous_im
  have h3 : IsOpen {z : ℂ | z.im < g z.re} :=
    isOpen_lt Complex.continuous_im (hg.comp Complex.continuous_re)
  have hS_open : IsOpen S := h1.inter (h2.inter h3)

  have c1 : IsClosed {z : ℂ | l ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have c2 : IsClosed {z : ℂ | -f z.re ≤ z.im} :=
    isClosed_le (hf.comp Complex.continuous_re).neg Complex.continuous_im
  have c3 : IsClosed {z : ℂ | z.im ≤ g z.re} :=
    isClosed_le Complex.continuous_im (hg.comp Complex.continuous_re)
  have hC_closed : IsClosed {z : ℂ | l ≤ z.re ∧ -f z.re ≤ z.im ∧ z.im ≤ g z.re} :=
    c1.inter (c2.inter c3)
  have hSC : S ⊆ {z : ℂ | l ≤ z.re ∧ -f z.re ≤ z.im ∧ z.im ≤ g z.re} :=
    fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have h_closure_S : closure S ⊆ {z : ℂ | l ≤ z.re ∧ -f z.re ≤ z.im ∧ z.im ≤ g z.re} :=
    closure_minimal hSC hC_closed

  have h_re_dist : Continuous (fun z : ℂ => |z.re - a|) :=
    (Complex.continuous_re.sub continuous_const).abs
  have cw1 : IsClosed {z : ℂ | |z.re - a| ≤ 1} := isClosed_le h_re_dist continuous_const
  have hCW_closed : IsClosed {z : ℂ | |z.re - a| ≤ 1 ∧ -f z.re ≤ z.im ∧ z.im ≤ g z.re} :=
    cw1.inter (c2.inter c3)
  have hWCW : W ⊆ {z : ℂ | |z.re - a| ≤ 1 ∧ -f z.re ≤ z.im ∧ z.im ≤ g z.re} :=
    fun z hz => ⟨hz.2.le, hz.1.2.1.le, hz.1.2.2.le⟩
  have h_closure_W : closure W ⊆ {z : ℂ | |z.re - a| ≤ 1 ∧ -f z.re ≤ z.im ∧ z.im ≤ g z.re} :=
    closure_minimal hWCW hCW_closed

  have hw_open : IsOpen {z : ℂ | |z.re - a| < 1} := isOpen_lt h_re_dist continuous_const
  have hW_open : IsOpen W := hS_open.inter hw_open
  have h_frontier : ∀ z ∈ frontier W, |z.re - a| = 1 ∨ z.im = g z.re ∨ z.im = -f z.re := by
    intro z hz
    rw [hW_open.frontier_eq] at hz
    have hz_cl := hz.1
    have hz_not := hz.2
    have hz_CW := h_closure_W hz_cl
    have h_abs_le : |z.re - a| ≤ 1 := hz_CW.1
    have h_im_ge : -f z.re ≤ z.im := hz_CW.2.1
    have h_im_le : z.im ≤ g z.re := hz_CW.2.2
    have ⟨hle1, _hle2⟩ := abs_le.mp h_abs_le
    have h_l_lt_re : l < z.re := by linarith [hla, hle1]
    by_cases h_end : |z.re - a| = 1
    · exact Or.inl h_end
    · right
      have h_abs_lt : |z.re - a| < 1 := lt_of_le_of_ne h_abs_le h_end
      by_cases h_g : z.im = g z.re
      · exact Or.inl h_g
      · right
        have h_im_lt_g : z.im < g z.re := lt_of_le_of_ne h_im_le h_g
        by_cases h_f : z.im = -f z.re
        · exact h_f
        · have h_f_lt_im : -f z.re < z.im := lt_of_le_of_ne h_im_ge (Ne.symm h_f)
          exfalso
          exact hz_not ⟨⟨h_l_lt_re, h_f_lt_im, h_im_lt_g⟩, h_abs_lt⟩

  have h5 : ∀ u, |u - a| ≤ 1 →
      (⟨u, g u⟩ : ℂ) ∈ closure W ∧ (⟨u, -f u⟩ : ℂ) ∈ closure W :=
    fun u hu => graph_point_in_closure hf hg hla hfg hu
  have h6 : Bornology.IsBounded W := strip_window_bounded hf hg l a

  exact ⟨hS_open, h_closure_S, h_closure_W, h_frontier, h5, h6⟩

end Hilbert16.PackageProofs.TerminalCauchyWindows
