import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
/-!
# Real jets of a polarized function
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

open scoped Topology

section IteratedDirectionalJets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- At a complex-differentiable point the real Fréchet derivative agrees with the complex
one. -/
private theorem fderiv_real_apply_eq_fderiv_complex {g : V → ℂ} {y v : V}
    (hg : DifferentiableAt ℂ g y) : (fderiv ℝ g y) v = (fderiv ℂ g y) v := by
  rw [DifferentiableAt.fderiv_restrictScalars ℝ hg]
  rfl

/-- Iterated real derivative along a fixed finite list of directions. -/
private def iterDirJet (dirs : List V) (f : V → ℂ) : V → ℂ :=
  match dirs with
  | [] => f
  | d :: rest => fun x => fderiv ℝ (iterDirJet rest f) x d

/-- Iterated directional derivatives of an analytic function are analytic. -/
private theorem iterDirJet_analytic {U : Set V} (hU : IsOpen U) {f : V → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (dirs : List V) :
    AnalyticOnNhd ℂ (iterDirJet dirs f) U := by
  induction dirs with
  | nil => simpa only [iterDirJet] using hf
  | cons d rest ih =>
    have hdiff : ∀ y ∈ U, DifferentiableAt ℂ (iterDirJet rest f) y :=
      fun y hy => (ih y hy).differentiableAt
    have hCval : ∀ y ∈ U,
        (fderiv ℂ (iterDirJet rest f) y) d = iterDirJet (d :: rest) f y := by
      intro y hy
      simp only [iterDirJet]
      exact (fderiv_real_apply_eq_fderiv_complex (hdiff y hy)).symm
    have hfull : AnalyticOnNhd ℂ (fderiv ℂ (iterDirJet rest f)) U :=
      AnalyticOnNhd.fderiv ih
    have happ : AnalyticOnNhd ℂ
        (fun y => (fderiv ℂ (iterDirJet rest f) y) d) U :=
      (ContinuousLinearMap.apply ℂ ℂ d).comp_analyticOnNhd hfull
    have heq : Set.EqOn
        (fun y => (fderiv ℂ (iterDirJet rest f) y) d)
        (iterDirJet (d :: rest) f) U :=
      fun y hy => hCval y hy
    exact AnalyticOnNhd.congr' happ
      (Filter.eventuallyEq_of_mem hU.mem_nhdsSet_self heq)

/-- One complex derivative of a slice is the real directional derivative. -/
private theorem fderiv_apply_eq_deriv_slice {g : V → ℂ} {x v : V}
    (hg : DifferentiableAt ℂ g x) :
    (fderiv ℝ g x) v = deriv (fun w : ℂ => g (x + w • v)) 0 := by
  have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℂ)).smul_const v
    rw [one_smul] at h
    exact h
  have hline : HasDerivAt (fun w : ℂ => x + w • v) v 0 := by
    have h2 := (hasDerivAt_const (0 : ℂ) x).add h1
    rw [zero_add] at h2
    exact h2
  have hline_diff : DifferentiableAt ℂ (fun w : ℂ => x + w • v) 0 :=
    hline.differentiableAt
  have e0 : (fun w : ℂ => x + w • v) (0 : ℂ) = x := by simp
  have hg0 : DifferentiableAt ℂ g ((fun w : ℂ => x + w • v) 0) := by
    rw [e0]; exact hg
  have hcomp := fderiv_comp_deriv (f := fun w : ℂ => x + w • v) (x := 0)
    hg0 hline_diff
  rw [hline.deriv] at hcomp
  simp only [zero_smul, add_zero] at hcomp
  rw [fderiv_real_apply_eq_fderiv_complex hg]
  simpa only [Function.comp_def] using hcomp.symm

/-- Cauchy estimate for iterated directional derivatives: each order costs one radius share,
for directions of norm at most one. -/
private theorem iterDirJet_bound {f : V → ℂ} {x : V} {R M : ℝ}
    (hana : AnalyticOnNhd ℂ f (Metric.ball x R))
    (hbnd : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ M)
    (dirs : List V) (hdirs : ∀ d ∈ dirs, ‖d‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {y : V} (hy : y ∈ Metric.ball x (R - dirs.length * δ)) :
    ‖iterDirJet dirs f y‖ ≤ M / δ ^ dirs.length := by
  induction dirs generalizing y with
  | nil =>
    simp only [iterDirJet, List.length_nil, Nat.cast_zero, zero_mul, sub_zero,
      pow_zero, div_one] at hy ⊢
    exact hbnd y hy
  | cons d rest ih =>
    have hdirs' : ∀ e ∈ rest, ‖e‖ ≤ 1 :=
      fun e he => hdirs e (List.mem_cons_of_mem d he)
    have hlen : (((d :: rest).length : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [hlen] at hy
    have hd : ‖d‖ ≤ 1 := hdirs d (by simp)
    have hjetana : AnalyticOnNhd ℂ (iterDirJet rest f) (Metric.ball x R) :=
      iterDirJet_analytic Metric.isOpen_ball hana rest
    have hmem0 : dist y x < R - ((rest.length : ℝ) + 1) * δ :=
      Metric.mem_ball.mp hy
    have hnn : (0 : ℝ) ≤ ((rest.length : ℝ) + 1) * δ :=
      mul_nonneg (by positivity) hδ.le
    have hUmem : y ∈ Metric.ball x R := Metric.mem_ball.mpr (by linarith)
    have hdiffC : DifferentiableAt ℂ (iterDirJet rest f) y :=
      (hjetana.differentiableOn).differentiableAt
        (Metric.isOpen_ball.mem_nhds hUmem)
    have hstep : iterDirJet (d :: rest) f y =
        deriv (fun w : ℂ => iterDirJet rest f (y + w • d)) 0 := by
      simp only [iterDirJet]
      exact fderiv_apply_eq_deriv_slice hdiffC
    rw [hstep]
    have hsub : Metric.closedBall (0 : ℂ) δ ⊆
        (fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R) := by
      intro t ht
      have htnorm : ‖t‖ ≤ δ := by
        have hmem := Metric.mem_closedBall.mp ht
        simpa [dist_eq_norm] using hmem
      have e : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by
        ring
      show y + t • d ∈ Metric.ball x R
      apply Metric.mem_ball.mpr
      have htri : dist (y + t • d) x ≤ dist y x + ‖t‖ * ‖d‖ := by
        have e2 : (y + t • d) - x = (y - x) + t • d := by abel
        calc dist (y + t • d) x = ‖(y + t • d) - x‖ := dist_eq_norm _ _
          _ = ‖(y - x) + t • d‖ := by rw [e2]
          _ ≤ ‖y - x‖ + ‖t • d‖ := norm_add_le _ _
          _ = dist y x + ‖t‖ * ‖d‖ := by rw [dist_eq_norm, norm_smul]
      have hle : ‖t‖ * ‖d‖ ≤ δ * 1 := by
        calc ‖t‖ * ‖d‖ ≤ δ * ‖d‖ := mul_le_mul_of_nonneg_right htnorm (norm_nonneg d)
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hd hδ.le
      have hlδ : (0 : ℝ) ≤ (rest.length : ℝ) * δ :=
        mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith
    have hSana : AnalyticOnNhd ℂ
        (fun t : ℂ => iterDirJet rest f (y + t • d))
        ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) := by
      intro t ht
      have hline : AnalyticAt ℂ (fun u : ℂ => y + u • d) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hpt' : y + t • d ∈ Metric.ball x R := ht
      have hcomp := AnalyticAt.comp (g := iterDirJet rest f)
        (f := fun u : ℂ => y + u • d) (x := t)
        (hjetana _ hpt') hline
      simpa only [Function.comp_def] using hcomp
    have hdiffU : DifferentiableOn ℂ
        (fun t : ℂ => iterDirJet rest f (y + t • d))
        ((fun t : ℂ => y + t • d) ⁻¹' (Metric.ball x R)) :=
      hSana.differentiableOn
    have hdiffCl : DiffContOnCl ℂ
        (fun t : ℂ => iterDirJet rest f (y + t • d))
        (Metric.ball (0 : ℂ) δ) :=
      hdiffU.diffContOnCl_ball hsub
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) δ,
        ‖(fun t : ℂ => iterDirJet rest f (y + t • d)) z‖ ≤
          M / δ ^ rest.length := by
      intro z hz
      have hznorm : ‖z‖ = δ := by
        have hmem := Metric.mem_sphere.mp hz
        simpa [dist_eq_norm] using hmem
      have hzmem : y + z • d ∈ Metric.ball x (R - rest.length * δ) := by
        apply Metric.mem_ball.mpr
        have htri : dist (y + z • d) x ≤ dist y x + ‖z‖ * ‖d‖ := by
          have e2 : (y + z • d) - x = (y - x) + z • d := by abel
          calc dist (y + z • d) x = ‖(y + z • d) - x‖ := dist_eq_norm _ _
            _ = ‖(y - x) + z • d‖ := by rw [e2]
            _ ≤ ‖y - x‖ + ‖z • d‖ := norm_add_le _ _
            _ = dist y x + ‖z‖ * ‖d‖ := by rw [dist_eq_norm, norm_smul]
        have hle : ‖z‖ * ‖d‖ ≤ δ * 1 := by
          calc ‖z‖ * ‖d‖ ≤ δ * ‖d‖ := by rw [hznorm]
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hd hδ.le
        have e : ((rest.length : ℝ) + 1) * δ = (rest.length : ℝ) * δ + δ := by
          ring
        linarith
      exact ih hdirs' hzmem
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      hδ hdiffCl hsphere
    have hpow : (M / δ ^ rest.length) / δ = M / δ ^ (rest.length + 1) := by
      rw [pow_succ, div_div]
    rw [hpow] at hcauchy
    rw [List.length_cons]
    exact hcauchy

end IteratedDirectionalJets

section DiagonalRestriction

variable {d : ℕ}

/-- The real-linear map `x ↦ (x, star x)` onto the diagonal. -/
private def pairMap : ComplexSpace d →L[ℝ] (ComplexSpace d × ComplexSpace d) :=
  (ContinuousLinearMap.id ℝ (ComplexSpace d)).prod ((starL' ℝ).toContinuousLinearMap)

private theorem pairMap_apply (v : ComplexSpace d) : pairMap v = (v, star v) := rfl

private theorem norm_pairMap (v : ComplexSpace d) : ‖pairMap v‖ = ‖v‖ := by
  rw [pairMap_apply, Prod.norm_def, norm_star, max_self]

private theorem pairMap_mem_ball {x : ComplexSpace d} {R : ℝ} {y : ComplexSpace d}
    (hy : y ∈ Metric.ball x R) : pairMap y ∈ Metric.ball (pairMap x) R := by
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  rw [show pairMap y - pairMap x = pairMap (y - x) from (map_sub _ _ _).symm, norm_pairMap]
  exact hy

/-- The independent jets of a diagonal restriction are iterated real derivatives of the
polarized function along the lifted slot directions. -/
private theorem complexIndependentJet_eq_iterDirJet {f : ComplexSpace d → ℂ}
    {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (pairMap x₀) R))
    (hf : ∀ x ∈ Metric.ball x₀ R, f x = G (pairMap x))
    (word : List (ComplexDerivativeSlot d)) :
    ∀ y ∈ Metric.ball x₀ R,
      complexIndependentJet word f y =
        iterDirJet (word.map (fun s => pairMap
          (Hilbert16.ExactZeroCharts.slotDirection s))) G (pairMap y) := by
  induction word with
  | nil =>
    intro y hy
    simp only [complexIndependentJet, iterDirJet, List.map_nil]
    exact hf y hy
  | cons slot rest ih =>
    intro y hy
    set J : ComplexSpace d × ComplexSpace d → ℂ :=
      iterDirJet (rest.map (fun s => pairMap
        (Hilbert16.ExactZeroCharts.slotDirection s))) G with hJdef
    have hball : ∀ z ∈ Metric.ball x₀ R, complexIndependentJet rest f z = J (pairMap z) := ih
    have heq : complexIndependentJet rest f =ᶠ[𝓝 y] fun z => J (pairMap z) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using hball z hz
    have hmemG : pairMap y ∈ Metric.ball (pairMap x₀) R := pairMap_mem_ball hy
    have hJana : AnalyticOnNhd ℂ J (Metric.ball (pairMap x₀) R) :=
      iterDirJet_analytic Metric.isOpen_ball hG _
    have hJdiff : DifferentiableAt ℝ J (pairMap y) :=
      ((hJana _ hmemG).differentiableAt).restrictScalars ℝ
    have hchain : HasFDerivAt (fun z => J (pairMap z))
        ((fderiv ℝ J (pairMap y)).comp pairMap) y :=
      hJdiff.hasFDerivAt.comp y pairMap.hasFDerivAt
    have hfe : fderiv ℝ (fun z => J (pairMap z)) y
        = (fderiv ℝ J (pairMap y)).comp pairMap := hchain.fderiv
    simp only [complexIndependentJet]
    rw [heq.fderiv_eq, hfe]
    simp only [ContinuousLinearMap.comp_apply, List.map_cons, hJdef, iterDirJet]
    simp only [Hilbert16.ExactZeroCharts.slotDirection]

end DiagonalRestriction

/-- If a function of complex independent inputs is the restriction `x ↦ G (x, x̄)` of a holomorphic function bounded by `M` on a bidisk of radius `R`, its real independent jets at the center are bounded by `M (2/δ)^N` for `N δ < R`. -/
theorem complexIndependentJet_bound_of_polarization {d : ℕ} {f : ComplexSpace d → ℂ}
    {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R M : ℝ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R))
    (hf : ∀ x ∈ Metric.ball x₀ R, f x = G (x, star x))
    (hM : ∀ p ∈ Metric.ball (x₀, star x₀) R, ‖G p‖ ≤ M)
    (word : List (ComplexDerivativeSlot d)) {δ : ℝ} (hδ : 0 < δ) (hR : word.length * δ < R) :
    ‖complexIndependentJet word f x₀‖ ≤ M * (2 / δ) ^ word.length := by
  have hlen0 : (0 : ℝ) ≤ word.length * δ :=
    mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hR0 : 0 < R := lt_of_le_of_lt hlen0 hR
  have hG' : AnalyticOnNhd ℂ G (Metric.ball (pairMap x₀) R) := hG
  have hM' : ∀ p ∈ Metric.ball (pairMap x₀) R, ‖G p‖ ≤ M := hM
  have hM0 : 0 ≤ M := by
    have hp : pairMap x₀ ∈ Metric.ball (pairMap x₀) R := Metric.mem_ball_self hR0
    exact (norm_nonneg _).trans (hM' _ hp)
  have hjet := complexIndependentJet_eq_iterDirJet (d := d) hG' hf word x₀
    (Metric.mem_ball_self hR0)
  rw [hjet]
  have hdirs : ∀ e ∈ word.map (fun s => pairMap
      (Hilbert16.ExactZeroCharts.slotDirection s)), ‖e‖ ≤ 1 := by
    intro e he
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
    rw [norm_pairMap, Hilbert16.ExactZeroCharts.norm_slot_direction]
  have hlenmap : (word.map (fun s => pairMap
      (Hilbert16.ExactZeroCharts.slotDirection s))).length = word.length :=
    List.length_map _
  have hy : pairMap x₀ ∈ Metric.ball (pairMap x₀)
      (R - (word.map (fun s => pairMap
        (Hilbert16.ExactZeroCharts.slotDirection s))).length * δ) := by
    rw [hlenmap, Metric.mem_ball, dist_self]
    linarith
  have hbound := iterDirJet_bound hG' hM' _ hdirs hδ hy
  rw [hlenmap] at hbound
  refine hbound.trans ?_
  have hpow : (1 / δ) ^ word.length ≤ (2 / δ) ^ word.length := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (by norm_num) hδ.le
  calc M / δ ^ word.length = M * (1 / δ) ^ word.length := by
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ M * (2 / δ) ^ word.length := mul_le_mul_of_nonneg_left hpow hM0

end Hilbert16.OneRateLayers
