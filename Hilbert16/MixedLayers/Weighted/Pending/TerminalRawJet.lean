import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.TerminalCoefficient
import Hilbert16.MixedLayers.Weighted.Pending.TerminalLeafBall
import Hilbert16.MixedLayers.Weighted.Pending.TerminalValue
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-! # Requested jets of weighted terminal raw functions -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Independent jets are local: two functions that agree on an open set have equal independent
jets at every point of that set. -/
private theorem complexIndependentJet_eq_of_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : Set.EqOn f g U) :
    ∀ (word : List (ComplexDerivativeSlot d)), ∀ y ∈ U,
      complexIndependentJet word f y = complexIndependentJet word g y := by
  intro word
  induction word with
  | nil =>
    intro y hy
    exact hfg hy
  | cons slot word ih =>
    intro y hy
    obtain ⟨j, im⟩ := slot
    have hev : complexIndependentJet word f =ᶠ[nhds y] complexIndependentJet word g :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ih z hz
    simp only [complexIndependentJet]
    rw [hev.fderiv_eq]

/-- Uniform jet bound for the terminal raw function of one label on the points whose ordinary part
lies in a subset of the plan room: the terminal raw function agrees with the terminal value composed
with the ordinary projection on the open preimage of the plan room, and that composite is bounded
and analytic on balls of a fixed radius, so Cauchy estimates apply. -/
private theorem terminal_rawJet_label_bound (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array) (W : PacketRequest m n k b)
    (Ω : Set (ComplexSpace n)) (hΩ : Ω ⊆ X.planRoom array W) (N : ℕ)
    (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m) (hα : W.RequestedMainLabel sign α) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ N →
      ∀ (r : ((X.jet array).raw sign α).Representative) (x : ComplexSpace (n + k)),
        x ∈ ((X.jet array).raw sign α).domain r → complexOrdinaryPart x ∈ Ω →
        ‖complexIndependentJet wd (((X.jet array).raw sign α).value r) x‖ ≤ Kc := by
  have hm : 0 < m := X.nodes_pos
  have hα0 : ¬ α.1 = 0 := by
    intro h0
    have h1 := congrArg Fin.val (h0.symm.trans h)
    simp at h1
    omega
  obtain ⟨r0, M, hr0, hM, hball⟩ := X.leafValue_ball_bound (α.terminalExponent h)
  set δ : ℝ := r0 / (2 * ((N : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨M * (1 + δ⁻¹) ^ N, mul_nonneg hM (by positivity), ?_⟩
  intro wd hwd r x _hx hxΩ
  -- the Cauchy radius share: the word has length at most `N`, so `x` lies in the shrunken ball
  have hy : x ∈ Metric.ball x (r0 - (wd.length : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]
    have hL : (wd.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hwd
    have hNδ : ((N : ℝ) + 1) * δ = r0 / 2 := by
      rw [hδdef]
      field_simp
    have hLδ : (wd.length : ℝ) * δ ≤ r0 / 2 := by
      rw [← hNδ]
      exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
    linarith
  by_cases hab : labelAbsent (X.jet array).tree sign α
  · -- absent label: the raw function is the zero lifted function for every representative
    have hab' : labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign α := hab
    have hraw : (X.jet array).raw sign α = Hilbert16.OneRateLayers.zeroLifted _ (n + k) := by
      dsimp only [MixedWeightedChart.jet]
      unfold mixedRaw
      rw [if_neg hα0, if_pos hab']
    have hz : ∀ r' : ((X.jet array).raw sign α).Representative,
        ((X.jet array).raw sign α).value r' = fun _ => (0 : ℂ) := by
      rw [hraw]
      intro r'
      rfl
    rw [hz r]
    have hbd := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball
      (f := fun _ : ComplexSpace (n + k) => (0 : ℂ)) (x := x) (R := r0) (M := 0)
      analyticOnNhd_const (fun y _ => by simp) wd hδ hy
    calc _ ≤ 0 / δ ^ wd.length := hbd
      _ = 0 := zero_div _
      _ ≤ M * (1 + δ⁻¹) ^ N := mul_nonneg hM (by positivity)
  · -- terminal label: the raw function is the ordinary coefficient lift of the terminal coefficient
    have hraw : (X.jet array).raw sign α =
        Hilbert16.OneRateLayers.ordinaryCoefficientLift
          ((X.jet array).coefficient sign (α.terminalExponent h)) _ := by
      have hab' : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign α := hab
      dsimp only [MixedWeightedChart.jet]
      unfold mixedRaw
      rw [if_neg hα0, if_neg hab', dif_pos h]
      rfl
    have hz : ∀ r' : ((X.jet array).raw sign α).Representative,
        ((X.jet array).raw sign α).value r' =
          fun x => ((X.jet array).coefficient sign (α.terminalExponent h)).value
            (complexOrdinaryPart x) := by
      rw [hraw]
      intro r'
      rfl
    -- the open preimage of the plan room, where the raw function is the terminal value
    set U : Set (ComplexSpace (n + k)) := {y | complexOrdinaryPart y ∈ X.planRoom array W}
      with hUdef
    have hUopen : IsOpen U :=
      (X.isOpen_planRoom array W).preimage (continuous_pi fun j => continuous_apply (Fin.castAdd k j))
    have hxU : x ∈ U := hΩ hxΩ
    have hEqOn : Set.EqOn (((X.jet array).raw sign α).value r)
        (fun y => X.leafValue (α.terminalExponent h) (complexOrdinaryPart y)) U := by
      intro y hy
      rw [hz r]
      exact (X.coefficient_eq_leafValue array harray W sign α h hα
        (w := complexOrdinaryPart y) hy).2
    rw [complexIndependentJet_eq_of_eqOn hUopen hEqOn wd x hxU]
    have hcopx : complexOrdinaryPart x ∈ X.boxRoom := (hΩ hxΩ).1
    obtain ⟨hana0, hbd0⟩ := hball (complexOrdinaryPart x) hcopx
    have hcop_ball : ∀ y ∈ Metric.ball x r0,
        complexOrdinaryPart y ∈ Metric.ball (complexOrdinaryPart x) r0 := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      calc dist (complexOrdinaryPart y) (complexOrdinaryPart x) ≤ dist y x :=
            (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist y x (Fin.castAdd k j)
        _ < r0 := hy
    have hgana : AnalyticOnNhd ℂ
        (fun y : ComplexSpace (n + k) => X.leafValue (α.terminalExponent h) (complexOrdinaryPart y))
        (Metric.ball x r0) := by
      have h1 : AnalyticOnNhd ℂ
          (fun y : ComplexSpace (n + k) => X.leafValue (α.terminalExponent h) (complexOrdinaryPart y))
          {y | complexOrdinaryPart y ∈ Metric.ball (complexOrdinaryPart x) r0} :=
        analyticOnNhd_comp_complexOrdinaryPart hana0
      exact h1.mono fun y hy => hcop_ball y hy
    have hgbd : ∀ y ∈ Metric.ball x r0,
        ‖(fun y : ComplexSpace (n + k) => X.leafValue (α.terminalExponent h)
          (complexOrdinaryPart y)) y‖ ≤ M :=
      fun y hy => hbd0 _ (hcop_ball y hy)
    have hbd := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball hgana hgbd wd hδ hy
    calc _ ≤ M / δ ^ wd.length := hbd
      _ = M * (δ⁻¹) ^ wd.length := by rw [inv_pow, div_eq_mul_inv]
      _ ≤ M * (1 + δ⁻¹) ^ N := by
          apply mul_le_mul_of_nonneg_left _ hM
          exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
            (pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ δ⁻¹ by positivity]) hwd)

/- Proof sketch. Use W = (raisePlanJetOrder (buildInitialSourcePlan core R).toPlannedPacketRequest
2).working, the actual input to fitPlanRoom in X.plan; fitPlanRoom_inside places the larger room
in X.planRoom array W. Bound the finite set of requested derivative lengths by N. For each terminal
label: if absent the raw is zero, otherwise every representative is the ordinaryCoefficientLift
of the actual terminal coefficient. On the open inverse image of planRoom, coefficient_eq_leafValue
identifies it with leafValue composed with the ordinary projection; locality of jets transfers it.
The projection is 1-Lipschitz, so leafValue_ball_bound and complexIndependentJet_bound_of_ball with
δ = r / (2 * (N + 1)) give a bound for every word of length at most N. Sum the nonnegative bounds
over the finite requested terminal labels. Keep all representatives and the actual larger room.
Source: `08-mixed.tex:1240–1246,1381–1405`; `04-calculus.tex:90–158`. -/
/-- Every requested terminal raw jet is bounded on the larger ordinary room of the working plan.
Source: `08-mixed.tex:1240–1246,1381–1405`; `04-calculus.tex:90–158`. -/
theorem MixedWeightedChart.terminal_rawJet_bound (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array) (R : PacketRequest m n k b) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ sign (α : PacketLabel m), α.1 = Fin.last m →
      (X.plan array R).working.RequestedMainLabel sign α →
      ∀ wd ∈ (X.plan array R).working.derivatives,
      ∀ (r : ((X.jet array).raw sign α).Representative) (x : ComplexSpace (n + k)),
        x ∈ ((X.jet array).raw sign α).domain r →
        complexOrdinaryPart x ∈ (X.plan array R).working.ordinary.larger →
        ‖complexIndependentJet wd (((X.jet array).raw sign α).value r) x‖ ≤ Kt := by
  obtain ⟨W, hWdef⟩ : ∃ W : PacketRequest m n k b,
      W = (raisePlanJetOrder
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R).toPlannedPacketRequest
        2).working :=
    ⟨_, rfl⟩
  have hlabels : requestedMainLabels (X.plan array R).working = requestedMainLabels W := by
    subst hWdef
    rfl
  have hΩ : (X.plan array R).working.ordinary.larger ⊆ X.planRoom array W := by
    subst hWdef
    exact fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ wd ∈ (X.plan array R).working.derivatives, wd.length ≤ N :=
    ⟨(X.plan array R).working.derivatives.sup List.length, fun wd hwd =>
      Finset.le_sup (f := List.length) hwd⟩
  have hlab : ∀ t : Bool × PacketLabel m, ∃ Kc : ℝ, 0 ≤ Kc ∧ (t ∈ requestedMainLabels W →
      ∀ h : t.2.1 = Fin.last m, ∀ wd : List (ComplexDerivativeSlot (n + k)), wd.length ≤ N →
      ∀ (r : ((X.jet array).raw t.1 t.2).Representative) (x : ComplexSpace (n + k)),
        x ∈ ((X.jet array).raw t.1 t.2).domain r →
        complexOrdinaryPart x ∈ (X.plan array R).working.ordinary.larger →
        ‖complexIndependentJet wd (((X.jet array).raw t.1 t.2).value r) x‖ ≤ Kc) := by
    rintro ⟨sign, α⟩
    by_cases hm : (sign, α) ∈ requestedMainLabels W
    · by_cases hl : α.1 = Fin.last m
      · obtain ⟨Kc, hKc0, hKc⟩ :=
          terminal_rawJet_label_bound X array harray W _ hΩ N sign α hl (mem_requestedMainLabels.mp hm)
        exact ⟨Kc, hKc0, fun _ _ wd hwd r x hx hxΩ => hKc wd hwd r x hx hxΩ⟩
      · exact ⟨0, le_rfl, fun _ h' => absurd h' hl⟩
    · exact ⟨0, le_rfl, fun hm' => absurd hm' hm⟩
  choose Kc hKc0 hKc using hlab
  refine ⟨∑ t ∈ requestedMainLabels W, Kc t, Finset.sum_nonneg fun t _ => hKc0 t, ?_⟩
  intro sign α hl hm wd hwd r x hx hxΩ
  have hm' : (sign, α) ∈ requestedMainLabels W := by
    rw [← hlabels]
    exact mem_requestedMainLabels.mpr hm
  have hle : Kc (sign, α) ≤ ∑ t ∈ requestedMainLabels W, Kc t :=
    Finset.single_le_sum (f := Kc) (fun t _ => hKc0 t) hm'
  exact (hKc (sign, α) hm' hl wd (hN wd hwd) r x hx hxΩ).trans hle

end Hilbert16.MixedLayers
