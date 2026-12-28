import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.TerminalCoefficient
import Hilbert16.MixedLayers.Charge.Pending.TerminalLeafBall
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
/-! # Requested jets of the terminal raws of a charge chart -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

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
private theorem terminal_rawJet_label_bound (X : MixedChargeChart G c₀ word A)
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
      dsimp only [MixedChargeChart.jet]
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
      dsimp only [MixedChargeChart.jet]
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
      exact (X.coefficient_eq_leafValue_of_requested array harray W sign α h hα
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

/- Proof sketch ([critical]; assembly; the terminal-label input of the charge column certificate). `W₀` := the
working request of `buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R`, so `X.plan array R =
fitPlanRoom … (X.planRoom array W₀) …` (Charge/Plan.lean): its working labels and derivatives are `W₀`'s and its
larger room lies in `X.planRoom array W₀` (`fitPlanRoom_inside`). The terminal labels of `W₀.labels` and the words
of `W₀.derivatives` are finitely many; let `N` bound the word lengths.
Fix a terminal `(sign, α)`, `e := α.terminalExponent h`, `r₀ M` from `X.leafValue_ball_bound e`. The raw
(`mixedRaw`, ComparableRaw.lean:152–162; `α.1 ≠ 0` as `0 < m`): if `labelAbsent`, the zero lifted function (every jet
`0`); otherwise `ordinaryCoefficientLift c` with `c := (X.jet array).coefficient sign e` (same germ,
`leafExponent = terminalExponent`), value `fun x => c.value (complexOrdinaryPart x)`. Let
`V := {x | complexOrdinaryPart x ∈ X.planRoom array W₀}`, open (`X.isOpen_planRoom`, continuity of
`complexOrdinaryPart`). On `V`, `c.value ∘ complexOrdinaryPart = X.leafValue e ∘ complexOrdinaryPart`
(`coefficient_eq_leafValue`), so their jets agree at `x ∈ V` (`Filter.EventuallyEq.fderiv_eq`, induction on the word).
`X.leafValue e ∘ complexOrdinaryPart` is analytic and bounded by `M` on `ball x r₀` (`complexOrdinaryPart` is a
1-Lipschitz linear projection, `complexOrdinaryPart x ∈ X.boxRoom`), so
`complexIndependentJet_bound_of_ball` (ExactZeroCharts/ComplexJetCauchy.lean:121) with `δ := r₀ / (2 (N + 1))` gives
`‖jet‖ ≤ M / δ ^ wd.length ≤ max 1 M · max 1 δ⁻¹ ^ N`. Take `K` the maximum over the finitely many terminal labels.
Source: `08-mixed.tex:1240–1246,1381–1405`; `03-separation.tex:91–112`; `04-calculus.tex:90–158`. -/
/-- **Terminal raw jets of a charge chart**: for every request there is one bound for every requested jet of
every requested terminal raw at every point of its domain whose ordinary part lies in the larger ordinary room of
the plan's working request.
Source: `08-mixed.tex:1240–1246,1381–1405`; `04-calculus.tex:90–158`. -/
theorem MixedChargeChart.terminal_requested_rawJet_bound (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array) (R : PacketRequest m n k b) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ sign (α : PacketLabel m), α.1 = Fin.last m →
      (X.plan array R).working.RequestedMainLabel sign α →
      ∀ wd ∈ (X.plan array R).working.derivatives,
      ∀ (r : ((X.jet array).raw sign α).Representative) (x : ComplexSpace (n + k)),
        x ∈ ((X.jet array).raw sign α).domain r →
        complexOrdinaryPart x ∈ (X.plan array R).working.ordinary.larger →
        ‖complexIndependentJet wd (((X.jet array).raw sign α).value r) x‖ ≤ Kt := by
  obtain ⟨W, hWdef⟩ : ∃ W : PacketRequest m n k b,
      W = (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R).toPlannedPacketRequest.working :=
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

/-- The terminal jet bound applied to the listed labels of the plan. -/
theorem MixedChargeChart.terminal_rawJet_bound (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (harray : array = X.array) (R : PacketRequest m n k b) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ sign (α : PacketLabel m), α.1 = Fin.last m →
      (sign, α) ∈ (X.plan array R).working.labels →
      ∀ wd ∈ (X.plan array R).working.derivatives,
      ∀ (r : ((X.jet array).raw sign α).Representative) (x : ComplexSpace (n + k)),
        x ∈ ((X.jet array).raw sign α).domain r →
        complexOrdinaryPart x ∈ (X.plan array R).working.ordinary.larger →
        ‖complexIndependentJet wd (((X.jet array).raw sign α).value r) x‖ ≤ Kt := by
  obtain ⟨K, nonnegative, bound⟩ := X.terminal_requested_rawJet_bound array harray R
  exact ⟨K, nonnegative, fun sign label terminal listed => bound sign label terminal (Or.inl listed)⟩

#print axioms MixedChargeChart.terminal_requested_rawJet_bound

end Hilbert16.MixedLayers
