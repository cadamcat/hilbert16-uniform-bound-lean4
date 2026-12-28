import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.Expansion
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem analyticOnNhd_mixedOutputJet_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      have hrest : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U := ih
      have hderiv := hrest.fderiv_of_isOpen hU
      let e := mixedDirection (C.layout (Pi.single j 1))
      have happly := (ContinuousLinearMap.apply ℂ ℂ e).comp_analyticOnNhd hderiv
      have heq : (ContinuousLinearMap.apply ℂ ℂ e) ∘ (fderiv ℂ (mixedOutputJet C f rest)) =
          (fun x => fderiv ℂ (mixedOutputJet C f rest) x e) := rfl
      rw [heq] at happly
      simpa [mixedOutputJet, e] using happly

private theorem analyticOnNhd_finset_sum_on
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))}
    (f : ι → ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U) :
    AnalyticOnNhd ℂ (fun x => ∑ i ∈ s, f i x) U := by
  classical
  have hsumEq : (∑ i ∈ s, f i) = (fun x => ∑ i ∈ s, f i x) := Finset.sum_fn s f
  rw [← hsumEq]
  exact Finset.analyticOnNhd_sum s hf

private theorem mixedOutputJet_translate
    (G : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) (word : List (Fin a))
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedOutputJet C (fun w => G (q + w)) word v = mixedOutputJet C G word (q + v) := by
  revert v
  induction word with
  | nil => intro v; rfl
  | cons j rest ih =>
      intro v
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ (mixedOutputJet C (fun w => G (q + w)) rest) v e =
        fderiv ℂ (mixedOutputJet C G rest) (q + v) e
      have hfun : mixedOutputJet C (fun z => G (q + z)) rest =
          (fun w => mixedOutputJet C G rest (q + w)) := by
        funext w
        exact ih w
      rw [hfun, fderiv_comp_add_left q]

private theorem mixedOutputJet_sub_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f g : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C (fun y => f y - g y) word x =
      mixedOutputJet C f word x - mixedOutputJet C g word x := by
  induction word with
  | nil => intro x hx; rfl
  | cons j rest ih =>
      have hF : AnalyticOnNhd ℂ (mixedOutputJet C (fun y => f y - g y) rest) U :=
        analyticOnNhd_mixedOutputJet_on hU _ (hf.sub hg) rest
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        analyticOnNhd_mixedOutputJet_on hU f hf rest
      have hH : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        analyticOnNhd_mixedOutputJet_on hU g hg rest
      intro x hx
      let F := mixedOutputJet C (fun y => f y - g y) rest
      let G := mixedOutputJet C f rest
      let H := mixedOutputJet C g rest
      have hnear : F =ᶠ[nhds x] (fun y => G y - H y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hright : HasFDerivAt (fun y => G y - H y)
          (fderiv ℂ G x - fderiv ℂ H x) x :=
        ((hG x hx).differentiableAt.hasFDerivAt).sub (hH x hx).differentiableAt.hasFDerivAt
      have hleft := hright.congr_of_eventuallyEq hnear
      have hderiv : fderiv ℂ F x = fderiv ℂ G x - fderiv ℂ H x := hleft.fderiv
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ F x e = fderiv ℂ G x e - fderiv ℂ H x e
      rw [hderiv]
      simp

private theorem mixedOutputJet_finset_sum_on
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f : ι → ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U)
    (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C (fun y => ∑ i ∈ s, f i y) word x =
      ∑ i ∈ s, mixedOutputJet C (f i) word x := by
  classical
  induction word with
  | nil => intro x hx; rfl
  | cons j rest ih =>
      let F := fun y => ∑ i ∈ s, f i y
      let G := fun y => ∑ i ∈ s, mixedOutputJet C (f i) rest y
      have hF : AnalyticOnNhd ℂ F U := analyticOnNhd_finset_sum_on s f hf
      have hG : AnalyticOnNhd ℂ G U := by
        apply analyticOnNhd_finset_sum_on s (fun i y => mixedOutputJet C (f i) rest y)
        intro i hi
        exact analyticOnNhd_mixedOutputJet_on hU (f i) (hf i hi) rest
      have hleft : AnalyticOnNhd ℂ (mixedOutputJet C F rest) U :=
        analyticOnNhd_mixedOutputJet_on hU F hF rest
      intro x hx
      have hnear : (mixedOutputJet C F rest) =ᶠ[nhds x] G := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hright : HasFDerivAt G
          (∑ i ∈ s, fderiv ℂ (mixedOutputJet C (f i) rest) x) x := by
        change HasFDerivAt (fun y => ∑ i ∈ s, mixedOutputJet C (f i) rest y)
          (∑ i ∈ s, fderiv ℂ (mixedOutputJet C (f i) rest) x) x
        apply HasFDerivAt.fun_sum
        intro i hi
        exact (analyticOnNhd_mixedOutputJet_on hU (f i) (hf i hi) rest x hx).differentiableAt.hasFDerivAt
      have hleft' := hright.congr_of_eventuallyEq hnear
      have hderiv : fderiv ℂ (mixedOutputJet C F rest) x =
          ∑ i ∈ s, fderiv ℂ (mixedOutputJet C (f i) rest) x := hleft'.fderiv
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ (mixedOutputJet C F rest) x e =
        ∑ i ∈ s, fderiv ℂ (mixedOutputJet C (f i) rest) x e
      rw [hderiv]
      simp

private theorem finite_fastChargeTruncation (N : ℝ) :
    {ν : ℝ | ν ∈ fastChargeSet ∧ ν < N}.Finite := by
  classical
  let B : ℕ := ⌈max N 0⌉₊
  apply (Set.finite_range (fun i : Fin B => (i.val : ℝ))).subset
  intro ν hν
  rcases hν.1 with ⟨n, hn⟩
  have hnReal : (n : ℝ) < (B : ℝ) := by
    calc
      (n : ℝ) < N := by simpa [hn] using hν.2
      _ ≤ max N 0 := le_max_left _ _
      _ ≤ (B : ℝ) := Nat.le_ceil _
  have hnNat : n < B := by exact_mod_cast hnReal
  exact ⟨⟨n, hnNat⟩, hn⟩

/-- The transition at shifted points gives the transition of every word jet. Source: `08-mixed.tex:918–1006,1130–1135`. -/
theorem fastTransitionBalls_of_shifted (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (N ε K₁ ρ : ℝ) (hρ : 0 < ρ) (hT : FastShiftedTransitionBalls P g Φ κ N ε K₁ ρ) :
    ∃ K₂ : ℝ, FastTransitionBalls P g Φ κ word N ε K₂ := by
  classical
  obtain ⟨K₀, hK₀, hjetBound⟩ := norm_mixedOutputJet_le C word
  let K₂ := K₀ * max K₁ 0 / ρ ^ word.length
  rcases hT with ⟨C₀, ε₀, hC₀, hε₀, hmain⟩
  refine ⟨K₂, ?_⟩
  refine ⟨C₀, ε₀, hC₀, hε₀, ?_⟩
  intro W hW M pw εm
  obtain ⟨H, hHcomp, hballs⟩ := hmain W hW M pw εm
  refine ⟨H, hHcomp, ?_⟩
  intro T hordinary hrooms hconstant hbuffer hpoly herror sign z hz hready p Wb hWb hbin hscales x hx
  obtain ⟨hxbase, hshift⟩ :=
    hballs T hordinary hrooms hconstant hbuffer hpoly herror sign z hz hready p Wb hWb hbin hscales x hx
  have hxbaseWord : x ∈ fastExpansionBase P g Φ κ word N p := by
    unfold fastExpansionBase at hxbase ⊢
    rcases hxbase with ⟨hcentral, hrest⟩
    rcases hrest with ⟨hbin', hcharges⟩
    refine ⟨hcentral, hbin', ?_⟩
    intro ν hν hνcharge hνlt
    have hsource := hcharges ν hν hνcharge hνlt
    let B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
    let R := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
    let hR := fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
    let f₀ := fastValue g (fastChartData A) Φ [] κ.cutoff κ.gevrey ν false p
    let hf₀ := AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ [] ν false p)
      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    let fw := fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
    let hfw := AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν false p)
      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    have hdomain : (B.withRoomValue R hR f₀ hf₀).extractDomain 0 =
        (B.withRoomValue R hR fw hfw).extractDomain 0 := by
      ext y
      simp [FlagPresentation.extractDomain, FlagPresentation.withRoomValue,
        FlagPresentation.pointAt, FlagPresentation.argument, FlagPresentation.Early]
      intro hy
      rfl
    rw [← hdomain]
    exact hsource
  let V := ((ℂ × ℂ) × MixedCoefficientPoint S)
  let U : Set V := Metric.ball (0 : V) ρ
  let q : V := (fastChartData A).point x
  let G : V → ℂ := Function.uncurry P.output
  let charges : Set ℝ := {ν : ℝ | ν ∈ fastChargeSet ∧ ν < N}
  have hcharges : charges.Finite := by
    simpa [charges] using finite_fastChargeTruncation N
  let chargesFin : Finset ℝ := hcharges.toFinset
  let term : ℝ → V → ℂ := fun ν v =>
    if hν : 0 ≤ ν then
      fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt 0 x) v
    else 0
  have hU : IsOpen U := by
    dsimp [U]
    exact Metric.isOpen_ball
  have hzeroU : (0 : V) ∈ U := by
    simpa [U, Metric.mem_ball] using hρ
  have hvnorm {v : V} (hv : v ∈ U) : ‖v‖ < ρ := by
    simpa [U, Metric.mem_ball] using hv
  have hshiftSum : ∀ v : V,
      (∑ᶠ (ν : ℝ) (_ : ν ∈ charges), term ν v) = ∑ ν ∈ chargesFin, term ν v := by
    intro v
    change (∑ᶠ (ν : ℝ) (_ : ν ∈ charges), term ν v) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hcharges]
  have hpassMapAnal : AnalyticOnNhd ℂ (fun v : V => q + v) U := by
    intro v hv
    exact analyticAt_const.add analyticAt_id
  have hpassMapsTo : MapsTo (fun v : V => q + v) U
      (mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedFastOuterBox S) := by
    intro v hv
    exact (hshift v (hvnorm hv)).1
  have hpassAnal : AnalyticOnNhd ℂ (fun v : V => G (q + v)) U :=
    P.analytic.comp hpassMapAnal hpassMapsTo
  have htermAnal : ∀ ν ∈ chargesFin, AnalyticOnNhd ℂ (term ν) U := by
    intro ν hνFin
    have hνcharges := hcharges.mem_toFinset.mp hνFin
    have hνcharge : ν ∈ fastChargeSet := hνcharges.1
    have hνlt : ν < N := hνcharges.2
    have hνpos : 0 ≤ ν := by
      change ν ∈ Set.range (Nat.cast : ℕ → ℝ) at hνcharge
      rcases hνcharge with ⟨n, hn⟩
      rw [← hn]
      exact_mod_cast (Nat.zero_le n)
    let y := (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hνpos).pointAt 0 x
    have hshiftJointAnal :=
      (analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p
        (fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastBaseValueAt_analytic_joint g Φ κ ν false p)).2
    have hmapAnal : AnalyticOnNhd ℂ (fun v : V => (y, v)) U := by
      intro v hv
      exact analyticAt_const.prod analyticAt_id
    have hmapsTo : MapsTo (fun v : V => (y, v)) U
        {w | w.1.2 ∈ (fastChartData A).ordinaryDomain ∧
          ((fastSlotShift g (fastOmega S : ℝ) ν w.2.1 y.1,
              w.1.2), fastCoefficientPoint (fastChartData A) w.1.2 + w.2.2) ∈
            fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p} := by
      intro v hv
      have hroom := (hshift v (hvnorm hv)).2.1 ν hνpos hνcharge hνlt
      exact ⟨hroom.1, hroom⟩
    have hvalueAnal : AnalyticOnNhd ℂ
        (fun v : V => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p y v) U := by
      exact AnalyticOnNhd.congr hU (hshiftJointAnal.comp hmapAnal hmapsTo) (fun v hv => rfl)
    simpa [term, hνpos, y] using hvalueAnal
  have hsumAnal : AnalyticOnNhd ℂ (fun v : V => ∑ ν ∈ chargesFin, term ν v) U :=
    analyticOnNhd_finset_sum_on chargesFin term htermAnal
  let F : V → ℂ := fun v => G (q + v) - ∑ ν ∈ chargesFin, term ν v
  have hFAnal : AnalyticOnNhd ℂ F U := by
    exact hpassAnal.sub hsumAnal
  let exponent : ℝ := -((N - ε) * g.leadingCoeff 1 *
    (flagScales (fastExtension D) x (g.leadingNode 1)).re)
  let E : ℝ := Real.exp exponent
  have hFbound : ∀ v ∈ U, ‖F v‖ ≤ max K₁ 0 * E := by
    intro v hv
    have hdata := hshift v (hvnorm hv)
    calc
      ‖F v‖ = ‖Function.uncurry P.output (q + v) -
          (∑ᶠ (ν : ℝ) (_ : ν ∈ charges), term ν v)‖ := by
        dsimp [F, G]
        rw [← hshiftSum v]
      _ ≤ K₁ * E := by
        simpa [q, E, exponent, term, charges] using hdata.2.2
      _ ≤ max K₁ 0 * E :=
        mul_le_mul_of_nonneg_right (le_max_left K₁ 0) (Real.exp_pos exponent).le
  have htrans : mixedOutputJet C (fun v : V => G (q + v)) word 0 =
      fastCentralValue P A word x := by
    simpa [fastCentralValue, q] using mixedOutputJet_translate (C := C) G q word (0 : V)
  have hsumJet := mixedOutputJet_finset_sum_on (C := C) chargesFin hU term htermAnal word 0 hzeroU
  have hexpansion : fastExpansionSum g Φ κ word N p x =
      ∑ ν ∈ chargesFin, mixedOutputJet C (term ν) word 0 := by
    unfold fastExpansionSum
    rw [finsum_mem_eq_finite_toFinset_sum _ hcharges]
    apply Finset.sum_congr rfl
    intro ν hνFin
    have hνcharges := hcharges.mem_toFinset.mp hνFin
    have hνcharge : ν ∈ fastChargeSet := hνcharges.1
    have hνpos : 0 ≤ ν := by
      change ν ∈ Set.range (Nat.cast : ℕ → ℝ) at hνcharge
      rcases hνcharge with ⟨n, hn⟩
      rw [← hn]
      exact_mod_cast (Nat.zero_le n)
    simp [term, hνpos, fastValue, FlagPresentation.chargePart, FlagPresentation.withRoomValue] <;> rfl
  have hjet : mixedOutputJet C F word 0 =
      fastCentralValue P A word x - fastExpansionSum g Φ κ word N p x := by
    have hsub := mixedOutputJet_sub_on (C := C) hU (fun v : V => G (q + v))
      (fun v : V => ∑ ν ∈ chargesFin, term ν v) hpassAnal hsumAnal word 0 hzeroU
    calc
      mixedOutputJet C F word 0 =
          mixedOutputJet C (fun v : V => G (q + v)) word 0 -
            mixedOutputJet C (fun v : V => ∑ ν ∈ chargesFin, term ν v) word 0 := by
              simpa [F] using hsub
      _ = fastCentralValue P A word x -
            ∑ ν ∈ chargesFin, mixedOutputJet C (term ν) word 0 := by
              rw [htrans, hsumJet]
      _ = fastCentralValue P A word x - fastExpansionSum g Φ κ word N p x := by
              rw [hexpansion]
  have hjetEstimate := hjetBound F ρ (max K₁ 0 * E) hρ hFAnal hFbound
  have hdesired : ‖fastCentralValue P A word x - fastExpansionSum g Φ κ word N p x‖ ≤ K₂ * E := by
    calc
      _ = ‖mixedOutputJet C F word 0‖ := by rw [hjet]
      _ ≤ K₀ * (max K₁ 0 * E) / ρ ^ word.length := hjetEstimate
      _ = K₂ * E := by
        dsimp [K₂]
        ring
  refine ⟨hxbaseWord, ?_⟩
  simpa [K₂, E, exponent] using hdesired

end Hilbert16.MixedLayers
