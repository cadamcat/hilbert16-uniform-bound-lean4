import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.AnalyticBallRealDerivatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RealPartBallDerivatives
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.AnchorWindow
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ChargeBinRemainder
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ChargeChildren
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ChargeReindex
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ExpansionAnalytic
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.LeadBall
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBinLead
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.PrefixZeroLead
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaQPoint
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.TransitionBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
/-! # Jets of the leading fringe transition under a side weight bound -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem exists_pow_mul_exp_neg_bound' (P : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ P * Real.exp (-(c * x)) ≤ K := by
  classical
  set f : ℝ → ℝ := fun x => (1 + x) ^ P * Real.exp (-(c * x)) with hf
  have hcont : Continuous f := by
    rw [hf]; fun_prop
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P : ℝ) c hc
  have hupper : Filter.Tendsto
      (fun x : ℝ => (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))))
      Filter.atTop (nhds 0) := by
    simpa using hbase.const_mul ((2 : ℝ) ^ P)
  have htend : Filter.Tendsto f Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [hf]
      exact mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) P) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : (0 : ℝ) ≤ x := by linarith
      have hle : (1 + x) ^ P ≤ (2 * x) ^ P :=
        pow_le_pow_left₀ (by linarith) (by linarith) P
      calc (1 + x) ^ P * Real.exp (-(c * x)) ≤ (2 * x) ^ P * Real.exp (-(c * x)) := by
            gcongr
        _ = (2 : ℝ) ^ P * (x ^ P * Real.exp (-(c * x))) := by rw [mul_pow]; ring
        _ = (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))) := by rw [Real.rpow_natCast]
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ x : ℝ, R₀ ≤ x → f x ≤ 1 := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop, f x ∈ Metric.closedBall (0 : ℝ) 1 :=
      htend (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num))
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 hev
    refine ⟨R₀, fun x hx => ?_⟩
    have h := hR₀ x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    have := (abs_le.1 h).2
    linarith
  set R := max R₀ 0 with hRdef
  have hRle : ∀ x : ℝ, R ≤ x → f x ≤ 1 := fun x hx => hR₀ x ((le_max_left _ _).trans hx)
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) R).Nonempty from ⟨0, le_refl 0, le_max_right _ _⟩)
    hcont.continuousOn
  refine ⟨max 1 (f x₀), le_trans zero_le_one (le_max_left _ _), fun x hx => ?_⟩
  rcases lt_or_ge x R with h | h
  · exact (hx₀max ⟨hx, le_of_lt h⟩).trans (le_max_right _ _)
  · exact (hRle x h).trans (le_max_left _ _)

private theorem exists_poly_exp_absorb' (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (P Q : ℕ) {d₁ d₂ d₀ : ℝ} (hd₁ : d₀ < d₁) (hd₂ : d₀ < d₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
      (A₁ * ((1 + r) ^ P * Real.exp (-(d₁ * r))) + A₂ * Real.exp (-(d₂ * r))) *
        (1 + r) ^ Q ≤ K * Real.exp (-(d₀ * r)) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_pow_mul_exp_neg_bound' (P + Q) (sub_pos.mpr hd₁)
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_pow_mul_exp_neg_bound' Q (sub_pos.mpr hd₂)
  refine ⟨A₁ * K₁ + A₂ * K₂, add_nonneg (mul_nonneg hA₁ hK₁0) (mul_nonneg hA₂ hK₂0),
    fun r hr => ?_⟩
  have hsplit : Real.exp (-(d₁ * r)) = Real.exp (-((d₁ - d₀) * r)) * Real.exp (-(d₀ * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit₂ : Real.exp (-(d₂ * r)) = Real.exp (-((d₂ - d₀) * r)) * Real.exp (-(d₀ * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : A₁ * ((1 + r) ^ (P + Q) * Real.exp (-((d₁ - d₀) * r))) ≤ A₁ * K₁ :=
    mul_le_mul_of_nonneg_left (hK₁ r hr) hA₁
  have h2 : A₂ * ((1 + r) ^ Q * Real.exp (-((d₂ - d₀) * r))) ≤ A₂ * K₂ :=
    mul_le_mul_of_nonneg_left (hK₂ r hr) hA₂
  calc (A₁ * ((1 + r) ^ P * Real.exp (-(d₁ * r))) + A₂ * Real.exp (-(d₂ * r))) * (1 + r) ^ Q
      = Real.exp (-(d₀ * r)) * (A₁ * ((1 + r) ^ (P + Q) * Real.exp (-((d₁ - d₀) * r))) +
          A₂ * ((1 + r) ^ Q * Real.exp (-((d₂ - d₀) * r)))) := by
        rw [hsplit, hsplit₂, pow_add]; ring
    _ ≤ Real.exp (-(d₀ * r)) * (A₁ * K₁ + A₂ * K₂) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith
    _ = (A₁ * K₁ + A₂ * K₂) * Real.exp (-(d₀ * r)) := by ring

private theorem complexIndependentJet_eventuallyEq' {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[nhds x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[nhds x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [complexIndependentJet, hy]

private theorem ord_mem_of_ball (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {w : ComplexSpace n} (hw : w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G)) :
    w ∈ (additiveChartData G).ordinaryDomain := by
  have hr := additiveOrdRadius_pos X G
  have h4 : w ∈ Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
    Metric.ball_subset_ball (by linarith) hw
  exact (ball_four_additiveOrdRadius_subset X G h4).1.1

set_option maxHeartbeats 8000000 in
/-- Jets of the outer leading fringe transition, given that the minimal side weight of the plan
pays the later coefficients of the charge shift against the budget:
`⌈cut / A₀⌉ · S < (⌈cut / A₀⌉ A₀ − budget) · sw_min`, where `cut` is the truncation cutoff and `S`
the mass of the later coefficients of `chargeBaseShift`. Then the first dropped charge
`e^{-(K+1)(Q - q)}` of the finite expansion pays the budget on the whole fringe.
Source: `06-additive.tex:1300–1365`; `07-regular.tex:449–457,535–557`. -/
theorem additive_leadTransition_jets_of_sideWeight (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : t.band = additiveOuterLeadNode hmodel G)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hsw : (⌈((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation
          t ht).cutoff / additiveOuterLeadCoeff hmodel G⌉₊ : ℝ) *
        (∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then |chargeBaseShift hmodel G u| else 0) <
      ((⌈((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation
          t ht).cutoff / additiveOuterLeadCoeff hmodel G⌉₊ : ℝ) * additiveOuterLeadCoeff hmodel G -
          t.budget) *
        (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  -- the plan, its truncation and the cutoff
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht with htr
  set A₀ : ℝ := additiveOuterLeadCoeff hmodel G with hA₀def
  have hA₀ : 0 < A₀ := additiveOuterLeadCoeff_pos hmodel G
  set cut : ℝ := tr.cutoff with hcutdef
  have hcut_eq : cut = max 0 t.budget + 1 := rfl
  have hcutpos : 0 < cut := by
    rw [hcut_eq]; have := le_max_left 0 t.budget; linarith
  have hbcut : t.budget < cut := tr.deeper
  -- the largest retained charge
  set Kc : ℕ := ⌈cut / A₀⌉₊ - 1 with hKcdef
  have hceil_pos : 1 ≤ ⌈cut / A₀⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (div_pos hcutpos hA₀)))
  have hKc1 : Kc + 1 = ⌈cut / A₀⌉₊ := Nat.sub_add_cancel hceil_pos
  have hKc : ∀ n' : ℕ, n' ≤ Kc ↔ (n' : ℝ) * A₀ < cut := by
    intro n'
    constructor
    · intro hn
      have h1 : n' < ⌈cut / A₀⌉₊ := by omega
      have h2 := Nat.lt_ceil.mp h1
      rwa [lt_div_iff₀ hA₀] at h2
    · intro h
      have h1 : (n' : ℝ) < cut / A₀ := by rwa [lt_div_iff₀ hA₀]
      have h2 := Nat.lt_ceil.mpr h1
      omega
  have hKcR : ((Kc : ℝ) + 1) = (⌈cut / A₀⌉₊ : ℝ) := by
    rw [← hKc1]; push_cast; ring
  have hKcA : cut ≤ ((Kc : ℝ) + 1) * A₀ := by
    have h := Nat.le_ceil (cut / A₀)
    rw [hKcR]
    rwa [div_le_iff₀ hA₀] at h
  -- the zero prefix, the terms and the charges
  have hα0 : t.prefixValues = 0 :=
    lead_prefixValues_eq_zero hmodel X G word t.sign (le_of_eq hband) t.prefixValues hpres
  set terms := tr.terms with htermsdef
  have hterms_child : ∀ c ∈ terms, c ∈ (additiveTree X G word
      (additivePrefixData_mk hmodel X G word)).children t.sign t.band t.prefixValues :=
    fun c hc => ((tr.exact_terms c).mp hc).1
  have hterms_lt : ∀ c ∈ terms, c < cut := fun c hc => ((tr.exact_terms c).mp hc).2
  set Nset : Finset ℕ := (Finset.range (Kc + 1)).filter
    (fun n' : ℕ => ((n' : ℝ) * A₀) ∈ terms) with hNset
  have hNsub : Nset ⊆ Finset.range (Kc + 1) := Finset.filter_subset _ _
  have hNfull : ∀ n' ≤ Kc, (X.prefactors word t.sign n').Nonempty → n' ∈ Nset := by
    intro n' hn' hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    refine (tr.exact_terms _).mpr ⟨?_, (hKc n').mp hn'⟩
    have hmem := charge_mem_children_lead hmodel X G word t.sign hband n' hne
    rw [hα0]
    exact hmem
  -- the charge of a child
  set nf : ℝ → ℕ := fun c =>
    additiveCharge hmodel G (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) with hnfdef
  have hnf_eq : ∀ c : ℝ, nf c = ⌊c / A₀ + 1 / 2⌋₊ := by
    intro c
    have hlt : (additiveOuterLeadNode hmodel G).val < t.band.val + 1 := by
      rw [hband]; exact Nat.lt_succ_self _
    simp only [hnfdef, additiveCharge, hlt, dite_true]
    have hidx : (⟨(additiveOuterLeadNode hmodel G).val, hlt⟩ : Fin (t.band.val + 1)) =
        Fin.last t.band.val := Fin.ext (by simp [hband])
    rw [hidx, Fin.snoc_last]
  have hnf : ∀ n' : ℕ, nf ((n' : ℝ) * A₀) = n' := by
    intro n'
    rw [hnf_eq, mul_div_cancel_right₀ _ hA₀.ne']
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  -- the remainder of the finite charge expansion
  obtain ⟨T₀, Cr, cr, hCr, hcr, hS3⟩ := additive_outerBins_charge_remainder X G word t.sign Kc
  -- the side weight pays the later coefficients
  set S : ℝ := ∑ u : Fin m, if additiveOuterLeadNode hmodel G < u then
    |chargeBaseShift hmodel G u| else 0 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => by split_ifs <;> positivity
  set swmin : ℝ := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight with hswmin
  have hsw' : ((Kc : ℝ) + 1) * S < (((Kc : ℝ) + 1) * A₀ - t.budget) * swmin := by
    rw [hKcR]; exact hsw
  have hgap : 0 < ((Kc : ℝ) + 1) * A₀ - t.budget := by linarith
  have hswpos : 0 < swmin := by
    by_contra hneg
    rw [not_lt] at hneg
    have h1 : (((Kc : ℝ) + 1) * A₀ - t.budget) * swmin ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hgap.le hneg
    have h2 : 0 ≤ ((Kc : ℝ) + 1) * S := mul_nonneg (by positivity) hS0
    linarith
  set d₁ : ℝ := ((Kc : ℝ) + 1) * (A₀ - S / swmin) with hd₁def
  have hd₁ : t.budget < d₁ := by
    have h1 : ((Kc : ℝ) + 1) * S / swmin < ((Kc : ℝ) + 1) * A₀ - t.budget := by
      rw [div_lt_iff₀ hswpos]; exact hsw'
    have h2 : d₁ = ((Kc : ℝ) + 1) * A₀ - ((Kc : ℝ) + 1) * S / swmin := by
      rw [hd₁def]; ring
    linarith
  -- the modulus threshold
  set M : ℝ := max 1 ((max 0 t.budget + 1) / cr + 1) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hd₂ : t.budget < cr * M := by
    have h1 : (max 0 t.budget + 1) / cr + 1 ≤ M := le_max_right _ _
    have h2 : cr * ((max 0 t.budget + 1) / cr + 1) = max 0 t.budget + 1 + cr := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hcr.le
    have h4 := le_max_right 0 t.budget
    linarith
  -- the balls of the fringe
  obtain ⟨H₀, Kq, Cp, P, hH₀, hball⟩ :=
    additive_leadFringe_ball hmodel X G word R' T hT hrooms t.sign M T₀
  set C' : ℝ := |Cp| + 1 with hC'def
  have hC'1 : 1 ≤ C' := by rw [hC'def]; have := abs_nonneg Cp; linarith
  have hCpC' : Cp ≤ C' := by rw [hC'def]; have := le_abs_self Cp; linarith
  -- the jets of bin sums
  set Nmax : ℕ := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives.sup List.length with hNmax
  obtain ⟨Cbw, hCbw0, hbw⟩ := binWindow_independentJet_bound Nmax
  -- the absorption of the polynomial factors
  set Pc : ℕ := ⌈Cr⌉₊ with hPc
  set A₁ : ℝ := Cbw * Cr * (1 + C') ^ Cr * Real.exp (((Kc : ℝ) + 1) * Kq) *
    (2 * ((Nmax : ℝ) + 1) * C') ^ Nmax with hA₁def
  set A₂ : ℝ := Cbw * Cr * (2 * ((Nmax : ℝ) + 1) * C') ^ Nmax with hA₂def
  have hA₁ : 0 ≤ A₁ := by rw [hA₁def]; positivity
  have hA₂ : 0 ≤ A₂ := by rw [hA₂def]; positivity
  obtain ⟨Kabs, hKabs0, hKabs⟩ := exists_poly_exp_absorb' A₁ A₂ hA₁ hA₂ (P * Pc) (P * Nmax) hd₁ hd₂
  refine ⟨Kabs, H₀, hH₀, ?_⟩
  intro Kf H hKf hH i' word' hword z hz hready
  -- the point on the fringe of the leading band
  have hz' : z ∈ ((T.test i').geometry.room t.sign (additiveOuterLeadNode hmodel G)).fringe := by
    rw [← hband]; exact hz
  have hready₀ : H₀.Ready (T.test i').path z.re := fun e he => hready e (hH e he)
  obtain ⟨hrM, ρ, hρ, hρ1, hρC, hy⟩ := hball i' z hz' hready₀
  set x₀ := (T.test i').input z with hx₀
  set r : ℝ := (((T.test i').geometry.determination t.sign (additiveOuterLeadNode hmodel G)).scale
      (additiveOuterLeadNode hmodel G) z).re with hrdef
  have hr_goal : (((T.test i').geometry.determination t.sign t.band).scale t.band z).re = r := by
    rw [hrdef, hband]
  rw [hr_goal]
  have hr0 : 0 ≤ r := by linarith
  set sw : ℝ := (T.test i').geometry.sideWeight with hswdef
  have hsw_ge : swmin ≤ sw := (T.test i').side_weight_guard
  have hswpos' : 0 < sw := lt_of_lt_of_le hswpos hsw_ge
  -- the bin series of the transition
  set L : ComplexSpace (n + k) → ℝ := fun y => 16 * (outerLeadLog hmodel G y).re with hLdef
  set LT : ℤ → ComplexSpace (n + k) → ℂ := fun p y =>
    X.jet word (chartClock0Val G y) (chartClock1Val G y)
        (chartBoundedOrd G (complexOrdinaryPart y)) -
      ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) y t.band) *
        additiveOuterBinTerm hmodel X G word t.sign (t.band.val + 1)
          (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
          p y with hLTdef
  have hfun : additiveTransitionFun hmodel X G word t terms =
      fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * LT p y := by
    funext y
    exact additiveTransitionFun_lead_bins hmodel X G word t hband hpres terms hterms_child y
  rw [hfun]
  -- the finite charge expansions of the bins
  set g : ℤ → ComplexSpace (n + k) → ℂ := fun p y =>
    X.jet word (chartClock0Val G y) (chartClock1Val G y)
        (chartBoundedOrd G (complexOrdinaryPart y)) -
      ∑ n' ∈ Nset, Complex.exp (-(n' : ℂ) * (chartClock1Val G y - chartClock0Val G y)) *
        chargeFringeTerm X.denominator (X.prefactors word t.sign n') (X.fringe word t.sign n')
          (binOrderOuter X G word t.sign n' p) (binAnchor p)
          (chartClock0Val G y) (chartClock1Val G y)
          (chartBoundedOrd G (complexOrdinaryPart y)) with hgdef
  have hLTg : ∀ p : ℤ, ∀ y ∈ Metric.ball x₀ ρ, LT p y = g p y := by
    intro p y hyb
    obtain ⟨-, -, -, -, -, -, hQne, hQlog, hq, -⟩ := hy y hyb
    simp only [hLTdef, hgdef]
    congr 1
    have hterm : ∀ c ∈ terms,
        Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) y t.band) *
          additiveOuterBinTerm hmodel X G word t.sign (t.band.val + 1)
            (Nat.succ_le_of_lt t.band.isLt) (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
            p y =
        if c = (nf c : ℝ) * A₀ then
          Complex.exp (-((nf c : ℕ) : ℂ) * (chartClock1Val G y - chartClock0Val G y)) *
            chargeFringeTerm X.denominator (X.prefactors word t.sign (nf c))
              (X.fringe word t.sign (nf c)) (binOrderOuter X G word t.sign (nf c) p)
              (binAnchor p) (chartClock0Val G y) (chartClock1Val G y)
              (chartBoundedOrd G (complexOrdinaryPart y))
        else 0 := by
      intro c _
      rw [additiveOuterBinTerm_lead hmodel X G word t.sign hband _ t.prefixValues c p y
        hQne hQlog hq]
      by_cases hc : c = (nf c : ℝ) * A₀
      · rw [ite_cond_eq_true _ _ (eq_true ⟨hα0, hc⟩), ite_cond_eq_true _ _ (eq_true hc)]
      · rw [ite_cond_eq_false _ _ (eq_false (fun h => hc h.2)), ite_cond_eq_false _ _ (eq_false hc)]
    rw [Finset.sum_congr rfl hterm]
    exact sum_terms_eq_sum_charges hA₀ terms Kc hKc hterms_lt nf hnf (fun n' =>
      Complex.exp (-(n' : ℂ) * (chartClock1Val G y - chartClock0Val G y)) *
        chargeFringeTerm X.denominator (X.prefactors word t.sign n') (X.fringe word t.sign n')
          (binOrderOuter X G word t.sign n' p) (binAnchor p) (chartClock0Val G y) (chartClock1Val G y)
          (chartBoundedOrd G (complexOrdinaryPart y)))
  -- the jet of the bin series equals that of the charge expansions near the test input
  have hev : (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * LT p y) =ᶠ[nhds x₀]
      (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * g p y) := by
    filter_upwards [Metric.ball_mem_nhds x₀ hρ] with y hyb
    congr 1
    funext p
    rw [hLTg p y hyb]
  rw [(complexIndependentJet_eventuallyEq' hev word').eq_of_nhds]
  -- analyticity on the ball
  have hord : ∀ y ∈ Metric.ball x₀ ρ,
      complexOrdinaryPart y ∈ (additiveChartData G).ordinaryDomain :=
    fun y hyb => ord_mem_of_ball X G (hy y hyb).1
  set fL : ComplexSpace (n + k) → ℂ := fun y => (16 : ℂ) * outerLeadLog hmodel G y with hfLdef
  have hfLan : AnalyticOnNhd ℂ fL (Metric.ball x₀ ρ) := by
    intro y hyb
    exact analyticAt_const.mul (analyticAt_const.add
      (analyticAt_nodeScaleLog _ _ (hord y hyb).1.1.1))
  have hLeq : L = fun y => (fL y).re := by
    funext y
    simp [hLdef, hfLdef]
  -- the window of bins at the test input
  set W₀ : Finset ℤ := Finset.Icc (⌊L x₀⌋ - 1) (⌊L x₀⌋ + 2) with hW₀
  have hwin : ∀ p ∈ W₀, ∀ y ∈ Metric.ball x₀ ρ,
      (1 / 2) * ‖chartClock1Val G y‖ ≤ binAnchor p ∧ binAnchor p ≤ 2 * ‖chartClock1Val G y‖ := by
    intro p hp y hyb
    obtain ⟨-, -, -, -, hθ, -, hQne, hQlog, -, hmot, -⟩ := hy y hyb
    refine binAnchor_window (L₀ := (outerLeadLog hmodel G x₀).re) ?_ hQne hQlog hθ ?_
    · simpa [hW₀, hLdef] using hp
    · calc |(outerLeadLog hmodel G y).re - (outerLeadLog hmodel G x₀).re|
          = |(outerLeadLog hmodel G y - outerLeadLog hmodel G x₀).re| := by rw [Complex.sub_re]
        _ ≤ ‖outerLeadLog hmodel G y - outerLeadLog hmodel G x₀‖ := Complex.abs_re_le_norm _
        _ ≤ 1 / 64 := hmot
  have hgan : ∀ p ∈ W₀, AnalyticOnNhd ℂ (g p) (Metric.ball x₀ ρ) := by
    intro p hp y hyb
    obtain ⟨-, hclk, -, hw, -⟩ := hy y hyb
    have hqR : ‖chartClock0Val G y‖ < binAnchor p := by
      have h1 := hclk.2.1
      have h2 := (hwin p hp y hyb).1
      have h3 := norm_nonneg (chartClock0Val G y)
      linarith
    have hH := analyticAt_chargeExpansion X word t.sign Nset
      (fun n' => binOrderOuter X G word t.sign n' p) (binAnchor p) hclk hw hqR
      (by linarith [(hwin p hp y hyb).2, norm_nonneg (chartClock1Val G y)])
    exact analyticAt_comp_of (analyticAt_additiveChartPoint (additiveChartData G) y (hord y hyb)) hH
  -- the bounds of the charge expansions on the ball
  set Mg : ℝ := Cr * ((1 + C') ^ Cr * (1 + r) ^ (P * Pc) * Real.exp (((Kc : ℝ) + 1) * Kq) *
      Real.exp (-(d₁ * r)) + Real.exp (-((cr * M) * r))) with hMgdef
  have hMg0 : 0 ≤ Mg := by rw [hMgdef]; positivity
  have hgbd : ∀ p ∈ W₀, ∀ y ∈ Metric.ball x₀ ρ, ‖g p y‖ ≤ Mg := by
    intro p hp y hyb
    obtain ⟨-, hclk, hT₀, hw, -, -, -, -, -, -, hQlow, hQup, hre⟩ := hy y hyb
    have hrem := hS3 (chartClock0Val G y) (chartClock1Val G y) (chartBoundedOrd G (complexOrdinaryPart y))
      p Nset hclk hT₀ hw (hwin p hp y hyb).1 (hwin p hp y hyb).2 hNsub hNfull
    refine hrem.trans ?_
    rw [hMgdef]
    refine mul_le_mul_of_nonneg_left ?_ hCr.le
    set Qn := ‖chartClock1Val G y‖ with hQn
    -- the polynomial factor
    have hpow1 : (1 : ℝ) ≤ (1 + r) ^ P := one_le_pow₀ (by linarith)
    have hQn_le : 1 + Qn ≤ (1 + C') * (1 + r) ^ P := by
      have h1 : Qn ≤ C' * (1 + r) ^ P :=
        hQup.trans (mul_le_mul_of_nonneg_right hCpC' (by positivity))
      have h2 : (1 + C') * (1 + r) ^ P = (1 + r) ^ P + C' * (1 + r) ^ P := by ring
      linarith
    have hrpow : (1 + Qn) ^ Cr ≤ (1 + C') ^ Cr * (1 + r) ^ (P * Pc) := by
      calc (1 + Qn) ^ Cr ≤ ((1 + C') * (1 + r) ^ P) ^ Cr :=
            Real.rpow_le_rpow (by positivity) hQn_le hCr.le
        _ = (1 + C') ^ Cr * ((1 + r) ^ P) ^ Cr := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (1 + C') ^ Cr * ((1 + r) ^ P) ^ (Pc : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le hpow1 (Nat.le_ceil Cr)
        _ = (1 + C') ^ Cr * (1 + r) ^ (P * Pc) := by
            rw [Real.rpow_natCast, ← pow_mul]
    -- the charge factor
    have hSsw : S / sw ≤ S / swmin := div_le_div_of_nonneg_left hS0 hswpos hsw_ge
    have hexp : ‖Complex.exp (-(chartClock1Val G y - chartClock0Val G y))‖ ^ (Kc + 1) ≤
        Real.exp (((Kc : ℝ) + 1) * Kq) * Real.exp (-(d₁ * r)) := by
      rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hre' : A₀ * r - S * r / sw - Kq ≤ (chartClock1Val G y - chartClock0Val G y).re := hre
      have hSr : S * r / sw ≤ S / swmin * r := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hSsw hr0
      have hneg : (-(chartClock1Val G y - chartClock0Val G y)).re =
          -(chartClock1Val G y - chartClock0Val G y).re := Complex.neg_re _
      rw [hneg, hd₁def]
      push_cast
      nlinarith
    have hexp2 : Real.exp (-(cr * Qn)) ≤ Real.exp (-((cr * M) * r)) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hQlow hcr.le
      linarith
    have hprod := mul_le_mul hrpow hexp (by positivity) (by positivity)
    calc (1 + Qn) ^ Cr * ‖Complex.exp (-(chartClock1Val G y - chartClock0Val G y))‖ ^ (Kc + 1) +
          Real.exp (-(cr * Qn))
        ≤ (1 + C') ^ Cr * (1 + r) ^ (P * Pc) *
            (Real.exp (((Kc : ℝ) + 1) * Kq) * Real.exp (-(d₁ * r))) +
          Real.exp (-((cr * M) * r)) := add_le_add hprod hexp2
      _ = (1 + C') ^ Cr * (1 + r) ^ (P * Pc) * Real.exp (((Kc : ℝ) + 1) * Kq) *
            Real.exp (-(d₁ * r)) + Real.exp (-((cr * M) * r)) := by ring
  -- the bin window bound at the test input
  set D0 : ℝ := max 1 (2 * ((Nmax : ℝ) + 1) / ρ) with hD0def
  have hD01 : 1 ≤ D0 := le_max_left _ _
  have hlen : word'.length ≤ Nmax := Finset.le_sup (f := List.length) hword
  have hLcd : ContDiffOn ℝ (⊤ : ℕ∞) L (Metric.ball x₀ ρ) := by
    rw [hLeq]
    exact Complex.reCLM.contDiff.comp_contDiffOn ((hfLan.contDiffOn Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ)
  have hLder : ∀ r' : ℕ, 1 ≤ r' → r' ≤ Nmax → ‖iteratedFDeriv ℝ r' L x₀‖ ≤ D0 ^ r' := by
    intro r' hr1 hrN
    have hb : ∀ y ∈ Metric.ball x₀ ρ, ‖fL y - fL x₀‖ ≤ 1 / 4 := by
      intro y hyb
      obtain ⟨-, -, -, -, -, -, -, -, -, hmot, -⟩ := hy y hyb
      have h16 : fL y - fL x₀ = (16 : ℂ) * (outerLeadLog hmodel G y - outerLeadLog hmodel G x₀) := by
        rw [hfLdef]; ring
      rw [h16, norm_mul]
      have hn : ‖(16 : ℂ)‖ = 16 := by norm_num
      rw [hn]
      linarith
    have h := realPart_iteratedFDeriv_bound_of_analytic_ball hρ (by norm_num) hfLan hb Nmax r' hr1 hrN
    rw [hLeq]
    calc ‖iteratedFDeriv ℝ r' (fun y => (fL y).re) x₀‖
        ≤ 1 / 4 * (2 * ((Nmax : ℝ) + 1) / ρ) ^ r' := h
      _ ≤ 1 * D0 ^ r' := mul_le_mul (by norm_num)
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity) (by norm_num)
      _ = D0 ^ r' := one_mul _
  have hterm : ∀ p ∈ Finset.Icc (⌊L x₀⌋ - 1) (⌊L x₀⌋ + 2),
      ContDiffOn ℝ (⊤ : ℕ∞) (g p) (Metric.ball x₀ ρ) ∧
        ∀ r' : ℕ, r' ≤ Nmax → ‖iteratedFDeriv ℝ r' (g p) x₀‖ ≤ Mg * D0 ^ r' := by
    intro p hp
    have hp' : p ∈ W₀ := hp
    refine ⟨((hgan p hp').contDiffOn Metric.isOpen_ball.uniqueDiffOn).restrict_scalars ℝ, fun r' hr' => ?_⟩
    have hN1 : (0 : ℝ) < (Nmax : ℝ) + 1 := by positivity
    have hδ : 0 < ρ / ((Nmax : ℝ) + 1) := div_pos hρ hN1
    have hx : x₀ ∈ Metric.ball x₀ (ρ - (r' : ℝ) * (ρ / ((Nmax : ℝ) + 1))) := by
      rw [Metric.mem_ball, dist_self, sub_pos]
      have hrN : (r' : ℝ) ≤ Nmax := by exact_mod_cast hr'
      rw [mul_div_assoc', div_lt_iff₀ hN1]
      nlinarith
    have h := real_iteratedFDeriv_bound_of_analytic_ball hMg0 hδ (hgan p hp') (hgbd p hp') r' hx
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hMg0)
    apply pow_le_pow_left₀ (by positivity)
    rw [show 2 / (ρ / ((Nmax : ℝ) + 1)) = 2 * ((Nmax : ℝ) + 1) / ρ by field_simp]
    exact le_max_right _ _
  have hbw' := hbw (n + k) (Metric.ball x₀ ρ) L g x₀ Mg D0 Metric.isOpen_ball
    (Metric.mem_ball_self hρ) hLcd hMg0 hD01 hLder hterm word' hlen
  -- the radius is polynomial in the real part of the leading scale
  have hpow1 : (1 : ℝ) ≤ (1 + r) ^ P := one_le_pow₀ (by linarith)
  have hD0le : D0 ≤ 2 * ((Nmax : ℝ) + 1) * C' * (1 + r) ^ P := by
    have h2N : (2 : ℝ) ≤ 2 * ((Nmax : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Nmax := Nat.cast_nonneg _
      linarith
    apply max_le
    · have h1 : (1 : ℝ) ≤ C' * (1 + r) ^ P := one_le_mul_of_one_le_of_one_le hC'1 hpow1
      nlinarith
    · have h1 : 1 / ρ ≤ C' * (1 + r) ^ P :=
        hρC.trans (mul_le_mul_of_nonneg_right hCpC' (by positivity))
      have h2 : 2 * ((Nmax : ℝ) + 1) / ρ = 2 * ((Nmax : ℝ) + 1) * (1 / ρ) := by ring
      rw [h2, mul_assoc (2 * ((Nmax : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hD0pow : D0 ^ Nmax ≤ (2 * ((Nmax : ℝ) + 1) * C') ^ Nmax * (1 + r) ^ (P * Nmax) := by
    calc D0 ^ Nmax ≤ (2 * ((Nmax : ℝ) + 1) * C' * (1 + r) ^ P) ^ Nmax :=
          pow_le_pow_left₀ (by positivity) hD0le _
      _ = (2 * ((Nmax : ℝ) + 1) * C') ^ Nmax * (1 + r) ^ (P * Nmax) := by
          rw [mul_pow, ← pow_mul]
  have hfin := hKabs r hr0
  have hKf' : Kabs * Real.exp (-(t.budget * r)) ≤ Kf * Real.exp (-t.budget * r) := by
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right hKf (Real.exp_pos _).le
  calc ‖complexIndependentJet word' (fun y => ∑ᶠ p : ℤ, (binBump (L y - p) : ℂ) * g p y) x₀‖
      ≤ Cbw * Mg * D0 ^ Nmax := hbw'
    _ ≤ Cbw * Mg * ((2 * ((Nmax : ℝ) + 1) * C') ^ Nmax * (1 + r) ^ (P * Nmax)) :=
        mul_le_mul_of_nonneg_left hD0pow (by positivity)
    _ = (A₁ * ((1 + r) ^ (P * Pc) * Real.exp (-(d₁ * r))) +
          A₂ * Real.exp (-((cr * M) * r))) * (1 + r) ^ (P * Nmax) := by
        rw [hA₁def, hA₂def, hMgdef]; ring
    _ ≤ Kabs * Real.exp (-(t.budget * r)) := hfin
    _ ≤ Kf * Real.exp (-t.budget * r) := hKf'

end Hilbert16.AdditiveA
