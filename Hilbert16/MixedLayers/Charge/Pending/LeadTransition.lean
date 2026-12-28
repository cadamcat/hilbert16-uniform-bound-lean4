import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ExpansionJet
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.FamilyCauchyCost
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.LeadingExpansionBall
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.Prefix
import Hilbert16.MixedLayers.Charge.Pending.Motion
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundAnalyticAtMixedCentralOuter
import Hilbert16.MixedLayers.Pending.MixedPassageJetBoundExistsJetBound
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.PlanRoom
/-!
# The transition of a charge chart at the leading fringe
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


/- Proof sketch (larger, assembly; split freely). `i := mixedLeadNode A = t.band`, `x₀ := (T.test i').input z`,
`Z := flagScales X.extension`, `N := (max 0 t.budget + 1) / mixedLeadCoeff A`. (1) Present prefix: every exponent of the
support (`harray`, `X.array_before`, as in `transition_beforeLead`) and of the monoid vanishes before `i`, so `t.prefixValues = 0`; the
children are the node-`i` entries `c` of `support ∪ monoid` with zero prefix; the truncation terms are the children `< max 0
budget + 1` (`sourcePrefixTruncation`). Every charge `ν ∈ mixedMainChargeSet S c₀` with `ν A_L < max 0 budget + 1` is such a child
(`X.charge_slot`: an argument of the presentation of `ν` has node-`i` entry `ν A_L`; at `ν = 0` the entry `0` is the
monoid's zero). (2) Raw values
(`X.rawFun`): the label is central (`i ≤ lead`); a child `c` is, if `i + 1 < m`, the extraction of charge `c / A_L` at band
`i + 1` (or `0` for negative charge), and, if `i + 1 = m`, the terminal coefficient, which on the plan room equals
`X.leafValue (snoc 0 c)` (`X.leaf` with `harray`, both holomorphic on the connected `leafComponentRoom`, identity
theorem; `leafValue` at band `m` is the extraction of the same presentation). By `X.lead_child`, `exp (-c Z_i) * raw_c =
(X.pres (c / A_L) _).chargePart`. Hence on a ball about `x₀` where all these are defined, `X.transitionFun … = passage jet -
∑ᶠ_{ν ∈ charges, ν < N} chargePart ν` (children `c` with `c / A_L ∉` charges contribute `0`: their presentations have zero value, `X.value_zero`).
(3) `X.expansion N ε 2` with `ε := 1 / (8 A_L)` (`= N / (8 (max 0 budget + 1))`) gives `K₁, L₀, δ₁` (`δ₁ = X.detuningRadius t`,
Charge/Plan.lean) with `‖…‖ ≤ K₁ exp (-(N - ε) Re L(x))` wherever
also `‖L(x)‖ ≤ (Re L(x))^2`. That power bound holds at the fringe beyond thresholds: `side_buffer` with `retained_buffer` (the
later scales have positive real parts there) gives `P.scale i u / (C (referenceLog i u)^(sidePower + 1)) ≤ Re Z_i`, and
`‖Z_i‖ ≤ e^{error} P.scale i u` (`angular_real`), so `‖Z_i‖ ≤ C' Re Z_i (log Re Z_i)^(sidePower + 1)`; with `L = A_L Z_i (1 + Θ)`
and `Re L ≥ A_L Re Z_i / 2` (the smallness of `Θ` relative to `Re Z_i / ‖Z_i‖` that the decay below needs anyway) this gives
`‖L‖ ≤ (Re L)^2`, also on the ball of radius `r` (`mixedLatePoint_motion`). On the fringe of
band `i` beyond family thresholds: `Re L(x) ≥ A_L Re Z_i (1 - 1/(8 (budget + 1)))` (`L = A_L Z_i (1 + Θ)` with `|Θ| ≤ 1/(8 (budget+1))` and `|Im Z_i| ≤ Re Z_i`-type
angular bounds of the room, ratios `Z_l / Z_i` and `h₀` small by `later_ratio`/hierarchy), so `(N - ε) Re L ≥ (budget + 1/2) Re Z_i`.
Domain conditions at `x` (central domain, band-0 extraction domains for the finitely many charges below `N`, `Re L ≥ L₀`, and
the two detuning bounds of the field, `H := W - c₀ L`: `‖H‖ ≤ δ₁ ‖L‖` and `|Re H| ≤ δ₁ Re L`. The coefficients
`c_W - c₀ c_L` of `H` vanish up to the leading node `i` (`X.clock_lead`, leading ratio `c₀`), so `H = ∑_{l > i} h_l Z_l + o_H`
with `o_H` bounded on the box room. First bound: the modulus hierarchy, `‖Z_l‖ / ‖Z_i‖ → 0` for `l > i` beyond the family
thresholds (`angular_real` and the scale order of the path). Second bound: side dominance. On the fringe `Re Z_l > 0` for
`l > i` (`retained_buffer`) and `side_buffer` gives `sideWeight · ∑_{l > i} Re Z_l ≤ Re Z_i`; the test's side weight is at least
the plan's minimum side weight (`side_weight_guard`), which is at least `X.detuningWeight t = 4 (1 + ∑ |h_l|) / (A_L δ₁)`
(`X.detuning_sideWeight`; `t` is a transition of the initial plan, so its weight is a term of the fold `detuningSideWeight`);
hence `|Re H| ≤ (A_L δ₁ / 4) Re Z_i + ‖o_H‖ ≤ δ₁ Re L` once `Re L ≥ (A_L/2) Re Z_i` and `Re Z_i ≥ 4 ‖o_H‖ / (A_L δ₁)`. The
imaginary part of `H` is not bounded by `Re L` at the fringe for separated clocks (`08-mixed.tex:217–246`)) on the
ball of radius `r := ε / (C₀ W)^(m+1)` from `mixedLatePoint_motion` and coverage of the test input. (4) Cauchy
(`complexIndependentJet_bound_of_ball`): jets cost `((Nw + 1)/r)^Nw`, polynomial in `exp (Re Z_i)`, absorbed into
`exp (-(1/2) Re Z_i)` beyond thresholds (`exists_log_absorb`), giving `≤ K exp (-budget Re Z_i)`. -/
/-- At the leading fringe the passage jet minus the charge expansion below the cutoff decays at the budget. -/
theorem MixedChargeChart.leadTransition_jets (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hT : T.Covers (X.plan array R').comparisons)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  have hpre := ChargeLeadTransition.prefix_zero X array harray t hj hpres
  obtain ⟨K₁, L₀, hK₁, hjet⟩ :=
    ChargeLeadTransition.transition_jet_bound_of_expansion_ball X array R' t ht harray hpres hj hpre
  obtain ⟨C₀, ε₀, hC₀, hε₀, hε1, Hb, hHbc, hball⟩ :=
    ChargeLeadTransition.leading_expansion_ball X array R' T seed E' hE t ht hpres hj hpre L₀
  let N := (X.plan array R').working.derivatives.sup List.length
  obtain ⟨Hc, hHcc, hcost⟩ :=
    ChargeLeadTransition.eventually_family_cauchy_cost T N ε₀ C₀ hε₀ hε1 hC₀
  let H₀ : RateThreshold m := ⟨Hb.comparisons ++ Hc.comparisons⟩
  refine ⟨K₁, H₀, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHbc e he
    · exact hHcc e he
  intro K H hK hretained i wd hwd z hz hready
  have hreadyB : Hb.Ready (T.test i).path z.re :=
    fun e he => hready e (hretained e (List.mem_append_left _ he))
  have hreadyC : Hc.Ready (T.test i).path z.re :=
    fun e he => hready e (hretained e (List.mem_append_right _ he))
  let r := ε₀ / (C₀ * Real.exp ((T.test i).path.referenceLog t.band z.re + 1)) ^ (m + 1)
  let s := (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
  have hCpos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hr : 0 < r := div_pos hε₀ (by positivity)
  have hx₀ : (T.test i).input z ∈ Metric.ball ((T.test i).input z) r := Metric.mem_ball_self hr
  have hdata (y : ComplexSpace (n + k)) (hy : y ∈ Metric.ball ((T.test i).input z) r) :=
    hball i z hz hreadyB y hy
  have hcentre := hdata ((T.test i).input z) hx₀
  have hord : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hordinary : complexOrdinaryPart ((T.test i).input z) ∈
      (X.plan array R').working.ordinary.larger := by
    rw [hord]
    exact ((T.test i).room_ordinary_range hz.1).2
  have hplan : complexOrdinaryPart ((T.test i).input z) ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working :=
    fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) hordinary
  have hbound := hjet ((T.test i).input z) r s hr hplan
    (fun c hc hν => hcentre.2.1 c hc hν (t.band.val + 1))
    (fun y hy => (hdata y hy).2.2.2.1)
    (fun ν hν hmem hlt y hy => (hdata y hy).2.2.1 ν hν hmem hlt 0)
    (fun y hy => (hdata y hy).2.2.2.2) wd
  have hn : wd.length ≤ N := Finset.le_sup hwd
  have hfactor := hcost i t.sign t.band z hz hreadyC wd.length hn
  calc
    _ ≤ (K₁ * Real.exp (-(t.budget + 1 / 2) * s)) /
        (r / ((wd.length : ℝ) + 1)) ^ wd.length := hbound
    _ = (K₁ * Real.exp (-(t.budget + 1 / 2) * s)) *
        (1 / (r / ((wd.length : ℝ) + 1)) ^ wd.length) := by ring
    _ ≤ (K₁ * Real.exp (-(t.budget + 1 / 2) * s)) * Real.exp (s / 2) :=
      mul_le_mul_of_nonneg_left hfactor (mul_nonneg hK₁ (Real.exp_pos _).le)
    _ = K₁ * Real.exp (-t.budget * s) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ K * Real.exp (-t.budget * s) :=
      mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

end Hilbert16.MixedLayers
