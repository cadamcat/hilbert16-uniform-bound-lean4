import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeAssembly
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixValueLast
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Terminal raw functions on the plan room -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- At band `m` the shift `exp (-∑_{l ≥ m} ν_l Z_l)` is `1`, since the sum is empty. -/
private theorem flagShiftFrom_last_eq_one {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (ν : Space m) (z : ComplexSpace (n + k)) : flagShiftFrom E m ν z = 1 := by
  unfold flagShiftFrom
  have hsum : ∑ l : Fin m, (if m ≤ l.val then (ν l : ℂ) * flagScales E z l else 0) = 0 :=
    Finset.sum_eq_zero fun l _ => if_neg (not_le.mpr l.isLt)
  rw [hsum, neg_zero, Complex.exp_zero]

/-- Every exponent of the additive geometric presentation is early at band `m`. -/
private theorem additiveGeom_early_last (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (t : Fin (additiveGeomPresentation hmodel X G).count) :
    (additiveGeomPresentation hmodel X G).Early m t :=
  flagFirstIndex_lt_of_pos_local ((additiveGeomPresentation hmodel X G).exponent_positive t)

/-- At band `m` an extraction depends on its input only through the ordinary part. -/
private theorem paramExtract_last_of_ordinary {E : FlagChartExtension D} (P : FlagPresentation E)
    (hE : ∀ t, P.Early m t) (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (α : Space m) (x y : ComplexSpace (n + k)) (hord : complexOrdinaryPart x = complexOrdinaryPart y) :
    paramExtract P f (fun _ => 0) m le_rfl α x = paramExtract P f (fun _ => 0) m le_rfl α y := by
  have hpt : ∀ z, (P.pointAt m z).1 = fun _ => (0 : ℂ) := by
    intro z
    funext t
    unfold FlagPresentation.pointAt
    simp only [if_pos (hE t)]
  unfold paramExtract
  simp only [hpt, FlagPresentation.shifted, flagShiftFrom_last_eq_one, one_mul, hord]

/-- The map `w ↦ (w, 1)` into the complex space of the ordinary and free variables is analytic. -/
private theorem analyticAt_append_one (w : ComplexSpace n) :
    AnalyticAt ℂ (fun v : ComplexSpace n => (Fin.append v (fun _ : Fin k => (1 : ℂ)) : ComplexSpace (n + k)))
      w := by
  refine (analyticAt_pi_iff (f := fun (i : Fin (n + k)) (v : ComplexSpace n) =>
    (Fin.append v (fun _ : Fin k => (1 : ℂ)) : ComplexSpace (n + k)) i)).mpr fun i => ?_
  refine Fin.addCases (motive := fun i => AnalyticAt ℂ (fun v : ComplexSpace n =>
    (Fin.append v (fun _ : Fin k => (1 : ℂ)) : ComplexSpace (n + k)) i) w) (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticAt w
  · simp only [Fin.append_right]
    exact analyticAt_const

/-- At band `m` the prefix value depends on its input only through the ordinary part. The bin-weighted
branches are excluded by the first indices of the outer and primary leading rows, which lie below `m`
(`06-additive.tex:1279–1434`). -/
private theorem additivePrefixValue_last_of_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (ν : Space m) (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y) :
    additivePrefixValue hmodel X G word sign m le_rfl ν x =
      additivePrefixValue hmodel X G word sign m le_rfl ν y := by
  classical
  have hsO : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < m :=
    flagFirstIndex_lt_of_pos_local (outerLead_coeff_pos_local hmodel G).1
  have hpe : ∀ (f : (Fin (additiveGeomPresentation hmodel X G).count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
      (α' : Space m), paramExtract (additiveGeomPresentation hmodel X G) f (fun _ => 0) m le_rfl α' x =
        paramExtract (additiveGeomPresentation hmodel X G) f (fun _ => 0) m le_rfl α' y :=
    fun f α' => paramExtract_last_of_ordinary _ (additiveGeom_early_last hmodel X G) f α' x y hord
  unfold additivePrefixValue
  dsimp only
  cases hcl : G.clockExpression 0 with
  | ordinary v =>
    dsimp only
    split_ifs with hcon
    · exact absurd hcon (not_le.mpr hsO)
    · dsimp only
      simp only [flagShiftFrom_last_eq_one, one_mul, hord, hpe]
  | primary r0 =>
    dsimp only
    have hl := (primaryLead (G.primary r0)).isLt
    have hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < m :=
      flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).1
    have h1 : ¬ m ≤ min (primaryLead (G.primary r0)).val
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0)))) := by
      omega
    have h2 : ¬ ((primaryLead (G.primary r0)).val < m ∧
        m ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
      fun h => absurd h.2 (not_le.mpr hsO)
    have h3 : ¬ m ≤ (primaryLead (G.primary r0)).val := not_le.mpr hl
    have h4 : ¬ m ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := not_le.mpr hsl
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    simp only [flagShiftFrom_last_eq_one, one_mul, hord, hpe]

/-- At an input whose ordinary part lies in the plan room of the initial working request, the raw function of a
present label of the last band of that request is the prefix value at band `m` and its leaf exponent.

Proof sketch (identity theorem, as `layerCoefficient_eq_leafValue`,
`OneRateLayers/Pending/LayerTerminalCoefficient.lean:36`). `0 < m` (`additiveMap_nodes_pos`), so `α.1 ≠ 0`, and the
label is present: `additiveRawFun` (`PrefixTransitionDefs.lean:26`) is `c.value (complexOrdinaryPart x)` with
`c := flagCoefficient_local ((additiveTree …).array sign).coeff (exponentOfCoordinates m (leafExponent_local α h)))`, the
coefficient read by the atlas of the raw jet (`additiveRawJet`, `ChargeChart.lean:1391`; `l.2.terminalExponent h =
leafExponent_local α h`). `U := additiveBoxRoom X (additiveChartData G) ∩ (additivePrefixData_mk hmodel X G word).room W`
(`= additiveBoxRoom ∩ Metric.ball (complexify b) (additiveOrdRadius X G)` by `rfl`, `PrefixShiftsBase.lean:1048–1050`); the
plan room (`additivePlanRoom`, `ChargeChart.lean:1914`, leaf components taken in `U`) lies in
`V := connectedComponentIn (c.domain ∩ U) (complexify b)` (`leafComponentRoom_local`, at the
listed label or its owned use),
which is open and preconnected (`IsOpen.connectedComponentIn`, `isPreconnected_connectedComponentIn`), contains
`complexify b` and lies in the ball. On `V`, `c.value` and `w ↦ additivePrefixValue … m le_rfl ν (Fin.append w 1)` are
analytic (the band-`m` value is holomorphic on the inputs with ordinary part in the ball:
`analyticOnNhd_additivePrefixValue_last`, `Pending/PrefixValueLast.lean`; it reads `x` only through its ordinary part:
`pointAt m x = (0, ord x)`, `flagShiftFrom E m = 1`), and their germs at `complexify b` agree:
`additiveTerminalArray_coeff_eq_prefixValue` (`TerminalIdentity.lean:27`) and `c.coefficient_germ`. The identity theorem
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) gives equality on `V`; the band-`m` value at `x` equals its value at
`Fin.append (complexOrdinaryPart x) 1`. Source: `06-additive.tex:1713–1748`; `07-regular.tex:478–509`. -/
theorem additiveTerminal_raw_eq_prefixValue (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) (sign : Bool) (α : PacketLabel m) (h : α.1 = Fin.last m)
    (hα : (buildInitialPlan_local ((additivePrefixJet hmodel X G word
      (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R').working.RequestedMainLabel sign α)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) sign α)
    (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ additivePlanRoom hmodel X G word (additiveChartData G)
      (additivePrefixData_mk hmodel X G word)
      (buildInitialPlan_local ((additivePrefixJet hmodel X G word
        (additivePrefixData_mk hmodel X G word)).toCore (additiveMap_nodes_pos hmodel G)) R').working) :
    additiveRawFun hmodel X G word sign α x =
      additivePrefixValue hmodel X G word sign m le_rfl (leafExponent_local α h) x := by
  classical
  have hm : 0 < m := additiveMap_nodes_pos hmodel G
  have hα0 : ¬ α.1 = 0 := by
    rw [h]
    intro h0
    have h1 := congrArg Fin.val h0
    simp only [Fin.val_last, Fin.val_zero] at h1
    omega
  set W := (buildInitialPlan_local ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
    (additiveMap_nodes_pos hmodel G)) R').working with hW
  set ν : Space m := leafExponent_local α h with hν
  set c := flagCoefficient_local (((additiveTree X G word (additivePrefixData_mk hmodel X G word)).array sign).coeff
    (exponentOfCoordinates m ν)) with hc
  have hfinal : c.value (complexOrdinaryPart x) = additivePrefixValue hmodel X G word sign m le_rfl ν x := by
    set U := additiveBoxRoom X (additiveChartData G) ∩ (additivePrefixData_mk hmodel X G word).room W with hU
    have hUopen : IsOpen U :=
      (isOpen_additiveBoxRoom X (additiveChartData G)).inter ((additivePrefixData_mk hmodel X G word).room_open W)
    have hgerm : (fun j => (b j : ℂ)) ∈ U :=
      ⟨germ_mem_additiveBoxRoom X (additiveChartData G), (additivePrefixData_mk hmodel X G word).germ_mem_room W⟩
    set V := connectedComponentIn (c.domain ∩ U) (fun j => (b j : ℂ)) with hV
    have hVopen : IsOpen V := (c.domain_open.inter hUopen).connectedComponentIn
    have hVpre : IsPreconnected V := isPreconnected_connectedComponentIn
    have hVsub : V ⊆ c.domain ∩ U := connectedComponentIn_subset _ _
    have hgermV : (fun j => (b j : ℂ)) ∈ V := mem_connectedComponentIn ⟨c.contains_germ, hgerm⟩
    have hxV : complexOrdinaryPart x ∈ V := by
      unfold additivePlanRoom at hx
      have hlc := hx.2.1
      unfold leafComponentRoom_local at hlc
      rcases hα with listed | ⟨use, used, _, rfl, rfl, _⟩
      · have component := Set.mem_iInter₂.mp hlc.2 (sign, α) listed
        dsimp only at component
        rw [dif_pos h] at component
        exact component
      · have component := Set.mem_iInter₂.mp hlc.1 use used
        rw [dif_pos h] at component
        exact component
    have hcanV : AnalyticOnNhd ℂ c.value V := c.analytic.mono (hVsub.trans Set.inter_subset_left)
    have hVU : V ⊆ U := hVsub.trans Set.inter_subset_right
    have hΦ : AnalyticOnNhd ℂ (fun v : ComplexSpace n =>
        (Fin.append v (fun _ : Fin k => (1 : ℂ)) : ComplexSpace (n + k))) V :=
      fun w _ => analyticAt_append_one w
    have hgV : AnalyticOnNhd ℂ (fun v : ComplexSpace n =>
        additivePrefixValue hmodel X G word sign m le_rfl ν (Fin.append v (fun _ : Fin k => (1 : ℂ)))) V := by
      refine (analyticOnNhd_additivePrefixValue_last hmodel X G word sign ν).comp hΦ ?_
      intro w hw
      show complexOrdinaryPart (Fin.append w (fun _ : Fin k => (1 : ℂ))) ∈
        Metric.ball (complexify b) (additiveOrdRadius X G)
      rw [complexOrdinaryPart_append_one]
      exact (hVU hw).2
    have hgAt : AnalyticAt ℝ (fun t : Space n =>
        additivePrefixValue hmodel X G word sign m le_rfl ν (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) b := by
      have h1 := hgV (fun j => (b j : ℂ)) hgermV
      have h2 : AnalyticAt ℝ (fun t : Space n => complexify t) b := by
        have hL : (fun t : Space n => complexify t) = ⇑(ContinuousLinearMap.pi fun j : Fin n =>
            Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) := by
          funext t
          funext j
          rfl
        rw [hL]
        exact ContinuousLinearMap.analyticAt _ b
      exact AnalyticAt.comp (𝕜 := ℝ) (g := fun v : ComplexSpace n =>
        additivePrefixValue hmodel X G word sign m le_rfl ν (Fin.append v (fun _ : Fin k => (1 : ℂ))))
        (f := fun t : Space n => complexify t) (AnalyticAt.restrictScalars (𝕜 := ℝ) h1) h2
    have hord_eq : ordinaryGermAt b (fun t : Space n =>
        additivePrefixValue hmodel X G word sign m le_rfl ν (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) =
        ComplexOrdinaryGerm.ofFun (fun t : Space n =>
          additivePrefixValue hmodel X G word sign m le_rfl ν (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ))))
          hgAt := by
      unfold ordinaryGermAt
      rw [dif_pos hgAt]
    have htree : (additiveTree X G word (additivePrefixData_mk hmodel X G word)).array =
        additiveATerminalArray X.terminal G word :=
      (additiveRawJet hmodel X G word (additiveChartData G) (additivePrefixData_mk hmodel X G word)).tree_array
    have hcoeffEq : ((additiveTree X G word (additivePrefixData_mk hmodel X G word)).array sign).coeff
        (exponentOfCoordinates m ν) = ((additiveATerminalArray X.terminal G word) sign).coeff
        (exponentOfCoordinates m ν) := by
      rw [htree]
    have hEvR : (fun t : Space n => c.value (fun j => (t j : ℂ))) =ᶠ[nhds b]
        (fun t : Space n =>
          additivePrefixValue hmodel X G word sign m le_rfl ν (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) := by
      refine Germ.coe_eq.mp ?_
      refine c.coefficient_germ.trans ?_
      rw [hcoeffEq, additiveTerminalArray_coeff_eq_prefixValue hmodel X G word sign ν, hord_eq]
      rfl
    have hEvR' : ∀ᶠ t in nhds b, c.value (fun j => (t j : ℂ)) =
        additivePrefixValue hmodel X G word sign m le_rfl ν (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ))) :=
      hEvR
    obtain ⟨ε₁, hε₁, hεR⟩ := Metric.eventually_nhds_iff.mp hEvR'
    obtain ⟨ε₂, hε₂, hballV⟩ := Metric.isOpen_iff.mp hVopen _ hgermV
    have hrpos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    have hreal : ∀ x' : Fin n → ℝ, (∀ i, ‖(x' i : ℂ) - (b i : ℂ)‖ < min ε₁ ε₂) →
        c.value (fun i => (x' i : ℂ)) =
          additivePrefixValue hmodel X G word sign m le_rfl ν (Fin.append (fun i => (x' i : ℂ)) (fun _ : Fin k => (1 : ℂ))) := by
      intro x' hx'
      have hdist : dist x' b < ε₁ := by
        rw [dist_pi_lt_iff hε₁]
        intro i
        rw [Real.dist_eq]
        have hi : ‖(x' i : ℂ) - (b i : ℂ)‖ = |x' i - b i| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hxi := hx' i
        rw [hi] at hxi
        exact lt_of_lt_of_le hxi (min_le_left _ _)
      exact hεR hdist
    have hcomplex := Hilbert16.ComplexExtension.analytic_eq_of_real_eq b hrpos (min_le_right _ _)
      (hcanV.mono hballV) (hgV.mono hballV) hreal
    have hEvC : c.value =ᶠ[nhds (fun j => (b j : ℂ))]
        (fun v : ComplexSpace n => additivePrefixValue hmodel X G word sign m le_rfl ν
          (Fin.append v (fun _ : Fin k => (1 : ℂ)))) := by
      filter_upwards [Metric.ball_mem_nhds (fun j => (b j : ℂ)) hrpos] with z hz
      apply hcomplex z
      intro i
      have hz' := (dist_pi_lt_iff hrpos).mp (Metric.mem_ball.mp hz) i
      simpa only [dist_eq_norm] using hz'
    have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hcanV hgV hVpre hgermV hEvC
    have hval := hEq hxV
    have hordY : complexOrdinaryPart x =
        complexOrdinaryPart (Fin.append (complexOrdinaryPart x) (fun _ : Fin k => (1 : ℂ))) :=
      (complexOrdinaryPart_append_one _).symm
    have hPrefix := additivePrefixValue_last_of_ordinary hmodel X G word sign ν x
      (Fin.append (complexOrdinaryPart x) (fun _ : Fin k => (1 : ℂ))) hordY
    exact hval.trans hPrefix.symm
  unfold additiveRawFun
  rw [if_neg hα0, if_neg hpres, dif_pos h]
  exact hfinal

end Hilbert16.AdditiveA

#print axioms Hilbert16.AdditiveA.additiveTerminal_raw_eq_prefixValue
