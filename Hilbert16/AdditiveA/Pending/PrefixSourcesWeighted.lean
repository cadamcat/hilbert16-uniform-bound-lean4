import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.DefectBound
import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.SourceLosses
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.TransitionWindow
/-!
# Source bounds of the prefix labels on the weighted bands
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### The cutoff sources of one weighted label -/

/-- The simple cost of a node at a point of a band room: the modulus of its scale. -/
private def wsCost {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (j r : Fin m)
    (z : ℂ) : ℝ :=
  Real.exp ((T.geometry.determination sign j).logarithm r z).re

/-- A cutoff node of least simple cost at a point. -/
private def wsArgmin {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (j : Fin m)
    (z : ℂ) : Fin m := by
  classical
  exact if h : (cutoffNodes F j).Nonempty then
    Classical.choose ((cutoffNodes F j).exists_min_image (fun r => wsCost T sign j r z) h)
  else j

private theorem wsArgmin_spec {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool)
    (j : Fin m) (z : ℂ) (h : (cutoffNodes F j).Nonempty) :
    wsArgmin T sign j z ∈ cutoffNodes F j ∧
      ∀ r ∈ cutoffNodes F j, wsCost T sign j (wsArgmin T sign j z) z ≤ wsCost T sign j r z := by
  classical
  unfold wsArgmin
  rw [dif_pos h]
  exact Classical.choose_spec ((cutoffNodes F j).exists_min_image (fun r => wsCost T sign j r z) h)

/-- The cutoff rule used at a point: the cosine rule where the sine of the coordinate is nonzero. -/
private def wsBit {R : PacketRequest m n k b} (T : PacketTest F n b R) (c₀ : Fin (n + k)) (z : ℂ) :
    Bool :=
  decide (Real.sin ((T.input z) c₀).re = 0)

/-- The cutoff source of a cutoff node and a cutoff rule: the defect on the points of the room where
the node has least cost and the rule has a nonzero slot jet. -/
private def wsSource (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) {R : PacketRequest m n k b}
    {T : PacketTest F n b R}
    (Ev : PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) T)
    (sign : Bool) (j : Fin m) (H : RateThreshold m) (U : Set ℂ) (Dfun : ℂ → ℂ) (c₀ : Fin (n + k))
    (prec K₁ : ℝ) (hprec : 0 < prec) (hK₁ : 0 < K₁)
    (hroom : ∀ c, (T.geometry.room sign j).domain ⊆ Ev.cutoffDomain c)
    (hjet : ∀ c z, z ∈ (T.geometry.room sign j).domain →
      (Ev.cutoff c).jet [(c₀, false)] z =
        complexIndependentJet [(c₀, false)] ((additivePrefixCutoff G c).value none) (T.input z))
    (hbound : ∀ z ∈ (T.geometry.room sign j).domain, z ∈ U → H.Ready T.path z.re →
      ‖Dfun z‖ ≤ K₁ * ∑ r ∈ cutoffNodes F j, Real.exp (-(prec * wsCost T sign j r z)))
    (r : Fin m) (hr : r ∈ cutoffNodes F j) (bit : Bool) : PacketSource Ev sign j H := by
  classical
  exact
  { mechanism := SourceMechanism.cutoff (c₀, bit) r (mem_cutoffNodes.mp hr).1
      (mem_cutoffNodes.mp hr).2.1 (mem_cutoffNodes.mp hr).2.2 none (fun _ h => by cases h)
    value := fun z => if (z ∈ (T.geometry.room sign j).domain ∧ z ∈ U) ∧ wsArgmin T sign j z = r ∧
        wsBit T c₀ z = bit then Dfun z else 0
    support := by
      intro z hz
      have hne : (if (z ∈ (T.geometry.room sign j).domain ∧ z ∈ U) ∧ wsArgmin T sign j z = r ∧
          wsBit T c₀ z = bit then Dfun z else 0) ≠ 0 := hz
      by_cases hc : (z ∈ (T.geometry.room sign j).domain ∧ z ∈ U) ∧ wsArgmin T sign j z = r ∧
          wsBit T c₀ z = bit
      · refine ⟨hroom _ hc.1.1, (c₀, false), ?_⟩
        have hj := hjet (c₀, bit) z hc.1.1
        erw [hj]
        rw [← hc.2.2]
        exact additivePrefixCutoff_slot_jet_ne_zero G c₀ (T.input z) none
      · exact absurd (if_neg hc) hne
    cost := wsCost T sign j r
    costLower := 1
    costLower_positive := one_pos
    cost_comparison := by
      intro z _ _ _
      show 1 * wsCost T sign j r z ≤ wsCost T sign j r z
      rw [one_mul]
    cost_positive := fun z _ _ _ => Real.exp_pos _
    prefactor := K₁ * m
    prefactor_positive := mul_pos hK₁ (Nat.cast_pos.mpr j.pos)
    precision := prec
    precision_positive := hprec
    estimate := by
      intro z hz hready
      by_cases hc : (z ∈ (T.geometry.room sign j).domain ∧ z ∈ U) ∧ wsArgmin T sign j z = r ∧
          wsBit T c₀ z = bit
      · show ‖if (z ∈ (T.geometry.room sign j).domain ∧ z ∈ U) ∧ wsArgmin T sign j z = r ∧
            wsBit T c₀ z = bit then Dfun z else 0‖ ≤ _
        rw [if_pos hc]
        have hspec := wsArgmin_spec T sign j z ⟨r, hr⟩
        rw [hc.2.1] at hspec
        refine (hbound z hz hc.1.2 hready).trans ?_
        have hsum : ∑ r' ∈ cutoffNodes F j, Real.exp (-(prec * wsCost T sign j r' z)) ≤
            ∑ _r' ∈ cutoffNodes F j, Real.exp (-prec * wsCost T sign j r z) := by
          refine Finset.sum_le_sum fun r' hr' => Real.exp_le_exp.mpr ?_
          have := hspec.2 r' hr'
          nlinarith
        have hcard : ((cutoffNodes F j).card : ℝ) ≤ m := by
          have := Finset.card_le_univ (cutoffNodes F j)
          simp only [Fintype.card_fin] at this
          exact_mod_cast this
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        calc K₁ * ∑ r' ∈ cutoffNodes F j, Real.exp (-(prec * wsCost T sign j r' z))
            ≤ K₁ * (((cutoffNodes F j).card : ℝ) * Real.exp (-prec * wsCost T sign j r z)) :=
              mul_le_mul_of_nonneg_left hsum hK₁.le
          _ ≤ K₁ * ((m : ℝ) * Real.exp (-prec * wsCost T sign j r z)) := by
              gcongr
          _ = K₁ * m * Real.exp (-prec * wsCost T sign j r z) := by ring
      · show ‖if (z ∈ (T.geometry.room sign j).domain ∧ z ∈ U) ∧ wsArgmin T sign j z = r ∧
            wsBit T c₀ z = bit then Dfun z else 0‖ ≤ _
        rw [if_neg hc, norm_zero]
        exact mul_nonneg (mul_pos hK₁ (Nat.cast_pos.mpr j.pos)).le (Real.exp_pos _).le }

/-- The indexing of the cutoff sources of a band: a cutoff node and a cutoff rule. -/
private def wsIndex (F : FlagSignature m k) (j : Fin m) :
    Fin ((cutoffNodes F j).card * 2) ≃ (cutoffNodes F j) × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (cutoffNodes F j).equivFin.symm finTwoEquiv)

/-- The source decomposition of one weighted label. -/
private def wsDecomposition (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) {R : PacketRequest m n k b}
    {T : PacketTest F n b R}
    (Ev : PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G)) T)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k)) (H : RateThreshold m)
    (c₀ : Fin (n + k)) (prec K₁ : ℝ) (hprec : 0 < prec) (hK₁ : 0 < K₁)
    (hroom : ∀ c, (T.geometry.room sign j).domain ⊆ Ev.cutoffDomain c)
    (hjet : ∀ c z, z ∈ (T.geometry.room sign j).domain →
      (Ev.cutoff c).jet [(c₀, false)] z =
        complexIndependentJet [(c₀, false)] ((additivePrefixCutoff G c).value none) (T.input z))
    (hatom : ∀ z : ℂ, T.InWindow H z.re →
      T.MainDemandAt R sign ⟨j.castSucc, α⟩ z → z ∈ Ev.domain sign ⟨j.castSucc, α⟩)
    (hbound : ∀ z ∈ (T.geometry.room sign j).domain,
      z ∈ Ev.domain sign ⟨j.castSucc, α⟩ → H.Ready T.path z.re →
      ‖liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w dir z‖ ≤
        K₁ * ∑ r ∈ cutoffNodes F j, Real.exp (-(prec * wsCost T sign j r z))) :
    SourceDecomposition Ev sign j (.raw sign ⟨j.castSucc, α⟩) w dir H where
  count := (cutoffNodes F j).card * 2
  source := fun q => wsSource hmodel X G word Ev sign j H (Ev.domain sign ⟨j.castSucc, α⟩)
    (fun z => liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w dir z) c₀ prec K₁ hprec hK₁ hroom hjet
    hbound (wsIndex F j q).1.1 (wsIndex F j q).1.2 (wsIndex F j q).2
  atom_domain := fun z hz => hatom z hz.1.2 hz.2
  exact_sum := by
    classical
    intro z hpoint
    have hz : z ∈ (T.geometry.room sign j).domain := hpoint.1.1.1
    have admitted := hatom z hpoint.1.2 hpoint.2
    have hready := hpoint.1.2.2
    change liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w dir z = _
    rw [← (wsIndex F j).symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    by_cases hne : (cutoffNodes F j).Nonempty
    · have hspec := wsArgmin_spec T sign j z hne
      change _ = ∑ x : (cutoffNodes F j), ∑ t : Bool,
        (if (z ∈ (T.geometry.room sign j).domain ∧ z ∈ Ev.domain sign ⟨j.castSucc, α⟩) ∧ wsArgmin T sign j z = x.1 ∧
          wsBit T c₀ z = t then liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w dir z else 0)
      have hinner : ∀ x : (cutoffNodes F j), (∑ t : Bool,
          (if (z ∈ (T.geometry.room sign j).domain ∧ z ∈ Ev.domain sign ⟨j.castSucc, α⟩) ∧ wsArgmin T sign j z = x.1 ∧
            wsBit T c₀ z = t then liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w dir z else 0)) =
          if wsArgmin T sign j z = x.1 then
            liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w dir z else 0 := by
        intro x
        by_cases hx : wsArgmin T sign j z = x.1
        · rw [if_pos hx, Fintype.sum_bool]
          cases hb : wsBit T c₀ z <;> simp [hz, admitted, hx]
        · rw [if_neg hx]
          exact Finset.sum_eq_zero fun t _ => if_neg fun h => hx h.2.1
      rw [Finset.sum_congr rfl fun x _ => hinner x]
      rw [Finset.sum_coe_sort (cutoffNodes F j)
        (fun r => if wsArgmin T sign j z = r then
          liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w dir z else 0)]
      rw [Finset.sum_ite_eq]
      rw [if_pos hspec.1]
    · have hempty : cutoffNodes F j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hb := hbound z hz admitted hready
      rw [hempty, Finset.sum_empty, mul_zero] at hb
      have h0 : liftedDefect (Ev.raw sign ⟨j.castSucc, α⟩) w dir z = 0 :=
        norm_le_zero_iff.mp hb
      rw [h0]
      have : IsEmpty (cutoffNodes F j) := by
        rw [hempty]; exact Finset.isEmpty_coe_sort.mpr rfl
      simp
  root_count := by
    intro h0
    have : cutoffNodes F j = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro r hr
      have := (mem_cutoffNodes.mp hr).1
      have h1 : r.val < j.val := this
      omega
    simp [this]

/-- Cutoff anti-Cauchy–Riemann source bounds for the post-lead present labels on the weighted bands
(`additiveWeightedBand`). Source: `06-additive.tex:1436–1587`; `04-calculus.tex:455–489`. -/
theorem additivePrefix_weighted_sources (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hT : T.Covers
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      ∃ (sourceCount : ℕ) (sourcePrecision : ℝ) (_ : 0 < sourcePrecision)
        (loss : VanishingModulus)
        (src : ∀ i sign (j : Fin m) (α : Space j.val),
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
          additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
          additiveWeightedBand hmodel G j.val →
          ∀ w ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
          ∀ dir, SourceDecomposition (E' i) sign j (.raw sign ⟨j.castSucc, α⟩) w dir H),
        (∀ i sign j α hα hp hb w hw dir q,
          ((src i sign j α hα hp hb w hw dir).source q).mechanism.joinIndex = none) ∧
        (∀ i sign j α hα hp hb w hw dir,
          (src i sign j α hα hp hb w hw dir).count ≤ sourceCount) ∧
        (∀ i sign j α hα hp hb w hw dir q,
          sourcePrecision ≤ ((src i sign j α hα hp hb w hw dir).source q).precision) ∧
        (∀ i sign j α hα hp hb w hw dir q,
          ((src i sign j α hα hp hb w hw dir).source q).prefactor ≤ K) ∧
        (∀ i sign j α hα hp hb w hw dir q,
          sourcePrecision ≤ ((src i sign j α hα hp hb w hw dir).source q).costLower) ∧
        (∀ i sign j α hα hp hb w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp hb w hw dir).source q).value z ≠ 0 →
            1 ≤ loss.value z.re * ((src i sign j α hα hp hb w hw dir).source q).cost z) ∧
        (∀ i sign j α hα hp hb w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp hb w hw dir).source q).value z ≠ 0 →
          ∀ sign' α',
            (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign' α' →
            ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
            z ∈ (E' i).lossDomain sign' α' →
              logPlusNorm (((E' i).raw sign' α').jet w' z) ≤
                loss.value z.re * ((src i sign j α hα hp hb w hw dir).source q).cost z) ∧
        (∀ i sign j α hα hp hb w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp hb w hw dir).source q).value z ≠ 0 →
          ∀ r_n (hr_n : r_n ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.normalizations),
            r_n.band = j →
            ∀ w' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
              logPlusNorm ((chartNormalization (E' i) sign r_n).jet w' z) ≤
                loss.value z.re * ((src i sign j α hα hp hb w hw dir).source q).cost z) ∧
        (∀ i sign j α hα hp hb w hw dir q z,
          z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ((src i sign j α hα hp hb w hw dir).source q).value z ≠ 0 →
          ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
            |(((T.test i).geometry.determination sign' j').scale l z).re| +
                logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
              loss.value z.re * ((src i sign j α hα hp hb w hw dir).source q).cost z + K) := by
  classical
  obtain ⟨c₀, hc₀, defBound⟩ :=
    additivePrefix_weightedDefect_bound hmodel X G word R' T seed E' hT hrooms hE
  obtain ⟨K₀d, H₀d, hHd, hD⟩ := eventuallyInThreshold_and T defBound window.event
  obtain ⟨K₀l, H₀l, hHl, hL⟩ :=
    additivePrefix_weightedSourceLosses hmodel X G word R' T seed E' hT hrooms hE
  set K₁ : ℝ := max K₀d 1 with hK₁def
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (K₁ * m) K₀l, ⟨H₀d.comparisons ++ H₀l.comparisons⟩, ?_, fun K H hK hH => ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHd e he
    · exact hHl e he
  have hHd' : ∀ e ∈ H₀d.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_left _ he)
  have hHl' : ∀ e ∈ H₀l.comparisons, e ∈ H.comparisons :=
    fun e he => hH e (List.mem_append_right _ he)
  obtain ⟨loss, hloss⟩ := hL K H ((le_max_right _ _).trans hK) hHl'
  obtain ⟨hDK, covered⟩ := hD K₁ H (le_max_left _ _) hHd'
  -- a coordinate for the cutoff rules
  have hcoord : ∀ i, Nonempty (Fin (n + k)) := fun i =>
    ⟨Fin.natAdd n (Classical.choose (T.test i).path.smallest_free)⟩
  -- the rooms lie in the chart preimage
  have hpre : ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
      z ∈ chartPreimage (T.test i) (additiveChartExtension G).domain := fun i sign j z hz =>
    ⟨((T.test i).room_ordinary_range hz).1,
      additiveRequestPlan_chart hmodel X G word (additiveChartData G)
        (additivePrefixData_mk hmodel X G word) R'
        ((T.test i).room_ordinary_range hz).2⟩
  let src : ∀ i sign (j : Fin m) (α : Space j.val),
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      additiveLabelPrefix hmodel X G word (additivePrefixData_mk hmodel X G word) sign j α →
      additiveWeightedBand hmodel G j.val →
      ∀ w ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives,
      ∀ dir, SourceDecomposition (E' i) sign j (.raw sign ⟨j.castSucc, α⟩) w dir H :=
    fun i sign j α hα hp hb w hw dir =>
      wsDecomposition hmodel X G word (E' i) sign j α w dir H (Classical.choice (hcoord i))
        c₀ K₁ hc₀ hK₁
        (fun c z hz => (hE i).cutoff_domain c (hpre i sign j z hz))
        (fun c z hz => (hE i).cutoff_jet c none [(Classical.choice (hcoord i), false)] z
          (hpre i sign j z hz))
        (fun z time use => by
          rw [(hE i).domain]
          exact (covered i z time).1 _ _ use)
        (hDK i sign j α hα hp hb w hw dir)
  have hnode : ∀ i sign j α hα hp hb w hw dir q,
      ((wsIndex F j q).1.1 ∈ cutoffNodes F j) ∧
      ((src i sign j α hα hp hb w hw dir).source q).cost =
        wsCost (T.test i) sign j (wsIndex F j q).1.1 := fun _ _ j _ _ _ _ _ _ _ q =>
    ⟨(wsIndex F j q).1.2, rfl⟩
  refine ⟨2 * m, min c₀ 1, lt_min hc₀ one_pos, loss, src, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i sign j α hα hp hb w hw dir q
    rfl
  · intro i sign j α hα hp hb w hw dir
    show (cutoffNodes F j).card * 2 ≤ 2 * m
    have := Finset.card_le_univ (cutoffNodes F j)
    simp only [Fintype.card_fin] at this
    omega
  · intro i sign j α hα hp hb w hw dir q
    exact min_le_left _ _
  · intro i sign j α hα hp hb w hw dir q
    exact (le_max_left _ _).trans hK
  · intro i sign j α hα hp hb w hw dir q
    exact min_le_right _ _
  · intro i sign j α hα hp hb w hw dir q z hz hready _
    obtain ⟨hr, hc⟩ := hnode i sign j α hα hp hb w hw dir q
    rw [hc]
    exact (hloss i sign j _ hr z hz hready).1
  · intro i sign j α hα hp hb w hw dir q z hz hready _ sign' α' hα' w' hw' hz'
    obtain ⟨hr, hc⟩ := hnode i sign j α hα hp hb w hw dir q
    rw [hc]
    exact (hloss i sign j _ hr z hz hready).2.1 sign' α' hα' w' hw' hz'
  · intro i sign j α hα hp hb w hw dir q z hz hready _ r_n hr_n hband w' hw'
    obtain ⟨hr, hc⟩ := hnode i sign j α hα hp hb w hw dir q
    rw [hc]
    exact (hloss i sign j _ hr z hz hready).2.2.1 r_n hr_n hband w' hw'
  · intro i sign j α hα hp hb w hw dir q z hz hready _ sign' j' l hjl hz'
    obtain ⟨hr, hc⟩ := hnode i sign j α hα hp hb w hw dir q
    rw [hc]
    exact (hloss i sign j _ hr z hz hready).2.2.2 sign' j' l hjl hz'

end Hilbert16.AdditiveA
