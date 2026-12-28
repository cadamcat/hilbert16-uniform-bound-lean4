import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinSideWeight
import Hilbert16.MixedLayers.Weighted.Pending.BinTransitionRegularChosen
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.JetReserve
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.LocalIdentity
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Same-stage bin transition jet bounds

On the fringe of a band `t.band` with `X.lead < t.band` and `t.band.val < X.binLimit`, for any active
dyadic bin `q` with `binModulus X.extension X.binNode ((T.test i).input z) ∈ [2^{q-1}, 2^{q+1}]`,
the product `(X.weight q x : ℂ) * X.sameStageRem array R' t ht hν q x` is smooth on a ball around
`(T.test i).input z` and its requested independent jets decay at rate `t.budget`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The extraction domain of a restricted presentation lies in that of the unrestricted one. -/
theorem MixedWeightedChart.rawPres_extractDomain_sub (X : MixedWeightedChart word A)
    (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (p : ℤ) (j : ℕ) :
    (X.rawPres ν hν s p).extractDomain j ⊆ (X.pres ν hν s p).extractDomain j := by
  intro x hx
  exact ⟨hx.1.1, hx.2.1⟩

/-- The jets of a bin weight are bounded uniformly over words of length at most `L`. -/
theorem MixedWeightedChart.laterWeightJet_uniform (X : MixedWeightedChart word A) (L : ℕ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (p : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ)
      (g : ComplexSpace (n + k) → ℂ),
      0 < r → r ≤ 1 → AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
      (∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x = Real.exp (g x).re) →
      (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
      ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ L →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ Cw / r ^ v.length := by
  have hC : ∀ v : List (ComplexDerivativeSlot (n + k)), ∃ Cv : ℝ, 0 ≤ Cv ∧
      ∀ (p : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ) (g : ComplexSpace (n + k) → ℂ),
        0 < r → r ≤ 1 → AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
        (∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x = Real.exp (g x).re) →
        (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ Cv / r ^ v.length :=
    fun v => X.weight_jet_bound v
  choose C _ hCc using hC
  have hfin : (C '' {v : List (ComplexDerivativeSlot (n + k)) | v.length ≤ L}).Finite :=
    (List.finite_length_le _ L).image C
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro p x₀ r g hr hr1 hana hmod hmot v hv
  have hpow : 0 < r ^ v.length := pow_pos hr _
  refine (hCc v p x₀ r g hr hr1 hana hmod hmot).trans ?_
  apply div_le_div_of_nonneg_right _ hpow.le
  exact le_trans (hM ⟨v, hv, rfl⟩) (le_max_left _ _)

/-- Cauchy estimates on a ball of radius `r` shrunk to `r / (D + 1)` per derivative cost at most
`M * (D + 1) ^ D / r ^ D` for words of length at most `D`. -/
theorem MixedWeightedChart.laterCauchy_pow_le {M r : ℝ} {D v : ℕ}
    (hM : 0 ≤ M) (hr : 0 < r) (hr1 : r ≤ 1) (hv : v ≤ D) :
    M / (r / ((D : ℝ) + 1)) ^ v ≤ M * ((D : ℝ) + 1) ^ D / r ^ D := by
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hrD : 0 < r ^ D := pow_pos hr D
  have heq : M / (r / ((D : ℝ) + 1)) ^ v = M * ((D : ℝ) + 1) ^ v / r ^ v := by
    rw [div_pow]
    field_simp
  rw [heq]
  have hnum : M * ((D : ℝ) + 1) ^ v ≤ M * ((D : ℝ) + 1) ^ D := by
    apply mul_le_mul_of_nonneg_left _ hM
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]) hv
  have hden : r ^ D ≤ r ^ v := pow_le_pow_of_le_one hr.le hr1 hv
  exact div_le_div₀ (mul_nonneg hM (pow_nonneg hD1.le _)) hnum hrD hden

/-- Coordinate exponents add. -/
private theorem sameStage_exponentOfCoordinates_add (q : ℕ) (x y : Space q) :
    exponentOfCoordinates q (x + y) =
      exponentOfCoordinates q x + exponentOfCoordinates q y := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change toLex ((x + y) 0, exponentOfCoordinates q (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates q (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates q (Fin.tail y))
    rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y by rfl, ih]
    simp only [Pi.add_apply]
    rw [← Prod.mk_add_mk]
    exact toLex_add _ _

/-- Coordinate exponents commute with natural scaling. -/
private theorem sameStage_exponentOfCoordinates_nsmul (q c : ℕ) (x : Space q) :
    exponentOfCoordinates q (c • x) = c • exponentOfCoordinates q x := by
  induction c with
  | zero => simp [exponentOfCoordinates_zero]
  | succ c ih =>
    rw [succ_nsmul, sameStage_exponentOfCoordinates_add, ih, succ_nsmul]

/-- Coordinate exponents commute with finite sums. -/
private theorem sameStage_exponentOfCoordinates_sum {ι : Type*} (q : ℕ) (s : Finset ι)
    (f : ι → Space q) :
    exponentOfCoordinates q (∑ i ∈ s, f i) = ∑ i ∈ s, exponentOfCoordinates q (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [exponentOfCoordinates_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, sameStage_exponentOfCoordinates_add, ih]

/-- A multi-index matching a snoc prefix is a monoid child of that prefix. -/
private theorem sameStage_child_of_match (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (ν : ℝ) (hν : 0 ≤ ν) (hmem : ν ∈ X.chargeSet)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (β : Fin (X.basePres ν hν).count → ℕ)
    (hβ : (X.basePres ν hν).Matches (j.val + 1) j.isLt (Fin.snoc α a) β) :
    a ∈ (X.jet array).tree.children sign j α := by
  classical
  let P := X.basePres ν hν
  let v : Space m := fun l => ∑ t, (β t : ℝ) * P.exponent t l
  have hv : v = ∑ t, (β t) • P.exponent t := by
    funext l
    simp only [v]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul]
  let S : AddSubmonoid (Retest.FlagExponent m) :=
    AddSubmonoid.closure {e | ∃ ν ∈ X.chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
      e = exponentOfCoordinates m ((X.basePres ν hν).exponent t)}
  have hmon : exponentOfCoordinates m v ∈ S := by
    rw [hv, sameStage_exponentOfCoordinates_sum]
    refine AddSubmonoid.sum_mem S fun t _ => ?_
    rw [sameStage_exponentOfCoordinates_nsmul]
    exact AddSubmonoid.nsmul_mem S
      (AddSubmonoid.subset_closure ⟨ν, hmem, hν, t, rfl⟩) (β t)
  have hmon' : exponentOfCoordinates m v ∈ X.monoid := by
    simpa [MixedWeightedChart.monoid, S] using hmon
  have hpre : PacketLabel.takePrefix v j = α := by
    funext q
    simp only [PacketLabel.takePrefix, v]
    have hsum := hβ.2 (Fin.castSucc q)
    have hidx : (⟨(Fin.castSucc q).val, lt_of_lt_of_le (Fin.castSucc q).isLt j.isLt⟩ : Fin m) =
        ⟨q.val, lt_trans q.isLt j.isLt⟩ := by
      apply Fin.ext
      simp [Fin.coe_castSucc]
    rw [show ∑ t, (β t : ℝ) * P.exponent t ⟨q.val, lt_trans q.isLt j.isLt⟩ =
        ∑ t, (β t : ℝ) * P.exponent t
          ⟨(Fin.castSucc q).val, lt_of_lt_of_le (Fin.castSucc q).isLt j.isLt⟩ from
      congrArg (fun i : Fin m => ∑ t, (β t : ℝ) * P.exponent t i) hidx.symm]
    rw [hsum, Fin.snoc_castSucc]
  have ha : v j = a := by
    simp only [v]
    have hl : j.val < j.val + 1 := by omega
    have hsum := hβ.2 ⟨j.val, hl⟩
    have hidx : (⟨j.val, lt_of_lt_of_le hl j.isLt⟩ : Fin m) = ⟨j.val, j.isLt⟩ := Fin.ext rfl
    have hlast : (⟨j.val, hl⟩ : Fin (j.val + 1)) = Fin.last j.val := by
      apply Fin.ext
      simp [Fin.last]
    rw [show ∑ t, (β t : ℝ) * P.exponent t ⟨j.val, j.isLt⟩ =
        ∑ t, (β t : ℝ) * P.exponent t ⟨j.val, lt_of_lt_of_le hl j.isLt⟩ from
      congrArg (fun i : Fin m => ∑ t, (β t : ℝ) * P.exponent t i) hidx.symm]
    rw [hsum, hlast, Fin.snoc_last]
  have htree : (X.jet array).tree = supportPacketTree array X.monoid X.monoid_finite := rfl
  rw [htree]
  change a ∈ PacketDesign.supportNext
    (Function.support ((array sign).coeff) ∪ X.monoid) j α
  refine ⟨v, Or.inr hmon', hpre, ha⟩

/-- A matching child below the budget cutoff is one of the plan's retained terms. -/
private theorem sameStage_term_of_match (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (ν : ℝ) (hν : 0 ≤ ν) (hmem : ν ∈ X.chargeSet) (a : ℝ)
    (ha : a < max 0 t.budget + 1)
    (hβ : ∃ β, (X.basePres ν hν).Matches (t.band.val + 1) t.band.isLt
      (Fin.snoc t.prefixValues a) β) :
    a ∈ ((X.plan array R').truncation t ht).terms := by
  rcases hβ with ⟨β, hβ⟩
  have hchild := sameStage_child_of_match X array ν hν hmem t.sign t.band t.prefixValues a β hβ
  have htrunc : (X.plan array R').truncation t ht =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := rfl
  have htree : ((X.jet array).toCore X.nodes_pos).tree = (X.jet array).tree := rfl
  have hex : a ∈ ((X.plan array R').truncation t ht).terms ↔
      a ∈ ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band t.prefixValues ∧
        a < max 0 t.budget + 1 := by
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  exact hex.mpr ⟨by simpa [htree] using hchild, ha⟩

/-- A negative leading coordinate, after a string of zeros, is lexicographically negative. -/
private theorem sameStage_exponent_neg_of_leading {q : ℕ} {ν : Space q} {j : Fin q}
    (hν : ν j < 0) (hzero : ∀ l, l < j → ν l = 0) :
    exponentOfCoordinates q ν < 0 := by
  induction q with
  | zero => exact Fin.elim0 j
  | succ q ih =>
    rw [← exponentOfCoordinates_zero (q + 1)]
    change toLex (ν 0, exponentOfCoordinates q (Fin.tail ν)) <
      toLex (0, exponentOfCoordinates q 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hν)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hhead : ν 0 = 0 := hzero 0 (by simpa using hjpos)
      let j' : Fin q := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simpa [hhead]
      · rw [exponentOfCoordinates_zero q]
        exact ih (j := j') (by simpa only [Fin.tail, hj'] using hν) (by
          intro l hl
          apply hzero l.succ
          rw [← hj']
          exact Fin.succ_lt_succ_iff.mpr hl)

/-- The first index is the witness found by `Nat.find`. -/
private theorem sameStage_flagFirstIndex_eq_find {q : ℕ} {ν : Space q}
    (h : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

/-- Coordinates before the first index vanish. -/
private theorem sameStage_flagFirstIndex_zero_before {q : ℕ} {ν : Space q} {l : ℕ}
    (hl : l < q) (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < q, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [sameStage_flagFirstIndex_eq_find hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

/-- A lexicographically positive exponent has its first nonzero coordinate before the last node. -/
theorem sameStage_flagFirstIndex_lt {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) : flagFirstIndex ν < q := by
  classical
  by_cases hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0
  · rw [sameStage_flagFirstIndex_eq_find hex]
    exact (Nat.find_spec hex).1
  · have hzero : ν = 0 := by
      funext l
      by_contra hne
      exact hex ⟨l.val, l.isLt, hne⟩
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos).elim

/-- The first nonzero coordinate of a lexicographically positive exponent is positive. -/
theorem sameStage_flagFirstIndex_pos {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) {hf : flagFirstIndex ν < q} :
    0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : ν = 0 := funext fun l => h l.val l.isLt
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hne : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
    have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin q) = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
      apply Fin.ext
      exact sameStage_flagFirstIndex_eq_find hex
    intro hz
    exact (Nat.find_spec hex).2 (by rwa [hidx] at hz)
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hpos'
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin q) → ν l = 0 := by
      intro l hl
      exact sameStage_flagFirstIndex_zero_before l.isLt hl
    exact False.elim ((not_lt_of_ge hpos.le) (sameStage_exponent_neg_of_leading hneg hbefore))
  · exact False.elim (hne heq)
  · exact hpos'

/-- The tail mass after the first index is the first coordinate times the ratio sum. -/
private theorem sameStage_tail_abs (ν : Space m) (hpos : 0 < exponentOfCoordinates m ν) :
    ∑ l ∈ (Finset.univ : Finset (Fin m)).filter (fun l => flagFirstIndex ν < l.val), |ν l| =
      ν ⟨flagFirstIndex ν, sameStage_flagFirstIndex_lt hpos⟩ *
        ∑ l : Fin m, |if l = (⟨flagFirstIndex ν, sameStage_flagFirstIndex_lt hpos⟩ : Fin m) then 0
          else ν l / ν ⟨flagFirstIndex ν, sameStage_flagFirstIndex_lt hpos⟩| := by
  classical
  set hlt := sameStage_flagFirstIndex_lt hpos
  set f : Fin m := ⟨flagFirstIndex ν, hlt⟩
  have hc : 0 < ν f := sameStage_flagFirstIndex_pos hpos
  have hbefore : ∀ l : Fin m, l.val < f.val → ν l = (0 : ℝ) := by
    intro l hl
    exact sameStage_flagFirstIndex_zero_before l.isLt (by simpa [f] using hl)
  have hsum : (∑ l : Fin m, |if l = f then 0 else ν l / ν f|) =
      ∑ l ∈ Finset.univ.erase f, |ν l| / ν f := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun l => |if l = f then (0 : ℝ) else ν l / ν f|) (Finset.mem_univ f)]
    have hself : |if f = f then (0 : ℝ) else ν f / ν f| = 0 := by simp
    rw [hself, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hne : l ≠ f := (Finset.mem_erase.mp hl).1
    have hif : (if l = f then (0 : ℝ) else ν l / ν f) = ν l / ν f := by simp [hne]
    rw [hif, abs_div, abs_of_pos hc]
  have hmul : ν f * ∑ l : Fin m, |if l = f then 0 else ν l / ν f| =
      ∑ l ∈ Finset.univ.erase f, |ν l| := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    field_simp [hc.ne']
  have hsub : (Finset.univ.filter (fun l : Fin m => f.val < l.val)) ⊆ Finset.univ.erase f := by
    intro l hl
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ l⟩
    intro heq
    have hlt := (Finset.mem_filter.mp hl).2
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hrest : ∑ l ∈ Finset.univ.erase f \ Finset.univ.filter (fun l : Fin m => f.val < l.val),
      |ν l| = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl1 := (Finset.mem_sdiff.mp hl).1
    have hl2 := (Finset.mem_sdiff.mp hl).2
    have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
    have hnot : ¬ f.val < l.val := by
      intro hlt
      exact hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
    have hlt : l.val < f.val := by
      have hle : l.val ≤ f.val := le_of_not_gt hnot
      have hneq : l.val ≠ f.val := fun h => hne (Fin.ext h)
      omega
    have hv : ν l = (0 : ℝ) := hbefore l hlt
    simp only [hv, abs_zero]
  have hdecomp := Finset.sum_sdiff (f := fun l => |ν l|) hsub
  have htail : ∑ l ∈ Finset.univ.erase f, |ν l| =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |ν l| := by
    rw [← hdecomp, hrest, zero_add]
  rw [show (Finset.univ.filter (fun l : Fin m => flagFirstIndex ν < l.val)) =
      Finset.univ.filter (fun l : Fin m => f.val < l.val) from rfl, ← htail, ← hmul]

/-- A positive exponent sum splits into the first coordinate and the strict tail. -/
private theorem sameStage_sum_from_first (ν : Space m) (hpos : 0 < exponentOfCoordinates m ν)
    (Z : Fin m → ℝ) :
    ∑ l : Fin m, ν l * Z l =
      ν ⟨flagFirstIndex ν, sameStage_flagFirstIndex_lt hpos⟩ *
          Z ⟨flagFirstIndex ν, sameStage_flagFirstIndex_lt hpos⟩ +
        ∑ l ∈ (Finset.univ : Finset (Fin m)).filter (fun l => flagFirstIndex ν < l.val),
          ν l * Z l := by
  classical
  set hlt := sameStage_flagFirstIndex_lt hpos
  set f : Fin m := ⟨flagFirstIndex ν, hlt⟩
  have hbefore : ∀ l : Fin m, l.val < f.val → ν l = (0 : ℝ) := by
    intro l hl
    exact sameStage_flagFirstIndex_zero_before l.isLt (by simpa [f] using hl)
  rw [← Finset.add_sum_erase Finset.univ (fun l => ν l * Z l) (Finset.mem_univ f)]
  have hsub : (Finset.univ.filter (fun l : Fin m => f.val < l.val)) ⊆ Finset.univ.erase f := by
    intro l hl
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ l⟩
    intro heq
    have hlt2 := (Finset.mem_filter.mp hl).2
    rw [heq] at hlt2
    exact lt_irrefl _ hlt2
  have hrest : ∑ l ∈ Finset.univ.erase f \
      Finset.univ.filter (fun l : Fin m => f.val < l.val), ν l * Z l = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl1 := (Finset.mem_sdiff.mp hl).1
    have hl2 := (Finset.mem_sdiff.mp hl).2
    have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
    have hnot : ¬ f.val < l.val := by
      intro hlt2
      exact hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt2⟩)
    have hlt2 : l.val < f.val := by
      have hle : l.val ≤ f.val := le_of_not_gt hnot
      have hneq : l.val ≠ f.val := fun h => hne (Fin.ext h)
      omega
    have hv : ν l = (0 : ℝ) := hbefore l hlt2
    simp only [hv, zero_mul]
  have hdecomp := Finset.sum_sdiff (f := fun l => ν l * Z l) hsub
  have htail : ∑ l ∈ Finset.univ.erase f, ν l * Z l =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), ν l * Z l := by
    rw [← hdecomp, hrest, zero_add]
  rw [show (Finset.univ.filter (fun l : Fin m => flagFirstIndex ν < l.val)) =
      Finset.univ.filter (fun l : Fin m => f.val < l.val) from rfl, ← htail]

/-- A polynomial denominator loses to the exponential: `exp L / (1 + L) ^ p` exceeds any fixed real. -/
theorem sameStage_exists_exp_div_pow (p : ℕ) (M : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ L : ℝ, T ≤ L → M ≤ Real.exp L / (1 + L) ^ p := by
  refine ⟨max 1 ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1), le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hfact : (0 : ℝ) < (Nat.factorial (p + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p + 1)
  have htwo : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hden : 0 < (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p := mul_pos hfact htwo
  have hbound : (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1 ≤ L :=
    le_trans (le_max_right _ _) hL
  have h1L : 1 + L ≤ 2 * L := by linarith
  have hpow : (1 + L) ^ p ≤ (2 * L) ^ p :=
    pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + L) h1L p
  have hsplit : (2 * L) ^ p = (2 : ℝ) ^ p * L ^ p := by rw [mul_pow]
  have hden1 : 0 < (1 + L) ^ p := pow_pos (by linarith) p
  have hden2 : 0 < (2 : ℝ) ^ p * L ^ p := mul_pos htwo (pow_pos hL0 p)
  have hcmp : (1 + L) ^ p ≤ (2 : ℝ) ^ p * L ^ p := by
    rw [← hsplit]
    exact hpow
  have hseries : L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL0.le (p + 1)
  have hstep1 : Real.exp L / ((2 : ℝ) ^ p * L ^ p) ≤ Real.exp L / (1 + L) ^ p :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden1 hcmp
  have hstep2 : (L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) / ((2 : ℝ) ^ p * L ^ p) ≤
      Real.exp L / ((2 : ℝ) ^ p * L ^ p) :=
    div_le_div_of_nonneg_right hseries (le_of_lt hden2)
  have hrew : (L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) / ((2 : ℝ) ^ p * L ^ p) =
      L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := by
    have hLp : L ^ p ≠ 0 := (pow_pos hL0 p).ne'
    rw [div_div, pow_succ, mul_comm (L ^ p) L]
    have hassoc : (Nat.factorial (p + 1) : ℝ) * ((2 : ℝ) ^ p * L ^ p) =
        ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) * L ^ p := by ring
    rw [hassoc, mul_div_mul_right _ _ hLp]
  have hquot : L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) ≤
      Real.exp L / (1 + L) ^ p :=
    (hrew ▸ hstep2).trans hstep1
  have hM1 : max M 1 ≤ L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := by
    rw [le_div_iff₀ hden]
    have hord : max M 1 * ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) =
        (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1 := by ring
    rw [hord]
    exact hbound
  calc M ≤ max M 1 := le_max_left _ _
    _ ≤ L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := hM1
    _ ≤ Real.exp L / (1 + L) ^ p := hquot

/-- `exp (c * L)` is absorbed by `exp (δ * G)` once `G` dominates `exp L / (P L^{s+1})`. -/
theorem sameStage_exists_exp_over_buffer (c P δ : ℝ) (hP : 0 < P) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G →
        Real.exp (c * L) ≤ Real.exp (δ * G) := by
  refine ⟨max 1 (|c| * P * (Nat.factorial 7 : ℝ) / δ), le_max_left _ _, ?_⟩
  intro L G s hL hs hG
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hLP : |c| * P * (Nat.factorial 7 : ℝ) / δ ≤ L :=
    le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hF : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by exact_mod_cast Nat.factorial_pos 7
  have hfac : |c| * P * (Nat.factorial 7 : ℝ) ≤ δ * L := by
    have hfac' := (div_le_iff₀ hδ).mp hLP
    rw [mul_comm L δ] at hfac'
    exact hfac'
  have hpow : L ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL0.le 7
  have hpoly : |c| * P * L ^ 6 ≤ δ * Real.exp L := by
    have hsplit : |c| * P * L ^ 6 =
        (|c| * P * (Nat.factorial 7 : ℝ)) * (L ^ 6 / (Nat.factorial 7 : ℝ)) := by
      field_simp [hF.ne']
    calc |c| * P * L ^ 6
        = (|c| * P * (Nat.factorial 7 : ℝ)) * (L ^ 6 / (Nat.factorial 7 : ℝ)) := hsplit
      _ ≤ (δ * L) * (L ^ 6 / (Nat.factorial 7 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac (div_nonneg (pow_nonneg hL0.le 6) hF.le)
      _ = δ * (L ^ 7 / (Nat.factorial 7 : ℝ)) := by ring
      _ ≤ δ * Real.exp L := mul_le_mul_of_nonneg_left hpow hδ.le
  have hr : Real.rpow L (s + 1) ≤ L ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show s + 1 ≤ (5 : ℝ) by linarith)
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hQ : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hPQ : 0 < P * Real.rpow L (s + 1) := mul_pos hP hQ
  have hP5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  have hden : P * Real.rpow L (s + 1) ≤ P * L ^ 5 :=
    mul_le_mul_of_nonneg_left hr hP.le
  have hdiv : Real.exp L / (P * L ^ 5) ≤ Real.exp L / (P * Real.rpow L (s + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hPQ hden
  have hG' : Real.exp L / (P * L ^ 5) ≤ G := hdiv.trans hG
  have hcL : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0.le
  have hlin : |c| * L ≤ δ * (Real.exp L / (P * L ^ 5)) := by
    have hrewδ : δ * (Real.exp L / (P * L ^ 5)) = δ * Real.exp L / (P * L ^ 5) := by ring
    rw [hrewδ, le_div_iff₀ hP5]
    have hrew : |c| * L * (P * L ^ 5) = |c| * P * L ^ 6 := by ring
    rw [hrew]
    exact hpoly
  apply Real.exp_le_exp.mpr
  calc c * L ≤ |c| * L := hcL
    _ ≤ δ * (Real.exp L / (P * L ^ 5)) := hlin
    _ ≤ δ * G := mul_le_mul_of_nonneg_left hG' hδ.le

/-- Factors of one presentation are bounded on the closed ball of radius `2 * X.radius`. -/
theorem MixedWeightedChart.laterFactor_bound (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ Kf : ℝ, 0 ≤ Kf ∧ ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * X.radius),
      ∀ t, ‖(X.basePres ν hν).factor t w‖ ≤ Kf := by
  have hsub : Metric.closedBall (fun i => (b i : ℂ)) (2 * X.radius) ⊆
      (X.basePres ν hν).ordinaryDomain := by
    rw [X.basePres_ordinary ν hν]
    exact (Metric.closedBall_subset_ball (by linarith [X.radius_pos])).trans X.ball_inside
  let P := X.basePres ν hν
  choose Kt hKt using fun t : Fin P.count =>
    (isCompact_closedBall (fun i => (b i : ℂ)) (2 * X.radius)).exists_bound_of_continuousOn
      (f := P.factor t)
      (fun w hw => ((P.factor_analytic t) w (hsub hw)).continuousAt.continuousWithinAt)
  refine ⟨∑ t, max (Kt t) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, ?_⟩
  intro w hw t
  have hle : ‖P.factor t w‖ ≤ Kt t := hKt t w hw
  exact hle.trans (le_trans (le_max_left _ _)
    (Finset.single_le_sum (f := fun t => max (Kt t) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ t)))

/-- A shift monomial from node `j` has modulus `exp` of the negative weighted real parts. -/
theorem sameStage_shift_norm {E : FlagChartExtension D} (j : ℕ) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    ‖flagShiftFrom E j ν x‖ =
      Real.exp (-∑ l : Fin m, if j ≤ l.val then ν l * (flagScales E x l).re else 0) := by
  unfold flagShiftFrom
  rw [Complex.norm_exp]
  congr 1
  have hsum : (-(∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else (0 : ℂ))).re =
      -∑ l : Fin m, (if j ≤ l.val then (ν l : ℂ) * flagScales E x l else (0 : ℂ)).re := by
    rw [Complex.neg_re, Complex.re_sum]
  rw [hsum]
  refine congrArg Neg.neg ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : j ≤ l.val
  · simp only [hl, if_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp [hl, Complex.zero_re]

/-- The modulus of a real multiple of one scale is the exponential of the negative real part. -/
theorem sameStage_exp_neg_mul_norm (a : ℝ) (z : ℂ) :
    ‖Complex.exp (-(a : ℂ) * z)‖ = Real.exp (-a * z.re) := by
  rw [Complex.norm_exp]
  congr 1
  rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `C * exp(-logTerm) ≤ target` for the logarithm that clears `C / target`. -/
theorem sameStage_logTerm_small (C target logTerm : ℝ) (htarget : 0 < target) (hC : 0 ≤ C)
    (hlog : logTerm = if C = 0 then 0 else max 0 (Real.log (C / target))) :
    C * Real.exp (-logTerm) ≤ target := by
  rw [hlog]
  by_cases h0 : C = 0
  · rw [if_pos h0, h0, neg_zero, Real.exp_zero, mul_one]
    exact htarget.le
  · have hpos : 0 < C := lt_of_le_of_ne hC (Ne.symm h0)
    have harg : 0 < C / target := div_pos hpos htarget
    rw [if_neg h0]
    by_cases hlg : Real.log (C / target) ≤ 0
    · rw [max_eq_left hlg, neg_zero, Real.exp_zero, mul_one]
      have hle : C / target ≤ 1 := by
        rw [← Real.exp_log harg, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr hlg
      exact (div_le_one htarget).mp hle
    · have hlg0 : 0 ≤ Real.log (C / target) := le_of_lt (lt_of_not_ge hlg)
      rw [max_eq_right hlg0, Real.exp_neg, Real.exp_log harg, inv_div]
      field_simp [hpos.ne']
      exact le_rfl

/-- An argument whose weighted real part clears `logTerm` is at most `target`. -/
theorem sameStage_argument_small_of_real {E : FlagChartExtension D} (P : FlagPresentation E)
    (s : Fin P.count) (x : ComplexSpace (n + k)) (Kf target logTerm : ℝ)
    (hKf : 0 ≤ Kf) (hsmall : Kf * Real.exp (-logTerm) ≤ target)
    (hfac : ‖P.factor s (complexOrdinaryPart x)‖ ≤ Kf)
    (hRe : logTerm ≤ ∑ l : Fin m, P.exponent s l * (flagScales E x l).re) :
    ‖P.argument s x‖ ≤ target := by
  rw [FlagPresentation.argument, norm_mul]
  have hsh : ‖flagShiftFrom E 0 (P.exponent s) x‖ =
      Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) := by
    rw [sameStage_shift_norm]
    congr 1
  rw [hsh]
  calc Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) *
        ‖P.factor s (complexOrdinaryPart x)‖
      ≤ Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) * Kf :=
        mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
    _ = Kf * Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) := by ring
    _ ≤ Kf * Real.exp (-logTerm) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hRe)) hKf
    _ ≤ target := hsmall

/-- On a meromorphic band (or vacuously after `binNode`), controlled tests on the fringe satisfy the
pole regularity, sector, separation, ratio norm, and detuning premises at the test input. -/
private theorem sameStage_pole_control (X : MixedWeightedChart word A)
    (W_plan : PacketRequest m n k b) (hside : 2 + X.extraWeight ≤ W_plan.minimumSideWeight)
    (M_ctrl : ℝ) (pw_ctrl : ℕ) (εm_ctrl : VanishingModulus)
    (j : Fin m) (hj : X.lead < j) (ν : ℝ) (hν : 0 ≤ ν)
    (e_min eps_pole : ℝ) (he_min : 0 < e_min) (heps_pole : 0 < eps_pole) :
    ∃ (c_inv Ka : ℝ) (H_pole : RateThreshold m),
      1 ≤ c_inv ∧ 0 ≤ Ka ∧ (∀ e ∈ H_pole.comparisons, ChartComparison e) ∧
      ∀ T' : PacketTest F n b W_plan,
        ChartControlledTest X.extension X.boxRoom M_ctrl pw_ctrl εm_ctrl T' →
        ChartTestRooms X.extension T' →
        ∀ sign z, z ∈ (T'.geometry.room sign j).fringe → H_pole.Ready T'.path z.re →
          ∀ Wv : ℝ, (∀ l : Fin m, j ≤ l → ‖flagScales X.baseExtension (T'.input z) l‖ ≤ Wv) →
            ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧
              delta⁻¹ ≤ Real.exp Ka *
                Real.exp (eps_pole * max 0 ((T'.geometry.determination sign j).scale j z).re) ∧
              (j.val ≤ X.binNode.val →
                (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j.val (T'.input z)) ∧
                poleRatioSector (X.poleInverseRadius ν hν)
                  ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (T'.input z))) ∧
                (X.poleLattices ν hν j.val).Separated
                  ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (T'.input z))) delta ∧
                ‖(X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (T'.input z))‖ ≤
                  c_inv * Wv ∧
                ∃ delta' : ℝ, 0 < delta' ∧
                  (X.poleLattices ν hν j.val).Separated
                    ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (T'.input z))) delta' ∧
                  X.detuning ν hν j.val (T'.input z) ≤ e_min * delta') := by
  by_cases hjb : j ≤ X.binNode
  · obtain ⟨c₁, hc₁pos, hshape⟩ := X.ratio_shape ν hν j hj hjb
    obtain ⟨H_sh, hH_sh, hP_sh⟩ := hshape W_plan hside M_ctrl pw_ctrl εm_ctrl 1 zero_lt_one
    obtain ⟨H_bd, hH_bd, hP_bd⟩ := X.pole_band ν hν j hj hjb W_plan hside M_ctrl pw_ctrl εm_ctrl
    obtain ⟨H_dt, hH_dt, hP_dt⟩ :=
      X.pole_detuning ν hν j hj hjb W_plan hside M_ctrl pw_ctrl εm_ctrl e_min he_min
    obtain ⟨Ka, hKa0, hfringe⟩ := X.pole_fringe ν hν j hj hjb W_plan hside M_ctrl pw_ctrl εm_ctrl
    obtain ⟨H_fr, hH_fr, hP_fr⟩ := hfringe eps_pole heps_pole
    let H_pole : RateThreshold m :=
      ⟨(H_sh.comparisons ++ H_bd.comparisons) ++ (H_dt.comparisons ++ H_fr.comparisons)⟩
    have hH_pole : ∀ e ∈ H_pole.comparisons, ChartComparison e := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact hH_sh e he
        · exact hH_bd e he
      · rcases List.mem_append.mp he with he | he
        · exact hH_dt e he
        · exact hH_fr e he
    refine ⟨max 1 c₁⁻¹, Ka, H_pole, le_max_left _ _, hKa0, hH_pole, ?_⟩
    intro T' hctrl hrooms sign z hz hready Wv hWv
    have hR_sh : H_sh.Ready T'.path z.re := fun e he =>
      hready e (List.mem_append_left _ (List.mem_append_left _ he))
    have hR_bd : H_bd.Ready T'.path z.re := fun e he =>
      hready e (List.mem_append_left _ (List.mem_append_right _ he))
    have hR_dt : H_dt.Ready T'.path z.re := fun e he =>
      hready e (List.mem_append_right _ (List.mem_append_left _ he))
    have hR_fr : H_fr.Ready T'.path z.re := fun e he =>
      hready e (List.mem_append_right _ (List.mem_append_right _ he))
    obtain ⟨U, hUeq, _, hUle, _⟩ := hP_sh T' hctrl sign z hz.1 hR_sh hrooms
    have hbd := hP_bd T' hctrl sign z hz.1 hR_bd hrooms
    have hdt := hP_dt T' hctrl sign z hz.1 hR_dt hrooms
    obtain ⟨delta, hdelta0, hdelta1, hsep, hlog⟩ := hP_fr T' hctrl sign z hz hR_fr hrooms
    refine ⟨delta, hdelta0, hdelta1, ?_, fun _ => ⟨hbd.1, hbd.2, hsep, ?_, hdt⟩⟩
    · have hinv_pos : 0 < delta⁻¹ := inv_pos.mpr hdelta0
      rw [← Real.exp_log hinv_pos, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmax : ((T'.geometry.determination sign j).scale j z).re ≤
          max 0 ((T'.geometry.determination sign j).scale j z).re := le_max_right _ _
      linarith [mul_le_mul_of_nonneg_left hmax heps_pole.le]
    · dsimp only at hUeq
      rw [hUeq, norm_mul]
      have hkb : ‖flagScales X.extension (T'.input z) X.binNode‖ ≤ Wv := hWv X.binNode hjb
      calc ‖flagScales X.extension (T'.input z) X.binNode‖ * ‖U‖
          ≤ Wv * c₁⁻¹ := mul_le_mul hkb hUle (norm_nonneg _) ((norm_nonneg _).trans hkb)
        _ = c₁⁻¹ * Wv := by ring
        _ ≤ max 1 c₁⁻¹ * Wv := mul_le_mul_of_nonneg_right (le_max_right _ _)
            ((norm_nonneg _).trans hkb)
  · refine ⟨1, 0, ⟨[]⟩, le_rfl, le_rfl, fun _ h => by simp at h, ?_⟩
    intro T' _ _ sign z _ _ _ _
    refine ⟨1, zero_lt_one, le_rfl, ?_, fun hle => False.elim (hjb (Fin.le_def.mpr hle))⟩
    rw [inv_one, Real.exp_zero, one_mul]
    exact Real.one_le_exp (mul_nonneg heps_pole.le (le_max_left _ _))

/-- If `x ∈ (X.pres ν hν st q).extractDomain jn` and `x ∈ (X.pres ν hν st q).extractDomain (jn + 1)`
for every `x` in an open set `U`, then `X.sameStageRem array R' t ht hν q` is holomorphic on `U`. -/
private theorem sameStageRem_analyticOnNhd (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hν : 0 ≤ X.charge t.prefixValues) (q : ℤ) (U : Set (ComplexSpace (n + k)))
    (hdom : ∀ x ∈ U,
      x ∈ (X.pres (X.charge t.prefixValues) hν (bandStage X.binNode t.band.val) q).extractDomain
          t.band.val ∧
      x ∈ (X.pres (X.charge t.prefixValues) hν (bandStage X.binNode t.band.val) q).extractDomain
          (t.band.val + 1)) :
    AnalyticOnNhd ℂ (X.sameStageRem array R' t ht hν q) U := by
  intro x hx
  have hx1 := (hdom x hx).1
  have hx2 := (hdom x hx).2
  let Pq := X.pres (X.charge t.prefixValues) hν (bandStage X.binNode t.band.val) q
  have hbase : complexOrdinaryPart x ∈ X.baseExtension.domain :=
    Pq.ordinaryDomain_chart hx1.1
  unfold MixedWeightedChart.sameStageRem
  apply AnalyticAt.sub
  · exact Pq.analyticOnNhd_extract t.band.val t.band.isLt.le t.prefixValues x hx1
  · refine Finset.analyticAt_fun_sum _ fun c _ => ?_
    apply AnalyticAt.mul
    · apply AnalyticAt.cexp'
      exact analyticAt_const.mul (analyticOnNhd_flagScales X.baseExtension t.band x hbase)
    · exact Pq.analyticOnNhd_extract (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x hx2

/-- For a current argument `s` at `t.band`, the plan's bin-degree weight reserves `4 * Np * θ ≤ e_s`. -/
private theorem sameStage_current_theta_le (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hν : 0 ≤ X.charge t.prefixValues)
    (s : Fin (X.basePres (X.charge t.prefixValues) hν).count)
    (hs : (X.basePres (X.charge t.prefixValues) hν).Current t.band.val s) :
    4 * ((X.binDegrees t).2 : ℝ) *
        ((∑ s', ∑ l, |(X.basePres (X.charge t.prefixValues) hν).exponent s' l|) /
          (X.plan array R').working.minimumSideWeight) ≤
      (X.basePres (X.charge t.prefixValues) hν).exponent s t.band := by
  classical
  let P := X.basePres (X.charge t.prefixValues) hν
  let Nw : ℝ := ((X.binDegrees t).1 : ℝ)
  let Np : ℝ := ((X.binDegrees t).2 : ℝ)
  let mass : ℝ := ∑ s', ∑ l, |P.exponent s' l|
  let SW : ℝ := (X.plan array R').working.minimumSideWeight
  have hNp0 : 0 ≤ Np := Nat.cast_nonneg _
  have hNw0 : 0 ≤ Nw := Nat.cast_nonneg _
  have hmass0 : 0 ≤ mass :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpos_exp := P.exponent_positive s
  have hlt := sameStage_flagFirstIndex_lt hpos_exp
  have hf_eq : (⟨flagFirstIndex (P.exponent s), hlt⟩ : Fin m) = t.band := by
    apply Fin.ext
    exact hs
  have hes_pos : 0 < P.exponent s t.band := by
    rw [← hf_eq]
    exact sameStage_flagFirstIndex_pos hpos_exp
  have hcur_sum : (P.exponent s t.band)⁻¹ ≤
      ∑ s', if P.Current t.band.val s' then |P.exponent s' t.band|⁻¹ else 0 := by
    have hsingle := Finset.single_le_sum
      (f := fun s' => if P.Current t.band.val s' then |P.exponent s' t.band|⁻¹ else 0)
      (fun s' _ => by split_ifs <;> positivity) (Finset.mem_univ s)
    have hsP : P.Current t.band.val s := hs
    simpa [hsP, abs_of_pos hes_pos] using hsingle
  have hbinW : X.binDegreeWeight t ≤ SW := X.bin_sideWeight array R' ht
  have hbinW_eq : X.binDegreeWeight t =
      4 * (1 + Nw) * (1 + Np) * (1 + mass) *
        (1 + ∑ s', if P.Current t.band.val s' then |P.exponent s' t.band|⁻¹ else 0) := by
    unfold MixedWeightedChart.binDegreeWeight
    rw [dif_pos hν]
  rw [hbinW_eq] at hbinW
  have h1 : 4 * Np * mass * (P.exponent s t.band)⁻¹ ≤
      4 * (1 + Nw) * (1 + Np) * (1 + mass) *
        (1 + ∑ s', if P.Current t.band.val s' then |P.exponent s' t.band|⁻¹ else 0) := by
    have hA : 4 * Np ≤ 4 * (1 + Nw) * (1 + Np) := by nlinarith
    have hB : mass ≤ 1 + mass := by linarith
    have hC : (P.exponent s t.band)⁻¹ ≤
        1 + ∑ s', if P.Current t.band.val s' then |P.exponent s' t.band|⁻¹ else 0 := by
      linarith [hcur_sum]
    have hAB : 4 * Np * mass ≤ 4 * (1 + Nw) * (1 + Np) * (1 + mass) :=
      mul_le_mul hA hB hmass0 (by positivity)
    exact mul_le_mul hAB hC (inv_nonneg.mpr hes_pos.le) (by positivity)
  have h2 : 4 * Np * mass * (P.exponent s t.band)⁻¹ ≤ SW := h1.trans hbinW
  have hSWpos' : 0 < SW := by
    have hcur0 : 0 ≤ ∑ s', if P.Current t.band.val s' then |P.exponent s' t.band|⁻¹ else 0 :=
      Finset.sum_nonneg fun s' _ => by split_ifs <;> positivity
    have hA1 : 1 ≤ 4 * (1 + Nw) * (1 + Np) := by nlinarith
    have hB1 : 1 ≤ 1 + mass := by linarith
    have hC1 : 1 ≤ 1 + ∑ s', if P.Current t.band.val s' then |P.exponent s' t.band|⁻¹ else 0 := by
      linarith
    have h1' : (1 : ℝ) ≤ 4 * (1 + Nw) * (1 + Np) * (1 + mass) *
        (1 + ∑ s', if P.Current t.band.val s' then |P.exponent s' t.band|⁻¹ else 0) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA1 hB1) hC1
    linarith
  rw [mul_div_assoc', div_le_iff₀ hSWpos']
  have h3 := mul_le_mul_of_nonneg_right h2 hes_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hes_pos.ne', mul_one] at h3
  dsimp [Np, mass, P, SW] at h3
  linarith

/-- The presentation side weight of the parent label of a transition is at most the working plan's
minimum side weight. -/
theorem sameStage_pres_sideWeight_le (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hν : 0 ≤ X.charge t.prefixValues) :
    (X.basePres (X.charge t.prefixValues) hν).sideWeight ≤
      (X.plan array R').working.minimumSideWeight := by
  have hparent : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈
      (X.plan array R').working.labels :=
    (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').parent_requested t ht
  have hlab := X.label_sideWeight array R' hparent
  simpa [MixedWeightedChart.labelWeight, hν] using hlab

/-- Lower bounds on the weighted real-part sum `∑ l, P.exponent s l * (scale l z).re` at a fringe
point `z`: for any late argument (`j.val ≤ flagFirstIndex (P.exponent s)`) it is at least
`(muMin / 2) * Rneed`, and for any current argument (`P.Current j.val s`) it is at least
`(1 / 2) * P.exponent s j * (scale j z).re`. -/
theorem sameStage_re_sum_lower {E : FlagChartExtension D} {W_plan : PacketRequest m n k b}
    (P : FlagPresentation E)
    (T' : PacketTest F n b W_plan) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T'.geometry.room sign j).fringe)
    (muMin Rneed : ℝ) (hmu : 0 < muMin) (hRneed0 : 0 ≤ Rneed)
    (hmu_le : ∀ s : Fin P.count, muMin ≤
      P.exponent s ⟨flagFirstIndex (P.exponent s),
        sameStage_flagFirstIndex_lt (P.exponent_positive s)⟩)
    (hReGe : ∀ q : Fin m, j ≤ q → Rneed ≤ ((T'.geometry.determination sign j).scale q z).re)
    (hmassErr : (∑ s, ∑ l, |P.exponent s l|) * T'.geometry.error.value z.re ≤ muMin / 2)
    (hSide : P.sideWeight ≤ T'.geometry.sideWeight) :
    (∀ s : Fin P.count, j.val ≤ flagFirstIndex (P.exponent s) →
      (muMin / 2) * Rneed ≤
        ∑ l : Fin m, P.exponent s l * ((T'.geometry.determination sign j).scale l z).re) ∧
    (∀ s : Fin P.count, P.Current j.val s →
      (1 / 2) * P.exponent s j * ((T'.geometry.determination sign j).scale j z).re ≤
        ∑ l : Fin m, P.exponent s l * ((T'.geometry.determination sign j).scale l z).re) := by
  classical
  let geom := T'.geometry
  have hzRoom : z ∈ (geom.room sign j).domain := hz.1
  have hLj1 : 1 < T'.path.referenceLog j z.re := geom.reference_positive sign j j z.re hzRoom.1
  let Rej : ℝ := ((geom.determination sign j).scale j z).re
  have hRej : Rneed ≤ Rej := hReGe j le_rfl
  have hRej0 : 0 ≤ Rej := le_trans hRneed0 hRej
  let Splus : ℝ := ∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
    ((geom.determination sign j).scale q z).re
  have hSplus0 : 0 ≤ Splus := by
    refine Finset.sum_nonneg fun q hq => ?_
    have hlt : j < q := (Finset.mem_filter.mp hq).2
    exact le_trans hRneed0 (hReGe q hlt.le)
  have hSplusLe : Splus * geom.sideWeight ≤ Rej := by
    have hbuf := geom.side_buffer sign j z hz
    have hnn : 0 ≤ T'.path.scale j z.re /
        (geom.constant * Real.rpow (T'.path.referenceLog j z.re) (geom.sidePower + 1)) := by
      refine div_nonneg ?_ ?_
      · rw [FreePath.scale]
        exact (Real.exp_pos _).le
      · exact mul_nonneg geom.constant_positive.le (Real.rpow_nonneg (by linarith [hLj1]) _)
    have hdropS : geom.sideWeight * Splus ≤ Rej := by
      have hsame : ∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
          ((geom.determination sign j).scale q z).re = Splus := rfl
      linarith
    linarith
  have hcur_bound : ∀ s : Fin P.count, P.Current j.val s →
      (1 / 2) * P.exponent s j * Rej ≤
        ∑ l : Fin m, P.exponent s l * ((geom.determination sign j).scale l z).re := by
    intro s hcur
    set νe : Space m := P.exponent s
    have hpos := P.exponent_positive s
    set hlt := sameStage_flagFirstIndex_lt hpos
    set f : Fin m := ⟨flagFirstIndex νe, hlt⟩
    have hfEq : f = j := Fin.ext hcur
    have hcoord : 0 < νe f := sameStage_flagFirstIndex_pos hpos
    rw [sameStage_sum_from_first νe hpos (fun l => ((geom.determination sign j).scale l z).re)]
    have hratio : ∑ l : Fin m, |if l = f then (0 : ℝ) else νe l / νe f| ≤ P.sideWeight / 4 := by
      have hleS := FlagPresentation.le_sideWeight P s hlt
      have hleS' : 2 + 4 * ∑ l : Fin m, |if l = f then (0 : ℝ) else νe l / νe f| ≤
          P.sideWeight := by simpa [f, hlt] using hleS
      set S := ∑ l : Fin m, |if l = f then (0 : ℝ) else νe l / νe f|
      have h4 : 4 * S ≤ P.sideWeight := by linarith
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by rw [mul_comm]; exact h4)
    have htailAbs : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l| =
        νe f * ∑ l : Fin m, |if l = f then (0 : ℝ) else νe l / νe f| := by
      simpa [νe, f, hlt] using sameStage_tail_abs νe hpos
    have htailMass : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l| ≤
        νe f * (P.sideWeight / 4) := by
      rw [htailAbs]
      exact mul_le_mul_of_nonneg_left hratio hcoord.le
    have htailRe : -(νe f * Rej / 4) ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
          νe l * ((geom.determination sign j).scale l z).re := by
      have hle : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
          |νe l| * ((geom.determination sign j).scale l z).re ≤
          (∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l|) * Splus := by
        have hpt : ∀ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            ((geom.determination sign j).scale l z).re ≤ Splus := by
          intro l hl
          have hlt' : j < l := by
            apply Fin.lt_def.mpr
            have hfv : f.val < l.val := (Finset.mem_filter.mp hl).2
            rwa [hfEq] at hfv
          exact Finset.single_le_sum
            (fun q hq => le_trans hRneed0 (hReGe q (Finset.mem_filter.mp hq).2.le))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt'⟩)
        refine (Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (hpt l hl) (abs_nonneg _)).trans ?_
        rw [← Finset.sum_mul]
      have habsTail : -∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
          |νe l| * ((geom.determination sign j).scale l z).re ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            νe l * ((geom.determination sign j).scale l z).re := by
        have hterm : ∀ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            -(|νe l| * ((geom.determination sign j).scale l z).re) ≤
              νe l * ((geom.determination sign j).scale l z).re := by
          intro l hl
          have hRe0 : 0 ≤ ((geom.determination sign j).scale l z).re := by
            have hlt' : j < l := by
              apply Fin.lt_def.mpr
              have hfv : f.val < l.val := (Finset.mem_filter.mp hl).2
              rwa [hfEq] at hfv
            exact le_trans hRneed0 (hReGe l hlt'.le)
          have hmul := mul_le_mul_of_nonneg_right (neg_abs_le (νe l)) hRe0
          rwa [neg_mul] at hmul
        simpa [Finset.sum_neg_distrib] using Finset.sum_le_sum hterm
      have hprod : (∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l|) * Splus ≤
          νe f * Rej / 4 := by
        calc (∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l|) * Splus
            ≤ (νe f * (P.sideWeight / 4)) * Splus :=
              mul_le_mul_of_nonneg_right htailMass hSplus0
          _ ≤ (νe f * (geom.sideWeight / 4)) * Splus := by
              have hsw : P.sideWeight / 4 ≤ geom.sideWeight / 4 :=
                div_le_div_of_nonneg_right hSide (by norm_num)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsw hcoord.le) hSplus0
          _ = νe f / 4 * (Splus * geom.sideWeight) := by ring
          _ ≤ νe f / 4 * Rej := mul_le_mul_of_nonneg_left hSplusLe (by positivity)
          _ = νe f * Rej / 4 := by ring
      linarith
    have hReFeq : ((geom.determination sign j).scale f z).re = Rej := by
      rw [hfEq]
    have hνeq : νe f = P.exponent s j := by
      dsimp [νe]
      rw [hfEq]
    rw [hReFeq, hνeq]
    rw [hνeq] at htailRe hcoord
    have hnonneg : 0 ≤ P.exponent s j * Rej := mul_nonneg hcoord.le hRej0
    linarith
  refine ⟨?_, hcur_bound⟩
  intro s hs
  set νe : Space m := P.exponent s
  have hpos := P.exponent_positive s
  set hlt := sameStage_flagFirstIndex_lt hpos
  set f : Fin m := ⟨flagFirstIndex νe, hlt⟩
  have hfBand : j ≤ f := Fin.le_def.mpr hs
  have hcoord : 0 < νe f := sameStage_flagFirstIndex_pos hpos
  have hmuLe : muMin ≤ νe f := hmu_le s
  have hReF : Rneed ≤ ((geom.determination sign j).scale f z).re := hReGe f hfBand
  by_cases hcur : f.val = j.val
  · have hcur' : P.Current j.val s := hcur
    have h1 := hcur_bound s hcur'
    have hfEq : f = j := Fin.ext hcur
    have hνeq : νe f = P.exponent s j := by dsimp [νe]; rw [hfEq]
    calc (muMin / 2) * Rneed
        ≤ (muMin / 2) * Rej := mul_le_mul_of_nonneg_left hRej (by positivity)
      _ ≤ (νe f / 2) * Rej :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmuLe (by norm_num)) hRej0
      _ = (1 / 2) * P.exponent s j * Rej := by rw [hνeq]; ring
      _ ≤ ∑ l : Fin m, P.exponent s l * ((geom.determination sign j).scale l z).re := h1
  · have hgt : j.val < f.val := lt_of_le_of_ne hs (Ne.symm hcur)
    rw [sameStage_sum_from_first νe hpos (fun l => ((geom.determination sign j).scale l z).re)]
    let mass := ∑ s', ∑ l, |P.exponent s' l|
    have htailRe : -(mass * geom.error.value z.re *
        ((geom.determination sign j).scale f z).re) ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
          νe l * ((geom.determination sign j).scale l z).re := by
      have hterm : ∀ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
          -(|νe l| * geom.error.value z.re *
            ((geom.determination sign j).scale f z).re) ≤
            νe l * ((geom.determination sign j).scale l z).re := by
        intro l hl
        have hltf : f.val < l.val := (Finset.mem_filter.mp hl).2
        have hif : j < f := Fin.lt_def.mpr hgt
        have hil : f < l := Fin.lt_def.mpr hltf
        have hratioL := geom.later_ratio sign j f l z hif hil hz
        have hRe0 : 0 ≤ ((geom.determination sign j).scale l z).re :=
          le_trans hRneed0 (hReGe l (hif.trans hil).le)
        have hmul := mul_le_mul_of_nonneg_right (neg_abs_le (νe l)) hRe0
        rw [neg_mul] at hmul
        refine le_trans ?_ hmul
        refine neg_le_neg ?_
        calc |νe l| * ((geom.determination sign j).scale l z).re
            ≤ |νe l| * (geom.error.value z.re *
              ((geom.determination sign j).scale f z).re) :=
              mul_le_mul_of_nonneg_left hratioL (abs_nonneg _)
          _ = |νe l| * geom.error.value z.re *
              ((geom.determination sign j).scale f z).re := by ring
      have hsum := Finset.sum_le_sum hterm
      have hmass1 : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l| ≤ mass := by
        have hsub : Finset.univ.filter (fun l : Fin m => f.val < l.val) ⊆ Finset.univ :=
          Finset.filter_subset _ _
        have hsumAbs : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |νe l| ≤
            ∑ l : Fin m, |νe l| := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => abs_nonneg _)
        have hone : ∑ l : Fin m, |νe l| ≤ mass :=
          Finset.single_le_sum (f := fun r => ∑ l : Fin m, |P.exponent r l|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
        exact le_trans hsumAbs hone
      have hnegSum : ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
          |νe l| * geom.error.value z.re *
            ((geom.determination sign j).scale f z).re ≤
          mass * geom.error.value z.re *
            ((geom.determination sign j).scale f z).re := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmass1 (geom.error.nonnegative z.re))
          (le_trans hRneed0 hReF)
      have hsumNeg : -∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
          |νe l| * geom.error.value z.re *
            ((geom.determination sign j).scale f z).re ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
            νe l * ((geom.determination sign j).scale l z).re := by
        simpa [Finset.sum_neg_distrib] using hsum
      exact le_trans (neg_le_neg hnegSum) hsumNeg
    have hcoef : muMin / 2 ≤ νe f - mass * geom.error.value z.re := by linarith
    have hReF0 : 0 ≤ ((geom.determination sign j).scale f z).re := le_trans hRneed0 hReF
    calc (muMin / 2) * Rneed
        ≤ (muMin / 2) * ((geom.determination sign j).scale f z).re :=
          mul_le_mul_of_nonneg_left hReF (by positivity)
      _ ≤ (νe f - mass * geom.error.value z.re) *
            ((geom.determination sign j).scale f z).re :=
          mul_le_mul_of_nonneg_right hcoef hReF0
      _ = νe f * ((geom.determination sign j).scale f z).re +
            (-(mass * geom.error.value z.re *
              ((geom.determination sign j).scale f z).re)) := by ring
      _ ≤ νe f * ((geom.determination sign j).scale f z).re +
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val),
              νe l * ((geom.determination sign j).scale l z).re :=
          add_le_add_right htailRe _


/-- At a fringe test input `x₀ = T'.input z`, every band-`(j + 1)` shifted argument of `P` has norm
at most `Kf * Real.exp (theta * Rej)`, where `theta = mass / SW` for any `0 < SW ≤ T'.geometry.sideWeight`. -/
theorem sameStage_shifted_le {E : FlagChartExtension D} {W_plan : PacketRequest m n k b}
    (P : FlagPresentation E)
    (T' : PacketTest F n b W_plan) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T'.geometry.room sign j).fringe)
    (SW Kf : ℝ) (hSWpos : 0 < SW) (hSW_le : SW ≤ T'.geometry.sideWeight) (hKf0 : 0 ≤ Kf)
    (hReGe0 : ∀ q : Fin m, j ≤ q → 0 ≤ ((T'.geometry.determination sign j).scale q z).re)
    (hscaleEq : ∀ l : Fin m, flagScales E (T'.input z) l =
      (T'.geometry.determination sign j).scale l z)
    (hfac : ∀ s : Fin P.count, ‖P.factor s (complexOrdinaryPart (T'.input z))‖ ≤ Kf)
    (s : Fin P.count) :
    ‖P.shifted (j.val + 1) s (T'.input z)‖ ≤
      Kf * Real.exp (((∑ s', ∑ l, |P.exponent s' l|) / SW) *
        ((T'.geometry.determination sign j).scale j z).re) := by
  classical
  let geom := T'.geometry
  have hzRoom : z ∈ (geom.room sign j).domain := hz.1
  have hLj1 : 1 < T'.path.referenceLog j z.re := geom.reference_positive sign j j z.re hzRoom.1
  let Rej : ℝ := ((geom.determination sign j).scale j z).re
  have hRej0 : 0 ≤ Rej := hReGe0 j le_rfl
  let Splus : ℝ := ∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
    ((geom.determination sign j).scale q z).re
  have hSplus0 : 0 ≤ Splus :=
    Finset.sum_nonneg fun q hq => hReGe0 q (Finset.mem_filter.mp hq).2.le
  have hSplusLe : Splus ≤ Rej / SW := by
    have hbuf := geom.side_buffer sign j z hz
    have hnn : 0 ≤ T'.path.scale j z.re /
        (geom.constant * Real.rpow (T'.path.referenceLog j z.re) (geom.sidePower + 1)) := by
      refine div_nonneg ?_ ?_
      · rw [FreePath.scale]
        exact (Real.exp_pos _).le
      · exact mul_nonneg geom.constant_positive.le (Real.rpow_nonneg (by linarith [hLj1]) _)
    have hdropS : geom.sideWeight * Splus ≤ Rej := by
      have hsame : ∑ q ∈ Finset.univ.filter (fun q : Fin m => j < q),
          ((geom.determination sign j).scale q z).re = Splus := rfl
      linarith
    have hSWS : Splus * SW ≤ Rej := by
      calc Splus * SW ≤ Splus * geom.sideWeight := mul_le_mul_of_nonneg_left hSW_le hSplus0
        _ = geom.sideWeight * Splus := mul_comm _ _
        _ ≤ Rej := hdropS
    exact (le_div_iff₀ hSWpos).mpr hSWS
  let mass : ℝ := ∑ s', ∑ l, |P.exponent s' l|
  let theta : ℝ := mass / SW
  have hcenter : -(theta * Rej) ≤ ∑ l : Fin m,
      if j.val + 1 ≤ l.val then P.exponent s l * (flagScales E (T'.input z) l).re
      else 0 := by
    have hsumLe : (∑ l : Fin m, if j.val + 1 ≤ l.val then
        |P.exponent s l| * (flagScales E (T'.input z) l).re else 0) ≤
        (∑ l : Fin m, |P.exponent s l|) * (Rej / SW) := by
      have hpt : ∀ l : Fin m, (if j.val + 1 ≤ l.val then
          |P.exponent s l| * (flagScales E (T'.input z) l).re else 0) ≤
          |P.exponent s l| * Splus := by
        intro l
        by_cases hl : j.val + 1 ≤ l.val
        · simp only [hl, if_true]
          have hlt : j < l := Fin.lt_def.mpr (by omega)
          have hleS : (flagScales E (T'.input z) l).re ≤ Splus := by
            rw [hscaleEq]
            exact Finset.single_le_sum
              (fun q hq => hReGe0 q (Finset.mem_filter.mp hq).2.le)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
          exact mul_le_mul_of_nonneg_left hleS (abs_nonneg _)
        · simp [hl]
          exact mul_nonneg (abs_nonneg _) hSplus0
      refine (Finset.sum_le_sum fun l _ => hpt l).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left hSplusLe (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hneg : -(∑ l : Fin m, if j.val + 1 ≤ l.val then
          |P.exponent s l| * (flagScales E (T'.input z) l).re else 0) ≤
        ∑ l : Fin m, if j.val + 1 ≤ l.val then
          P.exponent s l * (flagScales E (T'.input z) l).re else 0 := by
      have hterm : ∀ l ∈ Finset.univ, -(if j.val + 1 ≤ l.val then
          |P.exponent s l| * (flagScales E (T'.input z) l).re else 0) ≤
          (if j.val + 1 ≤ l.val then
            P.exponent s l * (flagScales E (T'.input z) l).re else 0) := by
        intro l _
        by_cases hl : j.val + 1 ≤ l.val
        · simp only [hl, if_true]
          have hRe0 : 0 ≤ (flagScales E (T'.input z) l).re := by
            rw [hscaleEq]
            exact hReGe0 l (Fin.lt_def.mpr (by omega)).le
          have hmul := mul_le_mul_of_nonneg_right (neg_abs_le (P.exponent s l)) hRe0
          rwa [neg_mul] at hmul
        · simp [hl]
      simpa [Finset.sum_neg_distrib] using Finset.sum_le_sum hterm
    have hmass1 : ∑ l : Fin m, |P.exponent s l| ≤ mass :=
      Finset.single_le_sum (f := fun r => ∑ l : Fin m, |P.exponent r l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    have hprod : (∑ l : Fin m, |P.exponent s l|) * (Rej / SW) ≤ theta * Rej := by
      calc (∑ l : Fin m, |P.exponent s l|) * (Rej / SW)
          ≤ mass * (Rej / SW) := mul_le_mul_of_nonneg_right hmass1 (div_nonneg hRej0 hSWpos.le)
        _ = theta * Rej := by dsimp [theta]; ring
    linarith
  rw [FlagPresentation.shifted, norm_mul, sameStage_shift_norm]
  have hexp : Real.exp (-∑ l : Fin m, if j.val + 1 ≤ l.val then
      P.exponent s l * (flagScales E (T'.input z) l).re else 0) ≤
      Real.exp (theta * Rej) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc Real.exp (-∑ l : Fin m, if j.val + 1 ≤ l.val then
        P.exponent s l * (flagScales E (T'.input z) l).re else 0) *
      ‖P.factor s (complexOrdinaryPart (T'.input z))‖
      ≤ Real.exp (theta * Rej) * Kf :=
        mul_le_mul hexp (hfac s) (norm_nonneg _) (Real.exp_pos _).le
    _ = Kf * Real.exp (theta * Rej) := mul_comm _ _

set_option maxHeartbeats 1600000 in
/-- On the fringe of a band `t.band` with `X.lead < t.band` and `t.band.val < X.binLimit`, for any
bin `q` whose dyadic range `[2^{q-1}, 2^{q+1}]` contains the bin modulus of the test input, the
product `(X.weight q x : ℂ) * X.sameStageRem array R' t ht hν q x` is smooth on an open
neighbourhood of the test input and its requested independent jets decay at rate `t.budget`. -/
theorem MixedWeightedChart.sameStage_jets (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (hj : X.lead < t.band) (hb : t.band.val < X.binLimit)
    (hν : 0 ≤ X.charge t.prefixValues) (hmem : X.charge t.prefixValues ∈ X.chargeSet) :
    ∃ (K_same : ℝ) (H_same : RateThreshold m),
      0 ≤ K_same ∧
      (∀ e ∈ H_same.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i word', word' ∈ (X.plan array R').working.derivatives →
        ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
          H_same.Ready (T.test i).path z.re →
          ∀ q : ℤ, binModulus X.extension X.binNode ((T.test i).input z) ∈
              Set.Icc ((2 : ℝ) ^ (q - 1)) ((2 : ℝ) ^ (q + 1)) →
            (∃ V : Set (ComplexSpace (n + k)), IsOpen V ∧ (T.test i).input z ∈ V ∧
              ContDiffOn ℝ (⊤ : ℕ∞)
                (fun x => (X.weight q x : ℂ) * X.sameStageRem array R' t ht hν q x) V) ∧
            ‖complexIndependentJet word'
                (fun x => (X.weight q x : ℂ) * X.sameStageRem array R' t ht hν q x)
                ((T.test i).input z)‖ ≤
              K_same * Real.exp (-t.budget *
                (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  let ν : ℝ := X.charge t.prefixValues
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  let P : FlagPresentation X.baseExtension := X.basePres ν hν
  let jn : ℕ := t.band.val
  have hjn : jn < m := t.band.isLt
  let cut : ℝ := max 0 t.budget + 1
  have hcut0 : 0 ≤ cut := by dsimp [cut]; positivity
  let terms : Finset ℝ := ((X.plan array R').truncation t ht).terms
  let Nw : ℕ := (X.binDegrees t).1
  let Np : ℕ := (X.binDegrees t).2
  let Dmax : ℕ := maxDerivativeLength (X.plan array R').working
  let mass : ℝ := ∑ s, ∑ l, |P.exponent s l|
  have hmass0 : 0 ≤ mass :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let SW : ℝ := (X.plan array R').working.minimumSideWeight
  obtain ⟨hside_min, M_ctrl, pw_ctrl, εm_ctrl, hctrl⟩ := X.plan_chartControlled array R' T E'
  have hSWpos : 0 < SW := by linarith [X.extraWeight_nonneg]
  let theta : ℝ := mass / SW
  have htheta0 : 0 ≤ theta := div_nonneg hmass0 hSWpos.le
  -- Reserve bound: `(Nw + (m + 1 + Np) * Dmax) * theta ≤ 1 / 16`
  let E_W : ℕ := Nw + (m + 1 + Np) * Dmax
  have hEW_theta : (E_W : ℝ) * theta ≤ 1 / 16 := by
    have hres := X.bin_transition_jet_reserve array R' ht hν
    have hEW_cast : (E_W : ℝ) =
        (Nw : ℝ) + (Dmax : ℝ) * ((m : ℝ) + 1 + (Np : ℝ)) := by
      dsimp only [E_W]
      push_cast
      ring
    dsimp only [theta, mass, P, ν, Nw, Np, Dmax, SW] at hres ⊢
    rw [hEW_cast, mul_div_assoc', div_le_iff₀ hSWpos]
    linarith
  -- Chosen regular transition constants
  obtain ⟨N_drop, Cst, ρ, M_reg, C₀, ε₀, e₀, hCst0, hMreg0, hρpos, hρ1, hC₀1, hε₀, he₀,
    hdrop, htrans⟩ := X.bin_transition_regular_chosen t hν hl hb
  let dropped := P.droppedPairs jn hjn t.prefixValues cut N_drop
  have hdrop_card0 : (0 : ℝ) ≤ (dropped.card : ℝ) := Nat.cast_nonneg _
  obtain ⟨eps_ext, heps_ext, hext_small⟩ := X.extract_small ν hν
  let e_min : ℝ := min e₀ eps_ext
  have he_min : 0 < e_min := lt_min he₀ heps_ext
  have he_min_e₀ : e_min ≤ e₀ := min_le_left _ _
  have he_min_ext : e_min ≤ eps_ext := min_le_right _ _
  -- Minimum first coordinate of the presentation exponents
  let coord : Fin P.count → ℝ := fun s =>
    P.exponent s ⟨flagFirstIndex (P.exponent s), sameStage_flagFirstIndex_lt (P.exponent_positive s)⟩
  have hcoord_pos : ∀ s, 0 < coord s := fun s =>
    sameStage_flagFirstIndex_pos (P.exponent_positive s)
  have hne_P : (h : P.count ≠ 0) → (Finset.univ : Finset (Fin P.count)).Nonempty :=
    fun h => ⟨⟨0, Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩
  let muMin : ℝ := if h : P.count = 0 then 1 else
    (Finset.univ : Finset (Fin P.count)).inf' (hne_P h) coord
  have hmu : 0 < muMin := by
    by_cases h0 : P.count = 0
    · simp [muMin, h0]
    · dsimp only [muMin]
      rw [dif_neg h0]
      exact (Finset.lt_inf'_iff (hne_P h0)).mpr fun s _ => hcoord_pos s
  have hmu_le : ∀ s : Fin P.count, muMin ≤ coord s := by
    intro s
    have h0 : P.count ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) s.isLt)
    dsimp only [muMin]
    rw [dif_neg h0]
    exact Finset.inf'_le coord (Finset.mem_univ s)
  -- Pole separation epsilon chosen after `Np`, `Nw`, `Dmax`
  let E_delta : ℕ := Np + Np * Nw + Np * Dmax
  let eps_pole : ℝ :=
    min (muMin / (16 * ((Np : ℝ) + 1))) (1 / (16 * ((E_delta : ℝ) + 1)))
  have heps_pole : 0 < eps_pole := lt_min (by positivity) (by positivity)
  have hNp_eps : (Np : ℝ) * eps_pole ≤ muMin / 16 := by
    have h1 : eps_pole ≤ muMin / (16 * ((Np : ℝ) + 1)) := min_le_left _ _
    have h2 : (Np : ℝ) * (muMin / (16 * ((Np : ℝ) + 1))) ≤ muMin / 16 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ Np := Nat.cast_nonneg _
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans h2
  have hEd_eps : (E_delta : ℝ) * eps_pole ≤ 1 / 16 := by
    have h1 : eps_pole ≤ 1 / (16 * ((E_delta : ℝ) + 1)) := min_le_right _ _
    have h2 : (E_delta : ℝ) * (1 / (16 * ((E_delta : ℝ) + 1))) ≤ 1 / 16 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ E_delta := Nat.cast_nonneg _
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans h2
  -- Pole control on the fringe
  obtain ⟨c_inv, Ka, H_pole, hc_inv1, hKa0, hH_pole, hP_pole⟩ :=
    sameStage_pole_control X (X.plan array R').working hside_min M_ctrl pw_ctrl εm_ctrl
      t.band hj ν hν e_min eps_pole he_min heps_pole
  -- Factor bound, bin log radius, weight jet bound, and product jet bound
  obtain ⟨Kf, hKf0, hKf⟩ := X.laterFactor_bound ν hν
  obtain ⟨C₁, hC₁pos, hbl⟩ := X.laterBinLog_radius t.band hb
  obtain ⟨Cw, hCw0, hCwU⟩ := X.laterWeightJet_uniform Dmax
  choose Bf hBf0 hBf using fun w : List (ComplexDerivativeSlot (n + k)) =>
    MixedWeightedChart.jet_mul_bound w
  let Bmax : ℝ := ∑ w ∈ (X.plan array R').working.derivatives, |Bf w|
  have hBmax0 : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBw_le : ∀ w ∈ (X.plan array R').working.derivatives, Bf w ≤ Bmax := fun w hw =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |Bf w|) (fun _ _ => abs_nonneg _) hw)
  -- Shifted weight base constant `CW`
  let CW : ℝ := max 1 (max c_inv Kf)
  have hCW1 : 1 ≤ CW := le_max_left _ _
  have hCW_cinv : c_inv ≤ CW := (le_max_left _ _).trans (le_max_right _ _)
  have hCW_Kf : Kf ≤ CW := (le_max_right _ _).trans (le_max_right _ _)
  -- Logarithm absorption thresholds: (1) `(Np : ℝ) * Lj ≤ (muMin / 16) * Rej`,
  -- (2) `(E_L : ℝ) * Lj ≤ (1 / 16) * Rej`
  let E_L : ℕ := (m + 1) * Dmax + E_W
  obtain ⟨Tabs_cur, hTabs_cur1, habs_cur⟩ :=
    sameStage_exists_exp_over_buffer (Np : ℝ) T.commonBound (muMin / 16)
      T.commonBound_positive (by positivity)
  obtain ⟨Tabs_main, hTabs_main1, habs_main⟩ :=
    sameStage_exists_exp_over_buffer (E_L : ℝ) T.commonBound (1 / 16)
      T.commonBound_positive (by norm_num)
  -- Required real-part floor `Rneed` for late and current arguments and `1 ≤ Rneed`
  let logTerm_emin : ℝ := if Kf = 0 then 0 else max 0 (Real.log (Kf / e_min))
  have hlog_emin : Kf * Real.exp (-logTerm_emin) ≤ e_min :=
    sameStage_logTerm_small Kf e_min logTerm_emin he_min hKf0 rfl
  let C_cur : ℝ := Kf * (CW * Real.exp (1 + Ka)) ^ Np
  have hC_cur0 : 0 ≤ C_cur :=
    mul_nonneg hKf0 (pow_nonneg (mul_nonneg (zero_le_one.trans hCW1) (Real.exp_pos _).le) _)
  let logTerm_cur : ℝ := if C_cur = 0 then 0 else max 0 (Real.log (C_cur / (ρ / 4)))
  have hlog_cur : C_cur * Real.exp (-logTerm_cur) ≤ ρ / 4 :=
    sameStage_logTerm_small C_cur (ρ / 4) logTerm_cur (by positivity) hC_cur0 rfl
  let Rneed : ℝ := max 1 (max ((2 / muMin) * logTerm_emin) ((8 / muMin) * logTerm_cur))
  have hRneed1 : 1 ≤ Rneed := le_max_left _ _
  have hRneed0 : 0 ≤ Rneed := zero_le_one.trans hRneed1
  have hRneed_emin : logTerm_emin ≤ (muMin / 2) * Rneed := by
    have h1 : (2 / muMin) * logTerm_emin ≤ Rneed :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ muMin / 2 by positivity)
    have hinv : (muMin / 2) * ((2 / muMin) * logTerm_emin) = logTerm_emin := by
      field_simp [hmu.ne']
    rwa [hinv] at h2
  have hRneed_cur : logTerm_cur ≤ (muMin / 8) * Rneed := by
    have h1 : (8 / muMin) * logTerm_cur ≤ Rneed :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ muMin / 8 by positivity)
    have hinv : (muMin / 8) * ((8 / muMin) * logTerm_cur) = logTerm_cur := by
      field_simp [hmu.ne']
    rwa [hinv] at h2
  obtain ⟨Tre, hTre1, hdivPow⟩ := sameStage_exists_exp_div_pow T.bufferBound Rneed
  -- Geometry error threshold
  let epsErr : ℝ := muMin / (2 * (1 + mass))
  have hepsErr : 0 < epsErr := by dsimp only [epsErr]; positivity
  obtain ⟨U_err, hU_err⟩ := Filter.eventually_atTop.1
    (T.geometry_error.tends_zero.eventually (gt_mem_nhds (lt_min hepsErr zero_lt_one)))
  have hm_pos : 0 < m := X.nodes_pos
  let last : Fin m := ⟨m - 1, by omega⟩
  let T₀ : ℝ := max Tre (max Tabs_cur (max Tabs_main 1))
  have hT₀_Tre : Tre ≤ T₀ := le_max_left _ _
  have hT₀_cur : Tabs_cur ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₀_main : Tabs_main ≤ T₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₀1 : 1 ≤ T₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Combined threshold `H_same`
  let H_same : RateThreshold m := ⟨
    (H_pole.comparisons ++ T.threshold.comparisons.map (fun e => (e.1, max e.2 0))) ++
      ((List.finRange m).map (fun q => (.logarithm q, T₀)) ++
        [(.logarithm last, Real.exp U_err)])⟩
  have hH_same : ∀ e ∈ H_same.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rcases hH_pole e he with ⟨j, hj'⟩ | ⟨a, b', hab, hab'⟩
        · obtain ⟨t', ht', h'⟩ := T.logarithm_comparisons j
          exact ⟨t', ht', by rw [hj', h']⟩
        · obtain ⟨t', ht', h'⟩ := T.gap_comparisons a b' hab
          exact ⟨t', ht', by rw [hab', h']⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
        exact ⟨q, hq, rfl⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
        obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons q
        exact ⟨r, hr, hre.symm⟩
      · simp only [List.mem_singleton] at he
        subst e
        obtain ⟨r, hr, hre⟩ := T.logarithm_comparisons last
        exact ⟨r, hr, hre.symm⟩
  -- Radii constants and final prefactor `K_same`
  let ρ_w : ℝ := min C₁ 1
  have hρ_w_pos : 0 < ρ_w := lt_min hC₁pos zero_lt_one
  have hρ_w1 : ρ_w ≤ 1 := min_le_right _ _
  have hρ_w_C₁ : ρ_w ≤ C₁ := min_le_left _ _
  let ρ_same : ℝ := min (min ε₀ C₁) 1
  have hρ_same_pos : 0 < ρ_same := lt_min (lt_min hε₀ hC₁pos) zero_lt_one
  have hρ_same_ε₀ : ρ_same ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_same_w : ρ_same ≤ ρ_w := by
    dsimp [ρ_same, ρ_w]
    exact min_le_min (min_le_right ε₀ C₁) le_rfl
  let C_drop : ℝ := (Cst * M_reg / ρ ^ Nw) * (dropped.card : ℝ) * Real.exp cut
  have hC_drop0 : 0 ≤ C_drop :=
    mul_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg hCst0 hMreg0) (pow_pos hρpos _).le) hdrop_card0)
      (Real.exp_pos _).le
  let C_const : ℝ :=
    Bmax * (Cw / ρ_w ^ Dmax) * C_drop * ((Dmax : ℝ) + 1) ^ Dmax *
      (C₀ ^ ((m + 1 + Np) * Dmax) / ρ_same ^ Dmax)
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀1
  have hC_const0 : 0 ≤ C_const :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg hBmax0 (div_nonneg hCw0 (pow_pos hρ_w_pos _).le))
          hC_drop0)
        (pow_nonneg (by positivity) _))
      (div_nonneg (pow_pos hC₀_pos _).le (pow_pos hρ_same_pos _).le)
  let K_same : ℝ :=
    C_const * CW ^ E_W * Real.exp (E_L : ℝ) * Real.exp ((E_delta : ℝ) * Ka)
  have hK_same0 : 0 ≤ K_same :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg hC_const0 (pow_nonneg (zero_le_one.trans hCW1) _))
        (Real.exp_pos _).le)
      (Real.exp_pos _).le
  refine ⟨K_same, H_same, hK_same0, hH_same, ?_⟩
  intro i word' hword z hz hready q hq_mod
  let T' := T.test i
  let geom := T'.geometry
  have hzRoom : z ∈ (geom.room t.sign t.band).domain := hz.1
  let x₀ : ComplexSpace (n + k) := T'.input z
  have hctrl_i : ChartControlledTest X.extension X.boxRoom M_ctrl pw_ctrl εm_ctrl T' := hctrl i
  have hrooms_i : ChartTestRooms X.extension T' := hrooms i
  have hOrd : complexOrdinaryPart x₀ = T'.ordinary.value z := by
    funext l
    simp [x₀, complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hbox : complexOrdinaryPart x₀ ∈ X.boxRoom := by
    rw [hOrd]
    exact hctrl_i.1 t.sign t.band z hzRoom
  have hordBall : complexOrdinaryPart x₀ ∈ Metric.ball (fun l => (b l : ℂ)) X.radius :=
    (X.boxRoom_sub hbox).2
  have hclosed2 : complexOrdinaryPart x₀ ∈ Metric.closedBall (fun l => (b l : ℂ)) (2 * X.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [X.radius_pos]) hordBall)
  have hfacX₀ : ∀ s : Fin P.count, ‖P.factor s (complexOrdinaryPart x₀)‖ ≤ Kf :=
    fun s => hKf _ hclosed2 s
  have hbg : ∀ l, (geom.determination t.sign t.band).background z l =
      X.baseExtension.background (T'.ordinary.value z) l :=
    fun l => hctrl_i.2.1 t.sign t.band z hzRoom l
  have hscaleEq : ∀ l, flagScales X.baseExtension x₀ l =
      (geom.determination t.sign t.band).scale l z :=
    fun l => flagScales_input_eq_scale X.baseExtension T' hzRoom hbg l
  -- Unpack `H_same.Ready`
  have hR_pole : H_pole.Ready T'.path z.re := fun e he =>
    hready e (List.mem_append_left _ (List.mem_append_left _ he))
  have hLog : ∀ r : Fin m, T₀ ≤ T'.path.referenceLog r z.re := by
    intro r
    have hmem0 : (RateExpression.logarithm r, T₀) ∈ H_same.comparisons :=
      List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
    exact hready _ hmem0
  have hpathStart : T'.path.start < z.re := by
    have hzstart := hzRoom.1
    rw [geom.common_start] at hzstart
    exact lt_of_le_of_lt geom.path_start hzstart
  have hlastEq : T'.path.smallestNode = last := by
    apply Fin.ext
    have hlast := T'.path.smallest_last
    simp only [last]
    omega
  have hreadyLast : Real.exp U_err ≤ T'.path.referenceLog last z.re := by
    have hmem0 : (RateExpression.logarithm last, Real.exp U_err) ∈ H_same.comparisons :=
      List.mem_append_right _ (List.mem_append_right _ (by simp))
    exact hready _ hmem0
  have hzU : U_err ≤ z.re := by
    rw [← hlastEq, T'.path.smallest_log z.re hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr0 : geom.error.value z.re < min epsErr 1 :=
    lt_of_le_of_lt (T.geometry_error_le_of_mem_room hzRoom) (hU_err z.re hzU)
  have herr : geom.error.value z.re ≤ epsErr := le_trans herr0.le (min_le_left _ _)
  have herr1 : geom.error.value z.re ≤ 1 := le_trans herr0.le (min_le_right _ _)
  have hmassErr : mass * geom.error.value z.re ≤ muMin / 2 := by
    have hle : mass * geom.error.value z.re ≤ mass * epsErr :=
      mul_le_mul_of_nonneg_left herr hmass0
    have hhalf : mass / (2 * (1 + mass)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hmass0]
    calc mass * geom.error.value z.re ≤ mass * epsErr := hle
      _ = muMin * (mass / (2 * (1 + mass))) := by dsimp only [epsErr]; ring
      _ ≤ muMin * (1 / 2) := mul_le_mul_of_nonneg_left hhalf hmu.le
      _ = muMin / 2 := by ring
  let Lj : ℝ := T'.path.referenceLog t.band z.re
  have hLj : T₀ ≤ Lj := hLog t.band
  have hLj1 : 1 < Lj := geom.reference_positive t.sign t.band t.band z.re hzRoom.1
  have hReGe : ∀ r : Fin m, t.band ≤ r →
      Rneed ≤ ((geom.determination t.sign t.band).scale r z).re := by
    intro r hr
    have hLr : Tre ≤ T'.path.referenceLog r z.re := le_trans hT₀_Tre (hLog r)
    have hret := geom.retained_buffer t.sign t.band r z hr hzRoom
    have hbuf : geom.bufferPower ≤ T.bufferBound := T.buffer_bound i
    have hden : (1 + T'.path.referenceLog r z.re) ^ geom.bufferPower ≤
        (1 + T'.path.referenceLog r z.re) ^ T.bufferBound :=
      pow_le_pow_right₀ (by linarith [hLog r, hT₀1]) hbuf
    have hdiv : Real.exp (T'.path.referenceLog r z.re) /
        (1 + T'.path.referenceLog r z.re) ^ T.bufferBound ≤
        T'.path.scale r z.re / (1 + T'.path.referenceLog r z.re) ^ geom.bufferPower := by
      rw [FreePath.scale]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le
        (pow_pos (by linarith [hLog r, hT₀1]) _) hden
    exact le_trans (hdivPow _ hLr) (hdiv.trans hret)
  let Rej : ℝ := ((geom.determination t.sign t.band).scale t.band z).re
  have hRej : Rneed ≤ Rej := hReGe t.band le_rfl
  have hRej1 : 1 ≤ Rej := le_trans hRneed1 hRej
  have hRej0 : 0 ≤ Rej := zero_le_one.trans hRej1
  let Wv : ℝ := Real.exp (Lj + 1)
  have hWv1 : 1 ≤ Wv := Real.one_le_exp (by linarith)
  have hWv_pos : 0 < Wv := lt_of_lt_of_le zero_lt_one hWv1
  have hscales : ∀ l : Fin m, t.band ≤ l → ‖flagScales X.baseExtension x₀ l‖ ≤ Wv := by
    intro l hjl
    have hgap : 0 ≤ Lj - T'.path.referenceLog l z.re := by
      by_cases heq : t.band = l
      · subst heq; simp [Lj]
      · have hlt : t.band < l := lt_of_le_of_ne hjl heq
        obtain ⟨e, he, heqE⟩ := T.gap_comparisons t.band l hlt
        have hmem0 : (e.1, max e.2 0) ∈ H_same.comparisons :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        have h := hready (e.1, max e.2 0) hmem0
        change max e.2 0 ≤ e.1.eval T'.path z.re at h
        have heval : e.1.eval T'.path z.re = Lj - T'.path.referenceLog l z.re := by
          rw [heqE]
          simp [RateExpression.eval, Lj]
          ring
        exact le_trans (le_max_right _ _) (by rwa [heval] at h)
    rw [hscaleEq l, BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hangular := geom.angular_real t.sign t.band l z hjl hzRoom
    have hlogupper : ((geom.determination t.sign t.band).logarithm l z).re ≤
        T'.path.referenceLog l z.re + geom.error.value z.re := by
      linarith [(abs_le.mp hangular).2]
    linarith [hgap, herr1]
  -- Buffer inequality `Real.exp Lj / (T.commonBound * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej`
  have hG_buf : Real.exp Lj / (T.commonBound * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
    have hbuf := geom.side_buffer t.sign t.band z hz
    have hSplus0 : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin m => t.band < r),
        ((geom.determination t.sign t.band).scale r z).re :=
      Finset.sum_nonneg fun r hr => le_trans hRneed0 (hReGe r (Finset.mem_filter.mp hr).2.le)
    have hnn : 0 ≤ geom.sideWeight *
        ∑ r ∈ Finset.univ.filter (fun r : Fin m => t.band < r),
          ((geom.determination t.sign t.band).scale r z).re :=
      mul_nonneg geom.sideWeight_positive.le hSplus0
    have hleft : Real.exp Lj / (geom.constant * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
      have hbuf' : geom.sideWeight *
          (∑ r ∈ Finset.univ.filter (fun r : Fin m => t.band < r),
            ((geom.determination t.sign t.band).scale r z).re) +
          Real.exp Lj / (geom.constant * Real.rpow Lj (geom.sidePower + 1)) ≤ Rej := by
        simpa [FreePath.scale, Lj, Rej] using hbuf
      linarith
    have hden : geom.constant * Real.rpow Lj (geom.sidePower + 1) ≤
        T.commonBound * Real.rpow Lj (geom.sidePower + 1) :=
      mul_le_mul_of_nonneg_right (T.geometry_bound i) (Real.rpow_nonneg (by linarith) _)
    exact (div_le_div_of_nonneg_left (Real.exp_pos Lj).le
      (mul_pos geom.constant_positive (Real.rpow_pos_of_pos (by linarith) _)) hden).trans hleft
  have habs_cur_Lj : Real.exp ((Np : ℝ) * Lj) ≤ Real.exp ((muMin / 16) * Rej) :=
    habs_cur Lj Rej geom.sidePower (le_trans hT₀_cur hLj) geom.sidePower_upper hG_buf
  have habs_main_Lj : Real.exp ((E_L : ℝ) * Lj) ≤ Real.exp ((1 / 16) * Rej) :=
    habs_main Lj Rej geom.sidePower (le_trans hT₀_main hLj) geom.sidePower_upper hG_buf
  -- Pole control at `z`
  obtain ⟨delta, hdelta0, hdelta1, hdelta_inv, hpole_mer⟩ :=
    hP_pole T' hctrl_i hrooms_i t.sign z hz hR_pole Wv hscales
  have hdelta_inv' : delta⁻¹ ≤ Real.exp Ka * Real.exp (eps_pole * Rej) := by
    have hRej0' : 0 ≤ ((T'.geometry.determination t.sign t.band).scale t.band z).re := hRej0
    simpa [Rej, geom, max_eq_right hRej0'] using hdelta_inv
  -- Shifted weight `W`
  let W : ℝ := CW * Wv * Real.exp (theta * Rej)
  have htheta_Rej : 0 ≤ theta * Rej := mul_nonneg htheta0 hRej0
  have hexp_theta1 : 1 ≤ Real.exp (theta * Rej) := Real.one_le_exp htheta_Rej
  have hW1 : 1 ≤ W := by
    dsimp only [W]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCW1 hWv1) hexp_theta1
  have hWv_le_W : Wv ≤ W := by
    dsimp only [W]
    calc Wv = 1 * Wv * 1 := by ring
      _ ≤ CW * Wv * Real.exp (theta * Rej) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCW1 hWv_pos.le) hexp_theta1 zero_le_one
            (mul_nonneg (zero_le_one.trans hCW1) hWv_pos.le)
  have hcinv_Wv_le_W : c_inv * Wv ≤ W := by
    dsimp only [W]
    calc c_inv * Wv = (c_inv * Wv) * 1 := by ring
      _ ≤ (CW * Wv) * Real.exp (theta * Rej) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCW_cinv hWv_pos.le) hexp_theta1 zero_le_one
            (mul_nonneg (zero_le_one.trans hCW1) hWv_pos.le)
  -- Argument bounds at `x₀`
  have hSide_pres : P.sideWeight ≤ geom.sideWeight :=
    (sameStage_pres_sideWeight_le X array R' t ht hν).trans T'.side_weight_guard
  obtain ⟨hRe_late, hRe_cur⟩ :=
    sameStage_re_sum_lower P T' t.sign t.band z hz muMin Rneed hmu hRneed0 hmu_le
      hReGe hmassErr hSide_pres
  have harg_emin : ∀ s : Fin P.count, ¬ P.Early jn s → ‖P.argument s x₀‖ ≤ e_min := by
    intro s hs
    have hidx : jn ≤ flagFirstIndex (P.exponent s) := not_lt.mp hs
    have hsum : logTerm_emin ≤ ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension x₀ l).re := by
      have h1 := hRe_late s hidx
      simpa [hscaleEq] using hRneed_emin.trans h1
    exact sameStage_argument_small_of_real P s x₀ Kf e_min logTerm_emin hKf0 hlog_emin (hfacX₀ s) hsum
  have harg_cur : ∀ s : Fin P.count, P.Current jn s →
      ‖P.argument s x₀‖ ≤ ρ * (delta / W) ^ Np / 4 := by
    intro s hs
    have hsum := hRe_cur s hs
    have hsum' : (1 / 2) * P.exponent s t.band * Rej ≤
        ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension x₀ l).re := by
      simpa [hscaleEq] using hsum
    have harg_norm : ‖P.argument s x₀‖ ≤ Kf * Real.exp (-(1 / 2) * P.exponent s t.band * Rej) := by
      rw [FlagPresentation.argument, norm_mul, sameStage_shift_norm]
      have hexp : Real.exp (-∑ l : Fin m, if 0 ≤ l.val then
          P.exponent s l * (flagScales X.baseExtension x₀ l).re else 0) ≤
          Real.exp (-(1 / 2) * P.exponent s t.band * Rej) := by
        apply Real.exp_le_exp.mpr
        have hif : (∑ l : Fin m, if 0 ≤ l.val then
            P.exponent s l * (flagScales X.baseExtension x₀ l).re else 0) =
            ∑ l : Fin m, P.exponent s l * (flagScales X.baseExtension x₀ l).re :=
          Finset.sum_congr rfl fun l _ => by simp
        rw [hif]
        linarith
      calc Real.exp (-∑ l : Fin m, if 0 ≤ l.val then
            P.exponent s l * (flagScales X.baseExtension x₀ l).re else 0) *
          ‖P.factor s (complexOrdinaryPart x₀)‖
          ≤ Real.exp (-(1 / 2) * P.exponent s t.band * Rej) * Kf :=
            mul_le_mul hexp (hfacX₀ s) (norm_nonneg _) (Real.exp_pos _).le
        _ = Kf * Real.exp (-(1 / 2) * P.exponent s t.band * Rej) := mul_comm _ _
    have hW_div_delta : W / delta ≤
        (CW * Real.exp (1 + Ka)) * Real.exp Lj * Real.exp ((theta + eps_pole) * Rej) := by
      rw [div_eq_mul_inv]
      have hW_pos : 0 ≤ W := zero_le_one.trans hW1
      calc W * delta⁻¹
          ≤ W * (Real.exp Ka * Real.exp (eps_pole * Rej)) :=
            mul_le_mul_of_nonneg_left hdelta_inv' hW_pos
        _ = (CW * Real.exp (1 + Ka)) * Real.exp Lj * Real.exp ((theta + eps_pole) * Rej) := by
            dsimp only [W, Wv]
            rw [add_mul, Real.exp_add, Real.exp_add, Real.exp_add]
            ring
    have hWd_pos : 0 < W / delta := div_pos (zero_lt_one.trans_le hW1) hdelta0
    have hWd_pow : (W / delta) ^ Np ≤
        (CW * Real.exp (1 + Ka)) ^ Np * Real.exp ((Np : ℝ) * Lj) *
          Real.exp ((Np : ℝ) * (theta + eps_pole) * Rej) := by
      have hpow := pow_le_pow_left₀ hWd_pos.le hW_div_delta Np
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← mul_assoc (Np : ℝ)] at hpow
      exact hpow
    have hWd_pow' : (W / delta) ^ Np ≤
        (CW * Real.exp (1 + Ka)) ^ Np * Real.exp ((muMin / 16) * Rej) *
          Real.exp ((Np : ℝ) * (theta + eps_pole) * Rej) := by
      refine hWd_pow.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs_cur_Lj
          (pow_nonneg (mul_nonneg (zero_le_one.trans hCW1) (Real.exp_pos _).le) _))
        (Real.exp_pos _).le
    have htheta_es : (Np : ℝ) * theta ≤ (1 / 4) * P.exponent s t.band := by
      have h4 := sameStage_current_theta_le X array R' t ht hν s hs
      linarith
    have hmu_es : muMin ≤ P.exponent s t.band := by
      have h1 := hmu_le s
      have hf_eq : (⟨flagFirstIndex (P.exponent s),
          sameStage_flagFirstIndex_lt (P.exponent_positive s)⟩ : Fin m) = t.band :=
        Fin.ext hs
      rwa [show coord s = P.exponent s t.band by dsimp only [coord]; rw [hf_eq]] at h1
    have hexp_sum : -(1 / 2) * P.exponent s t.band * Rej + (muMin / 16) * Rej +
        (Np : ℝ) * (theta + eps_pole) * Rej ≤ -logTerm_cur := by
      have hrate : -(1 / 2) * P.exponent s t.band + muMin / 16 + (Np : ℝ) * (theta + eps_pole) ≤
          -(muMin / 8) := by
        linarith [htheta_es, hNp_eps, hmu_es]
      have hmul := mul_le_mul_of_nonneg_right hrate hRej0
      have hR := mul_le_mul_of_nonneg_left hRej (show 0 ≤ muMin / 8 by positivity)
      linarith [hRneed_cur]
    have hprod_le : ‖P.argument s x₀‖ * (W / delta) ^ Np ≤ ρ / 4 := by
      calc ‖P.argument s x₀‖ * (W / delta) ^ Np
          ≤ (Kf * Real.exp (-(1 / 2) * P.exponent s t.band * Rej)) *
              ((CW * Real.exp (1 + Ka)) ^ Np * Real.exp ((muMin / 16) * Rej) *
                Real.exp ((Np : ℝ) * (theta + eps_pole) * Rej)) :=
            mul_le_mul harg_norm hWd_pow' (pow_nonneg hWd_pos.le _)
              (mul_nonneg hKf0 (Real.exp_pos _).le)
        _ = C_cur * Real.exp (-(1 / 2) * P.exponent s t.band * Rej + (muMin / 16) * Rej +
              (Np : ℝ) * (theta + eps_pole) * Rej) := by
            rw [Real.exp_add (-(1 / 2) * P.exponent s t.band * Rej + (muMin / 16) * Rej),
              Real.exp_add (-(1 / 2) * P.exponent s t.band * Rej)]
            dsimp only [C_cur]
            ring
        _ ≤ C_cur * Real.exp (-logTerm_cur) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_sum) hC_cur0
        _ ≤ ρ / 4 := hlog_cur
    have hinv_pow : (W / delta) ^ Np * (delta / W) ^ Np = 1 := by
      have hW_ne : W ≠ 0 := (zero_lt_one.trans_le hW1).ne'
      rw [← mul_pow, div_mul_div_comm, mul_comm delta W,
        div_self (mul_ne_zero hW_ne hdelta0.ne'), one_pow]
    calc ‖P.argument s x₀‖
        = (‖P.argument s x₀‖ * (W / delta) ^ Np) * (delta / W) ^ Np := by
          rw [mul_assoc, hinv_pow, mul_one]
      _ ≤ (ρ / 4) * (delta / W) ^ Np :=
          mul_le_mul_of_nonneg_right hprod_le (pow_nonneg (div_nonneg hdelta0.le (zero_le_one.trans hW1)) _)
      _ = ρ * (delta / W) ^ Np / 4 := by ring
  have hshift_W : ∀ s : Fin P.count, ‖P.shifted (jn + 1) s x₀‖ ≤ W := by
    intro s
    have hsh := sameStage_shifted_le P T' t.sign t.band z hz SW Kf hSWpos T'.side_weight_guard
      hKf0 (fun r hr => le_trans hRneed0 (hReGe r hr)) hscaleEq hfacX₀ s
    refine hsh.trans ?_
    dsimp only [W, theta, mass]
    calc Kf * Real.exp ((mass / SW) * Rej)
        ≤ (CW * 1) * Real.exp ((mass / SW) * Rej) :=
          mul_le_mul_of_nonneg_right (by linarith [hCW_Kf]) (Real.exp_pos _).le
      _ ≤ (CW * Wv) * Real.exp ((mass / SW) * Rej) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWv1 (zero_le_one.trans hCW1))
            (Real.exp_pos _).le
  -- Radii `r_w` and `r_same`, and extract domain at `x₀` in bin `q`
  let r_w : ℝ := ρ_w / Wv ^ (m + 1)
  have hr_w_pos : 0 < r_w := div_pos hρ_w_pos (pow_pos hWv_pos _)
  have hr_w1 : r_w ≤ 1 :=
    (div_le_self hρ_w_pos.le (one_le_pow₀ hWv1)).trans hρ_w1
  have hr_w_C₁ : r_w ≤ C₁ / Wv ^ (m + 1) :=
    div_le_div_of_nonneg_right hρ_w_C₁ (pow_pos hWv_pos _).le
  obtain ⟨g_log, hg_ana, hg_mod, hg_osc, hg_bin, hg_sc⟩ :=
    hbl Wv hWv1 x₀ hordBall hscales r_w hr_w_pos hr_w_C₁
  have hbm_q : binModulus X.baseExtension X.binNode x₀ ∈ binRange q :=
    hg_bin q hq_mod x₀ (Metric.mem_ball_self hr_w_pos)
  have hx₀_ext : x₀ ∈ (X.pres ν hν (bandStage X.binNode jn) q).extractDomain jn := by
    apply X.rawPres_extractDomain_sub ν hν (bandStage X.binNode jn) q jn
    refine hext_small q jn x₀ hl hbox hbm_q ?_ (fun s hs => (harg_emin s hs).trans he_min_ext)
    intro hle_bin
    obtain ⟨hreg, hsec, _, _, delta', hdelta'0, hsep', hdet'⟩ := hpole_mer hle_bin
    exact ⟨hreg, hsec, delta', hdelta'0, hsep',
      hdet'.trans (mul_le_mul_of_nonneg_right he_min_ext hdelta'0.le)⟩
  let r_same : ℝ := ρ_same * delta ^ Np / (C₀ * W) ^ (m + 1 + Np)
  have hC₀W1 : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀1 hW1
  have hC₀W_pos : 0 < C₀ * W := zero_lt_one.trans_le hC₀W1
  have hr_same_pos : 0 < r_same :=
    div_pos (mul_pos hρ_same_pos (pow_pos hdelta0 _)) (pow_pos hC₀W_pos _)
  have hr_same_w : r_same ≤ r_w := by
    dsimp only [r_same, r_w]
    have hnum : ρ_same * delta ^ Np ≤ ρ_w := by
      calc ρ_same * delta ^ Np ≤ ρ_same * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hdelta0.le hdelta1) hρ_same_pos.le
        _ = ρ_same := mul_one _
        _ ≤ ρ_w := hρ_same_w
    have hden : Wv ^ (m + 1) ≤ (C₀ * W) ^ (m + 1 + Np) := by
      have h1 : Wv ≤ C₀ * W := hWv_le_W.trans (le_mul_of_one_le_left (zero_le_one.trans hW1) hC₀1)
      have h2 : Wv ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) := pow_le_pow_left₀ hWv_pos.le h1 _
      exact h2.trans (pow_le_pow_right₀ hC₀W1 (Nat.le_add_right _ _))
    exact div_le_div₀ hρ_w_pos.le hnum (pow_pos hWv_pos _) hden
  have hr_same1 : r_same ≤ 1 := hr_same_w.trans hr_w1
  have hr_same_pole : r_same ≤ poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta := by
    dsimp only [r_same, poleCauchyRadius]
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hρ_same_ε₀ (pow_nonneg hdelta0.le _))
      (pow_pos hC₀W_pos _).le
  -- Apply `htrans` on `Metric.ball x₀ r_same`
  have hcut_terms : ∀ a ∈ terms, a < cut :=
    fun a ha => (X.plan array R').truncation_terms t ht a ha
  have hcover_terms : ∀ a, a < cut →
      (∃ β, P.Matches (jn + 1) hjn (Fin.snoc t.prefixValues a) β) → a ∈ terms :=
    fun a ha hβ => sameStage_term_of_match X array R' t ht ν hν hmem a ha hβ
  have hscales_W : ∀ l : Fin m, jn ≤ l.val → ‖flagScales X.baseExtension x₀ l‖ ≤ W :=
    fun l hl => (hscales l (Fin.le_def.mpr hl)).trans hWv_le_W
  have hpole_mer_W : jn ≤ X.binNode.val →
      (X.poleRatio ν hν).Regular (P.pointAt jn x₀) ∧
      poleRatioSector (X.poleInverseRadius ν hν) ((X.poleRatio ν hν).value (P.pointAt jn x₀)) ∧
      (X.poleLattices ν hν jn).Separated ((X.poleRatio ν hν).value (P.pointAt jn x₀)) delta ∧
      ‖(X.poleRatio ν hν).value (P.pointAt jn x₀)‖ ≤ W ∧
      ∃ delta' : ℝ, 0 < delta' ∧
        (X.poleLattices ν hν jn).Separated ((X.poleRatio ν hν).value (P.pointAt jn x₀)) delta' ∧
        X.detuning ν hν jn x₀ ≤ e₀ * delta' := by
    intro hle_bin
    obtain ⟨hreg, hsec, hsep, hval, delta', hdelta'0, hsep', hdet'⟩ := hpole_mer hle_bin
    exact ⟨hreg, hsec, hsep, hval.trans hcinv_Wv_le_W, delta', hdelta'0, hsep',
      hdet'.trans (mul_le_mul_of_nonneg_right he_min_e₀ hdelta'0.le)⟩
  have hball_trans : ∀ x ∈ Metric.ball x₀ r_same,
      x ∈ (X.pres ν hν (bandStage X.binNode jn) q).extractDomain jn ∧
      x ∈ (X.pres ν hν (bandStage X.binNode jn) q).extractDomain (jn + 1) ∧
      ‖X.sameStageRem array R' t ht hν q x‖ ≤
        Cst * M_reg * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
          ∑ pair ∈ dropped,
            ‖Complex.exp (-(P.nodeExponent jn hjn (pair.1 + pair.2) : ℂ) *
              flagScales X.baseExtension x t.band)‖ := by
    intro x hx
    have hx_pole : x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta) :=
      Metric.ball_subset_ball hr_same_pole hx
    have hx_w : x ∈ Metric.ball x₀ r_w := Metric.ball_subset_ball hr_same_w hx
    have hbm_x : binModulus X.baseExtension X.binNode x ∈ binRange q :=
      hg_bin q hq_mod x hx_w
    exact htrans q terms hcut_terms hcover_terms x₀ W delta hW1 hdelta0 hdelta1
      hx₀_ext hbox hscales_W hpole_mer_W
      (fun s hs => (harg_emin s hs).trans he_min_e₀) harg_cur hshift_W x hx_pole hbm_x
  -- Analyticity and smoothness on `Metric.ball x₀ r_same`
  have hana_rem : AnalyticOnNhd ℂ (X.sameStageRem array R' t ht hν q) (Metric.ball x₀ r_same) :=
    sameStageRem_analyticOnNhd X array R' t ht hν q (Metric.ball x₀ r_same)
      (fun x hx => ⟨(hball_trans x hx).1, (hball_trans x hx).2.1⟩)
  have hcd_rem : ContDiffOn ℝ (⊤ : ℕ∞) (X.sameStageRem array R' t ht hν q)
      (Metric.ball x₀ r_same) :=
    ContDiffOn.restrict_scalars ℝ (hana_rem.contDiffOn Metric.isOpen_ball.uniqueDiffOn)
  have hcd_w : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) (Metric.ball x₀ r_same) :=
    (X.laterWeight_contDiffOn q x₀ r_w g_log hg_ana hg_mod).mono
      (Metric.ball_subset_ball hr_same_w)
  refine ⟨⟨Metric.ball x₀ r_same, Metric.isOpen_ball, Metric.mem_ball_self hr_same_pos,
    hcd_w.mul hcd_rem⟩, ?_⟩
  -- Value bound `M_ball` on `Metric.ball x₀ r_same`
  let M_ball : ℝ :=
    C_drop * W ^ Nw * (delta⁻¹) ^ (Np + Np * Nw) * Real.exp (-cut * Rej)
  have hM_ball0 : 0 ≤ M_ball :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg hC_drop0 (pow_nonneg (zero_le_one.trans hW1) _))
        (pow_nonneg (inv_nonneg.mpr hdelta0.le) _))
      (Real.exp_pos _).le
  have hrem_bound : ∀ x ∈ Metric.ball x₀ r_same,
      ‖X.sameStageRem array R' t ht hν q x‖ ≤ M_ball := by
    intro x hx
    have hx_w : x ∈ Metric.ball x₀ r_w := Metric.ball_subset_ball hr_same_w hx
    have hsc_diff : ‖flagScales X.baseExtension x t.band - flagScales X.baseExtension x₀ t.band‖ ≤ 1 :=
      hg_sc x hx_w t.band le_rfl
    have hRe_x : Rej - 1 ≤ (flagScales X.baseExtension x t.band).re := by
      have hre := (Complex.abs_re_le_norm
        (flagScales X.baseExtension x t.band - flagScales X.baseExtension x₀ t.band)).trans hsc_diff
      rw [Complex.sub_re, hscaleEq t.band] at hre
      have := (abs_le.mp hre).1
      linarith
    have hRe_x0 : 0 ≤ (flagScales X.baseExtension x t.band).re := by linarith [hRej1]
    have hdrop_sum : ∑ pair ∈ dropped,
        ‖Complex.exp (-(P.nodeExponent jn hjn (pair.1 + pair.2) : ℂ) *
          flagScales X.baseExtension x t.band)‖ ≤
        (dropped.card : ℝ) * Real.exp cut * Real.exp (-cut * Rej) := by
      have hpt : ∀ pair ∈ dropped,
          ‖Complex.exp (-(P.nodeExponent jn hjn (pair.1 + pair.2) : ℂ) *
            flagScales X.baseExtension x t.band)‖ ≤
          Real.exp cut * Real.exp (-cut * Rej) := by
        intro pair hpair
        rw [sameStage_exp_neg_mul_norm, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hnode := hdrop pair hpair
        have h1 : cut * (Rej - 1) ≤ cut * (flagScales X.baseExtension x t.band).re :=
          mul_le_mul_of_nonneg_left hRe_x hcut0
        have h2 : cut * (flagScales X.baseExtension x t.band).re ≤
            P.nodeExponent jn hjn (pair.1 + pair.2) *
              (flagScales X.baseExtension x t.band).re :=
          mul_le_mul_of_nonneg_right hnode hRe_x0
        linarith
      calc ∑ pair ∈ dropped,
            ‖Complex.exp (-(P.nodeExponent jn hjn (pair.1 + pair.2) : ℂ) *
              flagScales X.baseExtension x t.band)‖
          ≤ ∑ _ ∈ dropped, (Real.exp cut * Real.exp (-cut * Rej)) := Finset.sum_le_sum hpt
        _ = (dropped.card : ℝ) * Real.exp cut * Real.exp (-cut * Rej) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hW_rho : (W / (ρ * delta ^ Np)) ^ Nw =
        (1 / ρ ^ Nw) * W ^ Nw * (delta⁻¹) ^ (Np * Nw) := by
      have hd_eq : W / (ρ * delta ^ Np) = (1 / ρ) * W * (delta⁻¹) ^ Np := by
        rw [inv_pow]
        field_simp [hρpos.ne', hdelta0.ne']
      rw [hd_eq, mul_pow, mul_pow, one_div_pow, ← pow_mul]
    have hpre_nn : 0 ≤ Cst * M_reg * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw :=
      mul_nonneg
        (mul_nonneg (mul_nonneg hCst0 hMreg0) (pow_nonneg (inv_nonneg.mpr hdelta0.le) _))
        (pow_nonneg (div_nonneg (zero_le_one.trans hW1) (mul_nonneg hρpos.le (pow_nonneg hdelta0.le _))) _)
    calc ‖X.sameStageRem array R' t ht hν q x‖
        ≤ Cst * M_reg * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
            ∑ pair ∈ dropped,
              ‖Complex.exp (-(P.nodeExponent jn hjn (pair.1 + pair.2) : ℂ) *
                flagScales X.baseExtension x t.band)‖ := (hball_trans x hx).2.2
      _ ≤ Cst * M_reg * delta⁻¹ ^ Np * (W / (ρ * delta ^ Np)) ^ Nw *
            ((dropped.card : ℝ) * Real.exp cut * Real.exp (-cut * Rej)) :=
          mul_le_mul_of_nonneg_left hdrop_sum hpre_nn
      _ = M_ball := by
          dsimp only [M_ball, C_drop]
          rw [hW_rho, pow_add]
          ring
  -- Cauchy jet bound for `sameStageRem` and weight jet bound for `weight q`
  have hw_len : word'.length ≤ Dmax := Finset.le_sup (f := List.length) hword
  have hcau_rem : ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ word'.length →
      ‖complexIndependentJet v (X.sameStageRem array R' t ht hν q) x₀‖ ≤
        M_ball * ((Dmax : ℝ) + 1) ^ Dmax / r_same ^ Dmax := by
    intro v hv
    have hvD : v.length ≤ Dmax := hv.trans hw_len
    have hδ : 0 < r_same / ((Dmax : ℝ) + 1) := div_pos hr_same_pos (by positivity)
    have hlt : (v.length : ℝ) * (r_same / ((Dmax : ℝ) + 1)) < r_same := by
      have hvD' : (v.length : ℝ) ≤ Dmax := by exact_mod_cast hvD
      have hD1 : (0 : ℝ) < (Dmax : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hD1]
      nlinarith
    have hy : x₀ ∈ Metric.ball x₀ (r_same - (v.length : ℝ) * (r_same / ((Dmax : ℝ) + 1))) := by
      rw [Metric.mem_ball, dist_self]
      linarith
    have h1 := ExactZeroCharts.complexIndependentJet_bound_of_ball
      hana_rem hrem_bound v hδ hy
    exact h1.trans (MixedWeightedChart.laterCauchy_pow_le hM_ball0 hr_same_pos hr_same1 hvD)
  have hjet_w : ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ word'.length →
      ‖complexIndependentJet v (fun x => (X.weight q x : ℂ)) x₀‖ ≤ Cw / r_w ^ Dmax := by
    intro v hv
    have hvD : v.length ≤ Dmax := hv.trans hw_len
    have h1 := hCwU q x₀ r_w g_log hr_w_pos hr_w1 hg_ana hg_mod hg_osc v hvD
    exact h1.trans (div_le_div_of_nonneg_left hCw0 (pow_pos hr_w_pos Dmax)
      (pow_le_pow_of_le_one hr_w_pos.le hr_w1 hvD))
  -- Product jet bound
  have hprod := hBf word' (fun x => (X.weight q x : ℂ)) (X.sameStageRem array R' t ht hν q)
    x₀ (Metric.ball x₀ r_same) (Cw / r_w ^ Dmax)
    (M_ball * ((Dmax : ℝ) + 1) ^ Dmax / r_same ^ Dmax)
    Metric.isOpen_ball (Metric.mem_ball_self hr_same_pos) hcd_w hcd_rem hjet_w hcau_rem
  have hBf_le : Bf word' ≤ Bmax := hBw_le word' hword
  have hprod' : ‖complexIndependentJet word'
      (fun x => (X.weight q x : ℂ) * X.sameStageRem array R' t ht hν q x) x₀‖ ≤
      Bmax * (Cw / r_w ^ Dmax) * (M_ball * ((Dmax : ℝ) + 1) ^ Dmax / r_same ^ Dmax) := by
    refine hprod.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBf_le (div_nonneg hCw0 (pow_pos hr_w_pos _).le))
      (div_nonneg (mul_nonneg hM_ball0 (pow_nonneg (by positivity) _)) (pow_pos hr_same_pos _).le)
  refine hprod'.trans ?_
  -- Expand `1 / r_w ^ Dmax` and `1 / r_same ^ Dmax`
  have hrw_inv : Cw / r_w ^ Dmax = (Cw / ρ_w ^ Dmax) * Wv ^ ((m + 1) * Dmax) := by
    dsimp only [r_w]
    rw [div_pow, div_div_eq_mul_div, ← pow_mul]
    ring
  have hrsame_inv : 1 / r_same ^ Dmax =
      (C₀ ^ ((m + 1 + Np) * Dmax) / ρ_same ^ Dmax) *
        W ^ ((m + 1 + Np) * Dmax) * (delta⁻¹) ^ (Np * Dmax) := by
    dsimp only [r_same]
    rw [div_pow, one_div_div, ← pow_mul, mul_pow C₀ W, mul_pow ρ_same (delta ^ Np),
      ← pow_mul, inv_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  have hW_pow_id : W ^ Nw * W ^ ((m + 1 + Np) * Dmax) =
      CW ^ E_W * Wv ^ E_W * Real.exp ((E_W : ℝ) * theta * Rej) := by
    rw [← pow_add, show Nw + (m + 1 + Np) * Dmax = E_W from rfl]
    dsimp only [W]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul (theta * Rej) E_W]
    congr 1
    congr 1
    ring
  have hWv_pow_id : Wv ^ ((m + 1) * Dmax) * Wv ^ E_W =
      Real.exp (E_L : ℝ) * Real.exp ((E_L : ℝ) * Lj) := by
    rw [← pow_add, show (m + 1) * Dmax + E_W = E_L from rfl]
    dsimp only [Wv]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hdelta_pow_id : (delta⁻¹) ^ (Np + Np * Nw) * (delta⁻¹) ^ (Np * Dmax) =
      (delta⁻¹) ^ E_delta := by
    rw [← pow_add]
  have hdelta_pow_le : (delta⁻¹) ^ E_delta ≤
      Real.exp ((E_delta : ℝ) * Ka) * Real.exp ((E_delta : ℝ) * eps_pole * Rej) := by
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hdelta0.le) hdelta_inv' E_delta
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hpow
    refine hpow.trans (le_of_eq ?_)
    congr 2
    ring
  have hRHS_eq : Bmax * (Cw / r_w ^ Dmax) * (M_ball * ((Dmax : ℝ) + 1) ^ Dmax / r_same ^ Dmax) =
      (C_const * CW ^ E_W * Real.exp (E_L : ℝ)) *
        (delta⁻¹) ^ E_delta *
        Real.exp ((E_L : ℝ) * Lj) *
        Real.exp ((E_W : ℝ) * theta * Rej) *
        Real.exp (-cut * Rej) := by
    rw [div_eq_mul_one_div (M_ball * _), hrw_inv, hrsame_inv]
    dsimp only [M_ball, C_const]
    have h1 : Bmax * (Cw / ρ_w ^ Dmax * Wv ^ ((m + 1) * Dmax)) *
        (C_drop * W ^ Nw *
          (delta⁻¹) ^ (Np + Np * Nw) * Real.exp (-cut * Rej) * ((Dmax : ℝ) + 1) ^ Dmax *
          (C₀ ^ ((m + 1 + Np) * Dmax) / ρ_same ^ Dmax * W ^ ((m + 1 + Np) * Dmax) *
            (delta⁻¹) ^ (Np * Dmax))) =
        (Bmax * (Cw / ρ_w ^ Dmax) * C_drop *
          ((Dmax : ℝ) + 1) ^ Dmax * (C₀ ^ ((m + 1 + Np) * Dmax) / ρ_same ^ Dmax)) *
          (W ^ Nw * W ^ ((m + 1 + Np) * Dmax)) *
          Wv ^ ((m + 1) * Dmax) *
          ((delta⁻¹) ^ (Np + Np * Nw) * (delta⁻¹) ^ (Np * Dmax)) *
          Real.exp (-cut * Rej) := by ring
    rw [h1, hW_pow_id, hdelta_pow_id]
    have h2 : (Bmax * (Cw / ρ_w ^ Dmax) * C_drop *
          ((Dmax : ℝ) + 1) ^ Dmax * (C₀ ^ ((m + 1 + Np) * Dmax) / ρ_same ^ Dmax)) *
          (CW ^ E_W * Wv ^ E_W * Real.exp ((E_W : ℝ) * theta * Rej)) *
          Wv ^ ((m + 1) * Dmax) *
          (delta⁻¹) ^ E_delta *
          Real.exp (-cut * Rej) =
        (Bmax * (Cw / ρ_w ^ Dmax) * C_drop *
          ((Dmax : ℝ) + 1) ^ Dmax * (C₀ ^ ((m + 1 + Np) * Dmax) / ρ_same ^ Dmax)) *
          CW ^ E_W *
          (Wv ^ ((m + 1) * Dmax) * Wv ^ E_W) *
          (delta⁻¹) ^ E_delta *
          Real.exp ((E_W : ℝ) * theta * Rej) *
          Real.exp (-cut * Rej) := by ring
    rw [h2, hWv_pow_id]
    ring
  rw [hRHS_eq]
  have hexp_EW : Real.exp ((E_W : ℝ) * theta * Rej) ≤ Real.exp ((1 / 16) * Rej) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hEW_theta hRej0)
  have hexp_Ed : Real.exp ((E_delta : ℝ) * eps_pole * Rej) ≤ Real.exp ((1 / 16) * Rej) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hEd_eps hRej0)
  have hexp_comb : Real.exp ((E_delta : ℝ) * eps_pole * Rej) *
      Real.exp ((E_L : ℝ) * Lj) *
      Real.exp ((E_W : ℝ) * theta * Rej) *
      Real.exp (-cut * Rej) ≤ Real.exp (-t.budget * Rej) := by
    have h1 : Real.exp ((E_delta : ℝ) * eps_pole * Rej) *
        Real.exp ((E_L : ℝ) * Lj) *
        Real.exp ((E_W : ℝ) * theta * Rej) ≤
        Real.exp ((1 / 16) * Rej) * Real.exp ((1 / 16) * Rej) * Real.exp ((1 / 16) * Rej) := by
      refine mul_le_mul (mul_le_mul hexp_Ed habs_main_Lj (Real.exp_pos _).le (Real.exp_pos _).le)
        hexp_EW (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-cut * Rej)).le
    refine h2.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hbud : t.budget ≤ max 0 t.budget := le_max_right _ _
    have hbud_Rej : t.budget * Rej ≤ max 0 t.budget * Rej :=
      mul_le_mul_of_nonneg_right hbud hRej0
    dsimp only [cut]
    linarith
  have hC_pre0 : 0 ≤ C_const * CW ^ E_W * Real.exp (E_L : ℝ) :=
    mul_nonneg (mul_nonneg hC_const0 (pow_nonneg (zero_le_one.trans hCW1) _)) (Real.exp_pos _).le
  calc (C_const * CW ^ E_W * Real.exp (E_L : ℝ)) *
        (delta⁻¹) ^ E_delta *
        Real.exp ((E_L : ℝ) * Lj) *
        Real.exp ((E_W : ℝ) * theta * Rej) *
        Real.exp (-cut * Rej)
      ≤ (C_const * CW ^ E_W * Real.exp (E_L : ℝ)) *
          (Real.exp ((E_delta : ℝ) * Ka) * Real.exp ((E_delta : ℝ) * eps_pole * Rej)) *
          Real.exp ((E_L : ℝ) * Lj) *
          Real.exp ((E_W : ℝ) * theta * Rej) *
          Real.exp (-cut * Rej) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdelta_pow_le hC_pre0)
              (Real.exp_pos _).le)
            (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = K_same * (Real.exp ((E_delta : ℝ) * eps_pole * Rej) *
          Real.exp ((E_L : ℝ) * Lj) *
          Real.exp ((E_W : ℝ) * theta * Rej) *
          Real.exp (-cut * Rej)) := by
        dsimp only [K_same]
        ring
    _ ≤ K_same * Real.exp (-t.budget * Rej) :=
        mul_le_mul_of_nonneg_left hexp_comb hK_same0

end Hilbert16.MixedLayers
