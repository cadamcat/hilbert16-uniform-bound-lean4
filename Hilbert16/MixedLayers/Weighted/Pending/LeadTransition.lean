import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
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
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.InnerBox
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.Pending.ExtractTransitionRooms
import Hilbert16.MixedLayers.Weighted.Pending.FarBins
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.TransitionSideWeight
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedDomainOpen
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The leading transition of a weighted charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The raw value of a label at or before the leading node is the central value. -/
private theorem leadRaw_central (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (sign : Bool) (α : PacketLabel m) (hα : α.1.val ≤ X.lead.val)
    (hpres : ¬ labelAbsent (X.jet array).tree sign α) :
    X.rawFun array sign α = X.centralValue := by
  classical
  unfold MixedWeightedChart.rawFun
  have hlast : α.1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_last] at hv
    have := X.lead.isLt
    omega
  by_cases h0 : α.1 = 0
  · rw [if_pos h0]
  · rw [if_neg h0, if_neg hpres, dif_neg hlast, if_pos hα]

/-- A child of a label at band `j` with a negative charge has raw value zero. -/
private theorem leadRaw_child_neg (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (sign : Bool) (j : Fin m) (pre : Space j.val) (c : ℝ) (hj : X.lead.val ≤ j.val)
    (hjm : j.val + 1 < m) (hν : ¬ 0 ≤ X.charge (Fin.snoc pre c)) (x : ComplexSpace (n + k)) :
    X.rawFun array sign (PacketLabel.child j pre c) x = 0 := by
  classical
  have hlab : (PacketLabel.child j pre c) = ⟨⟨j.val + 1, by omega⟩, Fin.snoc pre c⟩ := rfl
  unfold MixedWeightedChart.rawFun
  rw [hlab]
  have h0 : (⟨⟨j.val + 1, by omega⟩, Fin.snoc pre c⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hlast : (⟨⟨j.val + 1, by omega⟩, Fin.snoc pre c⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_last] at hv
    simp at hv
    omega
  have hle : ¬ ((⟨⟨j.val + 1, by omega⟩, Fin.snoc pre c⟩ : PacketLabel m).1.val ≤ X.lead.val) := by
    simp only
    omega
  rw [if_neg h0]
  by_cases habs : labelAbsent (X.jet array).tree sign ⟨⟨j.val + 1, by omega⟩, Fin.snoc pre c⟩
  · rw [if_pos habs]
  · rw [if_neg habs, dif_neg hlast, if_neg hle, dif_neg hν]

/-- The raw value of a present child of a label at band `j` with a nonnegative charge, below the bin limit:
the bin-weighted value at the stage of band `j + 1`. -/
private theorem leadRaw_child_bin (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (sign : Bool) (j : Fin m) (pre : Space j.val) (c : ℝ) (hj : X.lead.val ≤ j.val)
    (hb : j.val + 1 < X.binLimit) (hν : 0 ≤ X.charge (Fin.snoc pre c))
    (hpres : ¬ labelAbsent (X.jet array).tree sign (PacketLabel.child j pre c)) :
    X.rawFun array sign (PacketLabel.child j pre c) =
      X.weightedValue _ hν (bandStage X.binNode (j.val + 1)) (j.val + 1)
        (le_of_lt (lt_of_lt_of_le hb X.binLimit_le)) (Fin.snoc pre c) := by
  classical
  have hm : j.val + 1 < m := lt_of_lt_of_le hb X.binLimit_le
  have hlast' : (PacketLabel.child j pre c).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp [PacketLabel.child, Fin.val_last] at hv
    omega
  have h0 : (PacketLabel.child j pre c).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [PacketLabel.child] at hv
  have hle : ¬ ((PacketLabel.child j pre c).1.val ≤ X.lead.val) := by
    simp [PacketLabel.child]
    omega
  have hb' : (PacketLabel.child j pre c).1.val < X.binLimit := hb
  have hν' : 0 ≤ X.charge (PacketLabel.child j pre c).2 := hν
  unfold MixedWeightedChart.rawFun
  rw [if_neg h0, if_neg hpres, dif_neg hlast', if_neg hle, dif_pos hν', if_pos hb']
  rfl

/-- On a bin annulus the transition is the sum over the three bins meeting it of the bin weight times the
central value minus the bin-weighted children. -/
private theorem leadTransition_annulus (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (terms : Finset ℝ) (hj : t.band = X.lead)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hkids : ∀ c ∈ terms, ¬ labelAbsent (X.jet array).tree t.sign
      (PacketLabel.child t.band t.prefixValues c))
    (hb : t.band.val + 1 < X.binLimit) {x : ComplexSpace (n + k)} {p : ℤ}
    (hx : x ∈ X.binAnnulus p) :
    X.transitionFun array t terms x =
      ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), (X.weight q x : ℂ) *
        (X.centralValue x - ∑ c ∈ terms,
          if hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c) then
            Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
              (X.rawPres _ hν (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
                (lt_of_lt_of_le hb X.binLimit_le).le (Fin.snoc t.prefixValues c) x
          else 0) := by
  classical
  have hmod : binModulus X.extension X.binNode x ∈ binOpen p := hx.2
  have hpos : 0 < binModulus X.extension X.binNode x := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := by positivity
    exact lt_trans h1 hmod.1
  have hsum : ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), X.weight q x = 1 := by
    rw [← X.finsum_weight hpos]
    symm
    apply finsum_eq_sum_of_support_subset
    intro q hq
    rw [Function.mem_support] at hq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hcon
    apply hq
    unfold MixedWeightedChart.weight
    apply binWeight_eq_zero_of_far hmod
    omega
  have hsumC : ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), (X.weight q x : ℂ) = 1 := by
    exact_mod_cast hsum
  have hcenter : ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), (X.weight q x : ℂ) * X.centralValue x =
      X.centralValue x := by
    rw [← Finset.sum_mul, hsumC, one_mul]
  have hlead : t.band.val ≤ X.lead.val := by rw [hj]
  have hlead2 : X.lead.val ≤ t.band.val := by rw [hj]
  have hα : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤ X.lead.val := by
    simp only [Fin.coe_castSucc]
    exact hlead
  have hkid : ∀ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
      X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
      ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), (X.weight q x : ℂ) *
        (if hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c) then
            Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
              (X.rawPres _ hν (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
                (lt_of_lt_of_le hb X.binLimit_le).le (Fin.snoc t.prefixValues c) x
          else 0) := by
    intro c hc
    by_cases hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c)
    · simp only [hν, ↓reduceDIte]
      rw [leadRaw_child_bin X array t.sign t.band t.prefixValues c hlead2 hb hν (hkids c hc),
        X.weightedValue_eq_sum _ hν _ _ _ _ p hx, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    · simp only [hν, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      rw [leadRaw_child_neg X array t.sign t.band t.prefixValues c hlead2
        (lt_of_lt_of_le hb X.binLimit_le) hν x, mul_zero]
  unfold MixedWeightedChart.transitionFun
  rw [leadRaw_central X array t.sign _ hα hpres, Finset.sum_congr rfl hkid, Finset.sum_comm]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hcenter]

/-- The exponent encoding of coordinates is additive. -/
private theorem leadExp_add (q : ℕ) (x y : Space q) :
    exponentOfCoordinates q (x + y) = exponentOfCoordinates q x + exponentOfCoordinates q y := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h := ih (Fin.tail x) (Fin.tail y)
    show toLex (x 0 + y 0, exponentOfCoordinates q (Fin.tail x + Fin.tail y)) =
      toLex (x 0, exponentOfCoordinates q (Fin.tail x)) + toLex (y 0, exponentOfCoordinates q (Fin.tail y))
    rw [h]
    rfl

/-- The exponent encoding of the zero coordinates is zero. -/
private theorem leadExp_zero (q : ℕ) : exponentOfCoordinates q 0 = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    show toLex ((0 : ℝ), exponentOfCoordinates q 0) = 0
    rw [ih]
    rfl

/-- The exponent encoding of coordinates is injective. -/
private theorem leadExp_injective (q : ℕ) {x y : Space q}
    (h : exponentOfCoordinates q x = exponentOfCoordinates q y) : x = y := by
  induction q with
  | zero => funext i; exact Fin.elim0 i
  | succ q ih =>
    change toLex (x 0, exponentOfCoordinates q (Fin.tail x)) =
      toLex (y 0, exponentOfCoordinates q (Fin.tail y)) at h
    have h1 : x 0 = y 0 := congrArg (fun z => (ofLex z).1) h
    have h2 : exponentOfCoordinates q (Fin.tail x) = exponentOfCoordinates q (Fin.tail y) :=
      congrArg (fun z => (ofLex z).2) h
    funext i
    induction i using Fin.cases with
    | zero => exact h1
    | succ l => exact congrFun (ih h2) l

/-- The monoid of the presentation exponents has zero coordinates below the leading node. -/
private theorem leadMonoid_before (X : MixedWeightedChart word A) {e : Retest.FlagExponent m}
    (he : e ∈ X.monoid) :
    ∃ ν : Space m, e = exponentOfCoordinates m ν ∧ ∀ l : Fin m, l < X.lead → ν l = 0 := by
  unfold MixedWeightedChart.monoid at he
  induction he using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨ν, hνS, hν, t, rfl⟩ := hx
    exact ⟨(X.basePres ν hν).exponent t, rfl, fun l hl => X.exponent_before ν hν t l hl⟩
  | zero => exact ⟨0, (leadExp_zero m).symm, fun _ _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨ν₁, rfl, h₁⟩ := hx
    obtain ⟨ν₂, rfl, h₂⟩ := hy
    exact ⟨ν₁ + ν₂, (leadExp_add m ν₁ ν₂).symm, fun l hl => by simp [h₁ l hl, h₂ l hl]⟩

/-- A charge of the chart set is a child of the empty prefix at the leading node, in the tree of the jet. -/
private theorem leadChild_mem (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (sign : Bool) {ν : ℝ} (hνS : ν ∈ X.chargeSet) (hν : 0 < ν) :
    ν * X.leadCoeff ∈ (X.jet array).tree.children sign X.lead (0 : Space X.lead.val) := by
  obtain ⟨t, ht⟩ := X.charge_slot ν hνS hν
  have hmem : exponentOfCoordinates m ((X.basePres ν hν.le).exponent t) ∈ X.monoid := by
    unfold MixedWeightedChart.monoid
    apply AddSubmonoid.subset_closure
    exact ⟨ν, hνS, hν.le, t, rfl⟩
  refine ⟨(X.basePres ν hν.le).exponent t, Or.inr hmem, ?_, ht⟩
  funext l
  exact X.exponent_before ν hν.le t ⟨l.val, lt_trans l.isLt X.lead.isLt⟩ (Fin.lt_def.mpr l.isLt)

/-- A label at the leading node that is not absent has the zero prefix: a child of the last prefix entry
comes from an exponent whose coordinates vanish below the leading node. -/
private theorem leadPre_core (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (sign : Bool) (pre : Space X.lead.val)
    (hpres : ¬ labelAbsent (X.jet array).tree sign ⟨X.lead.castSucc, pre⟩) : pre = 0 := by
  subst harray
  rcases Nat.eq_zero_or_pos X.lead.val with h0 | hpos
  · funext l
    exact absurd l.isLt (by omega)
  · have hL : X.lead.val - 1 + 1 = X.lead.val := by omega
    have hjm : X.lead.val - 1 < m := lt_of_le_of_lt (Nat.sub_le _ _) X.lead.isLt
    have hchild : pre ⟨X.lead.val - 1, by omega⟩ ∈
        (X.jet X.array).tree.children sign ⟨X.lead.val - 1, hjm⟩
          (fun i : Fin (X.lead.val - 1) => pre ⟨i.val, by have := i.isLt; omega⟩) := by
      by_contra hnot
      exact hpres ⟨⟨X.lead.val - 1, hjm⟩, hL, hnot⟩
    obtain ⟨ν, hU, hpre, hlast⟩ := hchild
    have hzero : ∀ l : Fin m, l < X.lead → ν l = 0 := by
      rcases hU with hA | hS
      · intro l hl
        exact X.array_before sign ν (Function.mem_support.mp hA) l hl
      · obtain ⟨ν₀, he, h₀⟩ := leadMonoid_before X hS
        have hν : ν = ν₀ := leadExp_injective m he
        subst hν
        exact h₀
    funext l
    by_cases hl : l.val = X.lead.val - 1
    · have e1 : pre l = pre ⟨X.lead.val - 1, by omega⟩ := congrArg pre (Fin.ext hl)
      have h2 : ν ⟨X.lead.val - 1, hjm⟩ = 0 := hzero _ (Fin.lt_def.mpr (by simp; omega))
      rw [e1]
      first
        | exact hlast.symm.trans h2
        | exact hlast.trans h2
    · have hlt : l.val < X.lead.val - 1 := by
        have := l.isLt
        omega
      have hpl := congrFun hpre ⟨l.val, hlt⟩
      simp only [PacketLabel.takePrefix] at hpl
      have h2 : ν ⟨l.val, lt_trans l.isLt X.lead.isLt⟩ = 0 :=
        hzero _ (Fin.lt_def.mpr l.isLt)
      first
        | exact hpl.symm.trans h2
        | exact hpl.trans h2

/-- The leading-node version of `leadPre_core` for an arbitrary band with `j = X.lead`. -/
private theorem leadPre_eq_zero (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (sign : Bool) (j : Fin m) (hj : j = X.lead) (pre : Space j.val)
    (hpres : ¬ labelAbsent (X.jet array).tree sign ⟨j.castSucc, pre⟩) : pre = 0 := by
  subst hj
  exact leadPre_core X array harray sign pre hpres

/-- The zero charge is a child of the empty prefix at the leading node. -/
private theorem leadChild_zero (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (sign : Bool) : (0 : ℝ) ∈ (X.jet array).tree.children sign X.lead (0 : Space X.lead.val) := by
  refine ⟨0, Or.inr ?_, ?_, rfl⟩
  · unfold MixedWeightedChart.monoid
    rw [leadExp_zero]
    exact AddSubmonoid.zero_mem _
  · funext l
    rfl

/-- The charge of the child at the leading node is the child value over the leading coefficient. -/
private theorem leadCharge_child (X : MixedWeightedChart word A) (c : ℝ) :
    X.charge (Fin.snoc (0 : Space X.lead.val) c : Space (X.lead.val + 1)) = c / X.leadCoeff := by
  unfold MixedWeightedChart.charge weightedCharge
  simp [Fin.snoc]

/-- The sum of the children of the transition, bin-weighted at the child extraction, is the finite
sum of the charge parts of the expansion below the cutoff. -/
private theorem leadChildSum (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (j : Fin m) (hj : j = X.lead) (pre : Space j.val) (hpre : pre = 0)
    (hb : j.val + 1 < X.binLimit) (sign : Bool) (cut : ℝ) (terms : Finset ℝ)
    (hterms : ∀ c, c ∈ terms ↔ c ∈ (X.jet array).tree.children sign j pre ∧ c < cut)
    (q : ℤ) (y : ComplexSpace (n + k))
    (hmem : ∀ c ∈ terms, ∀ hν : 0 ≤ X.charge (Fin.snoc pre c : Space (j.val + 1)),
      y ∈ (X.pres _ hν false q).extractDomain (j.val + 1)) :
    ∑ c ∈ terms, (if hν : 0 ≤ X.charge (Fin.snoc pre c : Space (j.val + 1)) then
        Complex.exp (-(c : ℂ) * flagScales X.extension y j) *
          (X.rawPres _ hν (bandStage X.binNode (j.val + 1)) q).extract (j.val + 1)
            (lt_of_lt_of_le hb X.binLimit_le).le (Fin.snoc pre c : Space (j.val + 1)) y
        else 0) =
    ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < cut / X.leadCoeff},
      (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0) := by
  classical
  subst hj
  subst hpre
  subst harray
  have hA : 0 < X.leadCoeff := X.leadCoeff_pos
  have hbs : bandStage X.binNode (X.lead.val + 1) = false := by
    have := Fin.lt_def.mp X.lead_lt_binNode
    unfold bandStage
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  simp only [hbs]
  have hraw : ∀ (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j' : ℕ) (hj' : j' ≤ m) (α : Space j')
      (x : ComplexSpace (n + k)),
      (X.rawPres ν hν false p).extract j' hj' α x = (X.pres ν hν false p).extract j' hj' α x :=
    fun _ _ _ _ _ _ _ => rfl
  have hinj : ∀ x ∈ terms, ∀ y ∈ terms,
      X.charge (Fin.snoc (0 : Space X.lead.val) x : Space (X.lead.val + 1)) =
        X.charge (Fin.snoc (0 : Space X.lead.val) y : Space (X.lead.val + 1)) → x = y := by
    intro x _ y _ h
    rw [leadCharge_child, leadCharge_child] at h
    exact (div_left_inj' hA.ne').mp h
  have hsupp : Function.support (Set.indicator {ν : ℝ | ν ∈ X.chargeSet ∧ ν < cut / X.leadCoeff}
      (fun ν : ℝ => if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)) ⊆
      ↑(terms.image (fun c : ℝ => X.charge (Fin.snoc (0 : Space X.lead.val) c : Space (X.lead.val + 1)))) := by
    intro ν hν
    rw [Function.mem_support, Set.indicator_apply] at hν
    by_cases hS : ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < cut / X.leadCoeff}
    · rw [if_pos hS] at hν
      obtain ⟨hνS, hνN⟩ := hS
      have hν0 : 0 ≤ ν := by
        by_contra hneg
        apply hν
        rw [dif_neg hneg]
      rw [Finset.coe_image]
      refine ⟨ν * X.leadCoeff, ?_, ?_⟩
      · rw [Finset.mem_coe, hterms]
        refine ⟨?_, ?_⟩
        · rcases hν0.lt_or_eq with hpos | hzero
          · exact leadChild_mem X X.array sign hνS hpos
          · rw [← hzero, zero_mul]
            exact leadChild_zero X X.array sign
        · exact (lt_div_iff₀ hA).mp hνN
      · dsimp only
        rw [leadCharge_child]
        field_simp
    · rw [if_neg hS] at hν
      exact absurd rfl hν
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hν : 0 ≤ X.charge (Fin.snoc (0 : Space X.lead.val) c : Space (X.lead.val + 1))
  · rw [dif_pos hν, Set.indicator_apply]
    by_cases hS : X.charge (Fin.snoc (0 : Space X.lead.val) c : Space (X.lead.val + 1)) ∈
        {ν : ℝ | ν ∈ X.chargeSet ∧ ν < cut / X.leadCoeff}
    · rw [if_pos hS, dif_pos hν, hraw]
      exact X.lead_child c hν (lt_of_lt_of_le hb X.binLimit_le).le q y (hmem c hc hν)
    · rw [if_neg hS]
      have hcut : X.charge (Fin.snoc (0 : Space X.lead.val) c : Space (X.lead.val + 1)) <
          cut / X.leadCoeff := by
        rw [leadCharge_child]
        exact div_lt_div_of_pos_right ((hterms c).mp hc).2 hA
      have hnot : X.charge (Fin.snoc (0 : Space X.lead.val) c : Space (X.lead.val + 1)) ∉
          X.chargeSet := fun h => hS ⟨h, hcut⟩
      have hl := X.lead_child c hν (lt_of_lt_of_le hb X.binLimit_le).le q y (hmem c hc hν)
      have hv := X.value_zero _ hν false q hnot
      rw [hraw]
      refine (show _ = (X.pres _ hν false q).chargePart y from hl).trans ?_
      unfold FlagPresentation.chargePart
      rw [show (X.pres _ hν false q).value = 0 from hv]
      rfl
  · rw [dif_neg hν]
    simp [Set.indicator_apply, hν]

/-- On an annulus point, where the children's band-`(lead+1)` extractions lie in the three bins meeting the
annulus, the transition is the sum over those bins of the bin weight times the bracket: the central value
minus the finite charge sum below the cutoff. -/
private theorem leadTransition_bracket (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (t : TransitionRequest m) (terms : Finset ℝ) (cut : ℝ)
    (hj : t.band = X.lead)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hkids : ∀ c ∈ terms, ¬ labelAbsent (X.jet array).tree t.sign
      (PacketLabel.child t.band t.prefixValues c))
    (hterms : ∀ c, c ∈ terms ↔ c ∈ (X.jet array).tree.children t.sign t.band t.prefixValues ∧ c < cut)
    (hb : t.band.val + 1 < X.binLimit) {x : ComplexSpace (n + k)} {p : ℤ}
    (hx : x ∈ X.binAnnulus p)
    (hmem : ∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ), ∀ c ∈ terms,
      ∀ hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1)),
        x ∈ (X.pres _ hν false q).extractDomain (t.band.val + 1)) :
    X.transitionFun array t terms x =
      ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), (X.weight q x : ℂ) *
        (X.centralValue x - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < cut / X.leadCoeff},
          (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart x else 0)) := by
  classical
  have hpre0 : t.prefixValues = 0 :=
    leadPre_eq_zero X array harray t.sign t.band hj t.prefixValues hpres
  rw [leadTransition_annulus X array t terms hj hpres hkids hb hx]
  apply Finset.sum_congr rfl
  intro q hq
  rw [leadChildSum X array harray t.band hj t.prefixValues hpre0 hb t.sign cut terms hterms q x
    (hmem q hq)]

/-- The jets of a bin weight are bounded uniformly over the words of length at most `L`. -/
private theorem leadWeightJet_uniform (X : MixedWeightedChart word A) (L : ℕ) :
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
        ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ Cv / r ^ v.length := by
    intro v
    exact X.weight_jet_bound v
  choose C hC0 hCc using hC
  have hfin : (C '' {v : List (ComplexDerivativeSlot (n + k)) | v.length ≤ L}).Finite :=
    (List.finite_length_le _ L).image C
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro p x₀ r g hr hr1 hana hmod hmot v hv
  have hpow : 0 < r ^ v.length := pow_pos hr _
  refine (hCc v p x₀ r g hr hr1 hana hmod hmot).trans ?_
  apply div_le_div_of_nonneg_right _ hpow.le
  exact le_trans (hM ⟨v, hv, rfl⟩) (le_max_left _ _)

/-- The charge part of a presentation is holomorphic at each point of its band-zero extraction domain. -/
private theorem leadChargePart_analyticAt {E : FlagChartExtension D} (P : FlagPresentation E)
    (x : ComplexSpace (n + k)) (hx : x ∈ P.extractDomain 0) :
    AnalyticAt ℂ (fun y => P.chargePart y) x := by
  have hord : complexOrdinaryPart x ∈ P.ordinaryDomain := hx.1
  have hroom : P.pointAt 0 x ∈ P.room := hx.2
  have hsc : ∀ l : Fin m, AnalyticAt ℂ (fun y => flagScales E y l) x := fun l =>
    analyticOnNhd_flagScales E l x (P.ordinaryDomain_chart hord)
  have hsh : ∀ ν : Space m, AnalyticAt ℂ (fun y => flagShiftFrom E 0 ν y) x := by
    intro ν
    unfold flagShiftFrom
    apply AnalyticAt.cexp'
    apply AnalyticAt.neg
    apply Finset.analyticAt_fun_sum
    intro l _
    split_ifs
    · exact analyticAt_const.mul (hsc l)
    · exact analyticAt_const
  have harg : ∀ t : Fin P.count, AnalyticAt ℂ (fun y => P.argument t y) x := by
    intro t
    unfold FlagPresentation.argument
    apply AnalyticAt.mul
    · exact hsh (P.exponent t)
    · exact (analyticOnNhd_comp_complexOrdinaryPart (P.factor_analytic t)) x hord
  have hord' : AnalyticAt ℂ (fun y => complexOrdinaryPart y) x := by
    unfold complexOrdinaryPart
    apply analyticAt_pi_iff.mpr
    intro j
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ) (Fin.castAdd k j)).analyticAt x
  have hpt : (fun y => P.pointAt 0 y) =
      fun y => ((fun t => P.argument t y), complexOrdinaryPart y) := by
    funext y
    unfold FlagPresentation.pointAt
    simp [FlagPresentation.Early]
  have hptA : AnalyticAt ℂ (fun y => P.pointAt 0 y) x := by
    rw [hpt]
    exact AnalyticAt.prod (analyticAt_pi_iff.mpr fun t => harg t) hord'
  have hval : AnalyticAt ℂ P.value (P.pointAt 0 x) := P.analytic _ hroom
  unfold FlagPresentation.chargePart
  exact hval.comp hptA

/-- The bracket of the transition on a set inside an expansion domain (central value minus the charge expansion
below the cutoff) is holomorphic there: the charge sum is a finite sum over any finite set containing the charges
below the cutoff. -/
private theorem leadBracket_analytic (X : MixedWeightedChart word A) (N ε : ℝ) (q : ℤ)
    (B : Set (ComplexSpace (n + k))) (hB : B ⊆ X.expansionDomain N ε q)
    (T : Finset ℝ) (hT : ∀ ν ∈ X.chargeSet, ∀ hν : 0 ≤ ν, ν < N → ν ∈ T) :
    AnalyticOnNhd ℂ (fun y => X.centralValue y - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
      (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)) B := by
  classical
  intro x hx
  have hxD := X.expansionDomain_sub N ε q (hB hx)
  have hcen : AnalyticAt ℂ X.centralValue x := X.central_analytic x hxD.1
  have hfun : (fun y => X.centralValue y - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
      (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)) =
      fun y => X.centralValue y - ∑ ν ∈ T, Set.indicator {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N}
        (fun ν : ℝ => if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0) ν := by
    funext y
    congr 1
    rw [finsum_mem_def]
    apply finsum_eq_sum_of_support_subset
    intro ν hν
    rw [Function.mem_support, Set.indicator_apply] at hν
    by_cases hS : ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N}
    · rw [if_pos hS] at hν
      obtain ⟨hcS, hcN⟩ := hS
      have hν0 : 0 ≤ ν := by
        by_contra hneg
        apply hν
        rw [dif_neg hneg]
      exact Finset.mem_coe.mpr (hT ν hcS hν0 hcN)
    · rw [if_neg hS] at hν
      exact absurd rfl hν
  rw [hfun]
  apply AnalyticAt.sub hcen
  apply Finset.analyticAt_fun_sum
  intro ν _
  by_cases hS : ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N}
  · simp only [Set.indicator_apply, hS, ↓reduceIte]
    by_cases hν0 : 0 ≤ ν
    · simp only [dif_pos hν0]
      exact leadChargePart_analyticAt (X.pres ν hν0 false q) x
        (hxD.2.2 ν hν0 hS.1 hS.2)
    · simp only [dif_neg hν0]
      exact analyticAt_const
  · simp only [Set.indicator_apply, hS, ↓reduceIte]
    exact analyticAt_const

/-- The weighted value of a label is the sum over any finite set of bins containing every bin of nonzero weight. -/
private theorem leadWeightedValue_finset (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (s : Bool)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (Q : Finset ℤ) {x : ComplexSpace (n + k)}
    (hQ : ∀ q ∉ Q, X.weight q x = 0) :
    X.weightedValue ν hν s j hj α x =
      ∑ q ∈ Q, (X.weight q x : ℂ) * (X.rawPres ν hν s q).extract j hj α x := by
  unfold MixedWeightedChart.weightedValue
  apply finsum_eq_sum_of_support_subset
  intro q hq
  rw [Finset.mem_coe]
  by_contra hc
  apply hq
  simp only [hQ q hc, Complex.ofReal_zero, zero_mul]

/-- On a point of positive bin modulus, the transition is the sum over a finite set `Q` of bins, containing all
bins of nonzero weight at `x`, of the bin weight times the bracket. -/
private theorem leadTransition_annulus_finset (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (terms : Finset ℝ) (hj : t.band = X.lead)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hkids : ∀ c ∈ terms, ¬ labelAbsent (X.jet array).tree t.sign
      (PacketLabel.child t.band t.prefixValues c))
    (hb : t.band.val + 1 < X.binLimit) {x : ComplexSpace (n + k)} (Q : Finset ℤ)
    (hx : 0 < binModulus X.extension X.binNode x) (hQ : ∀ q ∉ Q, X.weight q x = 0) :
    X.transitionFun array t terms x =
      ∑ q ∈ Q, (X.weight q x : ℂ) *
        (X.centralValue x - ∑ c ∈ terms,
          (if hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) then
            Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
              (X.rawPres _ hν (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
                (lt_of_lt_of_le hb X.binLimit_le).le (Fin.snoc t.prefixValues c) x
          else 0)) := by
  classical
  have hsum : ∑ q ∈ Q, X.weight q x = 1 := by
    rw [← X.finsum_weight hx]
    symm
    apply finsum_eq_sum_of_support_subset
    intro q hq
    rw [Finset.mem_coe]
    by_contra hc
    exact hq (hQ q hc)
  have hsumC : ∑ q ∈ Q, (X.weight q x : ℂ) = 1 := by
    exact_mod_cast hsum
  have hcenter : ∑ q ∈ Q, (X.weight q x : ℂ) * X.centralValue x = X.centralValue x := by
    rw [← Finset.sum_mul, hsumC, one_mul]
  have hlead : t.band.val ≤ X.lead.val := by rw [hj]
  have hlead2 : X.lead.val ≤ t.band.val := by rw [hj]
  have hα : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤ X.lead.val := by
    simp only [Fin.coe_castSucc]
    exact hlead
  have hkid : ∀ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
      X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x =
      ∑ q ∈ Q, (X.weight q x : ℂ) *
        (if hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) then
            Complex.exp (-(c : ℂ) * flagScales X.extension x t.band) *
              (X.rawPres _ hν (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
                (lt_of_lt_of_le hb X.binLimit_le).le (Fin.snoc t.prefixValues c) x
          else 0) := by
    intro c hc
    by_cases hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
    · simp only [hν, ↓reduceDIte]
      rw [leadRaw_child_bin X array t.sign t.band t.prefixValues c hlead2 hb hν (hkids c hc),
        leadWeightedValue_finset X _ hν _ _ _ _ Q hQ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    · simp only [hν, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
      rw [leadRaw_child_neg X array t.sign t.band t.prefixValues c hlead2
        (lt_of_lt_of_le hb X.binLimit_le) hν x, mul_zero]
  unfold MixedWeightedChart.transitionFun
  rw [leadRaw_central X array t.sign _ hα hpres, Finset.sum_congr rfl hkid, Finset.sum_comm]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hcenter]

/-- The finite-bin bracket identity: on a point of positive bin modulus whose nonzero bins lie in `Q`, and whose
children are extracted on those bins, the transition is the sum over `Q` of the bin weight times the central value
minus the finite charge sum below the cutoff. -/
private theorem leadTransition_bracket_finset (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (t : TransitionRequest m) (terms : Finset ℝ) (cut : ℝ)
    (hj : t.band = X.lead)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hkids : ∀ c ∈ terms, ¬ labelAbsent (X.jet array).tree t.sign
      (PacketLabel.child t.band t.prefixValues c))
    (hterms : ∀ c, c ∈ terms ↔ c ∈ (X.jet array).tree.children t.sign t.band t.prefixValues ∧ c < cut)
    (hb : t.band.val + 1 < X.binLimit) {x : ComplexSpace (n + k)} (Q : Finset ℤ)
    (hx : 0 < binModulus X.extension X.binNode x) (hQ : ∀ q ∉ Q, X.weight q x = 0)
    (hmem : ∀ q ∈ Q, ∀ c ∈ terms,
      ∀ hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1)),
        x ∈ (X.pres _ hν false q).extractDomain (t.band.val + 1)) :
    X.transitionFun array t terms x =
      ∑ q ∈ Q, (X.weight q x : ℂ) * (X.centralValue x -
        ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < cut / X.leadCoeff},
          (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart x else 0)) := by
  classical
  have hpre0 : t.prefixValues = 0 :=
    leadPre_eq_zero X array harray t.sign t.band hj t.prefixValues hpres
  rw [leadTransition_annulus_finset X array t terms hj hpres hkids hb Q hx hQ]
  apply Finset.sum_congr rfl
  intro q hq
  rw [leadChildSum X array harray t.band hj t.prefixValues hpre0 hb t.sign cut terms hterms q x
    (hmem q hq)]

/-- A lifted function's domain is invariant under the transport of its representatives along an equality. -/
private theorem leadLifted_domain_eq {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.domain r = g₂.domain (h ▸ r) := by
  cases h
  rfl

/-- Each child of the plan has a representative where the transition
uses it on the admitted leading fringe.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
private theorem leadFringe_sub_child (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (i : ι) (z : ℂ) (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (cover : (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z)
    (a : ℝ) (ha : a ∈ ((X.plan array R').truncation t ht).terms) :
    z ∈ (E' i).domain t.sign (PacketLabel.child t.band t.prefixValues a) := by
  rw [(hE i).domain]
  exact cover.1 _ _ (Or.inr ⟨_, (X.plan array R').child_use t ht a ha, rfl, rfl, rfl,
    Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩)

/-- A child label of a leading transition is present in the jet tree. -/
private theorem leadChild_present (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions) (a : ℝ)
    (ha : a ∈ ((X.plan array R').truncation t ht).terms) :
    ¬ labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues a) := by
  rintro ⟨j, hj, hnot⟩
  have hjb : j = t.band := Fin.ext (by
    have hv : j.val + 1 = t.band.val + 1 := hj
    omega)
  subst hjb
  apply hnot
  have hc := ((X.plan array R').truncation t ht).exact_terms a |>.mp ha
  have hpre : (fun i : Fin t.band.val =>
      (PacketLabel.child t.band t.prefixValues a).2 ⟨i.val, by omega⟩) = t.prefixValues := by
    funext i
    simp [PacketLabel.child, Fin.snoc, Fin.castLT]
  have hval : (PacketLabel.child t.band t.prefixValues a).2 ⟨t.band.val, by omega⟩ = a := by
    simp [PacketLabel.child, Fin.snoc]
  rw [hpre, hval]
  exact hc.1

/-- The domain of the raw representative of a child label is the weighted domain of its charge. -/
private theorem leadChild_domain_eq (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : t.band = X.lead) (hb : t.band.val + 1 < X.binLimit)
    (pre : Space t.band.val) (c : ℝ) (hν : 0 ≤ X.charge (Fin.snoc pre c : Space (t.band.val + 1)))
    (hkid : ¬ labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band pre c))
    (r : (((X.jet array).toCore X.nodes_pos).raw t.sign (PacketLabel.child t.band pre c)).Representative) :
    (((X.jet array).toCore X.nodes_pos).raw t.sign (PacketLabel.child t.band pre c)).domain r =
      X.weightedDomain _ hν (bandStage X.binNode (t.band.val + 1)) (t.band.val + 1) := by
  have hkid' : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) t.sign
      (PacketLabel.child t.band pre c) := hkid
  have hlt : (PacketLabel.child t.band pre c).1.val < X.binLimit := by
    simpa [PacketLabel.child] using hb
  have hlab0 : (PacketLabel.child t.band pre c).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [PacketLabel.child] at hv
  have hlast : (PacketLabel.child t.band pre c).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_last] at hv
    have := X.binLimit_le
    omega
  have hraw : (((X.jet array).toCore X.nodes_pos).raw t.sign (PacketLabel.child t.band pre c)) =
      X.prefixRaw t.sign (PacketLabel.child t.band pre c) := by
    change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw t.sign
      (PacketLabel.child t.band pre c) = _
    simp only [mixedRaw, if_neg hlab0, if_neg hkid', dif_neg hlast]
  have hle : ¬ ((PacketLabel.child t.band pre c).1.val ≤ X.lead.val) := by
    simp [PacketLabel.child, hj]
  have hpreEq : X.prefixRaw t.sign (PacketLabel.child t.band pre c) =
      smoothLifted (FlagLift F) (n + k)
        (X.weightedDomain _ hν (bandStage X.binNode (t.band.val + 1)) (t.band.val + 1))
        (X.weightedValue _ hν (bandStage X.binNode (t.band.val + 1)) (t.band.val + 1)
          (Nat.lt_succ_iff.mp (PacketLabel.child t.band pre c).1.isLt) (Fin.snoc pre c))
        (X.isOpen_weightedDomain _ hν _ _) (X.contDiffOn_weightedValue _ hν _ _ _ _) := by
    have hν' : 0 ≤ X.charge (PacketLabel.child t.band pre c).2 := hν
    unfold MixedWeightedChart.prefixRaw
    rw [if_neg hle, dif_pos hν', if_pos hlt]
    rfl
  exact (leadLifted_domain_eq hraw r).trans ((leadLifted_domain_eq hpreEq _).trans rfl)

/-- The presentation extraction domain of a restricted presentation lies in that of the unrestricted one. -/
private theorem leadRawPres_sub (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (p : ℤ) (j : ℕ) :
    (X.rawPres ν hν s p).extractDomain j ⊆ (X.pres ν hν s p).extractDomain j := by
  intro x hx
  exact ⟨hx.1.1, hx.2.1⟩

/-- A bin modulus lying in a dyadic bin `p` and in the closed range of `q` forces `q` to be one of `p-1, p, p+1`. -/
private theorem leadBin_window (p q : ℤ) (t : ℝ) (ht : t ∈ binOpen p)
    (hq : t ∈ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))) : p - 1 ≤ q ∧ q ≤ p + 1 := by
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨h3, h4⟩ := hq
  constructor
  · by_contra hc
    have hc' : q + 1 ≤ p - 1 := by omega
    have : (2:ℝ)^(q+1) ≤ (2:ℝ)^(p-1) := zpow_le_zpow_right₀ (by norm_num) hc'
    linarith
  · by_contra hc
    have hc' : p + 1 ≤ q - 1 := by omega
    have : (2:ℝ)^(p+1) ≤ (2:ℝ)^(q-1) := zpow_le_zpow_right₀ (by norm_num) hc'
    linarith

/-- At the test input of a child of the leading fringe, the child's band-`(lead+1)` extraction domain holds on the
three bins whose dyadic range contains the bin modulus of the input. -/
private theorem leadChild_raw_mem (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hj : t.band = X.lead) (hb : t.band.val + 1 < X.binLimit)
    (i : ι) (z : ℂ) (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (paid : ∀ a ∈ ((X.plan array R').truncation t ht).terms,
      z ∈ (E' i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (a : ℝ) (ha : a ∈ ((X.plan array R').truncation t ht).terms)
    (hν : 0 ≤ X.charge (Fin.snoc t.prefixValues a : Space (t.band.val + 1))) (q : ℤ)
    (hq : binModulus X.extension X.binNode ((T.test i).input z) ∈ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))) :
    (T.test i).input z ∈ (X.rawPres _ hν false q).extractDomain (t.band.val + 1) := by
  have hdom := paid a ha
  have hkid := leadChild_present X array R' t ht a ha
  obtain ⟨W, r, _, hzW, _, hloc⟩ :=
    ((E' i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).locally_represented z hdom
  have hmemD := (hloc z ⟨hzW, hdom⟩).1
  rw [leadChild_domain_eq X array t hj hb t.prefixValues a hν hkid r] at hmemD
  have hst : bandStage X.binNode (t.band.val + 1) = false := by
    have := Fin.lt_def.mp X.lead_lt_binNode
    unfold bandStage
    simp only [decide_eq_false_iff_not, not_lt]
    rw [hj]
    omega
  rw [hst] at hmemD
  simp only [MixedWeightedChart.weightedDomain, Set.mem_iUnion, Set.mem_inter_iff] at hmemD
  obtain ⟨p, ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩⟩ := hmemD
  obtain ⟨hlo, hhi⟩ := leadBin_window p q _ hA.2 hq
  rcases (show q = p - 1 ∨ q = p ∨ q = p + 1 by omega) with h | h | h
  · rw [h]
    exact hB
  · rw [h]
    exact hC
  · rw [h]
    exact hD

/-- The flag scales of a leading-fringe test input: the later ones are at most `exp (L + 1)` with `L` the
reference logarithm of the band, and the real part of the band's own scale dominates `exp L` up to a polynomial. Source:
`08-mixed.tex:1138–1225`; `02-flags.tex:581–634`. -/
private theorem leadFringe_scale_bounds (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room sign j).domain)
    (hfringe : z ∈ ((T.test i).geometry.room sign j).fringe)
    (hside : 2 + X.extraWeight ≤ (X.plan array R').working.minimumSideWeight)
    (hbg : ∀ l : Fin m, ((T.test i).geometry.determination sign j).background z l =
      X.baseExtension.background ((T.test i).ordinary.value z) l)
    (herr : (T.test i).geometry.error.value z.re ≤ 1)
    (hgap : ∀ l : Fin m, j < l →
      0 ≤ (T.test i).path.referenceLog j z.re - (T.test i).path.referenceLog l z.re) :
    ∃ W s : ℝ,
      1 ≤ W ∧ 0 ≤ s ∧
      W = Real.exp ((T.test i).path.referenceLog j z.re + 1) ∧
      s = (((T.test i).geometry.determination sign j).scale j z).re ∧
      (∀ l, j ≤ l → ‖flagScales X.baseExtension ((T.test i).input z) l‖ ≤ W) ∧
      (∀ l, j ≤ l → |(flagScales X.baseExtension ((T.test i).input z) l).re| ≤ s) ∧
      Real.exp ((T.test i).path.referenceLog j z.re) /
        (T.commonBound * Real.rpow ((T.test i).path.referenceLog j z.re)
          ((T.test i).geometry.sidePower + 1)) ≤ s := by
  let Ti := T.test i
  let L := Ti.path.referenceLog j z.re
  let x₀ := Ti.input z
  let W := Real.exp (L + 1)
  let s := ((Ti.geometry.determination sign j).scale j z).re
  have hroom : z ∈ (Ti.geometry.room sign j).domain := hz
  have hL : 1 < L := Ti.geometry.reference_positive sign j j z.re hz.1
  have hW : 1 ≤ W := by
    dsimp [W]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have hscales : ∀ l : Fin m,
      flagScales X.baseExtension x₀ l = (Ti.geometry.determination sign j).scale l z := by
    intro l
    exact flagScales_input_eq_scale X.baseExtension Ti hz hbg l
  have herr' : Ti.geometry.error.value z.re ≤ 1 := by simpa [Ti] using herr
  have hnorm : ∀ l : Fin m, j ≤ l →
      ‖flagScales X.baseExtension x₀ l‖ ≤ W := by
    intro l hjl
    have hangular := Ti.geometry.angular_real sign j l z hjl hz
    have hlogOrder : Ti.path.referenceLog l z.re ≤ L := by
      by_cases hlt : j < l
      · exact sub_nonneg.mp (hgap l hlt)
      · have hle : l ≤ j := le_of_not_gt hlt
        have heq : l = j := Fin.le_antisymm hle hjl
        subst l
        rfl
    rw [hscales l, BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hup := (abs_le.mp hangular).2
    dsimp [L] at hlogOrder ⊢
    linarith [herr']
  have hretained_pos : ∀ l : Fin m, j ≤ l → 0 <
      ((Ti.geometry.determination sign j).scale l z).re := by
    intro l hjl
    refine lt_of_lt_of_le ?_ (Ti.geometry.retained_buffer sign j l z hjl hz)
    exact div_pos (Real.exp_pos _)
      (pow_pos (by linarith [Ti.geometry.reference_positive sign j l z.re hz.1]) _)
  have hs : 0 < s := by
    dsimp [s]
    exact hretained_pos j le_rfl
  have hreal : ∀ l : Fin m, j ≤ l →
      |(flagScales X.baseExtension x₀ l).re| ≤ s := by
    intro l hjl
    rw [hscales l]
    by_cases heq : l = j
    · subst l
      change |s| ≤ s
      exact le_of_eq (abs_of_pos hs)
    · have hlt : j < l := lt_of_le_of_ne hjl (Ne.symm heq)
      let later : Finset (Fin m) := Finset.univ.filter (j < ·)
      have hmem : l ∈ later := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hsum : 0 ≤ ∑ q ∈ later, ((Ti.geometry.determination sign j).scale q z).re :=
        Finset.sum_nonneg fun q hq =>
          (hretained_pos q (Finset.mem_filter.mp hq).2.le).le
      have hsingle : ((Ti.geometry.determination sign j).scale l z).re ≤
          ∑ q ∈ later, ((Ti.geometry.determination sign j).scale q z).re :=
        Finset.single_le_sum (fun q hq => (hretained_pos q
          (Finset.mem_filter.mp hq).2.le).le) hmem
      have hside' := Ti.geometry.side_buffer sign j z hfringe
      have hweight : 2 ≤ Ti.geometry.sideWeight :=
        le_trans (le_add_of_nonneg_right X.extraWeight_nonneg)
          (le_trans hside Ti.side_weight_guard)
      have hle : ((Ti.geometry.determination sign j).scale l z).re ≤ s := by
        have hmul := mul_le_mul_of_nonneg_left hsingle (by linarith : 0 ≤ Ti.geometry.sideWeight)
        have hscalePos : 0 < Ti.path.scale j z.re := by
          simpa [FreePath.scale] using Real.exp_pos (Ti.path.referenceLog j z.re)
        have hdenPos : 0 < Ti.geometry.constant * Real.rpow
            (Ti.path.referenceLog j z.re) (Ti.geometry.sidePower + 1) :=
          mul_pos Ti.geometry.constant_positive
            (Real.rpow_pos_of_pos (by linarith [hL]) _)
        have hmargin : 0 ≤ Ti.path.scale j z.re /
            (Ti.geometry.constant * Real.rpow (Ti.path.referenceLog j z.re)
              (Ti.geometry.sidePower + 1)) :=
          div_nonneg hscalePos.le hdenPos.le
        have hsumBound : Ti.geometry.sideWeight *
            (∑ q ∈ later, ((Ti.geometry.determination sign j).scale q z).re) ≤ s := by
          have hsideBound : Ti.geometry.sideWeight *
              (∑ q ∈ later, ((Ti.geometry.determination sign j).scale q z).re) +
                (Ti.path.scale j z.re /
                  (Ti.geometry.constant * Real.rpow (Ti.path.referenceLog j z.re)
                    (Ti.geometry.sidePower + 1))) ≤ s := by
            simpa [s, later] using hside'
          exact (le_add_of_nonneg_right hmargin).trans hsideBound
        have htermpos := hretained_pos l (le_of_lt hlt)
        have htermBound := hmul.trans hsumBound
        nlinarith
      rw [abs_of_nonneg (le_of_lt (hretained_pos l hjl))]
      exact hle
  have hbuffer : Real.exp L /
      (T.commonBound * Real.rpow L (Ti.geometry.sidePower + 1)) ≤ s := by
    have hside' := Ti.geometry.side_buffer sign j z hfringe
    have hsumNonneg : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·),
        ((Ti.geometry.determination sign j).scale l z).re := by
      apply Finset.sum_nonneg
      intro l hl
      exact (hretained_pos l (Finset.mem_filter.mp hl).2.le).le
    have hmargin : Ti.path.scale j z.re /
        (Ti.geometry.constant * Real.rpow L (Ti.geometry.sidePower + 1)) ≤ s := by
      dsimp [s] at hside' ⊢
      have hprod : 0 ≤ Ti.geometry.sideWeight *
          (∑ l ∈ Finset.univ.filter (j < ·),
            ((Ti.geometry.determination sign j).scale l z).re) :=
        mul_nonneg Ti.geometry.sideWeight_positive.le hsumNonneg
      linarith
    have hconstant : Ti.geometry.constant ≤ T.commonBound := T.geometry_bound i
    have hdenpos : 0 < Ti.geometry.constant * Real.rpow L
        (Ti.geometry.sidePower + 1) := by
      exact mul_pos Ti.geometry.constant_positive
        (Real.rpow_pos_of_pos (by linarith) _)
    have hdenle : Ti.geometry.constant * Real.rpow L (Ti.geometry.sidePower + 1) ≤
        T.commonBound * Real.rpow L (Ti.geometry.sidePower + 1) :=
      mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg (by linarith) _)
    have hquot := div_le_div_of_nonneg_left (Real.exp_nonneg L) hdenpos hdenle
    have hscale : Ti.path.scale j z.re = Real.exp L := by rfl
    rw [hscale] at hmargin
    dsimp [L] at hquot hmargin ⊢
    exact hquot.trans hmargin
  exact ⟨W, s, hW, hs.le, rfl, rfl, hnorm, hreal, hbuffer⟩

/-! Calculus of independent jets on open sets. -/
open scoped Topology

private theorem leadJet_eqOn {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U) {f g : ComplexSpace d → ℂ}
    (hfg : Set.EqOn f g U) : ∀ word : List (ComplexDerivativeSlot d),
    Set.EqOn (complexIndependentJet word f) (complexIndependentJet word g) U := by
  intro word
  induction word generalizing f g with
  | nil => exact hfg
  | cons slot rest ih =>
    obtain ⟨j, im⟩ := slot
    intro y hy
    have hev : complexIndependentJet rest f =ᶠ[𝓝 y] complexIndependentJet rest g :=
      (ih hfg).eventuallyEq_of_mem (hU.mem_nhds hy)
    show fderiv ℝ (complexIndependentJet rest f) y _ = fderiv ℝ (complexIndependentJet rest g) y _
    rw [hev.fderiv_eq]

private theorem leadJet_contDiffOn {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U) {f : ComplexSpace d → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : ∀ word : List (ComplexDerivativeSlot d),
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet word f) U := by
  intro word
  induction word generalizing f with
  | nil => exact hf
  | cons slot rest ih =>
    obtain ⟨j, im⟩ := slot
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet rest f) U := ih hf
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ (complexIndependentJet rest f) y) U :=
      h1.fderiv_of_isOpen hU (by simp)
    have h3 := h2.clm_apply (contDiffOn_const (c := Pi.single j (if im then Complex.I else 1)))
    exact h3

private theorem leadJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    obtain ⟨j, im⟩ := slot
    funext y
    show fderiv ℝ (complexIndependentJet rest (fun _ => (0 : ℂ))) y _ = 0
    rw [ih]
    simp

private theorem leadJet_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U) {f g : ComplexSpace d → ℂ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ word : List (ComplexDerivativeSlot d),
    Set.EqOn (complexIndependentJet word (fun y => f y + g y))
      (fun y => complexIndependentJet word f y + complexIndependentJet word g y) U := by
  intro word
  induction word generalizing f g with
  | nil => intro y _; rfl
  | cons slot rest ih =>
    obtain ⟨j, im⟩ := slot
    intro y hy
    have hev : complexIndependentJet rest (fun y => f y + g y) =ᶠ[𝓝 y]
        fun y' => complexIndependentJet rest f y' + complexIndependentJet rest g y' :=
      (ih hf hg).eventuallyEq_of_mem (hU.mem_nhds hy)
    have hdf : DifferentiableAt ℝ (complexIndependentJet rest f) y :=
      ((leadJet_contDiffOn hU hf rest) y hy).differentiableWithinAt (by simp) |>.differentiableAt
        (hU.mem_nhds hy)
    have hdg : DifferentiableAt ℝ (complexIndependentJet rest g) y :=
      ((leadJet_contDiffOn hU hg rest) y hy).differentiableWithinAt (by simp) |>.differentiableAt
        (hU.mem_nhds hy)
    show fderiv ℝ (complexIndependentJet rest (fun y => f y + g y)) y _ =
      fderiv ℝ (complexIndependentJet rest f) y _ + fderiv ℝ (complexIndependentJet rest g) y _
    rw [hev.fderiv_eq, fderiv_fun_add hdf hdg]
    rfl

private theorem leadJet_finset_sum {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U) {ι : Type} [DecidableEq ι]
    (S : Finset ι) (F : ι → ComplexSpace d → ℂ) (hF : ∀ p ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (F p) U)
    (word : List (ComplexDerivativeSlot d)) :
    Set.EqOn (complexIndependentJet word (fun y => ∑ p ∈ S, F p y))
      (fun y => ∑ p ∈ S, complexIndependentJet word (F p) y) U := by
  induction S using Finset.induction_on with
  | empty =>
    intro y _
    have hz : (fun y : ComplexSpace d => ∑ p ∈ (∅ : Finset ι), F p y) = fun _ => (0 : ℂ) := by
      funext y
      simp
    simp only [Finset.sum_empty]
    rw [leadJet_zero word]
  | insert a S ha ih =>
    intro y hy
    have hFa : ContDiffOn ℝ (⊤ : ℕ∞) (F a) U := hF a (Finset.mem_insert_self a S)
    have hS : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ p ∈ S, F p y) U :=
      ContDiffOn.sum (fun p hp => hF p (Finset.mem_insert_of_mem hp))
    have hEq : (fun y : ComplexSpace d => ∑ p ∈ insert a S, F p y) =
        fun y => F a y + ∑ p ∈ S, F p y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hEq]
    have h1 := leadJet_add hU hFa hS word hy
    rw [h1]
    have h2 := ih (fun p hp => hF p (Finset.mem_insert_of_mem hp)) hy
    have h2' : complexIndependentJet word (fun y => ∑ p ∈ S, F p y) y =
        ∑ p ∈ S, complexIndependentJet word (F p) y := h2
    show complexIndependentJet word (F a) y + complexIndependentJet word (fun y => ∑ p ∈ S, F p y) y =
      ∑ p ∈ insert a S, complexIndependentJet word (F p) y
    rw [h2', Finset.sum_insert ha]


private theorem leadBackground_lipschitz (X : MixedWeightedChart word A)
    (l : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ComplexSpace n,
      u ∈ Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) →
      v ∈ Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) →
      ‖X.baseExtension.background u l - X.baseExtension.background v l‖ ≤ L * ‖u - v‖ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let radius := X.radius
  let f : ComplexSpace n → ℂ := fun w => X.baseExtension.background w l
  have hball4 : Metric.ball center (4 * radius) ⊆ X.baseExtension.domain := by
    intro w hw
    have hw' : w ∈ Metric.ball (fun j => (b j : ℂ)) (4 * X.radius) := by
      have hdist := Metric.mem_ball.mp hw
      change dist w (complexify b) < 4 * X.radius at hdist
      apply Metric.mem_ball.mpr
      change dist w (complexify b) < 4 * X.radius
      exact hdist
    have hdata : w ∈ X.baseData.ordinaryDomain := by
      exact X.ball_inside hw'
    exact hdata.1.1.1
  have hana : AnalyticOnNhd ℂ f (Metric.ball center (4 * radius)) := by
    exact (X.baseExtension.background_analytic l).mono hball4
  have hclosed3 : Metric.closedBall center (3 * radius) ⊆ Metric.ball center (4 * radius) := by
    intro w hw
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_closedBall.mp hw
    have hr : 0 < radius := X.radius_pos
    simpa [dist_eq_norm] using lt_of_le_of_lt hdist (by nlinarith)
  have hcompact : IsCompact (Metric.closedBall center (3 * radius)) :=
    isCompact_closedBall center (3 * radius)
  have hfd := hana.fderiv
  have hfdCont : ContinuousOn (fun w => fderiv ℂ f w) (Metric.closedBall center (3 * radius)) :=
    hfd.continuousOn.mono hclosed3
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hfdCont
  let L := max B 0
  have hL : 0 ≤ L := le_max_right _ _
  have hclosed2 : Metric.ball center (2 * radius) ⊆ Metric.closedBall center (3 * radius) := by
    intro w hw
    apply Metric.mem_closedBall.mpr
    have hd := Metric.mem_ball.mp hw
    simpa [dist_eq_norm] using le_trans hd.le (by nlinarith [X.radius_pos])
  have hfdBound : ∀ w ∈ Metric.ball center (2 * radius), ‖fderiv ℂ f w‖ ≤ L := by
    intro w hw
    exact (hB w (hclosed2 hw)).trans (le_max_left _ _)
  have hrestrictBound : ∀ w ∈ Metric.ball center (2 * radius),
      ‖fderiv ℝ f w‖ ≤ L := by
    intro w hw
    have hw4 : w ∈ Metric.ball center (4 * radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hw
    have hA := (hana w hw4).differentiableAt
    rw [hA.fderiv_restrictScalars ℝ]
    refine ContinuousLinearMap.opNorm_le_bound _ hL fun q => ?_
    calc
      ‖(fderiv ℂ f w).restrictScalars ℝ q‖ = ‖(fderiv ℂ f w) q‖ := rfl
      _ ≤ ‖fderiv ℂ f w‖ * ‖q‖ := (fderiv ℂ f w).le_opNorm q
      _ ≤ L * ‖q‖ := mul_le_mul_of_nonneg_right (hfdBound w hw) (norm_nonneg _)
  have hdiff : ∀ w ∈ Metric.ball center (2 * radius), DifferentiableAt ℝ f w := by
    intro w hw
    have hw4 : w ∈ Metric.ball center (4 * radius) :=
      Metric.ball_subset_ball (by nlinarith [X.radius_pos]) hw
    exact (hana w hw4).differentiableAt.restrictScalars ℝ
  have hconv : Convex ℝ (Metric.ball center (2 * radius)) := convex_ball _ _
  refine ⟨L, hL, ?_⟩
  intro u v hu hv
  have hu' : u ∈ Metric.ball center (2 * radius) := by simpa [center, radius] using hu
  have hv' : v ∈ Metric.ball center (2 * radius) := by simpa [center, radius] using hv
  exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hrestrictBound hv' hu'

private theorem leadFlag_flagScaleStep_free (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (L : Fin m → ℂ) (l : Fin k) :
    flagScaleStep F B X L (F.freeNode l) = X l := by
  have hmem : F.freeNode l ∈ Set.range F.freeNode := ⟨l, rfl⟩
  rw [flagScaleStep, dif_pos hmem]
  congr 1
  apply F.freeNode.injective
  exact Classical.choose_spec hmem

private theorem leadFlag_flagScaleStep_iterate_stable (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero => intro i _; omega
  | succ d ih =>
      intro i _
      let T := flagScaleStep F B X
      have ih' : ∀ j : Fin m, m - d ≤ j.val → (T^[d + 1] 0) j = (T^[d] 0) j := ih
      have hleft : (T^[d + 1 + 1] 0) i = flagScaleStep F B X (T^[d + 1] 0) i :=
        congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = flagScaleStep F B X (T^[d] 0) i :=
        congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dif_neg hfree]
        refine congrArg Complex.exp (congrArg (fun z : ℂ => z + B i) ?_)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · simp [F.triangular i j hji]
        · have hval : i.val < j.val := by
            simpa only [Fin.lt_def] using lt_of_not_ge hji
          rw [ih' j (by omega)]

private theorem leadFlag_flagScaleVector_dependent (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := fun j =>
    leadFlag_flagScaleStep_iterate_stable F B X m j (by simp)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dif_neg hi] using hcoord.symm

private theorem leadFlag_flagScales_dependent {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {i : Fin m} (hi : i ∉ Set.range F.freeNode) (x : ComplexSpace (n + k)) :
    flagScales E x i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScales E x j +
      E.background (complexOrdinaryPart x) i) := by
  exact leadFlag_flagScaleVector_dependent F _ _ hi

private theorem leadFlag_binLog {n : ℕ} {b : Space n} {D : RealFlagCoordinates F n b}
    (E : FlagChartExtension D) (kb : Fin m) (hkb : kb ∉ Set.range F.freeNode) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => ∑ j, (F.coefficient kb j : ℂ) * flagScales E x j +
      E.background (complexOrdinaryPart x) kb) {x | complexOrdinaryPart x ∈ E.domain} := by
  intro x hx
  apply AnalyticAt.add
  · apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul ((analyticOnNhd_flagScales E j) x hx)
  · exact (analyticOnNhd_comp_complexOrdinaryPart (E.background_analytic kb)) x hx

/-- On balls of a radius controlled by the wave size `W`, about points of the chart whose later scales are at most `W`, the
bin modulus has a holomorphic logarithm `g` with `binModulus = exp (Re g)` and oscillation at most one: the
hypotheses of the weight jet bound. The coefficients of the bin node involve only later nodes, whose scales move by at
most `δ` (the motion lemma), and the background moves by a Lipschitz constant times the radius. -/
private theorem leadBinLog_radius (X : MixedWeightedChart word A) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (W : ℝ), 1 ≤ W → ∀ x₀ : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) X.radius →
      (∀ l : Fin m, X.lead ≤ l → ‖flagScales X.extension x₀ l‖ ≤ W) →
      ∀ r : ℝ, 0 < r → r ≤ C₁ / W ^ (m + 1) →
      ∃ g : ComplexSpace (n + k) → ℂ, AnalyticOnNhd ℂ g (Metric.ball x₀ r) ∧
        (∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x = Real.exp (g x).re) ∧
        (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) := by
  classical
  obtain ⟨Cpm, hCpm1, hpm⟩ := X.point_motion
  obtain ⟨Lb, hLb0, hLb⟩ := leadBackground_lipschitz X X.binNode
  set Cc : ℝ := ∑ j : Fin m, |F.coefficient X.binNode j| with hCc
  have hCc0 : 0 ≤ Cc := Finset.sum_nonneg fun j _ => abs_nonneg _
  set δ : ℝ := 1 / (2 * (Cc + 1)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hCcδ : Cc * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  set C₁ : ℝ := min (min (δ / Cpm ^ (m + 1)) (1 / (2 * (Lb + 1)))) 1 with hC₁
  have hC₁pos : 0 < C₁ := by
    rw [hC₁]
    refine lt_min (lt_min (by positivity) (by positivity)) one_pos
  refine ⟨C₁, hC₁pos, ?_⟩
  intro W hW x₀ hx₀ hZ r hr hrC
  have hWpos : 0 < W := lt_of_lt_of_le one_pos hW
  have hkb : X.binNode ∉ Set.range F.freeNode := X.bin_dependent
  have hPow : (1 : ℝ) ≤ W ^ (m + 1) := one_le_pow₀ hW
  have hrδ : r ≤ δ / (Cpm * W) ^ (m + 1) := by
    have h1 : C₁ ≤ δ / Cpm ^ (m + 1) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : C₁ / W ^ (m + 1) ≤ δ / (Cpm * W) ^ (m + 1) := by
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : C₁ * Cpm ^ (m + 1) ≤ δ := by
        rwa [le_div_iff₀ (by positivity)] at h1
      have hW' : 0 ≤ W ^ (m + 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 hW']
    exact hrC.trans h2
  have hr1 : r ≤ 1 / (2 * (Lb + 1)) := by
    have h1 : C₁ ≤ 1 / (2 * (Lb + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have hC0 : 0 ≤ C₁ := hC₁pos.le
    calc r ≤ C₁ / W ^ (m + 1) := hrC
      _ ≤ C₁ := div_le_self hC0 hPow
      _ ≤ 1 / (2 * (Lb + 1)) := h1
  -- motion of the later scales on the ball
  have hmot : ∀ x ∈ Metric.ball x₀ r, complexOrdinaryPart x ∈ X.baseData.ordinaryDomain ∧
      complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * X.radius) ∧
      ∀ l : Fin m, X.lead ≤ l → ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ δ := by
    intro x hx
    have hdist : ‖x - x₀‖ < δ / (Cpm * W) ^ (m + 1) :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hx) hrδ
    have hcore := hpm X.lead W δ hW hδpos hδ1 x₀ x hx₀ hZ hdist
    exact ⟨hcore.1, Metric.ball_subset_ball (by linarith [X.radius_pos]) hcore.2.1,
      fun l hl => hcore.2.2.2.2 l hl⟩
  have hnormOrd : ∀ x y : ComplexSpace (n + k), ‖complexOrdinaryPart x - complexOrdinaryPart y‖ ≤ ‖x - y‖ := by
    intro x y
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact norm_le_pi_norm (x - y) (Fin.castAdd k j)
  refine ⟨fun x => ∑ j, (F.coefficient X.binNode j : ℂ) * flagScales X.baseExtension x j +
      X.baseExtension.background (complexOrdinaryPart x) X.binNode, ?_, ?_, ?_⟩
  · refine (leadFlag_binLog X.baseExtension X.binNode hkb).mono ?_
    intro x hx
    exact (hmot x hx).1.1.1.1
  · intro x _
    show ‖flagScales X.extension x X.binNode‖ = Real.exp _
    rw [show flagScales X.extension x X.binNode = flagScales X.baseExtension x X.binNode from rfl,
      leadFlag_flagScales_dependent X.baseExtension hkb x, Complex.norm_exp]
  · intro x hx
    have hxb : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hdiff : ∀ j : Fin m, ‖(F.coefficient X.binNode j : ℂ) *
        (flagScales X.baseExtension x j - flagScales X.baseExtension x₀ j)‖ ≤ |F.coefficient X.binNode j| * δ := by
      intro j
      by_cases hc : F.coefficient X.binNode j = 0
      · simp [hc]
      · have hlt : X.binNode < j := by
          by_contra h
          exact hc (F.triangular X.binNode j (not_lt.mp h))
        have hlead : X.lead ≤ j := le_of_lt (X.lead_lt_binNode.trans hlt)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hmot x hx).2.2 j hlead) (abs_nonneg _)
    have hsum : ‖∑ j, (F.coefficient X.binNode j : ℂ) *
        (flagScales X.baseExtension x j - flagScales X.baseExtension x₀ j)‖ ≤ Cc * δ := by
      refine (norm_sum_le _ _).trans ?_
      rw [hCc, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hdiff j
    have hBdiff : ‖X.baseExtension.background (complexOrdinaryPart x) X.binNode -
        X.baseExtension.background (complexOrdinaryPart x₀) X.binNode‖ ≤ Lb * r := by
      have hu : complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) :=
        (hmot x hx).2.1
      have hv : complexOrdinaryPart x₀ ∈ Metric.ball (fun j => (b j : ℂ)) (2 * X.radius) :=
        Metric.ball_subset_ball (by linarith [X.radius_pos]) hx₀
      calc _ ≤ Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ := hLb _ _ hu hv
        _ ≤ Lb * ‖x - x₀‖ := mul_le_mul_of_nonneg_left (hnormOrd x x₀) hLb0
        _ ≤ Lb * r := mul_le_mul_of_nonneg_left hxb.le hLb0
    have hLr : Lb * r ≤ 1 / 2 := by
      have h1 : Lb * (1 / (2 * (Lb + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left hr1 hLb0).trans h1
    have hsplit : (∑ j, (F.coefficient X.binNode j : ℂ) * flagScales X.baseExtension x j +
        X.baseExtension.background (complexOrdinaryPart x) X.binNode) -
        (∑ j, (F.coefficient X.binNode j : ℂ) * flagScales X.baseExtension x₀ j +
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) =
        ∑ j, (F.coefficient X.binNode j : ℂ) * (flagScales X.baseExtension x j - flagScales X.baseExtension x₀ j) +
        (X.baseExtension.background (complexOrdinaryPart x) X.binNode -
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    show ‖(∑ j, (F.coefficient X.binNode j : ℂ) * flagScales X.baseExtension x j +
        X.baseExtension.background (complexOrdinaryPart x) X.binNode) -
        (∑ j, (F.coefficient X.binNode j : ℂ) * flagScales X.baseExtension x₀ j +
          X.baseExtension.background (complexOrdinaryPart x₀) X.binNode)‖ ≤ 1
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hCδ : Cc * δ ≤ 1 / 2 := hCcδ
    linarith

/-- The charges below the cutoff are the children below the cutoff, divided by the leading coefficient. -/
private theorem leadCharge_mem_image (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (j : Fin m) (hj : j = X.lead) (pre : Space j.val) (hpre : pre = 0)
    (sign : Bool) (cut : ℝ) (terms : Finset ℝ) (hcut : 0 < cut)
    (hterms : ∀ c, c ∈ terms ↔ c ∈ (X.jet array).tree.children sign j pre ∧ c < cut)
    {ν : ℝ} (hνS : ν ∈ X.chargeSet) (hν : 0 ≤ ν) (hlt : ν < cut / X.leadCoeff) :
    ν ∈ terms.image (fun c => c / X.leadCoeff) := by
  subst hj
  subst hpre
  subst harray
  have hA : 0 < X.leadCoeff := X.leadCoeff_pos
  rcases hν.lt_or_eq with hpos | hzero
  · have hc := leadChild_mem X X.array sign hνS hpos
    have hlt' : ν * X.leadCoeff < cut := (lt_div_iff₀ hA).mp hlt
    refine Finset.mem_image.mpr ⟨ν * X.leadCoeff, (hterms _).mpr ⟨hc, hlt'⟩, ?_⟩
    field_simp
  · refine Finset.mem_image.mpr ⟨0, (hterms 0).mpr ⟨?_, hcut⟩, ?_⟩
    · have h0 := leadChild_zero X X.array sign
      exact h0
    · rw [← hzero]
      simp

/-- On a ball inside an expansion domain at a bin, where the leading scale has real part at least `s - 1`, the bracket
is holomorphic and bounded by `K₁ exp((N-ε)A) exp(-(N-ε)A s)`. -/
private theorem leadBracket_ball_bound (X : MixedWeightedChart word A) (N ε K₁ s r : ℝ)
    (hN : 0 ≤ (N - ε) * X.leadCoeff) (q : ℤ) (x₀ : ComplexSpace (n + k)) (T : Finset ℝ)
    (hT : ∀ ν ∈ X.chargeSet, ∀ hν : 0 ≤ ν, ν < N → ν ∈ T)
    (hK : ∀ p : ℤ, ∀ x ∈ X.expansionDomain N ε p,
      ‖X.centralValue x - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
        (if hν : 0 ≤ ν then (X.pres ν hν false p).chargePart x else 0)‖ ≤
        K₁ * Real.exp (-((N - ε) * X.leadCoeff * (flagScales X.baseExtension x X.lead).re)))
    (hB : Metric.ball x₀ r ⊆ X.expansionDomain N ε q)
    (hs : ∀ y ∈ Metric.ball x₀ r, s - 1 ≤ (flagScales X.baseExtension y X.lead).re) :
    AnalyticOnNhd ℂ (fun y => X.centralValue y - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
        (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)) (Metric.ball x₀ r) ∧
      ∀ y ∈ Metric.ball x₀ r, ‖X.centralValue y - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
        (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)‖ ≤
        K₁ * Real.exp ((N - ε) * X.leadCoeff) * Real.exp (-((N - ε) * X.leadCoeff * s)) := by
  refine ⟨leadBracket_analytic X N ε q (Metric.ball x₀ r) hB T hT, ?_⟩
  intro y hy
  have h1 := hK q y (hB hy)
  have hsy := hs y hy
  set E : ℝ := (N - ε) * X.leadCoeff with hE_def
  set R : ℝ := (flagScales X.baseExtension y X.lead).re with hR_def
  have hpos : 0 < Real.exp (-(E * R)) := Real.exp_pos _
  have hK1 : 0 ≤ K₁ := by
    have h2 : 0 ≤ K₁ * Real.exp (-(E * R)) := (norm_nonneg _).trans h1
    exact (mul_nonneg_iff_of_pos_right hpos).mp h2
  have key : E * (s - 1) ≤ E * R := mul_le_mul_of_nonneg_left hsy hN
  have hexp : Real.exp (-(E * R)) ≤ Real.exp E * Real.exp (-(E * s)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [key]
  calc _ ≤ K₁ * Real.exp (-(E * R)) := h1
    _ ≤ K₁ * (Real.exp E * Real.exp (-(E * s))) := mul_le_mul_of_nonneg_left hexp hK1
    _ = K₁ * Real.exp E * Real.exp (-(E * s)) := by ring

/-- The bin weight is smooth on a ball where the bin modulus is `exp (Re g)` for a holomorphic `g`. -/
private theorem leadWeight_contDiffOn (X : MixedWeightedChart word A) (q : ℤ) (x₀ : ComplexSpace (n + k)) (r : ℝ)
    (g : ComplexSpace (n + k) → ℂ) (hg : AnalyticOnNhd ℂ g (Metric.ball x₀ r))
    (hmod : ∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x = Real.exp (g x).re) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) (Metric.ball x₀ r) := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) binBump := by
    unfold binBump
    exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_id.add contDiff_const) |>.sub (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))
  have hgR : ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball x₀ r) :=
    (ContDiffOn.restrict_scalars ℝ (hg.contDiffOn Metric.isOpen_ball.uniqueDiffOn))
  have hre : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x).re) (Metric.ball x₀ r) :=
    (Complex.reCLM.contDiff.comp_contDiffOn hgR)
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => binBump ((g x).re / Real.log 2 - q)) (Metric.ball x₀ r) := by
    refine (hsmooth.comp_contDiffOn ?_)
    exact ((hre.div_const _).sub contDiffOn_const)
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn hcomp).congr ?_
  intro x hx
  simp only [Function.comp, Complex.ofRealCLM_apply]
  congr 1
  unfold MixedWeightedChart.weight binWeight
  rw [hmod x hx, Real.logb, Real.log_exp]

/-- Jets of the product of a bin weight and a bracket on a ball, bounded uniformly in the word length up to `D`. -/
private theorem leadProduct_jet_bound (w : List (ComplexDerivativeSlot (n + k))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f g : ComplexSpace (n + k) → ℂ) (x₀ : ComplexSpace (n + k)) (U : Set (ComplexSpace (n + k)))
      (Mf Mg : ℝ), IsOpen U → x₀ ∈ U → ContDiffOn ℝ (⊤ : ℕ∞) f U → ContDiffOn ℝ (⊤ : ℕ∞) g U →
      (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ w.length → ‖complexIndependentJet v f x₀‖ ≤ Mf) →
      (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ w.length → ‖complexIndependentJet v g x₀‖ ≤ Mg) →
      ‖complexIndependentJet w (fun x => f x * g x) x₀‖ ≤ B * Mf * Mg :=
  MixedWeightedChart.jet_mul_bound w

/-- At the test input of a child of the leading fringe, the child's band-`(lead+1)` extraction domain holds on the
three bins whose dyadic range contains the bin modulus of the input (unrestricted presentation). -/
private theorem leadChild_mem_bins' (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hj : t.band = X.lead) (hb : t.band.val + 1 < X.binLimit)
    (i : ι) (z : ℂ) (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (paid : ∀ a ∈ ((X.plan array R').truncation t ht).terms,
      z ∈ (E' i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (a : ℝ) (ha : a ∈ ((X.plan array R').truncation t ht).terms)
    (hν : 0 ≤ X.charge (Fin.snoc t.prefixValues a : Space (t.band.val + 1))) (q : ℤ)
    (hq : binModulus X.extension X.binNode ((T.test i).input z) ∈ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))) :
    (T.test i).input z ∈ (X.pres _ hν false q).extractDomain (t.band.val + 1) :=
  leadRawPres_sub X _ hν false q _ (leadChild_raw_mem X array R' T E' t ht hj hb i z hz paid a ha hν q hq)

/-- Near the test input of a child of the leading transition, the transition is a finite sum over the bins whose
dyadic range contains the bin modulus of the input, of the bin weight times the bracket. -/
private theorem leadTransition_germ (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hj : t.band = X.lead) (hb : t.band.val + 1 < X.binLimit)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (i : ι) (z : ℂ) (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (paid : ∀ a ∈ ((X.plan array R').truncation t ht).terms,
      z ∈ (E' i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (r : ℝ) (hr : 0 < r) (g : ComplexSpace (n + k) → ℂ)
    (hg : AnalyticOnNhd ℂ g (Metric.ball ((T.test i).input z) r))
    (hmod : ∀ x ∈ Metric.ball ((T.test i).input z) r,
      binModulus X.extension X.binNode x = Real.exp (g x).re)
    (hpos : 0 < binModulus X.extension X.binNode ((T.test i).input z)) :
    ∃ U : Set (ComplexSpace (n + k)), IsOpen U ∧ (T.test i).input z ∈ U ∧
      U ⊆ Metric.ball ((T.test i).input z) r ∧
      ∃ Q : Finset ℤ, Q.card ≤ 3 ∧ (∀ q ∈ Q, binModulus X.extension X.binNode ((T.test i).input z) ∈
          Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))) ∧
        Set.EqOn (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
          (fun x => ∑ q ∈ Q, (X.weight q x : ℂ) * (X.centralValue x -
            ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < (max 0 t.budget + 1) / X.leadCoeff},
              (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart x else 0))) U := by
  classical
  set x₀ := (T.test i).input z with hx₀
  set terms := ((X.plan array R').truncation t ht).terms with hterms_def
  set bm : ℝ := binModulus X.extension X.binNode x₀ with hbm
  obtain ⟨p₀, hp₀⟩ := exists_mem_binOpen hpos
  set S₀ : Finset ℤ := {p₀ - 1, p₀, p₀ + 1} with hS₀
  set Q : Finset ℤ := S₀.filter (fun q => bm ∈ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))) with hQ
  have hQmem : ∀ q ∈ Q, bm ∈ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1)) :=
    fun q hq => (Finset.mem_filter.mp hq).2
  have hcont : ContinuousOn (fun x => binModulus X.extension X.binNode x) (Metric.ball x₀ r) := by
    have hexp : ContinuousOn (fun x => Real.exp (g x).re) (Metric.ball x₀ r) :=
      Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn hg.continuousOn)
    exact hexp.congr (fun x hx => hmod x hx)
  have hBinOpen : IsOpen (binOpen p₀) := by
    unfold binOpen
    exact isOpen_Ioo
  have hopenBin : IsOpen (Metric.ball x₀ r ∩ {x | binModulus X.extension X.binNode x ∈ binOpen p₀}) :=
    hcont.isOpen_inter_preimage Metric.isOpen_ball hBinOpen
  -- admissible bins: the raw child extraction holds at all points of the set, for every child with nonnegative charge
  have hopenQ : ∀ q : ℤ, IsOpen {x : ComplexSpace (n + k) | q ∈ Q → ∀ c ∈ terms,
      ∀ hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1)),
        x ∈ (X.rawPres _ hν false q).extractDomain (t.band.val + 1)} := by
    intro q
    by_cases hq : q ∈ Q
    · have hset : {x : ComplexSpace (n + k) | q ∈ Q → ∀ c ∈ terms,
          ∀ hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1)),
            x ∈ (X.rawPres _ hν false q).extractDomain (t.band.val + 1)} =
          ⋂ c ∈ terms, {x : ComplexSpace (n + k) | ∀ hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c :
            Space (t.band.val + 1)), x ∈ (X.rawPres _ hν false q).extractDomain (t.band.val + 1)} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iInter, hq, true_implies]
      rw [hset]
      refine isOpen_biInter_finset fun c _ => ?_
      by_cases hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1))
      · have hset2 : {x : ComplexSpace (n + k) | ∀ hν' : 0 ≤ X.charge (Fin.snoc t.prefixValues c :
            Space (t.band.val + 1)), x ∈ (X.rawPres _ hν' false q).extractDomain (t.band.val + 1)} =
            (X.rawPres _ hν false q).extractDomain (t.band.val + 1) := by
          ext x
          exact ⟨fun h => h hν, fun h _ => h⟩
        rw [hset2]
        exact (X.rawPres _ hν false q).isOpen_extractDomain _
      · have hset2 : {x : ComplexSpace (n + k) | ∀ hν' : 0 ≤ X.charge (Fin.snoc t.prefixValues c :
            Space (t.band.val + 1)), x ∈ (X.rawPres _ hν' false q).extractDomain (t.band.val + 1)} =
            Set.univ := by
          ext x
          exact ⟨fun _ => trivial, fun _ hν' => absurd hν' hν⟩
        rw [hset2]
        exact isOpen_univ
    · have hset : {x : ComplexSpace (n + k) | q ∈ Q → ∀ c ∈ terms,
          ∀ hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1)),
            x ∈ (X.rawPres _ hν false q).extractDomain (t.band.val + 1)} = Set.univ := by
        ext x
        simp [hq]
      rw [hset]
      exact isOpen_univ
  -- the bins outside the admissible set have a neighbourhood where the modulus avoids the closed range
  have hopenI : ∀ q : ℤ, IsOpen (Metric.ball x₀ r ∩ {x | q ∈ Q ∨
      binModulus X.extension X.binNode x ∉ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))}) := by
    intro q
    by_cases hq : q ∈ Q
    · have hset : Metric.ball x₀ r ∩ {x | q ∈ Q ∨
          binModulus X.extension X.binNode x ∉ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))} = Metric.ball x₀ r := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hq⟩⟩
      rw [hset]
      exact Metric.isOpen_ball
    · have hclosed : IsOpen ((Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1)))ᶜ) := isClosed_Icc.isOpen_compl
      have hset : Metric.ball x₀ r ∩ {x | q ∈ Q ∨
          binModulus X.extension X.binNode x ∉ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))} =
          Metric.ball x₀ r ∩ (fun x => binModulus X.extension X.binNode x) ⁻¹' (Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1)))ᶜ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff, hq, false_or]
      rw [hset]
      exact hcont.isOpen_inter_preimage Metric.isOpen_ball hclosed
  -- the open neighbourhood
  have hBset : x₀ ∈ ⋂ q ∈ S₀, {x : ComplexSpace (n + k) | q ∈ Q → ∀ c ∈ terms,
      ∀ hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1)),
        x ∈ (X.rawPres _ hν false q).extractDomain (t.band.val + 1)} := by
    refine Set.mem_iInter₂.mpr fun q hqS => ?_
    refine fun hq c hc hν => ?_
    exact leadChild_raw_mem X array R' T E' t ht hj hb i z hz paid c hc hν q (hQmem q hq)
  have hCset : x₀ ∈ ⋂ q ∈ S₀, Metric.ball x₀ r ∩ {x : ComplexSpace (n + k) | q ∈ Q ∨
      binModulus X.extension X.binNode x ∉ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))} := by
    refine Set.mem_iInter₂.mpr fun q hqS => ⟨Metric.mem_ball_self hr, ?_⟩
    by_cases hq : q ∈ Q
    · exact Or.inl hq
    · exact Or.inr fun hI => hq (Finset.mem_filter.mpr ⟨hqS, hI⟩)
  have hQcard : Q.card ≤ 3 := (Finset.card_filter_le _ _).trans (by
    simp only [hS₀]
    exact Finset.card_le_three)
  refine ⟨((Metric.ball x₀ r ∩ {x | binModulus X.extension X.binNode x ∈ binOpen p₀}) ∩
      (⋂ q ∈ S₀, {x : ComplexSpace (n + k) | q ∈ Q → ∀ c ∈ terms,
        ∀ hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c : Space (t.band.val + 1)),
          x ∈ (X.rawPres _ hν false q).extractDomain (t.band.val + 1)})) ∩
      (⋂ q ∈ S₀, Metric.ball x₀ r ∩ {x | q ∈ Q ∨
        binModulus X.extension X.binNode x ∉ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1))}), ?_, ?_, ?_, Q, hQcard, hQmem, ?_⟩
  · exact (hopenBin.inter (isOpen_biInter_finset fun q _ => hopenQ q)).inter
      (isOpen_biInter_finset fun q _ => hopenI q)
  · refine ⟨⟨⟨Metric.mem_ball_self hr, hp₀⟩, hBset⟩, hCset⟩
  · intro x hx
    exact hx.1.1.1
  · intro x hx
    have hterms' : ∀ c, c ∈ terms ↔ c ∈ (X.jet array).tree.children t.sign t.band t.prefixValues ∧
        c < max 0 t.budget + 1 := fun c => ((X.plan array R').truncation t ht).exact_terms c
    have hkids : ∀ c ∈ terms, ¬ labelAbsent (X.jet array).tree t.sign
        (PacketLabel.child t.band t.prefixValues c) := fun c hc => leadChild_present X array R' t ht c hc
    have hxpos : 0 < binModulus X.extension X.binNode x := by
      have h1 : binModulus X.extension X.binNode x ∈ binOpen p₀ := hx.1.1.2
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (p₀ - 1) := zpow_pos (by norm_num) _
      exact lt_trans h2 h1.1
    have hQ' : ∀ q ∉ Q, X.weight q x = 0 := by
      intro q hqQ
      by_cases hqS : q ∈ S₀
      · have hI := (Set.mem_iInter₂.mp hx.2 q hqS)
        rcases hI.2 with h | h
        · exact absurd h hqQ
        · unfold MixedWeightedChart.weight
          apply binWeight_eq_zero_of_not_mem q hxpos
          intro hin
          exact h (Set.Ioo_subset_Icc_self hin)
      · have hfar : q < p₀ - 1 ∨ p₀ + 1 < q := by
          simp only [hS₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hqS
          omega
        unfold MixedWeightedChart.weight
        exact binWeight_eq_zero_of_far hx.1.1.2 hfar
    have hmem : ∀ q ∈ Q, ∀ c ∈ terms, ∀ hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c :
        Space (t.band.val + 1)), x ∈ (X.pres _ hν false q).extractDomain (t.band.val + 1) := by
      intro q hq c hc hν
      have hqS : q ∈ S₀ := Finset.mem_of_mem_filter q hq
      have hB := Set.mem_iInter₂.mp hx.1.2 q hqS
      exact leadRawPres_sub X _ hν false q _ (hB hq c hc hν)
    show X.transitionFun array t terms x = _
    exact leadTransition_bracket_finset X array harray t terms (max 0 t.budget + 1) hj hpres hkids hterms'
      hb Q hxpos hQ' hmem

/-- Cauchy estimates on a ball of radius `r` at a point, shrunk to `r/(D+1)` per derivative, cost at most
`M (D+1)^D / r^D` for words of length at most `D`. -/
private theorem leadCauchy_pow_le {M r : ℝ} {D v : ℕ} (hM : 0 ≤ M) (hr : 0 < r) (hr1 : r ≤ 1) (hv : v ≤ D) :
    M / (r / ((D : ℝ) + 1)) ^ v ≤ M * ((D : ℝ) + 1) ^ D / r ^ D := by
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hrv : 0 < r ^ v := pow_pos hr v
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

/-- At the test input of a child of the leading fringe, the jet of the transition of a word of length at most `D`
is at most `3 B C M (D+1)^D / r^(2D)`: a finite sum over three bins of products of weight jets and bracket jets. -/
private theorem leadPoint_jet_bound (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (harray : array = X.array) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hj : t.band = X.lead) (hb : t.band.val + 1 < X.binLimit)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (i : ι) (z : ℂ) (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (paid : ∀ a ∈ ((X.plan array R').truncation t ht).terms,
      z ∈ (E' i).domain t.sign (PacketLabel.child t.band t.prefixValues a))
    (N ε K₁ s r : ℝ) (hNdef : N = (max 0 t.budget + 1) / X.leadCoeff) (hεdef : ε = 1 / (8 * X.leadCoeff))
    (hK₁ : 0 ≤ K₁)
    (hK : ∀ p : ℤ, ∀ x ∈ X.expansionDomain N ε p,
      ‖X.centralValue x - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
        (if hν : 0 ≤ ν then (X.pres ν hν false p).chargePart x else 0)‖ ≤
        K₁ * Real.exp (-((N - ε) * X.leadCoeff * (flagScales X.baseExtension x X.lead).re)))
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hcover : ∀ q : ℤ, binModulus X.extension X.binNode ((T.test i).input z) ∈
        Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1)) → Metric.ball ((T.test i).input z) r ⊆ X.expansionDomain N ε q)
    (g : ComplexSpace (n + k) → ℂ) (hg : AnalyticOnNhd ℂ g (Metric.ball ((T.test i).input z) r))
    (hmod : ∀ x ∈ Metric.ball ((T.test i).input z) r, binModulus X.extension X.binNode x = Real.exp (g x).re)
    (hpos : 0 < binModulus X.extension X.binNode ((T.test i).input z))
    (hs : ∀ y ∈ Metric.ball ((T.test i).input z) r, s - 1 ≤ (flagScales X.baseExtension y X.lead).re)
    (D : ℕ) (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ D)
    (Bw Cw : ℝ) (hBw0 : 0 ≤ Bw) (hCw0 : 0 ≤ Cw)
    (hBw : ∀ (f g' : ComplexSpace (n + k) → ℂ) (x₀' : ComplexSpace (n + k)) (U' : Set (ComplexSpace (n + k)))
      (Mf Mg : ℝ), IsOpen U' → x₀' ∈ U' → ContDiffOn ℝ (⊤ : ℕ∞) f U' → ContDiffOn ℝ (⊤ : ℕ∞) g' U' →
      (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ w.length → ‖complexIndependentJet v f x₀'‖ ≤ Mf) →
      (∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ w.length → ‖complexIndependentJet v g' x₀'‖ ≤ Mg) →
      ‖complexIndependentJet w (fun x => f x * g' x) x₀'‖ ≤ Bw * Mf * Mg)
    (hCw : ∀ (p : ℤ) (v : List (ComplexDerivativeSlot (n + k))), v.length ≤ D →
      ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) ((T.test i).input z)‖ ≤ Cw / r ^ v.length) :
    ‖complexIndependentJet w (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
        ((T.test i).input z)‖ ≤
      3 * (Bw * (Cw / r ^ D) * ((K₁ * Real.exp ((N - ε) * X.leadCoeff) *
        Real.exp (-((N - ε) * X.leadCoeff * s))) * ((D : ℝ) + 1) ^ D / r ^ D)) := by
  classical
  have hA := X.leadCoeff_pos
  set x₀ := (T.test i).input z with hx₀
  have hcut0 : (0 : ℝ) < max 0 t.budget + 1 := by
    have := le_max_left (0 : ℝ) t.budget
    linarith
  have hterms : ∀ c, c ∈ ((X.plan array R').truncation t ht).terms ↔
      c ∈ (X.jet array).tree.children t.sign t.band t.prefixValues ∧ c < max 0 t.budget + 1 :=
    fun c => ((X.plan array R').truncation t ht).exact_terms c
  have hpre0 : t.prefixValues = 0 := leadPre_eq_zero X array harray t.sign t.band hj t.prefixValues hpres
  have hN0 : 0 ≤ (N - ε) * X.leadCoeff := by
    rw [hNdef, hεdef]
    have h1 : ((max 0 t.budget + 1) / X.leadCoeff - 1 / (8 * X.leadCoeff)) * X.leadCoeff =
        max 0 t.budget + 1 - 1 / 8 := by
      field_simp
    rw [h1]
    have := le_max_left (0 : ℝ) t.budget
    linarith
  have hT : ∀ ν ∈ X.chargeSet, ∀ hν : 0 ≤ ν, ν < N →
      ν ∈ ((X.plan array R').truncation t ht).terms.image (fun c => c / X.leadCoeff) := by
    intro ν hνS hν hlt
    rw [hNdef] at hlt
    exact leadCharge_mem_image X array harray t.band hj t.prefixValues hpre0 t.sign (max 0 t.budget + 1)
      _ hcut0 hterms hνS hν hlt
  obtain ⟨U, hUo, hx₀U, hUball, Q, hQcard, hQbins, hEq⟩ :=
    leadTransition_germ X array harray R' T E' t ht hj hb hpres i z hz paid r hr g hg hmod hpos
  rw [← hNdef] at hEq
  set MB : ℝ := K₁ * Real.exp ((N - ε) * X.leadCoeff) * Real.exp (-((N - ε) * X.leadCoeff * s)) with hMB
  have hMB0 : 0 ≤ MB := by
    rw [hMB]
    exact mul_nonneg (mul_nonneg hK₁ (Real.exp_pos _).le) (Real.exp_pos _).le
  have hbr : ∀ q ∈ Q, AnalyticOnNhd ℂ (fun y => X.centralValue y - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
      (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)) (Metric.ball x₀ r) ∧
      ∀ y ∈ Metric.ball x₀ r, ‖X.centralValue y - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
        (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)‖ ≤ MB := by
    intro q hq
    exact leadBracket_ball_bound X N ε K₁ s r hN0 q x₀ _ hT hK (hcover q (hQbins q hq)) hs
  have hcau : ∀ q ∈ Q, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ D →
      ‖complexIndependentJet v (fun y => X.centralValue y - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
        (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)) x₀‖ ≤
        MB * ((D : ℝ) + 1) ^ D / r ^ D := by
    intro q hq v hv
    have hδ : 0 < r / ((D : ℝ) + 1) := by positivity
    have hlt : (v.length : ℝ) * (r / ((D : ℝ) + 1)) < r := by
      have hvD : (v.length : ℝ) ≤ D := by exact_mod_cast hv
      have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hD1]
      nlinarith
    have hy : x₀ ∈ Metric.ball x₀ (r - (v.length : ℝ) * (r / ((D : ℝ) + 1))) := by
      rw [Metric.mem_ball, dist_self]
      linarith
    have h1 := ExactZeroCharts.complexIndependentJet_bound_of_ball (hbr q hq).1 (hbr q hq).2 v hδ hy
    exact h1.trans (leadCauchy_pow_le hMB0 hr hr1 hv)
  have hwCD : ∀ q ∈ Q, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ)) (Metric.ball x₀ r) :=
    fun q _ => leadWeight_contDiffOn X q x₀ r g hg hmod
  have hbrCD : ∀ q ∈ Q, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => X.centralValue y - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
      (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)) (Metric.ball x₀ r) := by
    intro q hq
    exact ContDiffOn.restrict_scalars ℝ ((hbr q hq).1.contDiffOn Metric.isOpen_ball.uniqueDiffOn)
  have hprod : ∀ q ∈ Q, ‖complexIndependentJet w (fun x => (X.weight q x : ℂ) * (X.centralValue x -
      ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N}, (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart x else 0))) x₀‖ ≤
      Bw * (Cw / r ^ D) * (MB * ((D : ℝ) + 1) ^ D / r ^ D) := by
    intro q hq
    refine hBw (fun x => (X.weight q x : ℂ)) (fun y => X.centralValue y - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
      (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart y else 0)) x₀ (Metric.ball x₀ r) (Cw / r ^ D)
      (MB * ((D : ℝ) + 1) ^ D / r ^ D) Metric.isOpen_ball (Metric.mem_ball_self hr) (hwCD q hq) (hbrCD q hq) ?_ ?_
    · intro v hv
      have hvD : v.length ≤ D := hv.trans hw
      exact (hCw q v hvD).trans (div_le_div_of_nonneg_left hCw0 (pow_pos hr D)
        (pow_le_pow_of_le_one hr.le hr1 hvD))
    · intro v hv
      exact hcau q hq v (hv.trans hw)
  have hFsum : ∀ q ∈ Q, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ) * (X.centralValue x -
      ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N}, (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart x else 0))) U := by
    intro q hq
    exact ((hwCD q hq).mono hUball).mul ((hbrCD q hq).mono hUball)
  rw [leadJet_eqOn hUo hEq w hx₀U, leadJet_finset_sum hUo Q _ hFsum w hx₀U]
  have hB0 : 0 ≤ Bw * (Cw / r ^ D) * (MB * ((D : ℝ) + 1) ^ D / r ^ D) := by
    have h1 : 0 ≤ Cw / r ^ D := div_nonneg hCw0 (pow_pos hr D).le
    have h2 : 0 ≤ MB * ((D : ℝ) + 1) ^ D / r ^ D := div_nonneg (mul_nonneg hMB0 (by positivity)) (pow_pos hr D).le
    exact mul_nonneg (mul_nonneg hBw0 h1) h2
  refine (norm_sum_le _ _).trans ?_
  calc ∑ q ∈ Q, ‖complexIndependentJet w (fun x => (X.weight q x : ℂ) * (X.centralValue x -
        ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N}, (if hν : 0 ≤ ν then (X.pres ν hν false q).chargePart x else 0))) x₀‖
      ≤ ∑ q ∈ Q, Bw * (Cw / r ^ D) * (MB * ((D : ℝ) + 1) ^ D / r ^ D) :=
        Finset.sum_le_sum fun q hq => hprod q hq
    _ = (Q.card : ℝ) * (Bw * (Cw / r ^ D) * (MB * ((D : ℝ) + 1) ^ D / r ^ D)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * (Bw * (Cw / r ^ D) * (MB * ((D : ℝ) + 1) ^ D / r ^ D)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQcard) hB0

/-- A logarithmic variable is at most any bound that dominates `exp L / (P L^(s+1))` for large `L`. -/
private theorem leadLog_le (P : ℝ) (hP : 0 < P) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G → L ≤ G := by
  refine ⟨max 1 (P * (Nat.factorial 7 : ℝ)), le_max_left _ _, ?_⟩
  intro L G s hL hs hG
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hLP : P * (Nat.factorial 7 : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hexp : P * L ^ 6 ≤ Real.exp L := by
    have h1 : L ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp L :=
      Real.pow_div_factorial_le_exp L hL0.le 7
    have hF : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by
      exact_mod_cast Nat.factorial_pos 7
    have h2 : P * L ^ 6 * (Nat.factorial 7 : ℝ) ≤ L ^ 7 := by
      calc P * L ^ 6 * (Nat.factorial 7 : ℝ)
          = (P * (Nat.factorial 7 : ℝ)) * L ^ 6 := by ring
        _ ≤ L * L ^ 6 := mul_le_mul_of_nonneg_right hLP (by positivity)
        _ = L ^ 7 := by ring
    have h3 : P * L ^ 6 ≤ L ^ 7 / (Nat.factorial 7 : ℝ) := (le_div_iff₀ hF).mpr h2
    exact le_trans h3 h1
  have hr : Real.rpow L (s + 1) ≤ L ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show s + 1 ≤ (5 : ℝ) by linarith)
    have h5 : L ^ (5 : ℝ) = L ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h.trans_eq h5
  have hQ : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hPQ : 0 < P * Real.rpow L (s + 1) := mul_pos hP hQ
  have hG' : Real.exp L ≤ G * (P * Real.rpow L (s + 1)) := (div_le_iff₀ hPQ).mp hG
  have hG0 : 0 ≤ G := le_trans (div_nonneg (Real.exp_pos L).le hPQ.le) hG
  have hGR : G * (P * Real.rpow L (s + 1)) ≤ G * (P * L ^ 5) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hP.le) hG0
  have hPL5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  refine le_of_mul_le_mul_right ?_ hPL5
  calc L * (P * L ^ 5) = P * L ^ 6 := by ring
    _ ≤ Real.exp L := hexp
    _ ≤ G * (P * Real.rpow L (s + 1)) := hG'
    _ ≤ G * (P * L ^ 5) := hGR

/-- Absorption of a linear logarithmic term into a fraction of the exponential rate: beyond a threshold, `M L ≤ (7/8) s`
whenever `exp L / (Cb L^(p+1)) ≤ s` with `p ≤ 4`. -/
private theorem leadAbsorb (Cb M : ℝ) (hCb : 0 < Cb) (hM : 0 < M) (p : ℝ) (hp : p ≤ 4) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ L s : ℝ, T₀ ≤ L → Real.exp L / (Cb * Real.rpow L (p + 1)) ≤ s →
      M * L ≤ 7 / 8 * s := by
  obtain ⟨T₀, hT₀, hlog⟩ := leadLog_le (Cb * (8 * M / 7)) (by positivity)
  refine ⟨T₀, hT₀, ?_⟩
  intro L s hL hs
  have hsL : 0 ≤ Real.rpow L (p + 1) := Real.rpow_nonneg (by linarith) _
  have heq : Real.exp L / (Cb * (8 * M / 7) * Real.rpow L (p + 1)) =
      (7 / (8 * M)) * (Real.exp L / (Cb * Real.rpow L (p + 1))) := by
    field_simp
  have hle : Real.exp L / (Cb * (8 * M / 7) * Real.rpow L (p + 1)) ≤ (7 / (8 * M)) * s := by
    rw [heq]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hLG := hlog L ((7 / (8 * M)) * s) p hL hp hle
  calc M * L ≤ M * ((7 / (8 * M)) * s) := mul_le_mul_of_nonneg_left hLG hM.le
    _ = 7 / 8 * s := by field_simp

/-- Monotone product of four nonnegative-type factors. -/
private theorem leadProd_mono {a b q p p' e : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hpp : p ≤ p') (he : 0 ≤ e) : a * q * p * e ≤ b * q * p' * e := by
  have hb : 0 ≤ b := ha.trans hab
  have h1 : a * q ≤ b * q := mul_le_mul_of_nonneg_right hab hq
  have h2 : a * q * p ≤ b * q * p' := mul_le_mul h1 hpp hp (mul_nonneg hb hq)
  exact mul_le_mul_of_nonneg_right h2 he

set_option maxHeartbeats 0 in
/-- At the leading fringe the passage jet minus the bin-weighted charge expansion below the cutoff decays at the budget. Source: `08-mixed.tex:1138–1225`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedWeightedChart.leadTransition_jets (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hT : T.Covers (X.plan array R').comparisons)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = X.lead) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  have hA : 0 < X.leadCoeff := X.leadCoeff_pos
  have hmpos : 0 < m := X.nodes_pos
  have hmax0 : (0 : ℝ) ≤ max 0 t.budget := le_max_left _ _
  have hbud : t.budget ≤ max 0 t.budget := le_max_right _ _
  have hb : t.band.val + 1 < X.binLimit := by
    have h1 := Fin.lt_def.mp X.lead_lt_binNode
    have h2 := X.binNode_lt_binLimit
    rw [hj]
    omega
  have hside : 2 + X.extraWeight ≤ (X.plan array R').working.minimumSideWeight := by
    have h2 := X.transition_sideWeight array R' ht
    have h3 : (1 : ℝ) ≤ 8 * (max 0 t.budget + 1) := by linarith
    have h4 : 2 + X.extraWeight ≤ 8 * (max 0 t.budget + 1) * (2 + X.extraWeight) := by
      have hx : (0 : ℝ) ≤ 2 + X.extraWeight := by linarith [X.extraWeight_nonneg]
      nlinarith
    linarith
  have hbox_sub : (X.plan array R').working.ordinary.larger ⊆ X.boxRoom := by
    unfold MixedWeightedChart.plan
    intro x hx
    exact Set.inter_subset_left (fitPlanRoom_inside _ _ _ _ hx)
  have hbox : ∀ i : ι, ∀ (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign j).domain → (T.test i).ordinary.value z ∈ X.boxRoom :=
    fun i sign j z hz => hbox_sub ((T.test i).room_ordinary_range hz).2
  set N : ℝ := (max 0 t.budget + 1) / X.leadCoeff with hN
  set ε : ℝ := 1 / (8 * X.leadCoeff) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hside' : max 1 (N / ε) * (2 + X.extraWeight) ≤ (X.plan array R').working.minimumSideWeight := by
    have h1 : N / ε = 8 * (max 0 t.budget + 1) := by
      rw [hN, hε]
      field_simp
    have h2 := X.transition_sideWeight array R' ht
    have h3 : (1 : ℝ) ≤ 8 * (max 0 t.budget + 1) := by linarith
    rw [h1, max_eq_right h3]
    exact h2
  obtain ⟨K₁, hK₁⟩ := X.expansion N ε hεpos
  obtain ⟨C₀, ε₀, hC₀, hε₀, hcov⟩ := X.expansion_cover N ε hεpos
  obtain ⟨H_cov, hHc, hHcP⟩ := hcov (X.plan array R').working hside' T.commonBound
    (max T.bufferBound T.polylogBound) T.geometry_error
  obtain ⟨Cpm, hCpm1, hpm⟩ := X.point_motion
  obtain ⟨C₁, hC₁pos, hbl⟩ := leadBinLog_radius X
  set Dmax : ℕ := (X.plan array R').working.derivatives.sup List.length with hDmax
  obtain ⟨Cw, hCw0, hCwU⟩ := leadWeightJet_uniform X Dmax
  choose Bf hBf0 hBf using fun w : List (ComplexDerivativeSlot (n + k)) => leadProduct_jet_bound w
  set Bmax : ℝ := ∑ w ∈ (X.plan array R').working.derivatives, |Bf w| with hBmax
  have hBw_le : ∀ w ∈ (X.plan array R').working.derivatives, Bf w ≤ Bmax := fun w hw =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun w => |Bf w|) (fun w' _ => abs_nonneg _) hw)
  set ρ : ℝ := min (min ε₀ C₁) 1 with hρ
  set C : ℝ := max (max C₀ Cpm) 1 with hC
  have hρpos : 0 < ρ := lt_min (lt_min hε₀ hC₁pos) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρε₀ : ρ ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρC₁ : ρ ≤ C₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCCpm : Cpm ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCb : 0 < T.commonBound := T.commonBound_positive
  have hMabs : 0 < 2 * ((m : ℝ) + 1) * ((Dmax : ℝ) + 1) := by positivity
  obtain ⟨T₀, hT₀1, hTabs⟩ := leadAbsorb T.commonBound (2 * ((m : ℝ) + 1) * ((Dmax : ℝ) + 1)) hCb hMabs 4
    (by norm_num)
  obtain ⟨Uerr, hUerr⟩ : ∃ U : ℝ, ∀ u ≥ U, T.geometry_error.value u ≤ 1 := by
    have h := T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨U, hU⟩ := Filter.mem_atTop_sets.mp h
    exact ⟨U, fun u hu => hU u hu⟩
  have hlast_lt : m - 1 < m := by omega
  set last : Fin m := ⟨m - 1, hlast_lt⟩ with hlast
  set Kfin : ℝ := 3 * Bmax * Cw * (max K₁ 0 * Real.exp ((N - ε) * X.leadCoeff)) * ((Dmax : ℝ) + 1) ^ Dmax *
    C ^ (2 * (m + 1) * Dmax) * Real.exp ((2 * (m + 1) * Dmax : ℕ)) / ρ ^ (2 * Dmax) with hKfin
  let H₀ : RateThreshold m := ⟨H_cov.comparisons ++ ((RateExpression.logarithm X.lead, T₀) ::
    (RateExpression.logarithm last, Real.exp Uerr) :: allGapComparisons m 0)⟩
  have hH₀match : ∀ e ∈ H₀.comparisons, ∃ t' ∈ T.threshold.comparisons, e.1 = t'.1 := by
    intro e he
    simp only [H₀, List.mem_append, List.mem_cons] at he
    rcases he with he | he | he | he
    · rcases hHc e he with ⟨j, hj'⟩ | ⟨a, b, hab, hab'⟩
      · obtain ⟨t', ht', h'⟩ := T.logarithm_comparisons j
        exact ⟨t', ht', by rw [hj', h']⟩
      · obtain ⟨t', ht', h'⟩ := T.gap_comparisons a b hab
        exact ⟨t', ht', by rw [hab', h']⟩
    · obtain ⟨t', ht', h'⟩ := T.logarithm_comparisons X.lead
      exact ⟨t', ht', by rw [he]; simp only; rw [h']⟩
    · obtain ⟨t', ht', h'⟩ := T.logarithm_comparisons last
      exact ⟨t', ht', by rw [he]; simp only; rw [h']⟩
    · rcases mem_allGapComparisons.mp he with ⟨a, b, hab, rfl⟩
      obtain ⟨t', ht', h'⟩ := T.gap_comparisons a b hab
      exact ⟨t', ht', by simp only [gapExpression]; rw [h']⟩
  refine ⟨Kfin, H₀, hH₀match, fun K H hK hKeep => ?_⟩
  intro i word' hword z hz hready covered
  have paid := leadFringe_sub_child X array R' T seed E' hE t ht i z hz covered
  have hzdom : z ∈ ((T.test i).geometry.room t.sign t.band).domain := hz.1
  have hzfr : z ∈ ((T.test i).geometry.room t.sign t.band).fringe := hz
  have hstart : ((T.test i).geometry.room t.sign t.band).start < z.re := hzdom.1
  have hpstart : (T.test i).path.start < z.re := by
    have h1 := (T.test i).geometry.path_start
    have h2 := (T.test i).geometry.common_start t.sign t.band
    linarith
  have hreadyC : H_cov.Ready (T.test i).path z.re := fun e he =>
    hready e (hKeep e (by simp only [H₀, List.mem_append]; exact Or.inl he))
  have hT₀le : T₀ ≤ (T.test i).path.referenceLog X.lead z.re := by
    have h := hready (RateExpression.logarithm X.lead, T₀) (hKeep _ (by simp [H₀]))
    simpa [RateExpression.eval] using h
  have hlast_eq : (T.test i).path.smallestNode = last := by
    apply Fin.ext
    have h1 := (T.test i).path.smallest_last
    simp only [hlast]
    omega
  have hUerr_le : Real.exp Uerr ≤ (T.test i).path.referenceLog last z.re := by
    have h := hready (RateExpression.logarithm last, Real.exp Uerr) (hKeep _ (by simp [H₀]))
    simpa [RateExpression.eval] using h
  have hsmall_log : (T.test i).path.referenceLog last z.re = Real.exp z.re := by
    rw [← hlast_eq]
    exact (T.test i).path.smallest_log z.re hpstart
  have hUle : Uerr ≤ z.re := by
    rw [hsmall_log, Real.exp_le_exp] at hUerr_le
    exact hUerr_le
  have herr : (T.test i).geometry.error.value z.re ≤ 1 :=
    (T.geometry_error_le_of_mem_room hzdom).trans (hUerr z.re hUle)
  have hgap : ∀ l : Fin m, t.band < l →
      0 ≤ (T.test i).path.referenceLog t.band z.re - (T.test i).path.referenceLog l z.re := by
    intro l hl
    have hmem : (gapExpression t.band l, (0 : ℝ)) ∈ H₀.comparisons := by
      simp only [H₀, List.mem_append, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (mem_allGapComparisons.mpr ⟨t.band, l, hl, rfl⟩)))
    have h := hready _ (hKeep _ hmem)
    simp only [RateExpression.eval, gapExpression] at h
    linarith
  have hbg : ∀ l : Fin m, ((T.test i).geometry.determination t.sign t.band).background z l =
      X.baseExtension.background ((T.test i).ordinary.value z) l :=
    fun l => (hrooms i).1 t.sign t.band z hzdom l
  obtain ⟨Wv, s, hW1, hs0, hWdef, hsdef, hnormS, hrealS, hbufS⟩ :=
    leadFringe_scale_bounds X array R' T i t.sign t.band z hzdom hzfr hside hbg herr hgap
  have hWpos : 0 < Wv := lt_of_lt_of_le one_pos hW1
  have hnormL : ∀ l : Fin m, X.lead ≤ l →
      ‖flagScales X.baseExtension ((T.test i).input z) l‖ ≤ Wv :=
    fun l hl => hnormS l (by rw [hj]; exact hl)
  have hscale_lead : (flagScales X.baseExtension ((T.test i).input z) X.lead).re = s := by
    rw [flagScales_input_eq_scale X.baseExtension (T.test i) hzdom hbg X.lead, hsdef, hj]
  have hordeq : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
    funext j
    simp [complexOrdinaryPart, PacketTest.input]
  have hord : complexOrdinaryPart ((T.test i).input z) ∈ Metric.ball (fun j => (b j : ℂ)) X.radius := by
    rw [hordeq]
    exact (X.boxRoom_sub (hbox i t.sign t.band z hzdom)).2
  set x₀ := (T.test i).input z with hx₀
  have hP1 : 1 ≤ (C * Wv) ^ (m + 1) := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC1 hW1)
  set r : ℝ := ρ / (C * Wv) ^ (m + 1) with hr_def
  have hPpos : 0 < (C * Wv) ^ (m + 1) := by positivity
  have hr : 0 < r := div_pos hρpos hPpos
  have hr1 : r ≤ 1 := by
    rw [hr_def]
    exact (div_le_self hρpos.le hP1).trans hρ1
  have hrC1 : r ≤ C₁ / Wv ^ (m + 1) := by
    rw [hr_def]
    have hWk : 0 < Wv ^ (m + 1) := by positivity
    calc ρ / (C * Wv) ^ (m + 1) ≤ C₁ / (C * Wv) ^ (m + 1) :=
          div_le_div_of_nonneg_right hρC₁ hPpos.le
      _ ≤ C₁ / Wv ^ (m + 1) := by
          apply div_le_div_of_nonneg_left hC₁pos.le hWk
          exact pow_le_pow_left₀ hWpos.le (le_mul_of_one_le_left hWpos.le hC1) _
  have hrε : r ≤ ε₀ / (C₀ * Wv) ^ (m + 1) := by
    rw [hr_def]
    have hC0pos : 0 < C₀ * Wv := mul_pos (lt_of_lt_of_le one_pos hC₀) hWpos
    have hle : (C₀ * Wv) ^ (m + 1) ≤ (C * Wv) ^ (m + 1) :=
      pow_le_pow_left₀ hC0pos.le (mul_le_mul_of_nonneg_right hCC₀ hWpos.le) _
    calc ρ / (C * Wv) ^ (m + 1) ≤ ε₀ / (C * Wv) ^ (m + 1) :=
          div_le_div_of_nonneg_right hρε₀ hPpos.le
      _ ≤ ε₀ / (C₀ * Wv) ^ (m + 1) := div_le_div_of_nonneg_left hε₀.le (by positivity) hle
  have hrmot : r ≤ 1 / (Cpm * Wv) ^ (m + 1) := by
    rw [hr_def]
    have hle : (Cpm * Wv) ^ (m + 1) ≤ (C * Wv) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCCpm hWpos.le) _
    calc ρ / (C * Wv) ^ (m + 1) ≤ 1 / (C * Wv) ^ (m + 1) :=
          div_le_div_of_nonneg_right hρ1 hPpos.le
      _ ≤ 1 / (Cpm * Wv) ^ (m + 1) := div_le_div_of_nonneg_left zero_le_one (by positivity) hle
  obtain ⟨g, hg, hmod, hosc⟩ := hbl Wv hW1 x₀ hord hnormL r hr hrC1
  have hpos : 0 < binModulus X.extension X.binNode x₀ := by
    rw [hmod x₀ (Metric.mem_ball_self hr)]
    exact Real.exp_pos _
  have hs : ∀ y ∈ Metric.ball x₀ r, s - 1 ≤ (flagScales X.baseExtension y X.lead).re := by
    intro y hy
    have hdist : ‖y - x₀‖ < 1 / (Cpm * Wv) ^ (m + 1) := by
      have := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at this
      exact this.trans_le hrmot
    have hm := hpm X.lead Wv 1 hW1 zero_lt_one le_rfl x₀ y hord hnormL hdist
    have hdiff : ‖flagScales X.baseExtension y X.lead - flagScales X.baseExtension x₀ X.lead‖ ≤ 1 :=
      hm.2.2.2.2 X.lead le_rfl
    have hre := Complex.abs_re_le_norm (flagScales X.baseExtension y X.lead - flagScales X.baseExtension x₀ X.lead)
    rw [Complex.sub_re] at hre
    have := (abs_le.mp (hre.trans hdiff)).1
    linarith
  have hcover_r : ∀ q : ℤ, binModulus X.extension X.binNode x₀ ∈ Set.Icc ((2:ℝ)^(q-1)) ((2:ℝ)^(q+1)) →
      Metric.ball x₀ r ⊆ X.expansionDomain N ε q := by
    intro q hq
    have hz' : z ∈ ((T.test i).geometry.room t.sign X.lead).fringe := by
      rw [← hj]
      exact hzfr
    have hbase := hHcP (T.test i).errorFromStart (fun sign j z hz => hbox i sign j z hz) (hrooms i)
      (T.geometry_bound i) ((T.buffer_bound i).trans (le_max_left _ _))
      ((T.polylog_bound i).trans (le_max_right _ _)) (T.errorFromStart_error_le i)
      t.sign z hz' hreadyC q Wv hW1 hq hnormL
    exact (Metric.ball_subset_ball hrε).trans hbase
  have hK₁0 : 0 ≤ max K₁ 0 := le_max_right _ _
  have hKbound : ∀ p : ℤ, ∀ x ∈ X.expansionDomain N ε p,
      ‖X.centralValue x - ∑ᶠ ν ∈ {ν : ℝ | ν ∈ X.chargeSet ∧ ν < N},
        (if hν : 0 ≤ ν then (X.pres ν hν false p).chargePart x else 0)‖ ≤
        max K₁ 0 * Real.exp (-((N - ε) * X.leadCoeff * (flagScales X.baseExtension x X.lead).re)) := by
    intro p x hx
    exact (hK₁ p x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hw : word'.length ≤ Dmax := Finset.le_sup (f := List.length) hword
  have hCwp : ∀ (p : ℤ) (v : List (ComplexDerivativeSlot (n + k))), v.length ≤ Dmax →
      ‖complexIndependentJet v (fun x => (X.weight p x : ℂ)) x₀‖ ≤ Cw / r ^ v.length :=
    fun p v hv => hCwU p x₀ r g hr hr1 hg hmod hosc v hv
  have hpt := leadPoint_jet_bound X array harray R' T E' t ht hj hb hpres i z hzfr paid N ε (max K₁ 0) s r hN hε
    hK₁0 hKbound hr hr1 hcover_r g hg hmod hpos hs Dmax word' hw (Bf word') Cw (hBf0 word') hCw0 (hBf word') hCwp
  have hBfle : Bf word' ≤ Bmax := hBw_le word' hword
  rw [← hsdef]
  refine hpt.trans ?_
  -- abbreviations
  set E : ℝ := (N - ε) * X.leadCoeff with hEdef
  have hEval : E = max 0 t.budget + 7 / 8 := by
    rw [hEdef, hN, hε]
    field_simp
    ring
  set L : ℝ := (T.test i).path.referenceLog t.band z.re with hLdef
  have hWL : Wv = Real.exp (L + 1) := by rw [hWdef]
  have hL1 : 1 < L := (T.test i).geometry.reference_positive t.sign t.band t.band z.re hstart
  have hT₀L : T₀ ≤ L := by rw [hLdef, hj]; exact hT₀le
  have hspow : (T.test i).geometry.sidePower ≤ 4 := (T.test i).geometry.sidePower_upper
  have hexpL : Real.exp L / (T.commonBound * Real.rpow L (4 + 1)) ≤ s := by
    have hmono : Real.rpow L ((T.test i).geometry.sidePower + 1) ≤ Real.rpow L (4 + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hCbpos : 0 < T.commonBound * Real.rpow L ((T.test i).geometry.sidePower + 1) :=
      mul_pos hCb (Real.rpow_pos_of_pos (by linarith) _)
    calc Real.exp L / (T.commonBound * Real.rpow L (4 + 1))
        ≤ Real.exp L / (T.commonBound * Real.rpow L ((T.test i).geometry.sidePower + 1)) :=
          div_le_div_of_nonneg_left (Real.exp_pos L).le hCbpos (mul_le_mul_of_nonneg_left hmono hCb.le)
      _ ≤ s := hbufS
  have hMabsL := hTabs L s hT₀L hexpL
  have hM2 : ((2 * (m + 1) * Dmax : ℕ) : ℝ) * L ≤ 2 * ((m : ℝ) + 1) * ((Dmax : ℝ) + 1) * L := by
    have hcast : ((2 * (m + 1) * Dmax : ℕ) : ℝ) = 2 * ((m : ℝ) + 1) * (Dmax : ℝ) := by
      push_cast
      ring
    have hle : 2 * ((m : ℝ) + 1) * (Dmax : ℝ) ≤ 2 * ((m : ℝ) + 1) * ((Dmax : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hcast]
    exact mul_le_mul_of_nonneg_right hle (by linarith)
  have hexpM2 : Real.exp (((2 * (m + 1) * Dmax : ℕ) : ℝ) * L) ≤ Real.exp (7 / 8 * s) :=
    Real.exp_le_exp.mpr (hM2.trans hMabsL)
  have hBmax0 : 0 ≤ Bmax := Finset.sum_nonneg fun w _ => abs_nonneg _
  have hXX : 0 ≤ max K₁ 0 * Real.exp E := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hKfin0 : 0 ≤ Kfin := by
    rw [hKfin]
    have h1 : 0 ≤ 3 * Bmax * Cw * (max K₁ 0 * Real.exp ((N - ε) * X.leadCoeff)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBmax0) hCw0)
        (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    have h2 : 0 ≤ C ^ (2 * (m + 1) * Dmax) := pow_nonneg (by linarith) _
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 (by positivity)) h2) (Real.exp_pos _).le)
      (pow_nonneg hρpos.le _)
  have hu : (1 / r ^ Dmax) = (C * Wv) ^ ((m + 1) * Dmax) / ρ ^ Dmax := by
    rw [hr_def, div_pow, one_div_div, ← pow_mul]
  have hu2 : (1 / r ^ Dmax) ^ 2 = C ^ (2 * (m + 1) * Dmax) * Wv ^ (2 * (m + 1) * Dmax) / ρ ^ (2 * Dmax) := by
    rw [hu, div_pow, ← pow_mul, ← pow_mul, mul_pow]
    ring
  have hWpow : Wv ^ (2 * (m + 1) * Dmax) =
      Real.exp (((2 * (m + 1) * Dmax : ℕ) : ℝ) * L) * Real.exp ((2 * (m + 1) * Dmax : ℕ) : ℝ) := by
    rw [hWL, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hq2 : (1 / r ^ Dmax) ^ 2 = (C ^ (2 * (m + 1) * Dmax) / ρ ^ (2 * Dmax)) *
      (Real.exp (((2 * (m + 1) * Dmax : ℕ) : ℝ) * L) * Real.exp ((2 * (m + 1) * Dmax : ℕ) : ℝ)) := by
    rw [hu2, hWpow]
    ring
  have hEs : Real.exp (7 / 8 * s) * Real.exp (-(E * s)) = Real.exp (-(max 0 t.budget) * s) := by
    rw [← Real.exp_add]
    congr 1
    rw [hEval]
    ring
  have hfac : 0 ≤ C ^ (2 * (m + 1) * Dmax) / ρ ^ (2 * Dmax) :=
    div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρpos.le _)
  have hp0 : 0 ≤ Real.exp (((2 * (m + 1) * Dmax : ℕ) : ℝ) * L) * Real.exp ((2 * (m + 1) * Dmax : ℕ) : ℝ) :=
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hp' : Real.exp (((2 * (m + 1) * Dmax : ℕ) : ℝ) * L) * Real.exp ((2 * (m + 1) * Dmax : ℕ) : ℝ) ≤
      Real.exp (7 / 8 * s) * Real.exp ((2 * (m + 1) * Dmax : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hexpM2 (Real.exp_pos _).le
  have hA0 : 0 ≤ 3 * Bf word' * Cw * (max K₁ 0 * Real.exp E) * ((Dmax : ℝ) + 1) ^ Dmax :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hBf0 word')) hCw0) hXX) (by positivity)
  have hA : 3 * Bf word' * Cw * (max K₁ 0 * Real.exp E) * ((Dmax : ℝ) + 1) ^ Dmax ≤
      3 * Bmax * Cw * (max K₁ 0 * Real.exp E) * ((Dmax : ℝ) + 1) ^ Dmax := by
    have h2 : 3 * Bf word' * Cw ≤ 3 * Bmax * Cw :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBfle (by norm_num)) hCw0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hXX) (by positivity)
  have hmono := leadProd_mono hA0 hA hfac hp0 hp' (Real.exp_pos (-(E * s))).le
  have hLHS : 3 * (Bf word' * (Cw / r ^ Dmax) * ((max K₁ 0 * Real.exp E * Real.exp (-(E * s))) *
      ((Dmax : ℝ) + 1) ^ Dmax / r ^ Dmax)) =
      3 * Bf word' * Cw * (max K₁ 0 * Real.exp E) * ((Dmax : ℝ) + 1) ^ Dmax * (1 / r ^ Dmax) ^ 2 *
        Real.exp (-(E * s)) := by
    ring
  calc 3 * (Bf word' * (Cw / r ^ Dmax) * ((max K₁ 0 * Real.exp E * Real.exp (-(E * s))) *
          ((Dmax : ℝ) + 1) ^ Dmax / r ^ Dmax))
      = 3 * Bf word' * Cw * (max K₁ 0 * Real.exp E) * ((Dmax : ℝ) + 1) ^ Dmax * (1 / r ^ Dmax) ^ 2 *
          Real.exp (-(E * s)) := hLHS
    _ = 3 * Bf word' * Cw * (max K₁ 0 * Real.exp E) * ((Dmax : ℝ) + 1) ^ Dmax *
          (C ^ (2 * (m + 1) * Dmax) / ρ ^ (2 * Dmax)) *
          (Real.exp (((2 * (m + 1) * Dmax : ℕ) : ℝ) * L) * Real.exp ((2 * (m + 1) * Dmax : ℕ) : ℝ)) *
          Real.exp (-(E * s)) := by rw [hq2]; ring
    _ ≤ 3 * Bmax * Cw * (max K₁ 0 * Real.exp E) * ((Dmax : ℝ) + 1) ^ Dmax *
          (C ^ (2 * (m + 1) * Dmax) / ρ ^ (2 * Dmax)) *
          (Real.exp (7 / 8 * s) * Real.exp ((2 * (m + 1) * Dmax : ℕ) : ℝ)) * Real.exp (-(E * s)) := hmono
    _ = 3 * Bmax * Cw * (max K₁ 0 * Real.exp E) * ((Dmax : ℝ) + 1) ^ Dmax *
        (C ^ (2 * (m + 1) * Dmax) * Real.exp ((2 * (m + 1) * Dmax : ℕ) : ℝ) / ρ ^ (2 * Dmax)) *
        (Real.exp (7 / 8 * s) * Real.exp (-(E * s))) := by ring
    _ = Kfin * Real.exp (-(max 0 t.budget) * s) := by
          rw [← hEs, hKfin]
          ring
    _ ≤ Kfin * Real.exp (-t.budget * s) := by
          apply mul_le_mul_of_nonneg_left _ hKfin0
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_right hbud hs0]
    _ ≤ K * Real.exp (-t.budget * s) := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

end Hilbert16.MixedLayers
